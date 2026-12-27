import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s41489 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506487) (lf 57349) (lf 57349)) (node (lf 7969822190145161576596) (lf 1135023662652096540) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 101717107974297) (lf 666607517010395144) (lf 101717107974297) (lf 101717107974297)) (node (lf 1810587) (lf 93469226434602) (lf 1810587) (lf 1810587))) (node (node (lf 13745036271621) (lf 3309929) (lf 13745036271621) (lf 13745036271621)) (node (lf 99517413499013) (lf 116560447045686) (lf 99517413499013) (lf 99517413499013)) (node (lf 1614019) (lf 74774173319176) (lf 1614019) (lf 1614019)) (node (lf 7315693637) (lf 9002839860469435924516) (lf 7315693637) (lf 7315693637))) (node (node (lf 774698310208405636) (lf 13087703092) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12684992683) (lf 1098994316951322636) (lf 12684992683) (lf 12684992683)) (node (lf 13758980235) (lf 7231952416195958210572) (lf 13758980235) (lf 13758980235)) (node (lf 7852433461) (lf 103366039044146) (lf 7852433461) (lf 7852433461))) (node (node (lf 46731190542357) (lf 900803493189877784) (lf 46731190542357) (lf 46731190542357)) (node (lf 103915996995749) (lf 116009885892650) (lf 103915996995749) (lf 103915996995749)) (node (lf 134704738771141) (lf 78072708202510) (lf 134704738771141) (lf 134704738771141)) (lf 3195139))) (node (node (node (lf 1335435) (lf 3375433) (lf 1335435) (lf 1335435)) (node (lf 10478164980977407000588) (lf 7527082322370501181480) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 138001528627387) (lf 6789140484234552836104) (lf 138001528627387) (lf 138001528627387)) (node (lf 6241820749) (lf 1098979474886524984) (lf 6241820749) (lf 6241820749))) (node (node (lf 110512261111943) (lf 3424633) (lf 110512261111943) (lf 110512261111943)) (node (lf 819747502366670982) (lf 116561923440716) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 117111747289221) (lf 9002650696090946486284) (lf 117111747289221) (lf 117111747289221)) (node (lf 15503777959) (lf 6789167522324991524902) (lf 15503777959) (lf 15503777959))) (node (node (lf 87420906365067) (lf 13690830883) (lf 87420906365067) (lf 87420906365067)) (node (lf 4228177935) (lf 116008409726996) (lf 4228177935) (lf 4228177935)) (node (lf 121509793800333) (lf 76973196574732) (lf 121509793800333) (lf 121509793800333)) (node (lf 9298262528114529304756) (lf 855785089639366712) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 7822230218758660702340) (lf 109961363914776) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 6936804533563976614036) (lf 116011094704184) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1540279456575832086) (lf 846766899831537684) (lf 1540279456575832086) (lf 1540279456575832086)) (lf 3457297))) (node (node (node (lf 9463472261) (lf 3342673) (lf 9463472261) (lf 9463472261)) (node (lf 105014032031887) (lf 102266124582956) (lf 105014032031887) (lf 105014032031887)) (node (lf 9224227824150619963546) (lf 6789167505832317108232) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1585320401323098192) (lf 134151156957264) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 2885787659) (lf 3441023) (lf 2885787659) (lf 2885787659)) (node (lf 10920940888539839889416) (lf 950360685572194312) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 13893165191) (lf 87970326118412) (lf 13893165191) (lf 13893165191)) (node (lf 137454725709994) (lf 91266713518118) (lf 137454725709994) (lf 137454725709994))) (node (node (lf 44531361898505) (lf 16912769148) (lf 44531361898505) (lf 44531361898505)) (node (lf 92487031319406406334308386) (lf 14966587502) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 122059683872966) (lf 87970460581902) (lf 122059683872966) (lf 122059683872966)) (node (lf 8389615675) (lf 104466222006334) (lf 8389615675) (lf 8389615675))) (node (node (lf 10671546515) (lf 810740295393411100) (lf 10671546515) (lf 10671546515)) (node (lf 101717107957927) (lf 134154580099188) (lf 101717107957927) (lf 101717107957927)) (node (lf 1777753) (lf 103364026007572) (lf 1777753) (lf 1777753)) (lf 3473693))) (node (node (node (lf 1543626759) (lf 3318163) (lf 1543626759) (lf 1543626759)) (node (lf 352291) (lf 100067638165556) (lf 352291) (lf 352291)) (node (lf 4228341815) (lf 828737105609293832) (lf 4228341815) (lf 4228341815)) (node (lf 1925351) (lf 765702101975515172) (lf 1925351) (lf 1925351))) (node (node (lf 15944059559941) (lf 116561319460892) (lf 15944059559941) (lf 15944059559941)) (node (lf 7181131819) (lf 1004403881369075724) (lf 7181131819) (lf 7181131819)) (node (lf 99135754527527676485861384) (lf 747674510937079820) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 13651140117478999998514) (lf 103365502369834) (lf 13651140117478999998514) (lf 13651140117478999998514))) (node (node (lf 10805715081) (lf 98965710602256) (lf 10805715081) (lf 10805715081)) (node (lf 1482805) (lf 122606553251876) (lf 1482805) (lf 1482805)) (node (lf 12396644407632502292496) (lf 765690009226657806) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16980599029) (lf 1098986069003436100) (lf 16980599029) (lf 16980599029))) (node (node (lf 84122774184073) (lf 12214255644) (lf 84122774184073) (lf 84122774184073)) (node (lf 9076626847213796245654) (lf 630578719991365640) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14564270233) (lf 90170691797028) (lf 14564270233) (lf 14564270233)) (lf 3211559)))) (node (node (node (node (lf 155659) (lf 3359035) (lf 155659) (lf 155659)) (node (lf 1269787) (lf 6863008537417445982238) (lf 1269787) (lf 1269787)) (node (lf 101717040857256) (lf 738678308946083848) (lf 101717040857256) (lf 101717040857256)) (node (lf 1728715) (lf 828760198708920370) (lf 1728715) (lf 1728715))) (node (node (lf 40134926016521) (lf 3244397) (lf 40134926016521) (lf 40134926016521)) (node (lf 8412526040113757855906) (lf 109963645616186) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 46734412161093) (lf 1098953083654569992) (lf 46734412161093) (lf 46734412161093)) (node (lf 6778560549) (lf 103365099765796) (lf 6778560549) (lf 6778560549))) (node (node (lf 918828891447050372) (lf 13087719478) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 103915460059277) (lf 950352989393338382) (lf 103915460059277) (lf 103915460059277)) (node (lf 1679437) (lf 828739304632549388) (lf 1679437) (lf 1679437)) (node (lf 112434676543674628493180980) (lf 9002893911361545863218) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 83418980840614172431630340) (lf 7379454317788934766616) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134702322573477) (lf 116009886138410) (lf 134702322573477) (lf 134702322573477)) (node (lf 134705007206549) (lf 1098956382189453326) (lf 134705007206549) (lf 134705007206549)) (lf 3318163))) (node (node (node (lf 7158066364012550996100) (lf 3539273) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1279072873654419468) (lf 102265856147496) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 103916399583387) (lf 738665112659066888) (lf 103916399583387) (lf 103916399583387)) (node (lf 6241755165) (lf 12617777256) (lf 6241755165) (lf 6241755165))) (node (node (lf 92919001391241) (lf 3187075) (lf 92919001391241) (lf 92919001391241)) (node (lf 1035927981061849222) (lf 123159127523406) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8412634141899923931268) (lf 6789068428839538032652) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047258185) (lf 846777896155938854) (lf 7047258185) (lf 7047258185))) (node (node (lf 113810124972175) (lf 13825064995) (lf 113810124972175) (lf 113810124972175)) (node (lf 1360147564766478350) (lf 122606687879206) (lf 1360147564766478350) (lf 1360147564766478350)) (node (lf 120960038027404) (lf 1098955282677825548) (lf 120960038027404) (lf 120960038027404)) (node (lf 135805928259766) (lf 882806689282687032) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 1677910035) (lf 123155503644696) (lf 1677910035) (lf 1677910035)) (node (lf 9002857884217955877012) (lf 950367285863284792) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2023641) (lf 6789167512429386874900) (lf 2023641) (lf 2023641)) (lf 3277077))) (node (node (node (lf 10000375941) (lf 3473749) (lf 10000375941) (lf 10000375941)) (node (lf 8191210140627843072142) (lf 113261241024556) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 139100906021045) (lf 765686710423339016) (lf 139100906021045) (lf 139100906021045)) (node (lf 193520556769360) (lf 134151156957292) (lf 193520556769360) (lf 193520556769360))) (node (node (lf 11476770955) (lf 1597475) (lf 11476770955) (lf 11476770955)) (node (lf 101716168335525) (lf 116007604420616) (lf 101716168335525) (lf 101716168335525)) (node (lf 44535120453701) (lf 1098966279404814348) (lf 44535120453701) (lf 44535120453701)) (node (lf 68726792233005) (lf 6789203553321033809962) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1225023080250851340) (lf 7822104113566684741648) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 100617462112403) (lf 950357388916310052) (lf 100617462112403) (lf 100617462112403)) (node (lf 999912930287337614) (lf 6789140487533087719438) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16980599027) (lf 12617318480) (lf 16980599027) (lf 16980599027))) (node (node (lf 12282159239) (lf 837764092583575580) (lf 12282159239) (lf 12282159239)) (node (lf 105015777091735) (lf 116011630723140) (lf 105015777091735) (lf 105015777091735)) (node (lf 5973385241) (lf 81371243282452) (lf 5973385241) (lf 5973385241)) (lf 3408159))) (node (node (node (lf 11208302727) (lf 3473761) (lf 11208302727) (lf 11208302727)) (node (lf 1400995) (lf 109963242962996) (lf 1400995) (lf 1400995)) (node (lf 4228309023) (lf 103363220668424) (lf 4228309023) (lf 4228309023)) (node (lf 1990891) (lf 6789203550022498926628) (lf 1990891) (lf 1990891))) (node (node (lf 24740957888517) (lf 13087522846) (lf 24740957888517) (lf 24740957888517)) (node (lf 837764100167843978) (lf 950363984375562252) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 972888033719779464) (lf 7010528436916257636364) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16577880243) (lf 882798992432857130) (lf 16577880243) (lf 16577880243))) (node (node (lf 3422724115) (lf 109960827043856) (lf 3422724115) (lf 3422724115)) (node (lf 29140480991253) (lf 116011094556710) (lf 29140480991253) (lf 29140480991253)) (node (lf 942163) (lf 9002839848374808018958) (lf 942163) (lf 942163)) (node (lf 16980549821) (lf 134148204118096) (lf 16980549821) (lf 16980549821))) (node (node (lf 101715094462601) (lf 954865381221548060) (lf 101715094462601) (lf 101715094462601)) (node (lf 31339772813353) (lf 720654014831771656) (lf 31339772813353) (lf 31339772813353)) (node (lf 761883) (lf 828753601639153702) (lf 761883) (lf 761883)) (lf 3457321)))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 1204357) (lf 1204357)) (node (lf 3959660571) (lf 112160789856286) (lf 3959660571) (lf 3959660571)) (node (lf 1531963) (lf 828750301493657608) (lf 1531963) (lf 1531963)) (node (lf 1663131) (lf 1098976176351641650) (lf 1663131) (lf 1663131))) (node (node (lf 79791760605864921497911300) (lf 3482023) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1368103) (lf 123157785346106) (lf 1368103) (lf 1368103)) (node (lf 97926681115941660810297348) (lf 5460875833932270125068) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 134155788124324) (lf 882795693897973796) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 1140973579) (lf 13087752250) (lf 1140973579) (lf 1140973579)) (node (lf 103915460010125) (lf 122606285127700) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535388872717) (lf 103363489103884) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104664461525) (lf 1098976173398802482) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 117110136283283) (lf 98966247473176) (lf 117110136283283) (lf 117110136283283)) (node (lf 134702859493557) (lf 116011094655026) (lf 134702859493557) (lf 134702859493557)) (node (lf 9003002018649834406036) (lf 828750302298963988) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3293449))) (node (node (node (lf 2483101701) (lf 3457357) (lf 2483101701) (lf 2483101701)) (node (lf 1288063580369010710) (lf 116559507521576) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 138001528610995) (lf 6567788562548890320904) (lf 138001528610995) (lf 138001528610995)) (node (lf 16980386013) (lf 104464342941758) (lf 16980386013) (lf 16980386013))) (node (node (lf 6198790635083801870468) (lf 3416479) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 57727112241189) (lf 138553498501216) (lf 57727112241189) (lf 57727112241189)) (node (lf 5302198343) (lf 738678309214519308) (lf 5302198343) (lf 5302198343)) (node (lf 1925227) (lf 828753598149492774) (lf 1925227) (lf 1925227))) (node (node (lf 7600770206283894702214) (lf 14227767331) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1384593) (lf 14161510560) (lf 1384593) (lf 1384593)) (node (lf 61028331806735) (lf 738678309348737038) (lf 61028331806735) (lf 61028331806735)) (node (lf 206715971371064) (lf 1098979471933440056) (lf 206715971371064) (lf 206715971371064))) (node (node (lf 2080563219) (lf 7822338305145354944536) (lf 2080563219) (lf 2080563219)) (node (lf 31339772796967) (lf 122607895429176) (lf 31339772796967) (lf 31339772796967)) (node (lf 1728663) (lf 801722104780570644) (lf 1728663) (lf 1728663)) (lf 3375385))) (node (node (node (lf 13221666949) (lf 3408215) (lf 13221666949) (lf 13221666949)) (node (lf 123705863954577) (lf 7527172396562072010796) (lf 123705863954577) (lf 123705863954577)) (node (lf 1135011022429913260) (lf 801715507442368520) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 876647) (lf 7010510435711887654948) (lf 876647) (lf 876647))) (node (node (lf 13624270987) (lf 13087408144) (lf 13624270987) (lf 13624270987)) (node (lf 12416524453) (lf 122606285062156) (lf 12416524453) (lf 12416524453)) (node (lf 57729796874309) (lf 846766899294666764) (lf 57729796874309) (lf 57729796874309)) (node (lf 110016824868412175078228012) (lf 7231952432688632627242) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 88520417992845) (lf 1008885487810871312) (lf 88520417992845) (lf 88520417992845)) (node (lf 133602810945683) (lf 116011094540324) (lf 133602810945683) (lf 133602810945683)) (node (lf 53331750412361) (lf 738668411596603406) (lf 53331750412361) (lf 53331750412361)) (node (lf 16846250171) (lf 12617367660) (lf 16846250171) (lf 16846250171))) (node (node (lf 31337759285257) (lf 927836086473162780) (lf 31337759285257) (lf 31337759285257)) (node (lf 105015642841255) (lf 14966161512) (lf 105015642841255) (lf 105015642841255)) (node (lf 729161) (lf 801730904363253796) (lf 729161) (lf 729161)) (lf 3522847))) (node (node (node (lf 13355835527) (lf 3162467) (lf 13355835527) (lf 13355835527)) (node (lf 88253503491431971867082756) (lf 123157382692916) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 105015911309471) (lf 7231979435594699227144) (lf 105015911309471) (lf 105015911309471)) (node (lf 1990819) (lf 801730900873592868) (lf 1990819) (lf 1990819))) (node (node (lf 81000834017446539126980612) (lf 918841537642201128) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1053944578863022218) (lf 76971384635404) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 118760746287240) (lf 9002776796880513089548) (lf 118760746287240) (lf 118760746287240)) (node (lf 8389566579) (lf 93465871188010) (lf 8389566579) (lf 8389566579))) (node (node (lf 12013707411) (lf 123154966773776) (lf 12013707411) (lf 12013707411)) (node (lf 64325255864357) (lf 122606687469606) (lf 64325255864357) (lf 64325255864357)) (node (lf 1990867) (lf 103363623354382) (lf 1990867) (lf 1990867)) (node (lf 25636585534) (lf 134148204118124) (lf 25636585534) (lf 25636585534))) (node (node (lf 101715094446217) (lf 14227767324) (lf 101715094446217) (lf 101715094446217)) (node (lf 3825655849) (lf 846754804398145544) (lf 3825655849) (lf 3825655849)) (node (lf 1007691) (lf 91270203375654) (lf 1007691) (lf 1007691)) (lf 3162419)))) (node (node (node (node (lf 1204359) (lf 3260741) (lf 1204359) (lf 1204359)) (node (lf 12550660251) (lf 138549069316126) (lf 12550660251) (lf 12550660251)) (node (lf 94905178124557991190806554) (lf 87970057912328) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6510321749) (lf 101165807829048) (lf 6510321749) (lf 6510321749))) (node (node (lf 84122371432583) (lf 3309941) (lf 84122371432583) (lf 84122371432583)) (node (lf 100616656707719) (lf 116561655005256) (lf 100616656707719) (lf 100616656707719)) (node (lf 112713432342661) (lf 846754804666581004) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047274535) (lf 90167202086948) (lf 7047274535) (lf 7047274535))) (node (node (lf 5301739535) (lf 13422362659) (lf 5301739535) (lf 5301739535)) (node (lf 7449436199) (lf 116011094409236) (lf 7449436199) (lf 7449436199)) (node (lf 100344237589254090412032012) (lf 855760902262603788) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1135041812513980628) (lf 103366441926712) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 117110136283269) (lf 7379517368183718068248) (lf 117110136283269) (lf 117110136283269)) (node (lf 103915996881045) (lf 122607492726834) (lf 103915996881045) (lf 103915996881045)) (node (lf 729111) (lf 1098966279941685268) (lf 729111) (lf 729111)) (lf 3326221))) (node (node (node (lf 4630618117) (lf 3457359) (lf 4630618117) (lf 4630618117)) (node (lf 88521357615247) (lf 7822320299542938452008) (lf 88521357615247) (lf 88521357615247)) (node (lf 138001260109995) (lf 747672310303211528) (lf 138001260109995) (lf 138001260109995)) (node (lf 1843423) (lf 107762877825092) (lf 1843423) (lf 1843423))) (node (node (lf 7379454317793767399558) (lf 3539325) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 31338833158153) (lf 122606285029384) (lf 31338833158153) (lf 31338833158153)) (node (lf 13893181639) (lf 828750301762093068) (lf 13893181639) (lf 13893181639)) (node (lf 7449960523) (lf 103365233967142) (lf 7449960523) (lf 7449960523))) (node (node (lf 927828394254614662) (lf 15033172003) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 30240126951443) (lf 10738098256) (lf 30240126951443) (lf 30240126951443)) (node (lf 12322920481182758551566) (lf 103364831592462) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 2056315) (lf 101162452615224) (lf 2056315) (lf 2056315))) (node (node (lf 10268893331) (lf 927828389891653660) (lf 10268893331) (lf 10268893331)) (node (lf 11437260579666835947542) (lf 116011631607876) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 2023623) (lf 828743702544842772) (lf 2023623) (lf 2023623)) (lf 3490073))) (node (node (node (lf 1006706695) (lf 3359067) (lf 1006706695) (lf 1006706695)) (node (lf 123156108132496) (lf 7600977387255553949740) (lf 123156108132496) (lf 123156108132496)) (node (lf 138551150149804) (lf 7010591485112017682440) (lf 138551150149804) (lf 138551150149804)) (node (lf 1925349) (lf 6567806592340562624548) (lf 1925349) (lf 1925349))) (node (node (lf 1155085) (lf 13087473688) (lf 1155085) (lf 1155085)) (node (lf 1400875) (lf 950352989259120652) (lf 1400875) (lf 1400875)) (node (lf 99135754527527676485877828) (lf 9002749775282748817420) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 909415) (lf 9002839863767970807850) (lf 909415) (lf 909415))) (node (node (lf 10805715087) (lf 7600815242275805528080) (lf 10805715087) (lf 10805715087)) (node (lf 8929061901273753084066) (lf 116009483436068) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 44535388905489) (lf 6789167509130851991566) (lf 44535388905489) (lf 44535388905489)) (node (lf 1711436586065756268) (lf 104460584615998) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 84628054252196339615170568) (lf 927840484519739420) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 135802505322663) (lf 6124949611188743929864) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564368585) (lf 882795697656070180) (lf 14564368585) (lf 14564368585)) (lf 3260709))) (node (node (node (lf 1122313) (lf 3342691) (lf 1122313) (lf 1122313)) (node (lf 88255274414894044026257412) (lf 102266795671606) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12819284126) (lf 882780299124572168) (lf 12819284126) (lf 12819284126)) (node (lf 7852597349) (lf 828752496758816804) (lf 7852597349) (lf 7852597349))) (node (node (lf 112711552835723) (lf 13087637548) (lf 112711552835723) (lf 112711552835723)) (node (lf 59926403964941) (lf 122604942589964) (lf 59926403964941) (lf 59926403964941)) (node (lf 5167996939) (lf 801717706734059532) (lf 5167996939) (lf 5167996939)) (node (lf 8389566565) (lf 846777896961245234) (lf 8389566565) (lf 8389566565))) (node (node (lf 15944596496403) (lf 756688302966538264) (lf 15944596496403) (lf 15944596496403)) (node (lf 103916265447603) (lf 122608164356138) (lf 103916265447603) (lf 103916265447603)) (node (lf 64327135043605) (lf 855762001908449294) (lf 64327135043605) (lf 64327135043605)) (lf 2072801)) (node (node (lf 119309428072601) (lf 1135017065582231580) (lf 119309428072601) (lf 119309428072601)) (node (lf 3825639449) (lf 639585921259388936) (lf 3825639449) (lf 3825639449)) (node (lf 1827037) (lf 828755800662409258) (lf 1827037) (lf 1827037)) (lf 3424565))))) (node (node (node (node (node (lf 90117) (lf 3522871) (lf 90117) (lf 90117)) (node (lf 7969822186296669536392) (lf 92369580261406) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 101717107875993) (lf 666607518621007880) (lf 101717107875993) (lf 101717107875993)) (node (lf 1827019) (lf 93469226631210) (lf 1827019) (lf 1827019))) (node (node (lf 40133315338245) (lf 3342697) (lf 40133315338245) (lf 40133315338245)) (node (lf 125906229502117) (lf 123157516910646) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630403) (lf 1098953083654373384) (lf 1630403) (lf 1630403)) (node (lf 7315693605) (lf 103365099520036) (lf 7315693605) (lf 7315693605))) (node (node (lf 918813498284261508) (lf 12214255651) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11611234445) (lf 116009215311886) (lf 11611234445) (lf 11611234445)) (node (lf 15772278987) (lf 828739302619283468) (lf 15772278987) (lf 15772278987)) (node (lf 68727329300565) (lf 103366039273522) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 46732801155093) (lf 927825091356753944) (lf 46732801155093) (lf 46732801155093)) (node (lf 103915996995733) (lf 116009886089258) (lf 103915996995733) (lf 103915996995733)) (node (lf 119311307415701) (lf 1098956382189256718) (lf 119311307415701) (lf 119311307415701)) (lf 3252619))) (node (node (node (lf 1597579) (lf 3408201) (lf 1597579) (lf 1597579)) (node (lf 1279072873654468628) (lf 7822230227550390878248) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 103916399648939) (lf 846766899026231304) (lf 103916399648939) (lf 103916399648939)) (node (lf 8389369941) (lf 104466222415934) (lf 8389369941) (lf 8389369941))) (node (node (lf 84122371432581) (lf 3449251) (lf 84122371432581) (lf 84122371432581)) (node (lf 1035927981128999074) (lf 123158993305676) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 125908377182341) (lf 720657313635139596) (lf 125908377182341) (lf 125908377182341)) (node (lf 135255433986214) (lf 765703203097755686) (lf 135255433986214) (lf 135255433986214))) (node (node (lf 113809185431691) (lf 13691543628) (lf 113809185431691) (lf 113809185431691)) (node (lf 7449600039) (lf 90170691575844) (lf 7449600039) (lf 7449600039)) (node (lf 120960038027460) (lf 1098955282677628940) (lf 120960038027460) (lf 120960038027460)) (node (lf 1135041811574325428) (lf 855785091249979448) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 954862087049461892) (lf 112160387203096) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9002857885867424759972) (lf 122608164470840) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1777875) (lf 738671708118220820) (lf 1777875) (lf 1777875)) (lf 3490065))) (node (node (node (lf 10000343173) (lf 3375445) (lf 10000343173) (lf 10000343173)) (node (lf 8191075032088930599054) (lf 7527109346167288709164) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 9224218816401005428890) (lf 846770197561163784) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1585320401323098192) (lf 10738303080) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 2885804043) (lf 3473791) (lf 2885804043) (lf 2885804043)) (node (lf 10920940896786378440712) (lf 116011094310920) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 15503777927) (lf 87970326315020) (lf 15503777927) (lf 15503777927)) (node (lf 68726792478797) (lf 1098969576328790054) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 44531361882121) (lf 16913031292) (lf 44531361882121) (lf 44531361882121)) (node (lf 92487031301390908245950482) (lf 134155385176180) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 999912930287337614) (lf 1098966279539032078) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1007731) (lf 107764756643908) (lf 1007731) (lf 1007731))) (node (node (lf 12282159251) (lf 11274616860) (lf 12282159251) (lf 12282159251)) (node (lf 101717107957911) (lf 122608298033214) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510288981) (lf 1098981673104474132) (lf 6510288981) (lf 6510288981)) (lf 3490077))) (node (node (node (lf 2617368583) (lf 3375457) (lf 2617368583) (lf 2617368583)) (node (lf 417827) (lf 7379517383576880857140) (lf 417827) (lf 417827)) (node (lf 4228341791) (lf 9002839845076273135624) (lf 4228341791) (lf 4228341791)) (node (lf 1990887) (lf 765702103586127908) (lf 1990887) (lf 1990887))) (node (node (lf 24740957921293) (lf 10603487262) (lf 24740957921293) (lf 24740957921293)) (node (lf 90068884532266470469812234) (lf 103363488931852) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 110514274869385) (lf 6567806579146423091212) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577896691) (lf 103365502402602) (lf 16577896691) (lf 16577896691))) (node (node (lf 720655664502898824) (lf 100065222246416) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 31339638579237) (lf 1098994318561935396) (lf 31339638579237) (lf 31339638579237)) (node (lf 12396644407632502259728) (lf 9002812826777043746830) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16980598973) (lf 7248609360) (lf 16980598973) (lf 16980598973))) (node (node (lf 101715094462613) (lf 12482723868) (lf 101715094462613) (lf 101715094462613)) (node (lf 9076653869361651826838) (lf 630578721601978376) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1008925627771322520) (lf 1098968479770247204) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 3309863)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391803) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2080612379) (lf 100066161770526) (lf 2080612379) (lf 2080612379)) (node (lf 101717040857240) (lf 747685508200841224) (lf 101717040857240) (lf 101717040857240)) (node (lf 2056403) (lf 103366039699506) (lf 2056403) (lf 2056403))) (node (node (lf 40134926082057) (lf 3309933) (lf 40134926082057) (lf 40134926082057)) (node (lf 8412490009117514285188) (lf 112162668904506) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 55531042054213) (lf 74774173548552) (lf 55531042054213) (lf 55531042054213)) (node (lf 16443547845) (lf 1098981674178215972) (lf 16443547845) (lf 16443547845))) (node (node (lf 918828891648401540) (lf 12482723875) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12684992677) (lf 116011094360078) (lf 12684992677) (lf 12684992677)) (node (lf 59928551710789) (lf 9002839847275296391180) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104664576213) (lf 1098976173398556722) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 83418980840616371454885892) (lf 7527028270378879615000) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 134702322573461) (lf 1098994318964588586) (lf 134702322573461) (lf 134702322573461)) (node (lf 134704470204565) (lf 738678309751390228) (lf 134704470204565) (lf 134704470204565)) (lf 3326211))) (node (node (node (lf 1089541) (lf 3293515) (lf 1089541) (lf 1089541)) (node (lf 1302559) (lf 109962437656616) (lf 1302559) (lf 1302559)) (node (lf 138001394393259) (lf 738665113061720072) (lf 138001394393259) (lf 138001394393259)) (node (lf 8389369885) (lf 12617777260) (lf 8389369885) (lf 8389369885))) (node (node (lf 110511187435657) (lf 3219847) (lf 110511187435657) (lf 110511187435657)) (node (lf 1384489) (lf 138552290541646) (lf 1384489) (lf 1384489)) (node (lf 8412670170696942895236) (lf 846758103201513484) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047258153) (lf 7010591501604692099110) (lf 7047258153) (lf 7047258153))) (node (node (lf 113810124955787) (lf 13825761358) (lf 113810124955787) (lf 113810124955787)) (node (lf 11611218065) (lf 116009886548010) (lf 11611218065) (lf 11611218065)) (node (lf 990904631520952460) (lf 76973196804108) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7852597305) (lf 101162049732664) (lf 7852597305) (lf 7852597305))) (node (node (lf 2080579607) (lf 138548666662936) (lf 2080579607) (lf 2080579607)) (node (lf 9002857885867424645268) (lf 116010825613368) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1777815) (lf 6789203541226405904404) (lf 1777815) (lf 1777815)) (lf 3293461))) (node (node (node (lf 11074117765) (lf 3490133) (lf 11074117765) (lf 11074117765)) (node (lf 8191210140077751713934) (lf 116559775957036) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 139100906021037) (lf 765686710825992200) (lf 139100906021037) (lf 139100906021037)) (node (lf 15101304993) (lf 6272640672762163413028) (lf 15101304993) (lf 15101304993))) (node (node (lf 13624254603) (lf 9663963152) (lf 13624254603) (lf 13624254603)) (node (lf 92919941079177) (lf 1004380791624548364) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729259987013) (lf 6272631652368769122316) (lf 57729259987013) (lf 57729259987013)) (node (lf 13429788191944845590604) (lf 801734199408476202) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 1225023080250851336) (lf 756683904920027152) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 133602945179827) (lf 1004400584444756004) (lf 133602945179827) (lf 133602945179827)) (node (lf 44535523156041) (lf 846766899428884494) (lf 44535523156041) (lf 44535523156041)) (node (lf 16980599019) (lf 12617351248) (lf 16980599019) (lf 16980599019))) (node (node (lf 1253401) (lf 11543085084) (lf 1253401) (lf 1253401)) (node (lf 135802505339063) (lf 116011630952516) (lf 135802505339063) (lf 135802505339063)) (node (lf 6510288969) (lf 1098959680724369428) (lf 6510288969) (lf 6510288969)) (lf 3440927))) (node (node (node (lf 13355786375) (lf 3490145) (lf 13355786375) (lf 13355786375)) (node (lf 1466531) (lf 112162266251316) (lf 1466531) (lf 1466531)) (node (lf 516151) (lf 103363220701192) (lf 516151) (lf 516151)) (node (lf 1925315) (lf 846774597486788644) (lf 1925315) (lf 1925315))) (node (node (lf 42334217805837) (lf 11275624488) (lf 42334217805837) (lf 42334217805837)) (node (lf 1053944578930204834) (lf 1004407179904008204) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 110514207752328) (lf 765688907835981836) (lf 110514207752328) (lf 110514207752328)) (node (lf 16846315699) (lf 93465468338218) (lf 16846315699) (lf 16846315699))) (node (node (lf 3422740499) (lf 112159850332176) (lf 3422740499) (lf 3422740499)) (node (lf 64324987412517) (lf 122608164323366) (lf 64324987412517) (lf 64324987412517)) (node (lf 679955) (lf 855787292823371790) (lf 679955) (lf 679955)) (node (lf 16980353213) (lf 7382859880) (lf 16980353213) (lf 16980353213))) (node (node (lf 88520954912905) (lf 13422362652) (lf 88520954912905) (lf 88520954912905)) (node (lf 31339772813337) (lf 6051171642093026263048) (lf 31339772813337) (lf 31339772813337)) (node (lf 680011) (lf 103365234393126) (lf 680011) (lf 680011)) (lf 3162411)))) (node (node (node (node (lf 1335429) (lf 3178821) (lf 1335429) (lf 1335429)) (node (lf 3959676955) (lf 113260301500446) (lf 3959676955) (lf 3959676955)) (node (lf 34638576115755) (lf 103364831543304) (lf 34638576115755) (lf 34638576115755)) (node (lf 2056347) (lf 103366442352696) (lf 2056347) (lf 2056347))) (node (node (lf 79791760605869319544422404) (lf 3391859) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 3691323431) (lf 138550948364346) (lf 3691323431) (lf 3691323431)) (node (lf 97926681115943859833552900) (lf 720654015100207116) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892455) (lf 90166933454884) (lf 1892455) (lf 1892455))) (node (node (lf 1140973575) (lf 954870335869190202) (lf 1140973575) (lf 1140973575)) (node (lf 846771849111306380) (lf 950350790772703252) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 59928820162573) (lf 103363489136652) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104664461493) (lf 882808893406216248) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 99516071190661) (lf 7379508360984463310872) (lf 99516071190661) (lf 99516071190661)) (node (lf 101716973625493) (lf 1004407182454145074) (lf 101716973625493) (lf 101716973625493)) (node (lf 9002984002601856041108) (lf 103364831641620) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3326217))) (node (node (node (lf 4630585349) (lf 3490125) (lf 4630585349) (lf 4630585349)) (node (lf 1288063580369010702) (lf 123156577386536) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 105015911211163) (lf 6789149491433807593480) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832804045) (lf 104464342958142) (lf 14832804045) (lf 14832804045))) (node (node (lf 7379382255801213173892) (lf 3441021) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 31338833174537) (lf 7822338331533634011208) (lf 31338833174537) (lf 31338833174537)) (node (lf 6912811079) (lf 747685508469276684) (lf 6912811079) (lf 6912811079)) (node (lf 7449976939) (lf 828753598283710502) (lf 7449976939) (lf 7449976939))) (node (node (lf 927820697673220230) (lf 14228414548) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 11544101008) (lf 14966816928) (lf 11544101008) (lf 11544101008)) (node (lf 61028197523471) (lf 747685508603494414) (lf 61028197523471) (lf 61028197523471)) (node (lf 1693417238545760312) (lf 101162318364728) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 2080563207) (lf 8265096191712208519192) (lf 2080563207) (lf 2080563207)) (node (lf 34638441930791) (lf 1098994319904112696) (lf 34638441930791) (lf 34638441930791)) (node (lf 1827015) (lf 9002812830075578630164) (lf 1827015) (lf 1827015)) (lf 3408153))) (node (node (node (lf 13221798021) (lf 3424599) (lf 13221798021) (lf 13221798021)) (node (lf 123705863905425) (lf 7600959372857044434988) (lf 123705863905425) (lf 123705863905425)) (node (lf 138551150198964) (lf 801715507710803976) (lf 138551150198964) (lf 138551150198964)) (node (lf 942183) (lf 747687703466000420) (lf 942183) (lf 942183))) (node (node (lf 11476885643) (lf 10200834072) (lf 11476885643) (lf 11476885643)) (node (lf 11342749833) (lf 1004392886252634124) (lf 11342749833) (lf 11342749833)) (node (lf 44535120437257) (lf 7010501415318493364236) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449960527) (lf 828755795293700138) (lf 7449960527) (lf 7449960527))) (node (node (lf 9731956877) (lf 86871082516496) (lf 9731956877) (lf 9731956877)) (node (lf 102816619585683) (lf 122608164306980) (lf 102816619585683) (lf 102816619585683)) (node (lf 44535523123217) (lf 6789149494732342476814) (lf 44535523123217) (lf 44535523123217)) (node (lf 1135045111048913082) (lf 134153036005484) (lf 1135045111048913082) (lf 1135045111048913082))) (node (node (lf 10330428896601853558792) (lf 954857684640038940) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 105015642841239) (lf 14966177896) (lf 105015642841239) (lf 105015642841239)) (node (lf 5973286937) (lf 828752502127525924) (lf 5973286937) (lf 5973286937)) (lf 3178789))) (node (node (node (lf 11208417415) (lf 3228003) (lf 11208417415) (lf 11208417415)) (node (lf 88255274414894044227608610) (lf 138550545711156) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 105015844192414) (lf 855758701360300040) (lf 105015844192414) (lf 105015844192414)) (node (lf 8929278100447367282850) (lf 9002812838871671652388) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 81000834017453136398098442) (lf 11543085091) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1417261) (lf 116007872626700) (lf 1417261) (lf 1417261)) (node (lf 1663051) (lf 6789203536828359393292) (lf 1663051) (lf 1663051)) (node (lf 7852679253) (lf 1098971775352242218) (lf 7852679253) (lf 7852679253))) (node (node (lf 12013756563) (lf 138548129792016) (lf 12013756563) (lf 12013756563)) (node (lf 64325255864341) (lf 950357389318963242) (lf 64325255864341) (lf 64325255864341)) (node (lf 1728659) (lf 103363623370766) (lf 1728659) (lf 1728659)) (lf 210014909087806)) (node (node (lf 119307280490633) (lf 15033171996) (lf 119307280490633) (lf 119307280490633)) (node (lf 3825655833) (lf 7010402333927667777544) (lf 3825655833) (lf 3825655833)) (node (lf 614427) (lf 91270203408422) (lf 614427) (lf 614427)) (lf 3277107)))) (node (node (node (node (lf 1335431) (lf 3293509) (lf 1335431) (lf 1335431)) (node (lf 12550627475) (lf 9298086841542593069086) (lf 12550627475) (lf 12550627475)) (node (lf 105016045559987) (lf 1098966279136378888) (lf 105016045559987) (lf 105016045559987)) (node (lf 6510321741) (lf 101165808025656) (lf 6510321741) (lf 6510321741))) (node (node (lf 92918464454791) (lf 3252619) (lf 92918464454791) (lf 92918464454791)) (node (lf 127005875314855) (lf 123158724870216) (lf 127005875314855) (lf 127005875314855)) (node (lf 125908377215173) (lf 639588118269378572) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449927719) (lf 90167336304676) (lf 7449927719) (lf 7449927719))) (node (node (lf 2080497675) (lf 13423108168) (lf 2080497675) (lf 2080497675)) (node (lf 4228210703) (lf 1004407180440879124) (lf 4228210703) (lf 4228210703)) (node (lf 100344827939109294114947084) (lf 855760902396821516) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1135041812513980596) (lf 103366441943096) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 810731505810817156) (lf 7527091320773662916632) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 134702859460773) (lf 116010422992946) (lf 134702859460773) (lf 134702859460773)) (node (lf 680007) (lf 6272631656766815633428) (lf 680007) (lf 680007)) (lf 3375377))) (node (node (node (lf 2483200005) (lf 3211601) (lf 2483200005) (lf 2483200005)) (node (lf 105014166282395) (lf 98967589650476) (lf 105014166282395) (lf 105014166282395)) (node (lf 7010609527555859234970) (lf 747672311913824264) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1827023) (lf 1098986071956291652) (lf 1827023) (lf 1827023))) (node (node (lf 7379454317793767399556) (lf 3359103) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 57728185999397) (lf 1004392885984198664) (lf 57728185999397) (lf 57728185999397)) (node (lf 15503794375) (lf 103364831576076) (lf 15503794375) (lf 15503794375)) (node (lf 7449960491) (lf 855775195645329446) (lf 7449960491) (lf 7449960491))) (node (node (lf 1187857) (lf 15033720928) (lf 1187857) (lf 1187857)) (node (lf 63225610018867) (lf 14966587472) (lf 63225610018867) (lf 63225610018867)) (node (lf 12322920481182758518798) (lf 855771899660582926) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 1024123) (lf 1098979471933669432) (lf 1024123) (lf 1024123))) (node (node (lf 10671562903) (lf 954849988058529820) (lf 10671562903) (lf 10671562903)) (node (lf 11437233557518980268054) (lf 14161510504) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 1630359) (lf 9002839851673342902292) (lf 1630359) (lf 1630359)) (lf 3375389))) (node (node (node (lf 1543577607) (lf 3391835) (lf 1543577607) (lf 1543577607)) (node (lf 123156108083344) (lf 7822338316140471222316) (lf 123156108083344) (lf 123156108083344)) (node (lf 1564735) (lf 828737103596027912) (lf 1564735) (lf 1564735)) (node (lf 1990885) (lf 6789167521225479897124) (lf 1990885) (lf 1990885))) (node (node (lf 42332338626571) (lf 1335324) (lf 42332338626571) (lf 42332338626571)) (node (lf 3959791659) (lf 1004396184787566604) (lf 3959791659) (lf 3959791659)) (node (lf 99135164195684672269221896) (lf 6789149493632830849036) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 909391) (lf 855787294702420010) (lf 909391) (lf 909391))) (node (node (lf 88520417976457) (lf 7822176171160722800656) (lf 88520417976457) (lf 88520417976457)) (node (lf 8929043885775664726162) (lf 122606553202724) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53331750395921) (lf 846770197963816974) (lf 53331750395921) (lf 53331750395921)) (node (lf 1711436586065756252) (lf 107759119499332) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 10330573028832560988168) (lf 954862082686615580) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 7010591510958326464662) (lf 6789032397843495747592) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564368537) (lf 90170691551268) (lf 14564368537) (lf 14564368537)) (lf 3309861))) (node (node (node (lf 13745036271623) (lf 3178857) (lf 13745036271623) (lf 13745036271623)) (node (lf 99517413531813) (lf 109963377180726) (lf 99517413531813) (lf 99517413531813)) (node (lf 1597507) (lf 882780300735184904) (lf 1597507) (lf 1597507)) (node (lf 7047258181) (lf 828752498369429540) (lf 7047258181) (lf 7047258181))) (node (node (lf 112709673787525) (lf 12080021539) (lf 112709673787525) (lf 112709673787525)) (node (lf 59926403915789) (lf 116007872856076) (lf 59926403915789) (lf 59926403915789)) (node (lf 99740291179273090748661770) (lf 9002812825677532119052) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8389566549) (lf 828760193340211250) (lf 8389566549) (lf 8389566549))) (node (node (lf 46731190509587) (lf 810731499300290584) (lf 46731190509587) (lf 46731190509587)) (node (lf 101716973740197) (lf 950363986388828202) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762974726248130400632900) (lf 882783599270068238) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2064608)) (node (node (lf 119309428007049) (lf 954875276826345500) (lf 119309428007049) (lf 119309428007049)) (node (lf 3825541145) (lf 6051198663690790535176) (lf 3825541145) (lf 3825541145)) (node (lf 1810643) (lf 103365502828586) (lf 1810643) (lf 1810643)) (lf 3522869))))) (node (node (node (node (node (lf 90119) (lf 3277113) (lf 90119) (lf 90119)) (node (lf 7969822190145161576584) (lf 94568603549726) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 101716973658265) (lf 666607518889443336) (lf 101716973658265) (lf 101716973658265)) (node (lf 2056415) (lf 93469226663978) (lf 2056415) (lf 2056415))) (node (node (lf 22541666230281) (lf 3178861) (lf 22541666230281) (lf 22541666230281)) (node (lf 125906229436549) (lf 138550679928886) (lf 125906229436549) (lf 125906229436549)) (node (lf 1663171) (lf 74774039298056) (lf 1663171) (lf 1663171)) (node (lf 7852564549) (lf 103365099716644) (lf 7852564549) (lf 7852564549))) (node (node (lf 7527046280383705464964) (lf 12215148598) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 103915460059301) (lf 122606285078542) (lf 103915460059301) (lf 103915460059301)) (node (lf 13893197963) (lf 828739304229896204) (lf 13893197963) (lf 13893197963)) (node (lf 68727329169461) (lf 1098981675117740082) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 46731190509573) (lf 86871619387416) (lf 46731190509573) (lf 46731190509573)) (node (lf 134702859460787) (lf 116009886122026) (lf 134702859460787) (lf 134702859460787)) (node (lf 134705007206597) (lf 78072574181390) (lf 134705007206597) (lf 134705007206597)) (lf 3285391))) (node (node (node (lf 1335443) (lf 3424585) (lf 1335443) (lf 1335443)) (node (lf 1279072873654468620) (lf 6863008542915004121128) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 103916399648923) (lf 7010501413119470108680) (lf 103916399648923) (lf 103916399648923)) (node (lf 6241820701) (lf 107764757299268) (lf 6241820701) (lf 6241820701))) (node (node (lf 92919001325701) (lf 3473785) (lf 92919001325701) (lf 92919001325701)) (node (lf 1035920284480454790) (lf 138552156323916) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8412670172896167502018) (lf 6051198665889813790732) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047274569) (lf 801732000116785190) (lf 7047274569) (lf 7047274569))) (node (node (lf 87420906365063) (lf 13690830915) (lf 87420906365063) (lf 87420906365063)) (node (lf 7449403407) (lf 116009483894820) (lf 7449403407) (lf 7449403407)) (node (lf 990904631520952460) (lf 76973062553612) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16577880247) (lf 882806687403638840) (lf 16577880247) (lf 16577880247))) (node (node (lf 954862087250813060) (lf 113259898847256) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 9002857885867424759956) (lf 950363987328352312) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1827033) (lf 738671709997269012) (lf 1827033) (lf 1827033)) (lf 3522833))) (node (node (node (lf 11074084997) (lf 3391829) (lf 11074084997) (lf 11074084997)) (node (lf 8191210140627843104918) (lf 109962706092076) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9224227823600260169882) (lf 7010528434717234380808) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 193520556802136) (lf 134151156957288) (lf 193520556802136) (lf 193520556802136))) (node (node (lf 9597722763) (lf 3506559) (lf 9597722763) (lf 9597722763)) (node (lf 10920940896786378424328) (lf 74772361379848) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 8486430125394151096454) (lf 87970326347788) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 68726792478765) (lf 91266713714726) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1224988445433233416) (lf 684626310076760080) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 92487031319405306755432466) (lf 950352990869733412) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 122059683872910) (lf 6125057700878335901710) (lf 122059683872910) (lf 122059683872910)) (node (lf 1007723) (lf 107764756840516) (lf 1007723) (lf 1007723))) (node (node (lf 10671546503) (lf 900812289282998300) (lf 10671546503) (lf 10671546503)) (node (lf 135802102669491) (lf 122608298082366) (lf 135802102669491) (lf 135802102669491)) (node (lf 5973385289) (lf 882786898073387028) (lf 5973385289) (lf 5973385289)) (lf 3522845))) (node (node (node (lf 9597689991) (lf 3408225) (lf 9597689991) (lf 9597689991)) (node (lf 1351843) (lf 9297978767246163886132) (lf 1351843) (lf 1351843)) (node (lf 516155) (lf 882808890184990728) (lf 516155) (lf 516155)) (node (lf 1892547) (lf 765702103988781092) (lf 1892547) (lf 1892547))) (node (node (lf 42333143965709) (lf 10940039198) (lf 42333143965709) (lf 42333143965709)) (node (lf 102815948431499) (lf 116011094343692) (lf 102815948431499) (lf 102815948431499)) (node (lf 119310502109321) (lf 6789167508031340363788) (lf 119310502109321) (lf 119310502109321)) (node (lf 16846332147) (lf 103365502418986) (lf 16846332147) (lf 16846332147))) (node (node (lf 1204243) (lf 102264245534736) (lf 1204243) (lf 1204243)) (node (lf 31339638579221) (lf 1099000915631702052) (lf 31339638579221) (lf 31339638579221)) (node (lf 12396644407632368042000) (lf 846777894545326094) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 139105067245757) (lf 7382827088) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 88520954929289) (lf 918836583665713180) (lf 88520954929289) (lf 88520954929289)) (node (lf 9076653868811560468630) (lf 630578722004631560) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 761931) (lf 765703206855852070) (lf 761931) (lf 761931)) (lf 3326247)))) (node (node (node (node (lf 1106053) (lf 3506491) (lf 1106053) (lf 1106053)) (node (lf 1946378259) (lf 102265185058846) (lf 1946378259) (lf 1946378259)) (node (lf 101717040758936) (lf 765699906710355976) (lf 101717040758936) (lf 101717040758936)) (node (lf 1728667) (lf 97867273142322) (lf 1728667) (lf 1728667))) (node (node (lf 79790579942186610048679940) (lf 3342701) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8412526037914533249156) (lf 113262180548666) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 46734143692805) (lf 1098953083654602760) (lf 46734143692805) (lf 46734143692805)) (node (lf 16443547813) (lf 855774096133701668) (lf 16443547813) (lf 16443547813))) (node (node (lf 1171471) (lf 12483584058) (lf 1171471) (lf 1171471)) (node (lf 11611185293) (lf 1004407180038225934) (lf 11611185293) (lf 11611185293)) (node (lf 42336231399437) (lf 855787292689154060) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104664576181) (lf 1098976173398753330) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 99516071190675) (lf 7822176175558769311768) (lf 99516071190675) (lf 99516071190675)) (node (lf 103916265447589) (lf 950360688390766642) (lf 103916265447589) (lf 103916265447589)) (node (lf 9003002018649834406084) (lf 765699907515662356) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3350935))) (node (node (node (lf 872488965) (lf 3375437) (lf 872488965) (lf 872488965)) (node (lf 34636696870935) (lf 112161460944936) (lf 34636696870935) (lf 34636696870935)) (node (lf 105015911276715) (lf 9002749773083725561864) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101305045) (lf 12617777262) (lf 15101305045) (lf 15101305045))) (node (node (lf 110512261177481) (lf 3375485) (lf 110512261177481) (lf 110512261177481)) (node (lf 31338833174565) (lf 123159530176596) (lf 31338833174565) (lf 31338833174565)) (node (lf 8412670172895966150788) (lf 666609716033650700) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047028777) (lf 828753596270444582) (lf 7047028777) (lf 7047028777))) (node (node (lf 113810124955783) (lf 13825065027) (lf 113810124955783) (lf 113810124955783)) (node (lf 1417385) (lf 122606956314666) (lf 1417385) (lf 1417385)) (node (lf 120960037978252) (lf 1098955282677858316) (lf 120960037978252) (lf 120960037978252)) (node (lf 206715971502168) (lf 101162318168120) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 1677910023) (lf 7527172385566955733016) (lf 1677910023) (lf 1677910023)) (node (lf 1499191) (lf 116010825646136) (lf 1499191) (lf 1499191)) (node (lf 1728711) (lf 846774596413046804) (lf 1728711) (lf 1728711)) (lf 3211543))) (node (node (node (lf 13221601413) (lf 3539285) (lf 13221601413) (lf 13221601413)) (node (lf 88521357598865) (lf 123156845821996) (lf 88521357598865) (lf 88521357598865)) (node (lf 139100905971885) (lf 846774595607740424) (lf 139100905971885) (lf 139100905971885)) (node (lf 15101272225) (lf 6789149506826970382372) (lf 15101272225) (lf 15101272225))) (node (node (lf 10403045515) (lf 10939924496) (lf 10403045515) (lf 10403045515)) (node (lf 12416524455) (lf 950340894631034892) (lf 12416524455) (lf 12416524455)) (node (lf 40136939708425) (lf 6567779557548658819084) (lf 40136939708425) (lf 40136939708425)) (node (lf 13429788191944845590572) (lf 9002812842170206535722) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1225023080250834952) (lf 837748699420655632) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 102816485367955) (lf 950360687451242532) (lf 102816485367955) (lf 102816485367955)) (node (lf 53331750412365) (lf 738668409583337486) (lf 53331750412365) (lf 53331750412365)) (node (lf 16980598971) (lf 12617367632) (lf 16980598971) (lf 16980598971))) (node (node (lf 31337759301653) (lf 900814488306286620) (lf 31337759301653) (lf 31337759301653)) (node (lf 101717107859607) (lf 14160855120) (lf 101717107859607) (lf 101717107859607)) (node (lf 794713) (lf 747687708834709540) (lf 794713) (lf 794713)) (lf 3473695))) (node (node (node (lf 10134610055) (lf 3514795) (lf 10134610055) (lf 10134610055)) (node (lf 1351717) (lf 113261777895476) (lf 1351717) (lf 1351717)) (node (lf 4228309023) (lf 103363220717576) (lf 4228309023) (lf 4228309023)) (node (lf 1925283) (lf 801730898994544676) (lf 1925283) (lf 1925283))) (node (node (lf 80999653353768227677749252) (lf 11274838056) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1053936882281627786) (lf 950367282910494732) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 972888033719779464) (lf 765688909446594572) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 9224480056519836713138) (lf 1098971775352045610) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10134659219) (lf 113259361976336) (lf 10134659219) (lf 10134659219)) (node (lf 64324987412501) (lf 1004407181648838694) (lf 64324987412501) (lf 64324987412501)) (node (lf 1745107) (lf 103363623125006) (lf 1745107) (lf 1745107)) (node (lf 1139548161054572732) (lf 134148204101736) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 101715631349909) (lf 13690830876) (lf 101715631349909) (lf 101715631349909)) (node (lf 3825655861) (lf 6124958618387998687240) (lf 3825655861) (lf 3825655861)) (node (lf 1007699) (lf 882796797167697958) (lf 1007699) (lf 1007699)) (lf 3457325)))) (node (node (node (node (lf 1597573) (lf 3195205) (lf 1597573) (lf 1597573)) (node (lf 10671579283) (lf 116558836432926) (lf 10671579283) (lf 10671579283)) (node (lf 11585104751532957909018) (lf 87970057682952) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9224371956932425629850) (lf 855785095008075832) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 79791760605869320014209030) (lf 3424627) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 6912663591) (lf 112163608428616) (lf 6912663591) (lf 6912663591)) (node (lf 117111747322053) (lf 6051171644292049518604) (lf 117111747322053) (lf 117111747322053)) (node (lf 7449944167) (lf 90167336108068) (lf 7449944167) (lf 7449944167))) (node (node (lf 2080514063) (lf 1008913531397734458) (lf 2080514063) (lf 2080514063)) (node (lf 4228210727) (lf 950352989795991572) (lf 4228210727) (lf 4228210727)) (node (lf 59928551661581) (lf 103363489153036) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104664330421) (lf 103366441697336) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 117108257235077) (lf 7822230218754297856024) (lf 117108257235077) (lf 117108257235077)) (node (lf 134702591025317) (lf 950367285460631602) (lf 134702591025317) (lf 134702591025317)) (node (lf 9003002017000365523092) (lf 87970863185940) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3244301))) (node (node (node (lf 1409392645) (lf 3539277) (lf 1409392645) (lf 1409392645)) (node (lf 1288063580368977934) (lf 138549740404776) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 138001528610987) (lf 846767998537875464) (lf 138001528610987) (lf 138001528610987)) (node (lf 16980353237) (lf 107762877595716) (lf 16980353237) (lf 16980353237))) (node (node (lf 7379454313395251101828) (lf 3473789) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 57728185999399) (lf 9298077857433082495048) (lf 57728185999399) (lf 57728185999399)) (node (lf 4899528711) (lf 765699906978791436) (lf 4899528711) (lf 4899528711)) (node (lf 7315742795) (lf 103365233737766) (lf 7315742795) (lf 7315742795))) (node (node (lf 927828394321764490) (lf 14227767363) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 1466419) (lf 116011228725310) (lf 1466419) (lf 1466419)) (node (lf 12322920481182758551622) (lf 765699907113009166) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 206715166064696) (lf 101162452582456) (lf 206715166064696) (lf 206715166064696))) (node (node (lf 3691241495) (lf 9298113859841822457880) (lf 3691241495) (lf 3691241495)) (node (lf 34638441930775) (lf 1099000916973879352) (lf 34638441930775) (lf 34638441930775)) (node (lf 2023647) (lf 846777894947979284) (lf 2023647) (lf 2023647)) (lf 3424537))) (node (node (node (lf 7231862348606289805445) (lf 3473751) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 88521290481808) (lf 7822320301741961707564) (lf 88521290481808) (lf 88521290481808)) (node (lf 138551150198956) (lf 9002812823478508863496) (lf 138551150198956) (lf 138551150198956)) (node (lf 106994141370981130044981282) (lf 747687705076613156) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 13624500363) (lf 10939990040) (lf 13624500363) (lf 13624500363)) (node (lf 12416524425) (lf 950350790235832332) (lf 12416524425) (lf 12416524425)) (node (lf 57729259970569) (lf 738667311682322444) (lf 57729259970569) (lf 57729259970569)) (node (lf 909419) (lf 828755796904312874) (lf 909419) (lf 909419))) (node (node (lf 88520417992841) (lf 92368640737296) (lf 88520417992841) (lf 88520417992841)) (node (lf 133603213631667) (lf 950363985986175012) (lf 133603213631667) (lf 133603213631667)) (node (lf 53331750412305) (lf 846767998940528654) (lf 53331750412305) (lf 53331750412305)) (node (lf 2072701) (lf 882809985938522174) (lf 2072701) (lf 2072701))) (node (node (lf 10330573011789929414664) (lf 1008900880973791260) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 135802505322675) (lf 134154579509356) (lf 135802505322675) (lf 135802505322675)) (node (lf 729113) (lf 103365100175396) (lf 729113) (lf 729113)) (lf 3195173))) (node (node (node (lf 13356032135) (lf 3260771) (lf 13356032135) (lf 13356032135)) (node (lf 88255274378863047984037892) (lf 7527172400960118521908) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819316918) (lf 855758702970912776) (lf 12819316918) (lf 12819316918)) (node (lf 1876069) (lf 846777896021721124) (lf 1876069) (lf 1876069))) (node (node (lf 81000834017453136398098436) (lf 11544059948) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 24741897609229) (lf 122604942393356) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302231115) (lf 846774595876175884) (lf 5302231115) (lf 5302231115)) (node (lf 7852679221) (lf 93465871220778) (lf 7852679221) (lf 7852679221))) (node (node (lf 7748434236364146507923) (lf 7527172381168909221904) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64324987297813) (lf 950360687853895722) (lf 64324987297813) (lf 64324987297813)) (node (lf 1744981) (lf 1098981672701820942) (lf 1744981) (lf 1744981)) (lf 25636487230)) (node (node (lf 101715631349897) (lf 16912449564) (lf 101715631349897) (lf 101715631349897)) (node (lf 31339638497305) (lf 639585919246123016) (lf 31339638497305) (lf 31339638497305)) (node (lf 1007643) (lf 1098969579281874982) (lf 1007643) (lf 1007643)) (lf 3309875)))) (node (node (node (node (lf 1597575) (lf 3342661) (lf 1597575) (lf 1597575)) (node (lf 12550627467) (lf 94569274638376) (lf 12550627467) (lf 12550627467)) (node (lf 105016045559979) (lf 6125057697579801018376) (lf 105016045559979) (lf 105016045559979)) (node (lf 8389402717) (lf 101165808058424) (lf 8389402717) (lf 8389402717))) (node (node (lf 92919001325703) (lf 3375481) (lf 92919001325703) (lf 92919001325703)) (node (lf 127004935774343) (lf 138551887888456) (lf 127004935774343) (lf 127004935774343)) (node (lf 117111478853765) (lf 639588119879991308) (lf 117111478853765) (lf 117111478853765)) (node (lf 6912794663) (lf 90167336337444) (lf 6912794663) (lf 6912794663))) (node (node (lf 2080497671) (lf 13422362691) (lf 2080497671) (lf 2080497671)) (node (lf 7449600043) (lf 950367283447365652) (lf 7449600043) (lf 7449600043)) (node (lf 100344827939107644646129676) (lf 882782498147827724) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1135041812513849524) (lf 1098981675520393272) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 954846693886673028) (lf 7822239225953552613400) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 134702859460757) (lf 1098994319501459506) (lf 134702859460757) (lf 134702859460757)) (node (lf 679959) (lf 6567779561946705330196) (lf 679959) (lf 679959)) (lf 3408145))) (node (node (node (lf 4630683653) (lf 3244369) (lf 4630683653) (lf 4630683653)) (node (lf 88521357582479) (lf 7527082324569524437036) (lf 88521357582479) (lf 88521357582479)) (node (lf 9224227824150620029098) (lf 747672312182259720) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1826975) (lf 10738270288) (lf 1826975) (lf 1826975))) (node (node (lf 1138699) (lf 3383707) (lf 1138699) (lf 1138699)) (node (lf 57727112224777) (lf 950352988990685192) (lf 57727112224777) (lf 57727112224777)) (node (lf 13490512007) (lf 855771899526365196) (lf 13490512007) (lf 13490512007)) (node (lf 16846250155) (lf 882796793409601574) (lf 16846250155) (lf 16846250155))) (node (node (lf 9346855575561) (lf 15033172035) (lf 9346855575561) (lf 9346855575561)) (node (lf 63225878437907) (lf 14161281132) (lf 63225878437907) (lf 63225878437907)) (node (lf 12322920480632667160590) (lf 87970460336142) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 8389615731) (lf 1098979471933685816) (lf 8389615731) (lf 8389615731))) (node (node (lf 10268893319) (lf 1008893184392282140) (lf 10268893319) (lf 10268893319)) (node (lf 11437260579666835849238) (lf 14161510508) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 2023575) (lf 882808890990297108) (lf 2023575) (lf 2023575)) (lf 3391773))) (node (node (node (lf 2617319431) (lf 3490139) (lf 2617319431) (lf 2617319431)) (node (lf 303139) (lf 8265060173910305767468) (lf 303139) (lf 303139)) (node (lf 4228341815) (lf 828737105206640648) (lf 4228341815) (lf 4228341815)) (node (lf 1876163) (lf 846770199440212004) (lf 1876163) (lf 1876163))) (node (node (lf 24740957888523) (lf 1597468) (lf 24740957888523) (lf 24740957888523)) (node (lf 3020251147) (lf 950357387305697292) (lf 3020251147) (lf 3020251147)) (node (lf 99135754527523827993837576) (lf 846767998806310924) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1990771) (lf 882808892466692138) (lf 1990771) (lf 1990771))) (node (node (lf 9731940489) (lf 6862963493724590800912) (lf 9731940489) (lf 9731940489)) (node (lf 8929061900174174208146) (lf 122606553235492) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 53331750363153) (lf 765690007347609614) (lf 53331750363153) (lf 53331750363153)) (node (lf 1711436586065690716) (lf 1098986069003206724) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 10330573028832560971784) (lf 1008905279020367900) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 9076653869361651925158) (lf 846753704886501384) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101272265) (lf 90170691747876) (lf 15101272265) (lf 15101272265)) (lf 3326245))) (node (node (node (lf 40133315338247) (lf 3211625) (lf 40133315338247) (lf 40133315338247)) (node (lf 99517145063557) (lf 112162400469046) (lf 99517145063557) (lf 99517145063557)) (node (lf 565315) (lf 74773770665992) (lf 565315) (lf 565315)) (node (lf 7047258149) (lf 828752498637864996) (lf 7047258149) (lf 7047258149))) (node (node (lf 112711552868493) (lf 12080930868) (lf 112711552868493) (lf 112711552868493)) (node (lf 1351139264859291660) (lf 122604942622732) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 13893214411) (lf 846777894411108364) (lf 13893214411) (lf 13893214411)) (node (lf 8389566517) (lf 828760195219259442) (lf 8389566517) (lf 8389566517))) (node (node (lf 46732801122323) (lf 819738698689249304) (lf 46732801122323) (lf 46732801122323)) (node (lf 101716973740181) (lf 1004407181917274154) (lf 101716973740181) (lf 101716973740181)) (node (lf 102762089264516544363790356) (lf 78072305549326) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3162371)) (node (node (lf 6789122479188201341064) (lf 1135019264605519900) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11511025036863824265240) (lf 6567707497755597504520) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1810635) (lf 855777398426681386) (lf 1810635) (lf 1810635)) (lf 3359031))))) (node (node (node (node (node (lf 155655) (lf 3309881) (lf 155655) (lf 155655)) (node (lf 7969822190145161560200) (lf 98966650126366) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 833265998702641304) (lf 9002677715489687502856) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1826971) (lf 1098971778305130538) (lf 1826971) (lf 1826971))) (node (node (lf 40133852274697) (lf 3195245) (lf 40133852274697) (lf 40133852274697)) (node (lf 6641602578041397330052) (lf 7527172402059630149686) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1613893) (lf 74774173515784) (lf 1613893) (lf 1613893)) (node (lf 7852564517) (lf 103365099749412) (lf 7852564517) (lf 7852564517))) (node (node (lf 918828891648401546) (lf 12214362166) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 95119232770189) (lf 950349690858405902) (lf 95119232770189) (lf 95119232770189)) (node (lf 8634004080183119200394) (lf 828739304498331660) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 64328208916533) (lf 882803390747803698) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 46732801187861) (lf 92369177608216) (lf 46732801187861) (lf 46732801187861)) (node (lf 99517816152213) (lf 122606955888682) (lf 99517816152213) (lf 99517816152213)) (node (lf 121510330671253) (lf 78072708399118) (lf 121510330671253) (lf 121510330671253)) (lf 3293443))) (node (node (node (lf 1597587) (lf 3457353) (lf 1597587) (lf 1597587)) (node (lf 10478164980977407000588) (lf 100066832859176) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 138001394393267) (lf 738665111048454152) (lf 138001394393267) (lf 138001394393267)) (node (lf 8389369933) (lf 12617777232) (lf 8389369933) (lf 8389369933))) (node (node (lf 110511187370117) (lf 3506553) (lf 110511187370117) (lf 110511187370117)) (node (lf 8486322021408760414342) (lf 116562057658446) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7822338331541218279556) (lf 6567707499954620760076) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047274537) (lf 9002812839971183280166) (lf 7047274537) (lf 7047274537))) (node (node (lf 113809185431687) (lf 13691805772) (lf 113809185431687) (lf 113809185431687)) (node (lf 7449600015) (lf 122606553661476) (lf 7449600015) (lf 7449600015)) (node (lf 112713499443340) (lf 76973196771340) (lf 112713499443340) (lf 112713499443340)) (node (lf 16577781943) (lf 882806689014251576) (lf 16577781943) (lf 16577781943))) (node (node (lf 1237015) (lf 116558433779736) (lf 1237015) (lf 1237015)) (node (lf 9002839869819446395028) (lf 1004407182856798264) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1777863) (lf 9002749779680795328532) (lf 1777863) (lf 1777863)) (lf 3178773))) (node (node (node (lf 13221568645) (lf 3424597) (lf 13221568645) (lf 13221568645)) (node (lf 8191210140627843104910) (lf 112161729380396) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 103916399665325) (lf 765686708812726280) (lf 103916399665325) (lf 103916399665325)) (node (lf 193520556802128) (lf 10738319468) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 10403029131) (lf 3539327) (lf 10403029131) (lf 10403029131)) (node (lf 11342766245) (lf 122604674154504) (lf 11342766245) (lf 11342766245)) (node (lf 1646665) (lf 87970326364172) (lf 1646665) (lf 1646665)) (node (lf 59930162339885) (lf 91266847932454) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 10035389073414974177288) (lf 83572547584016) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 102816619602099) (lf 1004396186398179364) (lf 102816619602099) (lf 102816619602099)) (node (lf 122059683840142) (lf 6272631653468280750094) (lf 122059683840142) (lf 122059683840142)) (node (lf 1007675) (lf 107764756873284) (lf 1007675) (lf 1007675))) (node (node (lf 12282224791) (lf 954855485616750620) (lf 12282224791) (lf 12282224791)) (node (lf 105015777091751) (lf 1099000917376532542) (lf 105015777091751) (lf 105015777091751)) (node (lf 729173) (lf 1098959680724140052) (lf 729173) (lf 729173)) (lf 3359007))) (node (node (node (lf 10134560903) (lf 3440993) (lf 10134560903) (lf 10134560903)) (node (lf 1368227) (lf 102266661453876) (lf 1368227) (lf 1368227)) (node (lf 4228341791) (lf 103363220471816) (lf 4228341791) (lf 4228341791)) (node (lf 1892515) (lf 9002776810074652622884) (lf 1892515) (lf 1892515))) (node (node (lf 42334217707533) (lf 10603749406) (lf 42334217707533) (lf 42334217707533)) (node (lf 129205167038635) (lf 122608164110348) (lf 129205167038635) (lf 129205167038635)) (node (lf 118760746303684) (lf 846770197829599244) (lf 118760746303684) (lf 118760746303684)) (node (lf 16443662515) (lf 855777394937020458) (lf 16443662515) (lf 16443662515))) (node (node (lf 1543675923) (lf 7527109330774125920272) (lf 1543675923) (lf 1543675923)) (node (lf 64325255864371) (lf 950352991003951142) (lf 64325255864371) (lf 64325255864371)) (node (lf 696403) (lf 828740403741523982) (lf 696403) (lf 696403)) (node (lf 16980549853) (lf 134148204101712) (lf 16980549853) (lf 16980549853))) (node (node (lf 101715631349911) (lf 927843783054671900) (lf 101715631349911) (lf 101715631349911)) (node (lf 1515577) (lf 9002641686692668473352) (lf 1515577) (lf 1515577)) (node (lf 1007709) (lf 801732003874881574) (lf 1007709) (lf 1007709)) (lf 3424553)))) (node (node (node (node (lf 1138821) (lf 3350935) (lf 1138821) (lf 1138821)) (node (lf 1946378251) (lf 109961766567966) (lf 1946378251) (lf 1946378251)) (node (lf 101716906541208) (lf 801728703729385480) (lf 101716906541208) (lf 101716906541208)) (node (lf 2056395) (lf 97867273175090) (lf 2056395) (lf 2056395))) (node (node (lf 79791760533807327459983364) (lf 3285391) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8412526040113556504708) (lf 116560715481146) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681079912863791333380) (lf 1098953083654619144) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369543845) (lf 855774096402137124) (lf 15369543845) (lf 15369543845))) (node (node (lf 17043571204107) (lf 12482797626) (lf 17043571204107) (lf 17043571204107)) (node (lf 12684992653) (lf 116008007090190) (lf 12684992653) (lf 12684992653)) (node (lf 59928820162629) (lf 103363488907276) (lf 59928820162629) (lf 59928820162629)) (node (lf 134706483601589) (lf 1098976173398786098) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 117108257235091) (lf 94568200896536) (lf 117108257235091) (lf 117108257235091)) (node (lf 103916265447573) (lf 1004403883919212594) (lf 103916265447573) (lf 103916265447573)) (node (lf 8117540287063797563540) (lf 801728704534691860) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3178761))) (node (node (node (lf 1409359877) (lf 3391821) (lf 1409359877) (lf 1409359877)) (node (lf 1288046537603203086) (lf 113260972589096) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 105015911276699) (lf 6272640657369000624136) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101305037) (lf 134153036365940) (lf 15101305037) (lf 15101305037))) (node (node (lf 110512261243017) (lf 3391869) (lf 110512261243017) (lf 110512261243017)) (node (lf 22542605918217) (lf 138552693194836) (lf 22542605918217) (lf 22542605918217)) (node (lf 1630279) (lf 9002677717688710758412) (lf 1630279) (lf 1630279)) (node (lf 13282128667113555558440) (lf 828753597881057318) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 711647915559436422) (lf 13826023502) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1417361) (lf 122607493185586) (lf 1417361) (lf 1417361)) (node (lf 1695823) (lf 1098955282677874700) (lf 1695823) (lf 1695823)) (node (lf 206715971502136) (lf 101162452385848) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 3691192343) (lf 7822320290746845429784) (lf 3691192343) (lf 3691192343)) (node (lf 34638441930803) (lf 122607895412792) (lf 34638441930803) (lf 34638441930803)) (node (lf 2023635) (lf 801722102901522452) (lf 2023635) (lf 2023635)) (lf 3293463))) (node (node (node (lf 11074183301) (lf 3359063) (lf 11074183301) (lf 11074183301)) (node (lf 123705863954585) (lf 138550008840236) (lf 123705863954585) (lf 123705863954585)) (node (lf 103916332548268) (lf 801715505831755784) (lf 103916332548268) (lf 103916332548268)) (node (lf 1013431976714764448) (lf 846768000416923684) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 11476787339) (lf 9664225296) (lf 11476787339) (lf 11476787339)) (node (lf 11342766217) (lf 116009215295500) (lf 11342766217) (lf 11342766217)) (node (lf 57729259986953) (lf 6789140486433576091660) (lf 57729259986953) (lf 57729259986953)) (node (lf 13429720636300764741676) (lf 846777896424374314) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 79724190736521) (lf 9663905808) (lf 79724190736521) (lf 79724190736521)) (node (lf 133603213615283) (lf 1004403882979688484) (lf 133603213615283) (lf 133603213615283)) (node (lf 44535523155985) (lf 738668411193950222) (lf 44535523155985) (lf 44535523155985)) (node (lf 16846315707) (lf 12617351272) (lf 16846315707) (lf 16846315707))) (node (node (lf 31337759301641) (lf 918828887084204060) (lf 31337759301641) (lf 31337759301641)) (node (lf 135802102669479) (lf 14160855144) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510288921) (lf 765702107344224292) (lf 6510288921) (lf 6510288921)) (lf 3490079))) (node (node (node (lf 11208351879) (lf 3539297) (lf 11208351879) (lf 11208351879)) (node (lf 29140078370853) (lf 116560312827956) (lf 29140078370853) (lf 29140078370853)) (node (lf 516127) (lf 1098981672299167752) (lf 516127) (lf 516127)) (node (lf 1990851) (lf 801730900605157412) (lf 1990851) (lf 1990851))) (node (node (lf 81000833945388945089052676) (lf 13087604776) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8633913990596238000266) (lf 1004410478438940684) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 118760746303624) (lf 765688909849247756) (lf 118760746303624) (lf 118760746303624)) (node (lf 2007157) (lf 93465736970282) (lf 2007157) (lf 2007157))) (node (node (lf 10403094675) (lf 116557896908816) (lf 10403094675) (lf 10403094675)) (node (lf 31339638464533) (lf 116009617686566) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728707) (lf 103363623321614) (lf 1728707) (lf 1728707)) (node (lf 25636585582) (lf 134148204118120) (lf 25636585582) (lf 25636585582))) (node (node (lf 119307817394325) (lf 13825064988) (lf 119307817394325) (lf 119307817394325)) (node (lf 31339772715033) (lf 6272532570977943535624) (lf 31339772715033) (lf 31339772715033)) (node (lf 679963) (lf 91270203179046) (lf 679963) (lf 679963)) (lf 3457327)))) (node (node (node (node (lf 1138823) (lf 3227973) (lf 1138823) (lf 1138823)) (node (lf 10671579275) (lf 123155906297886) (lf 10671579275) (lf 10671579275)) (node (lf 11585104751532957843482) (lf 87970057879560) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1810525) (lf 882806692772347960) (lf 1810525) (lf 1810525))) (node (node (lf 79791760605869320014209028) (lf 3277173) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 88859811120682653817520134) (lf 113263120072776) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125907840344261) (lf 6272532573176966791180) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047274567) (lf 1098968476817162276) (lf 7047274567) (lf 7047274567))) (node (node (lf 43432789811215) (lf 1135014320964337722) (lf 43432789811215) (lf 43432789811215)) (node (lf 2886000655) (lf 950360686377500692) (lf 2886000655) (lf 2886000655)) (node (lf 100344827939109294114947140) (lf 1098981672567603212) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 134705544077493) (lf 103366441893944) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 117110136316053) (lf 100065759117336) (lf 117110136316053) (lf 117110136316053)) (node (lf 134702591025301) (lf 116010422960178) (lf 134702591025301) (lf 134702591025301)) (node (lf 729159) (lf 87970863218708) (lf 729159) (lf 729159)) (lf 3293453))) (node (node (node (lf 2483134469) (lf 3359055) (lf 2483134469) (lf 2483134469)) (node (lf 10551816850382935736334) (lf 7527172394363048755240) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 102816351084699) (lf 7010510420318724866056) (lf 102816351084699) (lf 102816351084699)) (node (lf 16980353229) (lf 107762877792324) (lf 16980353229) (lf 16980353229))) (node (node (lf 7379454317793297612932) (lf 3506557) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 57727112241161) (lf 950340894362599432) (lf 57727112241161) (lf 57727112241161)) (node (lf 98531217785703672605851654) (lf 801728703997820940) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315742763) (lf 103365233934374) (lf 7315742763) (lf 7315742763))) (node (node (lf 927828394321764486) (lf 14228676692) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 32439284441139) (lf 122608298491966) (lf 32439284441139) (lf 32439284441139)) (node (lf 12322785372643846045710) (lf 828750301896310798) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 1693417238545760312) (lf 1098979471933636664) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 84022336846697872777953286) (lf 10603446300) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11437260579666835947558) (lf 122608298721342) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 1826967) (lf 828743700665794580) (lf 1826967) (lf 1826967)) (lf 3473689))) (node (node (node (lf 1105927) (lf 3490135) (lf 1105927) (lf 1105927)) (node (lf 123156108132504) (lf 8265042159511796252716) (lf 123156108132504) (lf 123156108132504)) (node (lf 1135011022429913260) (lf 846777894142672904) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1892581) (lf 747687705479266340) (lf 1892581) (lf 1892581))) (node (node (lf 7453250302387237781643) (lf 10201096216) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 828755251310133384) (lf 1004393985764278284) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 57729796874249) (lf 738667312084975628) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449927759) (lf 828755797172748330) (lf 7449927759) (lf 7449927759))) (node (node (lf 9731956873) (lf 7379454313390888255504) (lf 9731956873) (lf 9731956873)) (node (lf 6863008549520194945170) (lf 1004407181514620964) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 53331750395977) (lf 747675610448707598) (lf 53331750395977) (lf 53331750395977)) (node (lf 14020088513050675347548) (lf 882809987549134910) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10330573028832560988180) (lf 12080021532) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 100617327796375) (lf 720652915320127496) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101272277) (lf 855774099891798052) (lf 15101272277) (lf 15101272277)) (lf 3227941))) (node (node (node (lf 7305658333200028598407) (lf 3309923) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 88255274414891845003001860) (lf 7822320306140008218676) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12819316894) (lf 855758703373565960) (lf 12819316894) (lf 12819316894)) (node (lf 7315726437) (lf 7010591500505180471332) (lf 7315726437) (lf 7315726437))) (node (node (lf 112709673787531) (lf 11543273516) (lf 112709673787531) (lf 112709673787531)) (node (lf 59926403964965) (lf 116007872823308) (lf 59926403964965) (lf 59926403964965)) (node (lf 7181279307) (lf 801717706465624076) (lf 7181279307) (lf 7181279307)) (node (lf 68727329415253) (lf 1098971775352274986) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1220629) (lf 7822320286348798918672) (lf 1220629) (lf 1220629)) (node (lf 11363716797751741415444) (lf 116011094589482) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 48933972254741) (lf 855761999895183374) (lf 48933972254741) (lf 48933972254741)) (lf 210014909087806)) (node (node (lf 119307817394313) (lf 954873077803057180) (lf 119307817394313) (lf 119307817394313)) (node (lf 3825639465) (lf 639585920856735752) (lf 3825639465) (lf 3825639465)) (node (lf 12765696388744587329562) (lf 801734202898137130) (lf 12765696388744587329562) (lf 12765696388744587329562)) (lf 3326259)))) (node (node (node (node (lf 1204363) (lf 3293511) (lf 1204363) (lf 1204363)) (node (lf 1279038238836817932) (lf 98967321215016) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 105016045559963) (lf 6567779555349635563528) (lf 105016045559963) (lf 105016045559963)) (node (lf 6510321693) (lf 101165808074808) (lf 6510321693) (lf 6510321693))) (node (node (lf 110511187370119) (lf 3408249) (lf 110511187370119) (lf 110511187370119)) (node (lf 127005875298439) (lf 113263388508236) (lf 127005875298439) (lf 127005875298439)) (node (lf 125908377247941) (lf 639588120282644492) (lf 125908377247941) (lf 125908377247941)) (node (lf 16577781927) (lf 1098968476817391652) (lf 16577781927) (lf 16577781927))) (node (node (lf 5301854223) (lf 13423370312) (lf 5301854223) (lf 5301854223)) (node (lf 7449436175) (lf 116008409694228) (lf 7449436175) (lf 7449436175)) (node (lf 112713566560397) (lf 76972793921548) (lf 112713566560397) (lf 112713566560397)) (node (lf 1103514964915290292) (lf 7231979461982978293816) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 954862087250813074) (lf 102264782405656) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 134702322458773) (lf 1099000916571226162) (lf 134702322458773) (lf 134702322458773)) (node (lf 581655) (lf 6789140490831622602772) (lf 581655) (lf 581655)) (lf 3440913))) (node (node (node (lf 4630814725) (lf 3293521) (lf 4630814725) (lf 4630814725)) (node (lf 105014166282383) (lf 100067101294636) (lf 105014166282383) (lf 105014166282383)) (node (lf 9224227824150620029082) (lf 747672312316477448) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1843297) (lf 10738303056) (lf 1843297) (lf 1843297))) (node (node (lf 1006739467) (lf 3408255) (lf 1006739467) (lf 1006739467)) (node (lf 57728185999369) (lf 950357387037261832) (lf 57728185999369) (lf 57728185999369)) (node (lf 15503843527) (lf 882793497290637324) (lf 15503843527) (lf 15503843527)) (node (lf 15772246187) (lf 91266445082662) (lf 15772246187) (lf 15772246187))) (node (node (lf 44531361898509) (lf 15033983072) (lf 44531361898509) (lf 44531361898509)) (node (lf 92484965266054652776169490) (lf 14966587500) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 113813078204559) (lf 87970460565518) (lf 113813078204559) (lf 113813078204559)) (node (lf 8389615723) (lf 104466221989950) (lf 8389615723) (lf 8389615723))) (node (node (lf 12282175639) (lf 1134993975837704220) (lf 12282175639) (lf 12282175639)) (node (lf 105015777091763) (lf 14966816876) (lf 105015777091763) (lf 105015777091763)) (node (lf 9076798002143725928598) (lf 103364025778196) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3440925))) (node (node (node (lf 4764803079) (lf 3539291) (lf 4764803079) (lf 4764803079)) (node (lf 319523) (lf 8265069181109560524844) (lf 319523) (lf 319523)) (node (lf 34638576148511) (lf 828737105475076104) (lf 34638576148511) (lf 34638576148511)) (node (lf 1876131) (lf 7010528450110397169700) (lf 1876131) (lf 1876131))) (node (node (lf 42333143932939) (lf 116559171977244) (lf 42333143932939) (lf 42333143932939)) (node (lf 7181017131) (lf 950360685840629772) (lf 7181017131) (lf 7181017131)) (node (lf 99135754527527676485877768) (lf 747674509326467084) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7852679219) (lf 103365502173226) (lf 7852679219) (lf 7852679219))) (node (node (lf 10805715085) (lf 94567664025616) (lf 10805715085) (lf 10805715085)) (node (lf 8929061901273685835922) (lf 116009483485220) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12396576851988690042896) (lf 765690008958222350) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1711436585663037532) (lf 107759522349124) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 88520954929301) (lf 1135006070465789980) (lf 88520954929301) (lf 88520954929301)) (node (lf 9076653869361651925142) (lf 7010393326728413020168) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101272217) (lf 90170691780644) (lf 15101272217) (lf 15101272217)) (lf 3162407))) (node (node (node (lf 40133852209159) (lf 3228009) (lf 40133852209159) (lf 40133852209159)) (node (lf 125906229469349) (lf 113261912113206) (lf 125906229469349) (lf 125906229469349)) (node (lf 581699) (lf 74774039101448) (lf 581699) (lf 581699)) (node (lf 7852630117) (lf 828752498772082724) (lf 7852630117) (lf 7852630117))) (node (node (lf 112711552835717) (lf 12080144436) (lf 112711552835717) (lf 112711552835717)) (node (lf 11611234469) (lf 122604942639116) (lf 11611234469) (lf 11611234469)) (node (lf 15772262603) (lf 7010591487311040937996) (lf 15772262603) (lf 15772262603)) (node (lf 7852564565) (lf 9002839868166017318962) (lf 7852564565) (lf 7852564565))) (node (node (lf 29139004497941) (lf 10200776728) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702591025331) (lf 950367284923760682) (lf 134702591025331) (lf 134702591025331)) (node (lf 102762974726248130400632852) (lf 78072573984782) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3187075)) (node (node (lf 7969714099905612644488) (lf 954876376337989660) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 101717107974313) (lf 846758102933078024) (lf 101717107974313) (lf 101717107974313)) (node (lf 2056413) (lf 882798996190953514) (lf 2056413) (lf 2056413)) (lf 3424567))))))
set_option maxRecDepth 524288 in
private def p41489 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41e083800f02153fce7f9904b188d3fce7f98c0198ce226c3eb8c01200e28ea600c7d704d6300463f44ad895a316c1428c27057631f2600c285184e0bdc17d8c4720ae2f8244dc4ad18b60a14613836f06e2300483a8c828faf319c1808c47061e2f8406082f3050a309c12e8c7f0d6e00dc34184ad18b631f415d82750fa622a43f582e308221f5c44d888920fa3e4c3aa8452a0fb319c803c4ad18b6401c63e507b83760f4c239507584d641d283cc68b0e3541de18f8bf4a00f0e14803406d81a214fc097806d0b7d41d60b8838b0f0541ce13583d1054541c611f8472a0df18b42c8500fa01e30e2836c0750549417e3eb889b11121b32639c0cf05d912b62568c668da311f428a8492895b1b441e08c39077e31cc256842320bd1b46256826b18ce108c20d86d0a07340e4097506b8c2a3dec28f81088da3311c3688c72a0d30034097506784d60dfc373835a8da30c6c18a86d117ea01bc61c481b90c2206a80fc285184e0bd480f505da0461f4a82dc4bb09dd225e1588c388da30c5461c82cd054112b61358285184e097482d905d20ce0d641ab865b0cde1b74373801102e2320c600868700760dd413c87d70fb2226c4478889112e319c227845306021d546238c7f0e121adc2ba85790da212b463c5067a0b60efc1e08c731872319c227830120bd41960b890638092066a830c51f0c29417e18a8c46a0bb416c179844f18cd416e1bc8c66a0b30c0c82bc0c905d1415635b86d0895b1424256505386060bba828c4bd0051413e23e85790921413613586610cd20aa400c835ea097320418e8c72a09309ac00b801f0552198c1af50478d661b32822c5d90b7d410e028858b0345410603a82a69fa301447e8487f913621fa81fc21d043600a23bec77d001540f610d843ea077097c1d883408f031e040055039847e305281bc6bd0c2940d623e86850af2124a819c265009e0e6414750318bb216423f8c8a90fe140be307852891331e2444c502d8d661a543668655110a22a4438502b8d5a29a2814c4810959409e03a85be8f0b223c44b477f82d21b7c131881310321dfc3c287f10f520d0c1f98188862309940258311050d409603782a4911b0a8415180170cc20bc23c6c78d1119408e45487dea0430994029868f051921e632a878d10f1407e7f98c46a03b19cc014829f0ce600a4393900b83920f8a804c4c3005128f6132868d0dce0a3c008835a88af1b9c38d428584ca402422b8c5b2016300451e836106ca0dcc1428c4f18ce320c163868d18720a3c00887830836403a51ed00908ae316c51e82c7050a31f4633839b200d4036163826520360a2c32b86592019406e006800f054a19841764285a0123fec63c826505120a14143501982d20cfa51ecc39147a403a3f9c7850fe5403e6398323190128f68078c8318ce31fc346900904ca0e6c147800f0096014c5f08c790a4e145451e82f9188e10741744fef84ca0e047f750178902014c34784a8a02b1204029868f09551eae0c487898f121eaa809c8a90fd5403e8048457201d404631a8458a01f316c3958c7ca01b0a9400b82eca017402c1cc8c66a017013c804845718b60994147868d200e31f2296c5ab07c5149e29685fd0a4d40261858c66a00f1cac64150058a0214a2801c5e109dd4006445879790c21e5a7ffc795102f226c40b4ffd910a1b3a3c1c6e706b9115e16882651ff631e47ff82851ffa0a22142c04f1802012c5f0802b001e11f413286590cea1a341428c7f190614542bc84931026205c3bf87830fd622241768c4704c21adc06082f905c61b44208875508ae319a7ffc2d104ca0a1c7fec38d18cd3fee13280530d1e0a2a7fcc8891fef226c3eb4ff58d7e03541774ff38846319a439c78310e619527f8c7eb115222127f7c41b06ae0d64008865b051d3fb631685d70c9d3fae3cd8fe9917a1f1a7f3c6110a4904de2d087cb1146214a09ac135002e04da7f2c3890e3d31de1bf83bf0815312e1f883fb132d311655a86fd14e92fce06a861497df2fcc5f78bf90636312a5f7c327063a2fba5f9cc4517e60c7c63b4fe3914a3f8644888269fbf18e42ee864e9fbb0074006868b0955301e31c856d0bae16fa5fdcbfb180e0da46164bfb86da0dac5fd4fab8c723eaa7edc63b1f4d3f66064830302012ba65748aeb0b7d3f5e35e82ec9fab1d443a786729fa73e4412584f1842e00a2275c4f10b4e13aa7e8c4810b161a2c2564fcf8bc2080a7e6c5e104093f2e4328fc9916221127e3c21701ad3f16312857d1f8708847e0c84711461efa7dfc61f0442190c7dec7bd1f7722c44324fb989ea14627dbc2d11bb13ed61688cb09f6717747d8c4b909dd3ebe202819704053eb631d84b91f5713f42a14fa98c723e9e25c85469f4b12e431c85429f471d343b64fa189fa148a7cfc7c7117a1ec27cec2130e8e08cc7cdc7711f331f3c43688c49f2f1c9c3394f9584221052103c6bf0c2907f610385ab03f920ee269848f0aca10f640a88ab107510ee21e861308753e4e35b86cc9f23070410a824a9f1f08641224f8d866e0ee27c5c5d507e61cc27c4c1ff040202a42044f87880a080a7c2c5c30c3219127c1c245042a066a7c0c1b504613dfe30d855b0a313df630d855b0c83173c3204f7b818e032c30a4f798cda1964027828e9eef05c41ad4f7584ba09d27b9c0490205) (ReplayFast.packedGroup 6 0x292436d817f0c3e41fc85590f71496218c2cf856d0c6a22f430a883709e614f28dcd0af089228ec50e824d12be163630f85cd07ee41fc3228a4b10ca21ac2b686350bb622c443687bd114e1cd439886ad0dde29142c68591092a05dc52380e5045146d652684491476287451f83e9043246d44c7817f236f06bc87b51b59476102419981bb143a28fc14983e911ea18f412682430252049452482a123671b6c75951b1893616328d7c1d703b605dc0bf8181011628ec5258a45206315b431a8715206144c62e49130a23715b431a911a8ffb1ff450e51ad85260eda8d5c2930779469e46187ef91221fba3fec74d11f2293447a8a050b9a08648d5898f07f64414431886b10ce469c45e886d114610fc3fe88a70f6a0cd439a86ad148a0eec51f90af231e0d4c1a3825b02aa048451d812509d641fc014849d14950eee0d783bb056e076a8d5c2190c7a187c2e688f511f21d340dd864510c621ac45e886d0ffa229c8d3843f208211041258335019e46ac51f835506a60d1c51d83f720fe1cd43988a4b0d5a1bbc2b686350bb616442c68a450c2a07b40ca849b0d7e40728d5c3f1052611ac1db51a98c6e1db28d3c86b10da229c43188bd11761ff410c863d11ea116c2388775147e1b6c1f8829314921cd41db86ad066a29142218fa70972033c2a0850305d946960c08222a34715b488d51a18e620f761ee88aea33f119c8b7519d87f205fc37e91798baa45e28cdc5d50c56159c0c086fb0afe46668ab8730a32f173430f864510c6462645e88bb2311465639d918ca2cb159c0c09164a32746441d2870f0e2e19ca8c8c199032200a28c7c63d038e0864125518d8dfa3eea8c5c747231311943b8510d842244328c3c5bb0b720f7a8c2c6350ed9460e0728220a2ff13f430a43a7a2fe0e9a8c0c18f005145fe7fd8592a0ff17347c2870120fd45f630e873b218d45ee2fa8770a2f3075c8bbcc010e6145d60c386250e02422a1eec8b1113d0f6e1ed85bd07b942b637e90aca2e71f0c43688b6a2e31d0437e875aa2df3e6c118516d837e45ae2ed8200a22f1d1c88b51698bfe180421f51678ace459637d857ea15f18f485751638c56175437d90d4a2c305dc111515f8e8e1dc28aec0e50449432630085f92191456e8419122a2b302ac7e651579f92227a8aac0a3013200a28a9c7010e61454637d908e9f77173430e8fbaa29f22c4405514d8ace12242bd514b917a1ff28a4d0b71139451e2589145917a213c2d051438bea42ca8a0c5db0b2144fe3778730a27b228430d913b9146219c3225139918620e64488838a26f021c608513583021bec849513381ca021c5ed512d841644b2898c18103ad44262369108a25f082c2e6912d8c3e44ae322912990c622f43e3912788d23e02892c4fd0a813e361f68f8ca247173430f8644a2431d1c23090c6a23f22f445d90fa82d70edc1de816b0689447619b8f94a237065c2c85119868e0e9288bc467218144562b88614a2273dec01451118e7642ca887c46f218144360bf8222a217167c0ea504b84161cec233822320964302884c73b21e343c47c051078b96157432151058c3e42aa837c56d20dd440e85581ab220321bc11887d190221f4287fce131c5e0dc46ea50fd8c5e193a87dc46b0ee143e645187fea1ef187c2e790ab03ae43d643390f391461ed2878cf99216543be2d087b1117a213a876c5e90c89432e86587c6a1af435c11850eb8092066c00f8108a1d315b43198590a1cf15b42c850e5892a1632871c0d9044943862b6858ca1bf21b443550dd8422088a86dc22321b342043d9506d841606ac8368230a1af3e7c0eb40bb838a12f42df40b98172003405d50d58302422e2b3908aa1a70d1c21d50d18e821d6a867c347087d43361f583b8a19722f443150c9838e0912863c645218b218c861c8bd218322ec3b850bf90da1f0c11150bd842e048412150938b92159c84948039022200a85dd095108942e643190b7917a22ea85ac13d044142660c39098a16711b43b850b188de08c2857c471038e3e3a856c223214342843e150ab8b9e1912854c8b1115d429e45988470afd42964328f84a147212c850c86d116e1d6a84fc4e1213b211484dc8b11045211e4518846a133189484bc5670b8615fc7e58f84a12b22c445f50938afe075c848c84511621eca847c73b20ee423645788b1117e1dc2845c57f108e228c3df82229f771d6c3228fbb115d42260df8200a10f17d43ad50858dde1d6a3e7c86d0f9d420e7de8222a10322c43de507f8e6241f6435886d114d41de39d875aa0db088c82bc7c7209722f43dd504183763e3a7f6c6391fd940e610b824484eb00fc13a501f8c6612542c74fa58a0a3e923efc0910fbe22a43c7469f8d421a7c2df4ff384ce1a848204c7f84ce10241e785bf0d4241b20b9c6690cda05cc1ae4c478cda198403482a4987301240844c01914e21b43dc489b8fe21f4a3f5c68b0b161c8a3ebc26901920c2417744ad82a60402085cff3095a042c44d44ad850a309c3eb8be1006e12b47f9825d18021044216901f188e09c406087d311521fac17186b718fd2fd65fa8c81064a30e2803c0d30c291f5e13587d71fe6401c82b8c47190240e40628bf5062e30e41e89048a07309ac3eb900720ae311c83b87d702a640e40068100a0733fcc0a99038a00f3fcc085c41b18cd)) (q (ReplayFast.packedGroup 6 0x22da84dc4b11f72136c84d882ea24b171426f84e1095e12c42448a49224a291a853c75b030e429a435d0ab10d621b44539222904f022c41352258242049401451658baa18ac8b252238baa0fec9035221940a47ee1059126a3b702ac0ff88af8b7613ba425c3f10e611ee63a08fba874f0fd45278a1d074e263c1fd85d52336292c3dc85d70bb2293452291fb22091ee61d387b910951ef686d81d28f730fd4527898f143a0fec8cd8a4b0c5a15b42ea862b2442257c0428827148a1ee439886ef0b2243940bb8a4703a603943d988b10f7a08a23dcc56d0e7618ac44f88a7116221b445787b903a605dc8ed48278ada17541fd86ad222e1cd42cf88a5114e224443688270f7213740e9848702ee163a910ca1d07ea293c1fd919b14963fb439d8251140a486610581ab242711bc8b751178baa0fec04586ad03b6300439a484b87ea1dea1d3c3f5149e18ac50e83a70b82177c2ed85e1149a292c52286fb0d5a44ec39643a787ea293c39d862b143a484c52683a71482212c525856d0c5a193c1278a05222e412c45e8177115a476e84285908c9f18e4327510f81ca32ea425c73b0c56159c2e386fb243a1d6c1f383f1115e22dc51f88b110da06fc45f884b0ee215fc2338177140a422e12782008f6b18bc29143a787ea293c39d862b143a1ed41f383f707e228ec51f834723962814845856d074e1d6c45688bd221d422e50e87b507e228fc8e58a05041606fc1f383f5149e18ac52585c70df6422c32590c188de159c39d8771218222fc45e88b1108622b442d857b0eae17dc243850b09e6148c523508b8b8e082c10081772115472e12790ae8f6b0fd452786390e7618ac90e8a4b0c5a48642cc85d1148a472c327895f049e281410587b511621ef4457908523b51ed63e4822f021a045c3da52198c5a15b41fa8a4f0e7618ac90f8a3b032e16443779218a08318e41279040a43f1cec31586fd2431487639d862b2437171c37d92198e62227c90bc8b1115e1d6a90ac89f0e59484e1fa92118c7e1dea907c401032e45b21d3c6ef0df6292c0cb83a6a41b06ac118520b82ee439a904c1770401481e3568734a40b1d2c3a48672a4071804309876c904b228c4125201a1ea074a3e2c8110f8947fe0dd824d015607fa52ec54b14b947f639a90c3113947ee35691f9a0fa1cd245dc8bd117644763a384610ee1425688e880ba316425440551f78c3e1d1c1088467218f431c2cc916ea23b1d1c230911ca3cb47944af51f5842a13c28c4c7470e6a462444e51b5811246d28f9c5cd0e8e119c86351f187e21cd28f7c6ad01121224270484f8bb6213a1fac3f514821de48cb8a4ca3db03ec014457d8ace15f289dd13b114147ae0728a46a32f1d1c8cb509382fe189438090928fff1f2c45187ff235546d68da814b104a228c3cf51e98962137a8f1c8370f35476e2ef856d0b2205dc87291cb148e257c8e7c62923050fd63bc83f4a397094c7ef51af830e088a8a0c6370c6a291c2448a4aa2370db41114787801621843c34fa78c3e082c881484f8e2a446a422c1ab03ad1f1e2b686352281163610e85010c29150e04281da87eb0fd41158a4d0b1a095c12c83f50b9a187c322886b10da229c43288b1108a1ef443188bd0f8e23d41058a1d0a86476c3568a450156178427784eb0b5a12f425d8ffb224e28fc42782bb057e0ad41528c1c909f173439886ef109e28ec2248401068e0e8a427c6ef0bc2173430f91cf149645842c8454387ea173430f864510ca22c44228863117a213c1058a1d0bf217f431b86350ece1dac5238a4b0ace150c8e78a45147602ac2f084ef09d612bc2438ffb0b4215f40da8177147e10041d547b59f4e29222c6ca4d239628741fa85cd0c3e191443388a30f6a46bc4c7886b10da229c43288b1108a478c4af874d23b61ab42c68a450bc21db4377873107ce0fdc1f88a3b147e1c540df8a4b0402479e2b381770afd4796523810701ca156c660458d8892163451d51e392be173430f83f5041618dc52380e50ab6190c8f0c86523bf22c43de8224a39729342e6861f07ea2874322886510ce22c445187bd0f6a46bc4c791cb015617841fa820b09de16ec8eed16103fd472e50e8a4d0b9a187c32291cb10d621b44538a450d5a476e3a68a1d0e6a1cb41fb86ef14764746224876ca3970fd450e85f90bfa18dc31a91cb149647444c751d988b647128d7c1ab07f646ba8ebc1bf147d47560fe81ff037e10228e9c0d90441474652385cd0c3e082c2a18a45239a218c43288bd11621f1c42291d1239e28ea8e5c5cd07f6472a8e8c0ab224e28fc0df84011f99473e2b381870e0215fa8e6c5cd0c89472e31a8a4b0ace18dc523861f041606ac0c091af0f661ed445888a30f7a211443382210afa144432051c98b7607fa2a1c5cd0d5a155c244864310c6219c45e88a30f8e209426c84af0b3e12c41178a49021a150a1fac77907e9471e436884a8f4b20443d24c3f990e30ac1588c3e906f22f441b51c58e9a112486741dd808204020e9c1dd0b32074a8e1c46b23550fd61fa8a04a38317d42f38222a37f056412d51bd8ace171c0c387010c4a15fa872c56d21c946ee072854f029146e62b6901ea36b1ab42e880890962154c26f47fd809a04021fac7fd149a112451d82190c7a1d3450e91b508e2463c857810d2372263c12d83f50252) (q (ReplayFast.packedGroup 6 0x1948c747b7931e49644af80870baa1bbc87390e102ee121c3db92af03a6075451f872b0b3e137c411882921021e9491692db9482463c086814a8f6f1edc7f092d989b64b5e25784b10e46292296ac73b0c561bec8519164a5a70d1c8c7843f08761d4463952cd931e18bc2ea85091f8a0aac47a88f9098e17749668a4b2372125427384bd259e28ec968c3f9243d4b3e8c885010a454b3639d85d50c561bec8b288431f92211c85b889f11661dbc39687570d2a217635986770d5e1b3c42e887ca59720e429c52c98e761dba7cdc11508de3e6c11a47ad8ace13bc27584af090e1eb47e4857aa58f086412552c58ba606bc0ea911fa23e1ec2961c01f03354b0624384e6a5530104292527b8cc61c6284ed09d0af5070e0e1927a98034abc6008f8aa46348c42bd50b388da4aa485952bfa4b2096a95ec59f0e56076a95dc5790e594ae636d8774a4171bbc90552b787e61cd295ac4b90a914ace2449298a563140429252af835e0fcc0ed52ad896214da955c047094d22f627f86148393072445e52a9918a4a9e3e78234a54b1de452751db8416476c4c752a38c5606047e19164a54341fc51d529f88de3e9a94ec1ab041608ba94dc73b0ead4a6630c86fb1f0a4a5e7e5857aa52b187c322820b10c63fa411752938afa4a467e488650c894a3e4188848a51b18643809268a51714ec944d1390ee54a1e2be8fc910ca190a919c98f0b9e219c87981d707e628fc4329081245a2904857923314094a160e08028a5071cec3b85281849249fe121821908e949f6459875a899b207c266857ca4f70d240ba52798d1612a2085c10b06c6309a93bd1570af51c8e27e85408e3b1c8c32d871ca4eb1724939c6fb0c4649c68cc857ea4df1d1c22f916ea4db19f47ba526b8c321bec934c6431f9615fa933c1c102e949962ca90170755498e0bb817f21ce1c5451d52618e8e214292fc78710a9497644d8342a4b70d24014525986623f1292bc85b0baa1cd292ac62b21a1494e2088454a4a317540c09165212342440ea500b8532402a919c20b0c56420a8f7c20b23b706ac8dac73b24254486029868f051d435627a85348c83187c3205097868e0f6a829c0510951412e094904789fa152280dc4f30a51406628080289fa713f45244fc5874e272a7d7c4b909cd3e7602180470b1d3e0e03585be917b070c01443bb87de0eea458c5db246520ee23e883a9157154c8da48a98c56412a451c62521a91dfe1b3877e914318f47e948958ace3f12449c63d1f0522462f091da911f17148f7488d8c32425a443c5cd2241220e2338f9c84eb1a2413a48778c5641da05dc63d017521d6134888c90e319dc823486d84d2414a368c6810da1098e131901890c309a480d485f8bb63eba408c24f136d0d0e13183428683098c1a0434584c60d1219fc263067d0b8e13082e2891f11f4247449188fa1242249c47d092509ce12e827284f3097413c457f8ace15fa2bdc5670af509de12e827684e3097413847fb90221fea429c86d10a51ebe43687ae8f4721b43d147c390da1f0a3c0c8ab0f01205645588148fab22ac3ea485d9156221a418c89110611fb644887ec8f4322443d047e991221fa2370c8a30dc1207e451881e8fcf228c3f3485b914622823fcc8a30ff121664588858905722c4415482f916220ba428c8bd10a1202645e8808901f203c4414841901e210240ec80f103913ee43084fa896f218425b41b790c206da41fc861107d1e464308790900b223c40247a9911e1ea242bc8a910ad1df6454877c8dc32254370485991261b8232ac8750ca9215e438865490ab21dc32a45f790be17da429c85d0bed214642c85f69057216c2fb45a190aa168240fc8530b411ebe42b85a08f5b21442d044fb905613ea25bc81f096d06de3d781b68f171eb40db400b8f16002a8cfc7470426467a927c699052f097c14b524d885a0bac33482e92497007c1ae50e58bb218cc87251ff8376091280fc635203d40e62f091fea06b18f481c5025807a40d2639c26918e53f5e13390248f0709ac3c14a3d871228f2627c2691fad0a3e132828e851b099414644a589021292255c48109551bb62b886ec82eb15cc0ba428984ca0a22145c26505150a1e1328286854f099c15342a984ce0aa2174c26905d10a9613382a48547099c15142a184ce0a822cac56d0b29163e2b6858e8b2715b42c94507890a141a253c481094d12a624084a8898b120c26242f184d20bc2175c26905d50bbe13482ee85db09a417645458c7615122a0c63b0a81151e31d85468a9318ec2a44c27850a309a085c10b189d0d76135835c86bf09ac1af435b84d60d6a1abc26b06ad0d6613583589eef09ac7bb42498c7a0922121c63d04853e3e31e8f8e848b18f412242478c7a091a924c5dd21f9463e238918e9feb09a47fa500d85fe40327c8c63d1f21491e0dc81fea3df15648f75245808e02c2125c63d0495490e25d85bea483173c0ed90f50c8148fe27e8528a47b42f401451b1a2921cc289ec0410161407e2b68711236116462b6901f0b221bbc523913d0e6148ee31d84b90b7d48e6235917ca46f0dcc1ba8e74a46b453c3e45233840208140c79154a17b18f485e5231890e13a2917c471038e0f7a853c705214d43f631c90fca45b18ac86e522b84164422914c8b7106721b441950a78ace18ac8535227a38e) (ReplayFast.packedGroup 6 0xcc48f2529393960e9c0e780af149a292c95e92a102ee4a4a96ec68f20514a4e0e780af0c32170c275848725254a860e780af25423f3a95ec5e1115d4a860e783e7080a4a82952ce3d1bde0ac46ed52a38b7a0812434c83910d1498e0dd8204a443167c29b50d58a9a43528edc1bf0376488451f510b8b7613b27c0c1cf037e06ec51f8a0508bf117c1098f80931f090c5024829890e15f20e7d10b254a442c0e788291fda292a414c9cb131e49644af81cf030220a4522808722ca494442681af03561f1451f8a05245a4bfa414d10b24b2257c4e581cf2492291c07291db10522812919c4870dde43828f5d0810441442e92c895f149a442c52591eb0aba4c442ec8a44a3d7442c52591eb0c6a272c526898f0b9e49644af81cf1f8a19044318867216e209487992632546291404392af03aa074c51f859f03560f9c1fc84db09be281451d84870e5642bc38a8c1b1482366487080430e8e16a491980b2a547498c4c789cb24b2257c526864110ce216c432910b149647ac31a85cf0bb249ac52392dd25f149ae2ec8635237212549515263931e272c92c895f149a190443390f3104a218c85b8fe92216292c8f586350b9e073c7e2817702fe498c51d85a90bb21c545228595010e4abc95e8a3f18360ffc9758047148202cc3a39233a5ea402a8f5c98f149a173c92c895f1396073c52793030c822194433908121e649ac5228087255e28fc8f5922d25f648ca8f5c98f149e29342e789cb24b2257c981864110ce43cc9358a45010e4abc51f882510ca42044318fe92216292c30f817725d629043dc8211257a089431991eaa5d7263c92c895f1396073c85792eaa4d7293452789cb24b24c0c0e7926b23c94be607292cca4d7263c4e58a4d0c82219c42d88652152442c52581cf0bb2439437791b924aa05dc52092331f1606ac97c8a3ea21729344e581cf24b2257c935910b0aba15548f28a45149218dc98bcfad09fa14a429180c509320402885c9cb131e060430f85cf24b2257c320886510ce3f2441290f30afe15f498b8a45010e442c0e95317931e272c243864110ce43cc0e7931503a61cac71e531580f213aa975ca050356082c9755313835e0fcc898526b9396263c0c08a4d0b9e293c981926aa62349644af855d0ab615545228a47149212547d7510b8e56442a987c523261b183c3b6530b890e146284fc4890c42427c2be5309822e220a983c46724194c162618c06a5974b2c4615303a4b2257c2ae855b0aaa29145238a49260312e439152ffa15e290297ec53522721dba97dc1ab14824be68578a04a5ef03140825091a12215fa97ac45b0ee14bce41284daa217138426f857922154af62e986ef0b2a121c27092bd09b54bc6307852aa5df011c05952ed8232051a96ec48721c21bbc38a92dca5d7045411752e99086213485b87c50ede17d411052e78e9a2902937c21324dd4b9603280b2a5c702cc970c01903354b7e9028614a5bb4afc51d51e78dde479a95fc3f90e61073e95f8779039d4b6e02380410a4d4b5e291804d09551ff606287fca59b18a4840882f04424b162f98518a547148c293850124b70124080521d89fe19ca877c837216e43ba8a1d1bd0e02466288fc72506961bb2877c535195b17c43b74af19ef60412562cfe9216e1ede8a19126839f4afc3258a4f257e272c92c82550f6e291c083873b12be03944c781cf148a021c2ac92d517c2292c3268f9d016601945628a3f231e11546874ac58baa4b149058c00839f291c92c895f01ca18e447a88f90bba20a4525856d223e28fc0e381cf0a9e292425c923b09ce1c94393849b0a6720d433941cf8c56291c92c895f01ca263c2ea8fc5259e28ec88f8a3f07fe073c0e3873b17c22bc468f8d030e56348c38b870f0a660734656839d1a1d14ce2b6925912be263c299858f09ce05dc25790ef03a914ce47a88f9090e138c2df87270ce614cc52488358a061502299cfb9105a20d485b91450f4a1dbc2998146839f49644af898f00f213bc56284b9039e29242a78d02a23f263c2ea925912be039431581af158a01e460092af0dde1ecc873908102ee08a2562c4ef09d612bc25c84871492153c5788fb910621682414cfc50bba263c9678a3b243a4a8c1f383f3042228fc5208471068e461c1ed82cf09dd1ede31789cb131e4b3496a8a4b0bae263c4e592cf1476291492c895f010e4b54525873b1f8a1edc2a98a4909fa20a451f83ff158a447c25081990b1d447e27e873b139623d447c911f117e42a492a8a41231e14a48cec12b0201447e3b8845b0a82151403891870256496a562d2cf14761cec2ea86ef21ce43840bb8487223e07540e9859f0e5613744108ac51045447e39d87b10f662b1685b90810ee248b422d8a410a820d1c8c348298baa447c95747b7931e272c9678a3b148a49644af808725aa292c39d85d51f8a23d447c87b7158a30042cf8a3f1052136c243858f21c2467422d84710ee22904968c8bf21524952967c5d525a146761ff838b07b60a649674829904620a485487a524aa4b6a562c98f0baa49644af8a45010e272c96a8a4b0f6e300451f873b233a28ec562858f21c205dc0cc839d071607543d887b3216e42043b8922d0a4e116c5208101019210ea562ca45090e128496b898f24b2257c522808709b62084411914521522b1492a80b31482)))) (q (q (ReplayFast.packedGroup 6 0x2a44af864510ce2094432873f148a157489d8177090e4be4523849f2649290652689cb0c3e073c2e681bf037628fc502820b2255078e0e78fc5080628fc89d81e302ee29342e681df1396187c322886310ca42dc840911d148247049488771140a116c7c7513b949a073c04185910b9a213c51d863503be176c87386ef22764c0c8b6931ea27729344e5861f0b9a44ea39fca4d01063f142e681df1396187c39f864510ce216c8ed86ef0b164bc28edca4d01063f140ef90e523c91cfe5268fc5039e020c0ef85db237247922c8c1df039e020c2ed8a4d149e18747e2873f148a172c4e585910c8a218c4328fe92102476c96c8200a3a74a447e9cfbd0c891cfe7e28a4f03be073c0418a4d015e16440fe8fcd032e06fc51d8459147e0fb470945918c3a073c2028a3b0b9a1bf489d930289f31b9438d41df949a1cfc4e583f5264229140ef855d1fa5077e2c889cb149a187c9908a450b961914432908102ee077c98d8a4683bf073c041873f0b2206540ef858b149a272c30f9321148a172c3228863106e05dc1fa86350ada3e8452484b10662257c12c84f90c7a14ac06c81011f7e3dec10892e683bf29344e5861f264229142e5864510ca42040e780830b2205dc39f863503be15742a8855712be2924523824d09fa2814294820b23a5077e0e780830bb61cfc31a90e1090e29344e5861f264229142e5864510ca16440bb83f503be291c97c8fd38662257a0efc73f13960fd419882590c7a073c041873f109e16440ca85db0c6a438424f828f264229344e5861f148a172c32288652102218c85b81ed03be07ac0bb83f50ada23d447c82d70d3e48143b6844f238208643b786150db63f4a990c1cf0b2207ac04181770e7e272c1fa8a4d0c3e1734198864512be49ac4328a470ab64be424384ea8b2329344e5861f0e7e073c041884f147618d42ed858f21ce1a2c37785cd0c8a219c42d882526061644992932104054c96522848713960fd40418635149a073c03c80a9014a257c254855d09b612bc2588a4909fa14a42a49323818a04022c8c73f0106272c1fa8591039d4c860df931f947e475e1f687308b23213c51d80af23ae293439f80830b9a18d40e785db0b214af642d87308e7f020c52681cf149e187495e8a450b96191443188651fd242044e591db0e7e4b660bb8197147647048c651dba3b6073a39fca4f1f8a4af45228a4d0b961874322886710b64c7c4e5886f0f4a209443190b7039e020c2ed820300f202a4052809d12be09642ae873f021a051c07292d9148d1cfe47a88f90e7d4b6652685cb039e020c2ed86330b1e121c96c531f839e101498186fd14754af67e28a4d0c3a073c04185db015e1734322886510ce420442d89cb257a217c51d86fd231a4c0c8e0817704054c762dc84eea637073c9488229140a0394126895ea5ff01e410252f1a606073c2ed80af22163f32976c1bf04094ace25c8540a54302740de81fea3af073c1f383ed23ae3f3a949c5f10a354a461058222a3a313d44285141809a129a892c5bd0401437630885289ffb01347c0c68b095523ce30c85c30aae1224943473d824e00a20dbd2910afd020e0418177252629145268a4b0c32170c7c2886521023f242be857f0e7a293c8a081b68e7b292c30c81770b86459a041d293148a293452586190b86073c041873d148e155c244864310ca219c7e4885b104a15ec3808a3b23a207f403c84e10d5a1cac50e80a5094e385a39ed293148a293486e873d0c6e020c9498a45149a292c30c85c3039e190c431886510ce21bc41b8fc910b61e94479857b090e3e8452484b1260607f403c8ffd12be4bb406c84f90a5523ce5268a4b0b8618643218867104a216c43190b71fd21cf431b875501064a4c52281cf11ee23cc37786ff0e021bcc51d8fbb148247440fe80791f0208042d287470ede449481692598e5638728e8c1cf080a100450e8a3f233b1ab48f850dd8aba49644af4ffda5fe073a041d293148a293452585c31f0a218c432886710de20dc84087a524b2257c2ae873d010645040db885b090e45042448a471f42292425884f90a56036497686b989aa1cb227cc4f3023214da0dbca4d0c321bbc2bc870114763eec52090dd1395059e978876c8107292c52685c30c324a4c5228f8510ca3f24433882524b2257c2ae873d105e23dc479857d0af61bfc379816709c21364041807d095e12c42598a49036e291c4e5817b01ca3dfc27bc4f909ee497a0dbc63709fa3e8412c85490a5201348ce4167949629342e18619252629147c288651f9249644af855d0af61c0451d81cf0d5a1cac50e840502ce291c4e5810701ca340a0b3ca4b149a170c30c9293148a3e1443188651f92219c412925912be157439e857b0e0228ec0e786ad143a101439586f30dfe1bbc2be85670c6e09647dd8a4102ce136c25784b1149213f47d08c5b0a9214a4023919c82cf272c108822b0d4a42dc0e781cb11ee23cc03e84cf228a059c443874710a206dc3b786b910a93eee3a691d08e7b29349498a4514963e14433885b10ca42a430c85c311ee23cc52786fb25664a64245872d0d4a1cf239fd2a111411cf67dd875f0e7a1cfc42b8ffca633216c39653118d5a1cb2981c3e70e61411e0869046a5ff02a47e252fba196190a97ac0a903f94bae1aa86eca543116c94151e59396) (q (ReplayFast.packedGroup 6 0x1bbc0bb8f8ca76f17647d853b58c3a190a2f5c5eb0a6d4ece8f587c8a76317540eb520b8baa3e2c90581d6a75b175c31693ab0dce3ddc9d653af8bae18b49d4d0e12752439a9d6c71b0d16163a9d5d0e721c205c49d4c05103354e9e2ff86010881293e2368a4f23f54e9639d91498e6245243b753a3a40a13e29d0c00d02054e7e34f82a8828f03942ac8146a73b18442608548a483141401452258a8e15142dd861104951e262ec91b88d870124026858e8ad74e2491284f1a712092412381c509e1133e062813281bf173c91c407f8aae18742e7924103ae00bc267807f09aa45142f5856b0a32145c36188550f12037a9cdc6af2733203c3ee5129841644a47c253978e8e43129cac60f0a454e4e10c8246a21716ac885507d9f1641f488253918982049c2a4538f8cd21c7a9c6c0ad09d54e2e7058d9306d2375245dd11d100622ea9c4c215038209129c3c619036d23de47b848ea4cf0854933538583564cea9c1c6af270302449bfc79111014df60208102a6f715349bcc4f50a714dde3779178a287171c8a144cb899615ea9bac6eb06b54a160e29284a6e7171c2e889aea6e31b6c6a0473f8e7e1cd29b7c5dd09dd428e37d90a2a6db082c90651998baa021c95750a3a33215ea7fbd0a30afd1e567fb8794a6d71b243ae53698cc61c7a9b3c04f26cb1a341474a0988d611bc2328a08936717344d950d78356435a9b1c05120514d862f38644a6bf1dd485c86429367171c2ea89b2a6974d2c717535d8e024d6a862d0c50c854d6e30c9270a6b31c043109270a6af12242be5355a44e41da1eec3dd20ed4d4e37e91b18e7646c43b853518e6241f4321534f887e313c21d534d801e0bb2520c48914814d2e705836b1ba94d262f493478bce45ba9a2c2e70ce5200e40188c6a4e7171c9394f8d835e45e245dc4611f19062e45d88ac81bf062c06f8786a687084431582249f7f17347df53418c3e17347e9533f8c3e448c7de9290a67b02bc20181bf1f994a3e94784e6a67705fc87b53398fee1e34367530382fe4c0a846c73b08ce423492a53378f8620327e5cfcb23794cd61fd808503a5429684090a4834b18dc291419f834a00440cf53338ab603947df53318df61cc2997c6fb0eb54cb600780b2a16b045444150918356082c2e481810c4a42442bf8843109a3fa43e290b5045d4cae0bf83f921ed4ca640e800aa64f012c0805325819e00a203dc87900f6002a990c181263f0fcc93a531b9f7a4412983c3f920fd4c0e1f581d68a870fec2a152ff90b63e2a97cc0c905d94bc65628862a5cf452c3d852d980d244f2947c047205149be2428614a3cb1a3438c51db823e08ba89dd0df1f0944ae83e8f84a233121c29250c38dca1b9c21f509b8c32190a6decfe910c6441a527cf990ee9292e39d90fa94931afc06a82ec948f200487c87cf0f6f23043db4a458432471251dc04b051d281642a881b091d272e08b814692bf045c11748f984264c1a47bc81d0fb9073e10b812b0485043e10582308107020c0878fed039d201e26285be839f020c3bc81ce874f06d493741cf91ee291c525810f039e293c47c8a050376272c51d90c3074e073c0dd8a4b0c42020c2ef8405100e081485e821700f202bc4af8243148a03942ac812b0b8a122484d8a489477272c1d38a471496073c04185df03fe080405780a5080a29142538a3b08b212240c38dbc91f3293c52589cb11f2430e51d90ad8b8e3f1639d90a691f3292c47b8a4f11f2272c1d381770106073c20290ad1492430c52285c5148e1884244857d108642dc0e784050416293c7e285f108de1dc2861c5df218302bc7d850ad9396082c52384f50b8e3f1631085671f8a2914244857d10861cec4284fc5821e073c04185df015e29364578fcc91f3292c08788f91476272c22c81871b2529063108fb9251e15ea47cc8f7021e23e251fc57b131f455c39648f9948e292c0e789cb074e10140fe80a9015e02944af8107148a129c0728489197d23de08781cf0106177c87e48f587ce4bfa403c1cf0106177c47a88f9031a064c4e58029074e027420282048e7f1ebc45346b58f763fa441b8591a44208ba087c0830ef2043a0efc4492231043e0e780831396093c502820b0bbe293c0ef862d074e442451f81bf0806164439f858f21ce080c34586b51f3a12a4284810e8d6b1bbc0e783a7080606fc527873b0c561c6c37186e70eb60f7c27dc8ad08b6430a087c1cf0106272c1d3824f140a082c5279109147e100c2ef81bf0e7e080c03c81df0c5a439c377858f090e164452285d10e760aac315825312be072c47b836108de45bc3b8859d0b3e22fc46088c5215220ac42d88250f9e1d5c35a873109b608cc1fe8553021e13ec403473f949e020c39d81df039e272c315824f140a082c0bb8197215a28ea2c8c1cf0106272c129895f0bbe02bc2778fcf097213ac42f8a490b16125451d8a47020e1bf4072854f1a451296331871a83c71a2c25241df8106192c0e780831396292c527862b049e281410585c70df64302041c1cf0106176c52688f511f2077c2c886351f8a173439f8a451396187c89d8177031e06540f18a41040a01e4054809d12be00a42ae864510de1e9489591db1f7e051c104820b021a263a8edc0d901ca4ac4523512b949a272c30f81cf010616447e285cd03be176c0f18a41040a) (ReplayFast.packedGroup 6 0xd0c1498b6d054221d45e2806f16f917e6a0b82f306c217e455c941310e22ec417f8303169e2ebc57086830d6600dc82f827890e32ae4a0982ff11362ae4a098aef0b6e16d42fc8b3b07c209a431e847705ca10441d6941711e20bcc1b083a116962d845ae8af90cca0a7c55d8b5b008621c4014888502ca1fc419f4af985560a940348aba91372bbc2db85b50bf22ae4a098b3b07c209a431e847705ca10441d688f105560bcc1b0826d05760e841818abb00d2010c152866500522f4457c8b9902ca1a0c01b833f113609e255ccaef0bf223c45638ab9284e2e9c582cb5705762f0a577c5f911e218f423c8ab905562e8c5a982ad05760ae4a1d8b6a9573181c30282ff0882509c57745f98bf22ae48678bc4957317e45e988f10c7a11e4a0983c705fe2dc41588b608bf318f431d832f026a23c415586050b6616d431c85f9288e09a417f942f160a11e423b83c708020b9c3bd86a30eda1c4c3868673003a00540588b29164e0abc55c4b05a85e18f431d8b04a88f181c30294130882509c5becb7d063e2c32582c135160a0c9c59b544580de0a82a21cb7d063e2f12a20c6b30d9d433e31e846508de11ac5068a0b158f181c30290ce95772aec15f82b916b52aee56382bb157550fe02180b4a82f1d54a0b543d80d20a92a1dc2a100d22b1aa1cc06905412d0609e805901192cee31e842d08ed2bbe197943691e323c4197942e91e32bbc47882f3164e2d0459f86b3167550dea178b36a86b172c54c543387fe0f7aa18c79501d950be31c863d04b12ceea048513167550ae3b6877a976f181c30285b50b6e18f421f83e108f12bbe30285f9176e2bbca15542d854a0074339542b8eda505a5dbcbb715de181c302838905fe110aa12c73b218d508e14f83e0976f09eca118aef15ea2edaa11ca290c7a119c501541d88ee0f7a57fc65905e12bbe226941691e323c422385b30b6a16dc31e85a5283a2bbca0e88f106022b6c18e8afea83b0c3c4784af58c7a11da577c47715d12bae02e829695af135c3574acb8d2a1aba478d41d11e20bcc1b085b30b6a16dc31e85a5285250943ee878d15d60c0c57e8ae90d062b2c56b8aff0d6611e41e883c707420e8c57e86030bf21b3c57a85290a1e3f445774acb8606508c565832515fd508e31d863d065e04d2575d4290c7618f4a098aeb16fa2f1418f94231619504e31e941308f150a6303860508b6509c21f834708de11ac31e8a0aa84f11bc232863d1419509617982730cfa1a0c5e8542382a604d2a10c40104ad507e2008204a827504c23b541d91e22b4c31c863d164e506e0af8258a83318f450448f191e20c1c1828ae6a82f18e43bd4ad18416187c11048f1861a2b9ca0b830d15a209ec141828104ca181c30186390b6e18f42fc85a507020e6c1cc825704b22bf40ba90e7015602640aa84ab01ae2bd42948aef0052143c478541795a218e42db863d0b4a505c1c683992829505e1868ae6a82b080c12b54138c0e1814a0946498b9a192284dc5c32135504e1a38442946f143c51b5411946628bc2a68a2c95a30c34568540f86de3a2a7ffc3a30b160e82077c039091e3ffc077540d80623dd2a05c07500de1522a04c683280a3fe436754078d2a19f49cd9405806e3dd2a01c091280320743c953ff8bbe094c87e47738db61dca29bc4b10aa214da9fec6e706b536de9fe8db71cf20da477d53c98082053c9e453fda7fa36bc1b78e6ca7fb0d8c1b28da2a7f712fc2a053f98c6613f49fbc49f0a453f1e0958fc6a5bf18dc96f49cb8a9e272a9fac57f1f82473a9f9c5cb0aa2190a9f8c16f019a00a29dac5cb27694fbe2e58648a05b19dc81650ef8b9612c42a886db0c9243bc4315101934243944d145978b2e167c88086428e671ab439953ed9186231441c90df0a6a165c32153eb8bb6028c0ca81fea0771b7c81d53e982b6149272ac29308d63aaa159d3e91cf639541598c28a7d34fa415682b918754fa662e82af1d5d22ae08b88aaa7cf18d431b9028a7cb004c0108100a0d341a408153e38d1a0e5438f4ea5982e37c41578ddc98633a9415e82b118613a9675282af18a14f8674182f51a1d4f7e1d5817106bd39769ef8e5d19ce0bdc6684e5d85f239729efcd131d0e0bd477153dd85f23d2a9edc00f003e067276dc00d00320672521c615139308e4066812e92bb25744e480e51485343679f8edb05f234329ecc1eb016149a62e19268a7af1e9443753d581ca05324b3c68d051125364a680eb01c6259a4f2c26f0ff71c043fd494d929a039c4f24e5d85f639729e9c04b050d4bee97d822ea637420410f47fba37a061c42687fb06ed47e604e80289dff0bdc6cb4ecba3f21912738d31b22190fa61f482931bd133e6169828699c7338c73882f705ea33e2738ce7105f23332671cecb1cb20bec6714db3803e068a6d5cf7b0d8604026cecdab1b6639cc1b98d9c9b670dc41b78db29b573bfc6d583751cd145d62e39174a7a301240d142298c5203ac113421f843e17a411453cf8c36190a9e6c12d025600a29e5c04d2793031408150f58b9e1574043864921ea4aba9e3c8810d5d4f160278594a787013c029858ea78347e432153bf8cbe004c338819b0e36439a9dec6ef20f94eee3c993b9901e1aba9a4c49527194bc60da85cd08da4d24905d2f10c8946e642d90f324153e362ec90e52372))) (q (ReplayFast.packedGroup 6 0x1cc34f54e78bae41bc93c8bc4a9cb035417852658e2a4992a71c5a90b560f82a70c5c722cd537e2d485ab07bd53763728752a9b706ac8bc54d98cb219a438d54d780ca02c2a12c73b2849533ea678e1ca9ab19643348718a9a71a341868afca9a33ccc73e82bd18bd533e6cb81d118311cf6181873ca99b06ac4af43d387aa0f4c2df5425a84a4a0a2d2c5a50c29532e37394a4a99352e488854c7a8f245529f6c4f50a9a1b6c9f68774a98b1b6c08c9378a98712f427754c18bfa4aca3fcc54d279d1cf6064810486ef0ddca50412382461cf21bbc26f11661fe41bb549588de5252a5fc2e5088152f62379352a9771a3414654b98eae22fa97fd2ff11651a761dc83bd068a1a7404b47b78f961edaa5bc3f310b643e47c583b90dde0cd41d250458c7612e4822517787f21bf48bb81daa4ef1ab4310848924ed4f1e39d92830d92509223fc47f278d52d62e6861b0e024a5aa59c8bf250552c623290c48a5b16a429654af88ce457aa56c11502914a6e37d86c92535146e36480e70a3552ae2e6864510ce216c95f54a989722f1aa53c06901691d5e8548fc90c4e171c37d857b0eae238294bc55709124a5c32154a58d1a1c6aa51d0b7250552863648758a8bf0fe4a2f5265a4ca439a3abc50b0ead49962ec9264a93f1ab4270549da16e462a9c7c659271d526e13283a0a9330fb483f549785b6105aa4acb990ee142ae30d90aaa72f119c9cb54938dde1db2a48cf9d03fd523e0d5919ea91b0034007812ea527179c949548b8e4e12fc60354898ee217d4906517b9fd242dc8bd8232a90f521c37e86fb14dd521e5398701155d5216241856f0b7d491e2ed818f248d49de2e39276a9070d34a3f54818b4616c40ff547f837205d2a3ec5a30b620802892c5a9224951ee0de8076a8f309ac13383e0a8ef16bc2b8835d07c13fde0df8ff7040947262d391c8a8eb12f403b547380ca010405a54718bc207fc10080af0811454e2e39152a8df22fc8a7841491c3159c310882a91bf237c4708028a13b427426c52318dfe1bcc1a280978fe6195204ac5c70e024d643988177113e07fc7e485bb2461000604a8001012d507e0df941ea8db1bf4847546b8eea51a689c9378a4ef49dc39b5467837e02a42018204a8cb101497a5463837a027c0ff54618c4e1224851545f8baa060c9ac545d8492091c2d5945b8c02193aa2cc5a70c9d515e85b914528ab17b43b8542d8c9e169c2d585490c22090aa07c62126ad5026133942c92bb0beca04473387e21cca4a6c94d12b94d6e2e6935aa2bb18a48ae5303835e4c0a2a1c5d50a8530062ea8c00a16706d4859530f8c6e4c3a946c5cd2519427e2e2909ea7b3010c9ec503b86ce40ea934c61924d14ade1b9940ea533170c94c52af8baa4ada948c5d5255d216630f92908dc315a437044b78ad2216223fc47f096d514e1ec847897871a2c5e14b6d859e2db27e3c5051f8d33e60228cf8a6e717549b95451819e0ba2522c471148909d612e8274a0b309a482c46d180721b42943c5c30c324a1a5e2c5d717894d9e1cf9366a03f176480f51358c5644d2a1dc1872875505620a914f117e5052a27c5470a8a130492050458ada411229ac551096214d2a26d1a120ed512e0df80af10bd2c3658683aaa893086431e874d0c6e1852a23c2190485510e12681bb040a42f48aa543b8c3250a62e191d29fef16a41f047058e0a3fdaa12c8bf21521d5aa10c8bf215241da763c5d70c5a438272bc481090a1ed261fcec7187e0adc15e8e56a8331204337865d0bb6163c87081970e35369e6ce8dbb06c6369aa0bc2d305153b1e6438ec7055e3a6a885d10b1f994f869f08edea82b119c3b8443388661852a09c74d0c294b6624084850349497624084830156178427451038c6e14aa867c6411f7a443282fcd8f06d6362a5e9c927091224da436c0c910d92f46223827b07452f1e09185050a912f16316858e9787162c25548a3801a066a3afc5c911451d663ac85e70ebd2ede88290b922392ec610590c6974f082ca124ba38fa2231c95c4b998bce17d48814b938956148a586c3a10dce1c6257cc9711546156454d4aef94621bec51a45f9a8522bbc2fc94130c7618f4586813502b22cda577c5f92886504c2fccb33285e2bbc2fc863b0c7a05641988a2f1406047c2378b0c8bf317e40418aef0c0e1814155833302be05845738b3b087e0dec1c38af896770ba4175800f16b52bbe31c863d166611dc23c8b3b15de50845db4aef966617e4041900d285e057c5734a1b822a046450d4ae795de2b9a5c3c26b04d2110a5bccb7905ee2efa5bec6c10ce52dc60ae833296db057496c4b6b80d202c25b0c66105d92d7630386050c7a2ca421f4b5b8cb20a2a5a3c0c905d12bf6025828a95b72d1c56d82f715f92d1e17a82fb170d2b4e5698b4705f22d725abc15902692ca61e3847896371b7c1a24b05802e0bb257cc6390b6e18f42d2941495df2d4c17d8bbe95c30d1c23c4abb8fb61e440464ab981221e443ed48f1942a1224507489b88ce29e2438c6df02d20d0a2fcc8f10c7a17e4223847710e2509c5d3830b160921c62fc844711e20bcc1b0838d071e0de41c8863d08ee21c41d6942716ae2f1c58d8b930d0e00ec36f816924ba09e243ac465141921c631e847728320aac5ab8bc716362e4c343803b0dbe05a413c87d30fe2) (q (ReplayFast.packedGroup 6 0x29ac1f3921e8f5b02ac2e385df0f5946ae8f8889d2223452c8d543778ef656fc2ef86272aca193c2fe837723d21bec2e3955f2a9212242bd8a3f10861ab485b911104160cc4a648a26a22344444f0555f8b8e1bec2ef86270156557c10595a5113e1cec3ab55a581561cc41f391590b764dbaaafc5c70df627843d6c1b50f5955264f58a7b041653228f4c9f11502082c888846d036a2304462885b0f9e08dc8f48a99233a49ce1988a30a3d3043495a95a486ef1decadf85df0c9e17f43139565037e519cae391e906ee55242e895c924e6122439d90a7147e1ab450f5273946229bc1fb921e86ef02ac8ac81ff07ce05dc9398a3114de0ddcaca5549aaba27ac54c85c72b6147a6a3381bf0c4e08aca0f87f5080201e40518099015605dc0c6955f0ba247a48b3848910923f84ae595492b8a28fc35688ef11d600a2ae5c4b10a96136aaa4d549145d47a62e88937126628c401486ad2b8a1cb455388a50a963f848f455c993e2270c2449548aabf189c11589eb1532247c48d820b0ace171c8b380290e76210cae2955eab8f1decadf85df28ce06fc32785fd0c4e559411586fb290e27c449b89331462507c3fa840104161cec03c80a3013202ac0c68a990052174435695c5154e13d42a591e910422ce442855c5978e4fec2dc82a507c20f8cae1c34708ed56fe3bd9565099a269c266897f041656fc4cb94c98e765322adfc5c70df613344bf820b2b7e46f4aaa8991090e12244d085dd0e7642343ab899f113e22fc1a3873125060f9c22d95c1a30e139aadfc8432b7b42dca9255bba48e00a28d5c1b508d246aaadcd16d2b6f05dc42c55b594d2287c8ce8a60ab63487c534559fa25a265a3ffc1b508d21ffc89344cdab3e484455895b121fa175c557856724922a742ea81ab13ea082c312818108de522490687b110861f2c26681d4ab6701240ce55b1ab3e48445588aa513ea06ac7f68aaf030256b489883fb2b5f0cc451a55ad8c52082c3d99081044256ae0759594ab53436442255a781fa020a39fc5d507e61cfaad2c11f154d568631595a0ab47140427e8138ab3f47bcacf55a18d92562c8b9875cab3f567c90889f31fda17544f886fb0e6254b444e559f87f6567619889c2ab37449c54255998dde164a985c4f52615565e514886b133d4c6698c88c0ab2b0cbc041557787ee55daa63c401037e07f489294c6a1774a0c85d94e0ab27128429255918df61ee2382c6230e094d5e8889217117d49de387911ea46318842e38567036a1ab493b919d29fa1cfc44e889f0966452c85b8fc907721dc49ab87452461563e0328028a663171c99854618ba251828cec5d1233928060728cb8912b0394244889493fb00c413b49f9940227e424489fca6c34d843b854838436520aac6c0a5032607f2ac5c62901d608925adc04b01920c1c5ad82ec9fd73fac11947ab82d21eaaac4c47922d1422638786ec8feb100484447ab8f561fd2ac3d081044a561606c8526ab071a2413c558181c60892abfc3e507fe3f5aabec06f025d55ee361810280ab12747ce86c327860152876c86321da45baabcc5cd0c39538631194e0aaef1ab43975575892a02ac27555738ba24d4aab8c17700f207faab7c5ad0c2955b624a84eaa8b318bca2c8722aad7177c3275569a07e18529fbc49f1d8d4bce979886689f31c7430785ff27ee13e230ec61d0c894d462e69350aacf166439850798b1e41e487355659fda1deaab1d173044954c624395308d6b045c27a86b5044954762cf951caac310248ac555f90a213d454b550784261d1c3b888bf2a0e238427a8aaa913711b444d555d94d20fdc515523182d248c2aadc4892aa9556653d83f11455555e4b083ed12c553d620294f4aaab171c310857aa4871c9c9215553822a11bc8bd5241813e490295ec3e7257955467ce8202aa9f06fc2018202a5eb100c97a554d837e2a0aaa5c62726d555263568a3eaa8f1c4c386867289b3174431084890af61cac26c4a3f8b8e28fa20ac21308ce1d1ca7e8771117e23048a7885b0e5a0d9c20a55458d7e141a7dcc54f1f71550e7ea8614aa83167441554258df65092914d2290a3954aea95851c87870f0c2df506f8bae41baa9fc5dd097213a2a9ec27b081954ee273905189064142a9cc3f907e62982a9bc79b029554d627a8aa6aa67121c5e2553182ee2f12a97c5d70d86539aa96c46f29114a3e25c85dd251e3eca919c0791f651cde42d88250e6e48cc26c4feb9fd60522a95c4870dde3b1a382c1830e0954a68cf8a66aa4f1bbc1f383a48137026c0144ae188862b84220552588de4a0aa91c71121cd548626186a2aa3f1c443b6551d906e14f204dc1c90532026c09384c100ed546e2318a90aa331e0c1f244a58cae1292a8bce751df20da46da471b8cba19bc38d55158c1a16faa89c6650cde1ca4a4255118cca0a92793cf331a0a145479352718b8e49c2a87c00d020954360629504aa170b4ca695509837e0f8aa83c2130e821d5aa82c065025d540e1f183db0e4a0d724a4c98d01122522a80c08918f553fe85b8774a5bb014c96e4a6587f20fcc53254fd8e8e119c8fe54fb872653e6027828c948f291c23683b8a9133fa485b9488a9ef04347ed54f584f60eaa9efd3df074553ce062812ea9e3196432d8752a9df05c41ae54eda6ce405c76354eb8cae1ca2a74c2a10546) (ReplayFast.packedGroup 6 0x7fa895c5e126393e9e04a809b1672171c4f689f313d602ac2f0941f13c206d47d38863279e424e2a68fb113dd3e9e2378fe9216e1dd43b886db0bea27bca7b82369673213c4f8409b812a1de47d390931322026c4d485cd0c3e19144328fc9237a269c433885b21022ce4105912b22f21ab41988986a2f31cd43968373044544ae28489a122024d2437795d10e61424e04a87791f4e026c84989a70c4a171c04a8b39045626a4322959f23ee2194433899f1f92216c1a3912b13420d1c224874d0b8e18dc7dd86ef0afe15ec398872d02ee121c1f386ad0742148c4c3827b0c22140427f82ed15c144ae2e3862513521914433885b10ca3f2422485c70c6e3eec37787130afe15ec3988177090e0f9c1d0938d0a4e012c07e828aa1273e9c59c809b012a3fb44d4959723ee267a7d3c0950ef2026c0d58fa72256549c849929f14e144ae89581ab0136467c5488fa7155a060404a8b390c6e3eec377917907f643de1988a32a15706042bf4fa7813606ac59c8fa721564a7c198920ca15706ac8558a9b14e243941fc817f29b542ae9958a690f124d240bb95bf21ed3e9e0d58b39012a1c5487295972baa42ac04d861f06623e9aacbc7151001424e0d583f92125549e556932b14dd2ce604a877916711ede1f991b90f6d2ce659c89a30662026c4d491f7133e1734acf86290c8a219c42d88651f9202544c39597134e46f44c88449068e57344d0940f0d5a4a5c0bb95270e6957362e6809b0c521914431846f22f6043408f8fdb1349565e4c389a923ee267c2e686290c8a219c42d86352b2e268435687350e5a5744ad6c6ef1f75565e31a89a923ee267c2e686290c8a219c42d88652102082c2ec9597081e57444c887310dde446c9d58e0896730cc459c55978c6a1c547dd55299ef6042259cc1ab167244ac906d117146544ae94f809aa157467c5484fa7a3ee565a59cc09b1f4e11bc59c4fa7812a026c7d385d521564a7c5518a9b225605dc0bf9131a06229c2895d5ad108942ae31a874d2b7e112438a876c9f4f17540d595cd1f4e5754a9490ab02ee060481895d6a15706ac10590f72a36435a470c50d11c13e9e2ea81ab07f205fc99d884515462a443d986292102443259cc1ab041648347d387cb14662ab487983fb2261026e04a90ab0c6e25fc2ea81ab22561de44f9919f25e2278c4f0874d013627c4ae78f848137237446d934913d6026c4f7855109624fbc59c881f10cd026e2b6863b09fa3e842948615094203dc10d809aa15727b4855897eabb3439c2ca85d9202d575e8cf8a8eabab467c54455d3a29e105a895d12b2ba202544bf89d7138606ac3bc89f3222e41fc4f589f1215627b43c490e502ee536e37794daaba356fc4c383f7132156fe1fc83fb143d44ae04a877912fe27ccadf81ab0baa467c4f1874d089242ac4f686370eda1bbc38a8731225627c2855c0950ef227cc85595cf90c642dca4a55cd83560fec8cf8a28ab970bdc6fd55c987e6289aae3c6ad1c5156fe4bf83fb13854a862ed92a10b1e128401455b980621a0c13b55af82e2566e02781a2a8ab1a0c1394bc380a22f0a400c6371f751ebe40090f90f5e2304a2a5129913a44a445355898ae61852ab2c58f24f2439aa83c63701fa48faa4fc04f050d520e8e08770a6c300a481f8f7b0c2a03440b15311831a520a457c8af22b149962f0819500a9481e31a856d0e9a1da4212906121c14776377906ea30b1c2c9755129a16e437c9b051118bce1dc23d6c10d1f591336135826908750dde38a9184845f18d4932409586ee0254542822f153a411cad7422f86ee025454284cd135608bc55885df08da193c8ee8aaf27fe2a94310822b01561eb4a4388911f6213bca8385bb152645641be838f2b11411e888919c845f0ddc04a8a8523ba2abc89489f4812b0ddc8ee84cd135608ac11785df28ce28d455793ff154a18840df89411286193c2fe8095153a12243568a3f290e1004a0f87f500f2028c04c8177031a00a484f95c50a962aaa04ac621037e02ac8ac941f07ce0254539422f86ee13344d591dd155e2ac44fa8f8510ce20944328fc9237a29cc20081bf22b22a749038aa510b642044318fe90c32171c117857f02ee51949888a34845f06fc8de8a730802456454e820b0b8e21640bb822f28ca1ab451a422f880205dc2bc87f503fa169c03c84e109ba15442cf8aab208e08ba903c5c711e6155c244817728ca07f451a8079293d47767f68377156227d430f85cd0c8a218c7f4820b2b360ddc26689ab13ea187c2e6864510ce216c43290810bb6483c0df946714e628d41fb9167240e2a728b3c61f041602ac8ee437786ee55948b355878b8e159c3968a3f113a229c8a290df0992190a94cc6ad2b39485e3a08623242d459e8b38377099a25fc10592990c5e1cecac395b1917e5492ac3c5c70df6188c2b390811f9220ac2bd84f3090e438c29252998416171c31189a90c3a4a6443284872b0d56961f38734a2cf459c1bb9565a7fe1dea888c89d07e24442aafc3e72b71552631d84fd27f24fec7ea861523d34e4481f5167899a55944d350a788de08ca1bbc4cd0ef655941bb89a3154247a454a85c70bbe1cec4f690a7041629ac8b394c9a21229f28b3c5c70df6188ca3387f5145a05dc356898f22cd47a62e386fb0c46177c05587ad13da29f40df941f22b2))))) (q (q (q (ReplayFast.packedGroup 6 0x22ec548874d0b2e22743dd91d70dde439c0bb8a4d0ed9165e2e88596978f02540db8bc71f971de45514ecb897e16fa5e3c09b012a18d42ed81bf27d6049c263956502ee1744a3381b710421de451989f30416138444f9081045308a4aca4a4d889608a40414127812a1de40934821909e12363bc8a70836f06dc2468821149a29f4a4c8aa0949b208424681b70c7e049c2ab861b296a2a042e6864310c63fa48fd89f09043123431f8127098e077c2e68a6b0aae186c321886710b60cc4ada448d836e18fc09381df013612344108aa113da23d67e58f849043026c31f81df024e06dc24685cd0aae186ca5a864310ce216c93984e18d5a0fdc39a448d8b9a29ac53785570c3623cc244864302ee219c97a885b104a287c356952709c106de2e681b7225606dc04d80950c6a18fc09381df0b9a155c30d864310c621944338fe92102216c2468821012a082c04d80a90bb6173416086ef0e620f9c10281a721610b0631a82c09043173490589e0891b219c42d88652102176c26385cd2b6a123437790e702ee216439bd23b13c11236abb91d7144d06de04d85db0c7e049c0ef85cd28ce06dc5358a2d13da1ab41fb861f1d9506de30d85cd013618fc0938095037e176ca3381df036e155c3218865210212341f383f7040256dc4e1448d8b9a190c433885b10ca420431a873526a21ab437782c1138506de2e6861b0aae190c433885b012a18d404d88fd1202287c3568735036e0f9c25784b111622f1c53641b78b9a155c30d864310ce20942ed873711ea137a093c1df0136049c5518a9b14e227cc05585e1036e2ab42e3818726b20f9c1f6954d040906de093809b153602ac0ef8a71127624fc04a856d0c6a491c93281b7150606d445d8a910e9a17840558331081208142db8820836f026c0938a9b015617840df81ff02ee27cc551820b065e020c23782290f7642dc3ba86db1f622aa2093c1df036e026c0ef812701560cc45264127824e026c2f080ab0b9a077c0df915903fe0f9c0bb848d14d64d74550448d824e077c30d809b015617840df81ff02ee45641f385cd091a44964f889d70e024d6a093c12703be44928b3d12d14c14496198809b015629362f084091499049e04d85e10b9a06fc09389ed213f187c32288652102459a093c1df0c36026c05585e1037e07fc0bb85cd024e123632288652102565a093c095013618d4932933d24ba06fc8ac80ab248e15b42f088db091a278c3a6846f212627bc31d936118fe049ca3a50938c364fb2246c61b0b9a424c9cb41b78b9a12340db8a7b1f4f44b44f5448d952a29a42e6809b012a02a4aae848d152a186c2e686350bb627ac322886510ce420442d87310dde0b06adb90e6836f2a547d38a9914d21c0430d85cd01360b041f381fd02ee06da160c70105824d6a7d3c09b037e2a5430d85cd0bb607fc4f5817723a520860de9360891b2a649ac82c1830e27aa0efc09b012a0d844278fa7058224e449e8aa3155a12340548a3303be2a0c23683f12461077e04d80a914661ab404c8079012a213c556893b127e08ac0df840103be05dc0c6909f22aa152c55485052b89077e04d8401037e02544278aad0c4212240548a330d5a28fc37780790ba208ac10091250b4e47642708821216e077c3f351d9880206fc49d893f0a962aa45e38f5ba2aa0d24988941c8fcf546c8af8a90891b0b044f9820b013602544278aad15463e9c2e8848d150606d42369047146651940bb940f1086165e7f49457046e12bc258810d0a8e2aa2246c2c11f4e2a8c04d8095109e2ab424484c70802507c0fe85a7031a064c253848d21ee1ab47ad448d927624fc2a58aa9178e00a4093854685833e9c2e8809b012a213c2468079014602640548597124e248c55089ed145a47dc8968f850d5a2a2c53e886310ce11241a3903f080242dc42d87e7238a1cb422d86ef22f61dd41d1832504da0b022cbc09b012a213c263848d0146129c054809900f217442ab861b241a082c71a8489225a17443218867104a24dc4998a8114624e5c3568a8f09be40fc8ec8596a41b174430d85570c86219c41280a900f2213c4f88489241a1382246c5d101360254427959f091a44ae53e912d13d912365508619124224942e881bf080207f495181772256082c7c291f710c621945458fe9216e3f241a3857f0afa0f7c37f86f3091a116c118917b218e1dd40d981b102361d1436c925eab3f174404d8095109e155c30d864310ce216cacf919d2b4a5194896912aab4b44b44e1559f8ba2186c2ab864310ce216c432908101360254427959f11e605dc0fe83e708021cd43569465144d567e540840103fa05dc8959597ab562b42951c5a92545549e03c95a503f948ee8ce89c2a41b1ab44e1512b82ee27b447989f09f4f026c04a884f241a02ac2f0941f1f4e2a0c23681b5155a171c05585e1283e2a0c893d0f70f5f0fc48e187af095e13ba7d3cfa70416173430f864510c63fa48938fa7241a026c05585e1283e187c2e6864510c63fa4105822b225611bc23c917b166a08c408f81a7247629faa6dc5cd225a47dc53c520d9f4e026c04a884f15362a6448f891b0b9a47dc8968f85151229ec431874d262211241a3920d014602648aa903f238a110c22d80cf22f6047ca278a96a41b3e1443290810b9a44b453d84012b6e07f28bcc1b9031a) (q (ReplayFast.packedGroup 6 0x184428084ab0cbe1a2c8aa876d02ea0d4c4f2c32f089d105604d8139015202640d985d1012a049c31b84150812279456881e114992b4604d8127012a18dc0d985d1013204e420a80a9081227942ed80a3040243a42c781b929764ff4240898f09fa140456849e5967205dc0f089e49673028c05480fd050e053c07b85db040243a42c785bb03724ff4240851f0a922b468aa88fd125615446db4415813604e405480990366174404a8127037e10540bb81f113ca29364c792d909fa140445888fd11d624ac35683f70aa23caa4f2c0d901ee20a446e88db1161105604a809b024e06cc09c80a90bb601e431b916d21d2163c1f386ef082a06dc4c7c6370a51105624385d109fa105445d86ad138628bc30f855125e64fca45dc5d10e5e3f8c26e441589fe13f430184810ada12bc258892b082906de04d8139015206cc2e880d9099206da09cc09b024e4ffc04c813914e206cc45d8aad0e02263cabb90f6931f026c09393ff155a0264538889f1f9246f44f948bb91760cc404d812727fe04e454181b3208e28ca45dc12701364ffc09c893b127e176c04a8099036618dc0df946703fe28cc0bb88bb037e4fac923856d02c614a429386030a0213fc0148071082922ee4f98a710ba2036427087afa636227a39bc4b113dd1326105861f23c2191209cc331012a049c04c81b30ba218dc09c861f0c8a218c433883710b613240b18529021a13cc27e853714da138451744c98272187c0d985d10f5d04e604a8127013206cc31b822b036e058c2938529204213f4280813900de270c3568ea488d331f474982af1d7d10560df85db093e16fc3928f96836f025409392d9013206cc2e8863701fa03dc07d89d711b6270c04182870d5a09bc20a89e30e9a06dc4f7863b09fa4e44014903f2b1106de2a88dda813306cc2e8809b024e4ffc04c81b7015211a45418a330d5a0fc48d54469813606dc04c8095024e06cc051884f098e18dc26485290a4e140425584690e263eeca6d44c9a5b202a42e8863701ee11a430f864510ce216ca6d93111f76455437788eb0e662412234d2d90152278446d873722aa227498890b7223a278a0dbc09b024e4ffc0db8099150606cc82390f6836f026404a809b024e213c0d985d1098e18dc11584c90662058c293852909fa140409c8fdd1f76536c4f089f1036e1cdc0da817708d1132604c80950136049c0d985d10c6e0364264861f29b620a43228fbb02ee219c37792bd03f9132604c80950136213c0d985d113c227c40da81b702ee11a4198873688d318642b3889d113e229c8a28fc921be15f4264909a836f026c04a884f024e27c430c809913c206d40d985d10c6e51940fe89c307ce1ab4a7e95872b5a278a04cc0950136049c9ff822b036e11a449f893b01311f9e2a48aa8813310040df86371176026407b85a91eb511a604d81b7012a06cc2e884c7024e1f9c23448bb8a521214308850111751f9e051884f0c6e4b643f385290a4e184428084ab0cbe22ee04c915503e6070a3f3c61f0f5f191443290810416438a234c09b012a213c09389f10c32236c46e81b70366174431b80990b4e07cc23485290c2214040e194c688d3237407b814f298e4c440e189e30c224e5c2a4855113dd06de234820b013610040fe8193031a05dc0df92a328f2507c2d38095109e06cc2e881270c6e4ffc11592d90f5e036407e80f7010600a40db947b053220a45568a330c4a1ab423782290dde3eec54887e70e8e0b6c457d5d3117d20a630f8fd315a11ebe0b18529036e568a234c0950136049c9ff89f3109e27c430c840103fa05dc0d985d10c6e4a6411486ef1f76278c23393970e8e15443b889ef117e3e847e488288453263c2bf41b788024a8c0df806f07c6570c7fb41b3836e049c04d81b3045211a419885e1015610248ea91590b7606e42748499034511a604d82290bc202ac0d98127036e4ffc23487af15062ab423681b50b8e449a3d7c09b0bc202ac04a81270c6e173430f94db0c8a3eec43386ef10b61cc41f388ae88d3026c11485e1015602540d98b3913c2171c0da84690f5e5672160c4052b1908a60d9809b0452049a0d9c1b70136049c9ff81bf036602ac2f0933d22b2507c0ff83e702ee0b041978083104222ec51989e5155922ee04d85e10b9a427a410d12513e50b0604d85e1037e02ac0ff8177283e049c9ff8a7114de1864a1489d683670cc40db8a991236026c09393ff1536025496c8637036616a41608099a83e1fd40518099031a00a4355c50101ee14a20d9ca2b0136049c9ff8a9b036e2a640d982c194d223d44f541b3812a049c0db809b27fe2a6c54c86190b9a247448c81bf0c6e10044f5820b1f0a47dc431886510ce2a247f490b71f92216c1a38fbb07be1bbc22d872d0afe1dd4863823304621a9c355817b030a1b543a181b30236497a0dbc09b0bb602544278127036e0b04055849509d216ec9a495608583026c09381b704534ffc54d81df94f617347d341b78136176c04a884f037e519c0db83e722b255720dbc09b024e02542ed93ff2aea2a6c2e689eb0c3e191443288672102216c89f82c0824f02540db8fcb036e049c04a877903be29c44f98aad030e46f4105884d0f8a08a22cbc5b1037a444a093c1b7012a3f2c0db81270ba22f1c04a809b1042176c31a877913e62a0c10581b508da) (ReplayFast.packedGroup 6 0x4472a4bc211292d57fe3a09496a7e31d047ca517d8b9a45f22cdc82b1072166c29e48bd917a19ca3f1c24f0bbe4fc43f155fd892e3f52afdc07505494fc69f88244abf306f404f8fcc83af06bc1f981d6abef1b6c97e4f878b62168c7c354299f3a55929e7c62d1f3a539a5bec0f901fe00a2502c54d279e50a4431497788fa28124adc56f0ae218243058b7c929325244ad808b010a25da4a4c949135d57d628784d3091d57ce6988dd70636373aaf8c5310abd2cde1b4836d1bc52cd659b8b350b7d104e71184131bf531fe1e68c7eabdf06fc2f09242abdb0c2c1c68288abd71adc17155e99ff209e293fd27f08f1579e1928d3eabcb2a6caf1c55315513c1600b800f01693a2e7828da11d160db47354f059e0a36b41b58dc29e0b0dd41b48f04abc3005c00780b0abbf1b8c37483a8abbb05a40c455db8dbe0d0aaebc68706ea00ec13b55d58cfa09daae9c3b12b0d573e1568276ab9b4f2c9e484e8ab8b17848288029013e13a2adfc065099d56d610a8242814720dc7f4820b014556b60de824d024a090a82ac2f720a922660b485790dbe062444c87089033062440c849280bf017c04955ab87163ddaad2c019003e04caad1c00d0032068c95e49fb8c32186c30f89faa78317349e052fb8416173430f92faab3f173494a559784a23f7aac6c55b01ce5626a1693d7a7ae0522842d08520dd561e81187f115d6194c1a154018cf613540009401091d4fc6102820100ca010c9f8556f8b3e0ef2ab0c5730ada068aa48c5db032a5242a7cc39f29f1557602c802d027a024256bc6770d322b5aaa6c2d503ea02c2aa1c0cf05e154e68c8906eaa4f46f40c3884d0f8a087aa8dc00f026553f604485590509468e2ed91a280ab176402a54e5829e031405880292a0a0854a3f54db9e0a3a2c1b18f1ca98f3c641d88f02a7db20dc85b93eca96b1eec456922d24aa47760bb91dc86530a4c194549ba16e1b6c3b754998a821514260812ea9270e54a5d547b80d20b2c05b4d9f9b3e0db474054738d3e201aa31c6bd05d550b630d855b0c8d50a630d91d0a37713d42a781190a72478c8dd541d82de066aa07c24f037649fc3f153f58932148a9f6ccad0a714bd609492f504a217f430085490bdb16ec12142378bda1dc446088c5103e1f3c2f782368bdb17d42f68137046d4efe3ba91390a794a2611a82330b3e17cc2fa92890a791f8e0dd824f04910b261e382c881b711f43f087e3102a1e043c8848f01b602429cbc011001e108c18282ef0cd20d729b0c02d0cee14549aec4d5091d0b2616482a0a6b70d5c1ac80190cc60aa29acc1ab2655432e22f90cb2af1438e87183a4a67b01a416782a4a6370604836530d8036008409752f584a250b2399c5d10e653f7610d8fdc9b6f170c6db52eb8e4a4baa979c5c5281d4afe0a79472a57b1784a31504d8d7e5392824c3d1085a412482682f0a3730fcc8dc52a78c4a4fd26d5c56d1b554a6601293bea50f175495f4f8d87e63e3241dc033107549be27f86c0a4770e243738720a46342dca57520d822e35b28abc4fd0e9a2e1c8ab8fa10eda1a2c09351e5819e55f28f0c1152165476625d84e6a3a7218c323495b92b6021c51c51ab890a1204295517f8e761d7230ec46f0c392e662b9857106b5187639d877310aa23142cc90df0c3921563b988c5023e4a9a1f7c3ef2385076e04281da8e07173c0d5846d24162e642f4916e83b70fbc0ed46f78dee1c0c42a51678d16148a8abc751227f18ec27e956f0e4544aea9c899107da265a894c5cd225143b65cc81ab0b9a52248764bc7880a2f1a893d4932aa944962d583e4a22b140406b51138eda1c3433987130ed943de2b7926ea1c747941d050b192d2427e2aa8a96a08f15742a8896c9fc715c438f4fdd86a651fa7e7c26b29353f2e4b9884f12dd3e9e04f8fce9f2f3e2c8eb89909eb7149c294858b261920663d488189b6f18642bd4bc7815e3f3a568c079040529360d984830e4522ee27e8544836715b431d84fd27f606ca410c63b22fd1fee250858e8fcf1e24872859182ee4dda26fc5b900ed1326357848f102a21f220ac08909bd06de380955a824f18ec9fd812683674fe4aa1413989fa4fec31d84b9106a049c24b8fa0824f19cc7ea9114814713d408b8590813312fc2a34095812a026c09393ff0c6e06cc04c813900f202a4051893f127629c451986ad07ee06dc20a81e103e227cc26488b10a02263a20ad3ff14660fdc35689f3082a13265568701237a455c3974415a7fe28cc35686370bb643a42c786ef090e22ec2588aa909fa263a0dbc0a927fe28cc1fb86ad127624fc03c80fd01ee053c4f9808322aa09bc3fd8aad0bb6063c874858f0dde121c28f88bb095e12c43f340a3813604e405480990366049c04a8415014606dc41040a3813604e40548099149a06dc20a80a30366131c04a81270c6e263c96c85270c1e18442808ad1204212ac32d865f0d1645543b681b902ea0d64225808309921ab451888f5138513262e88bc70992377417d8e42978f27c44f086190e0206d4ac34ad18ba2459c4eb4a4d882a026c09c80a9013206cc04a8127036e2934410c1770ba24ffc4c7852709fa121c56888211673187c8e9482193860fdc4104ad194de29b42a89286949b06dc20a809b027202640d984c7012a049c0df80a30c6e263c96c85270c1e))) (q (ReplayFast.packedGroup 6 0x572c6f28ad71c012c6eaeb87d30fe20dd417b82fb196a0134596968f24b20bcc22c844f08221d343b28df7084a1dac835476582d22c6a2c3c3912d0d114617992592d1e0bdc17d8cb52d3a109c0e5804d00622cb4341826d0eca09dc3e987d90f0a161c65192531c0e0e7422852538fe2072cb4b83831bee1b7c9298575033a007c0b2816f02da0404aed83452c320eb41d7841108e637f2929c6df0e120fcc3aa925306815a5e0e5819b02ca05c46fb83f32bb5161e026838f08b2113c0cf941d21d61d342c39060884f0bdc17d8cb5009a00c434182f3084e3634b4c876504ee1f6c3c8969701191d9692c804d165a5a3c179836108a25a4c1b58df702e2116422781a30c6a1d342c18f7b240e0422228c04d1fa2162c290851f034605bc30a876508b1109e17b82fb196a2cb4341968f24b20bccb4d836106d20dd46fb8e070d16109c0268459089e4f9c212906a884f1d942138450ad37013401882f32d3609dab4ec2bd1c055a6e3ed87912d2e0234b4cc13b009a4c8c69a81411c015a5e02c8d35095b0314256568384da5a0ab4ad6930e56572ab46d5f51c015a0e65181d106de0ae4adc87db0f220bdc17d8cb51c0605dc03c81fd00760bccb4184d71c015a0e03c80930002264c02c813b1a6a4c8c02684ea9c735a346ec4ca39ba60bdc6fc4c1985e6259c9b3868d26ca28ec155802b00a601146518c19058e0b44b4a8e051b2e38e4b418e43299e37cc13080c108fa1a6402e80930f1e408c3be8aeb02d20eb451e8e0ead2b0be46c68dff1c0637e46f284d526c2074402e881d0f26024a651c2ab1946331465f8bd7058e0b443408cc3196632e426a869900ba07449dd8092acfb59f465d56939c0e0bdc724568f96560bdc59e568d9c720bdc6ff4eff9dfe3632ae5ce0305ee390a92cd5cb1c5526c64d882f324b20bdc1798107198949660838cb4936326c4b4782f52d1926c64d882f32cfa306402282d319f23fc47fd839907020e3492c82f91c0e37fc368cd8d1bee37e42bc80390efe1b4260ccc1905f23032a0bc045282d5a3e6e782f91bbd26c64d8968f05f25a4617a8ddead1f26c46e7968d85f63812b45c5112d03050c4ba56798e56381a4d8d68125ba01e4b3e968b2cf20e641c681fd2d1a0be472494cf1c72365c2bc896f01ce26c2b46c07903fa38146c68e071bf237fcb3dc1d10a2a15e44d85679ad025a2c03c968d0d1e59ecb3c82d1081e47542f0968f05f236347038e031bfe15e428a84d515655a3e7248e392d06365c2bc8ab301ce25bab46d67d2bda59e2b45d67d07365a263b4871cad030bccb40967d07365a1e3b48458ad07390c26a8e38ad035a04b3dc2f32cf65a0cb3e56858e5638bab41c04f07320a1c1689258acf7013c17982f92cf6381c1cc82871c060b44b3f568185e6576431a967d08b20e34b3cd25905f259e4703567f8e5637e292cce4924b2390ab3ece2b2cf70be46fd56799bf259de3958e02aceb0bcc0834ff187364d92171c2e30d063fc482a567384a60252b38cffb0b2559be12890aea2e745cc91651b9832e41ba040c1af237101ee040807aa78b014c9e2566d84b609640dd92c6acd74a142df528b8962154c29d51118db64a2a28dc4f50a3514de2e685510bca14dc41b883910c6230c88886428bcb17342f885e5218959a62e391b18df646c2a72c065008253929b5c749223d32b6315936a8a6b4fcc36d8863106e42dc6568534accf06042be409b84ae026ab02d605239954ae232949691731bec9c347598f821f1441888b90eba1d642f8952aaa97562c2fa954aa1571894855527d908e17d493e56658bea08924e5c0e501461e6c4e55663808202ccb30c0170205597e312818104414ab62a992acacbb18a40728fb8acb7184c12156598c6a1852b2bd17310ed595610c81bb049a0912b29c1bb049a511ab28d4a30f75593e26384890ab233048a08e34ac9b13d4965564baac641da520c5d10df62902b24c0a50405591e08a90a6ac8b10ec220821b27f9590e3a3918b08ca22fc8a79496ac834f5c32346b5841603942a786b4ac7f028c3dd563d81c60532b1dc4650db61dde3a3877682cf18dc0b354f988ca28a23f1c1bb0fc54d7634694f88ca709ac13383da868719ec9ae4005801200141d883430ca60a5ab1cd6391ca60adc234563984da0af423453c18d5a4f02b1bc633092a148a8a8c62322a158d65cc8f770dd618527e6c405015e3f32900d2010c8958ce38083f924e158c637e9286ac5f0d8c787562d80360084099562b8a0204cab14c57106b9589e0dd8242ac4b034409956238cd20d7a077c4d501dd58860de8f8293fb1a1c4fe45978372165ab0fc0870ab22f82b0ec19729cd586e2ef825328cd58660af81530485585e37d9255244e538291bc1070c6e3dea78ecdb5246e3c7277ccef906ce0dc47354ef99cea0dac77c5615813e029ca5fc029207e52fa8d7c625235d2d5e11f8b56ac2707e40f385beac1f07c4b07505d80622bac82e8f74abdb0b44af65611861633e2b07c04305aa055ca6b4c7f98fe53a2b06c42306b9582e34182fb280958260dd824f288d4b2e36d811925961dba3ffc3f10ffd581e31594212a4948d63648d1291f3118c47c9235292d202e232880b2bfd5816a4e8862a82b1d1c10984672829580e0d18202ac0305fc8419104a8df1d1c230833728de) (q (ReplayFast.packedGroup 6 0x16c08282a70b42121c179847f0a4e012c18894d305160e641c0838d0cae0ccc16e8681090e11f4130815d02a613ac0fe8539062e142c15280570da2304470c8d911c1200ccafa816926511b463958d991836074415f89888a17142c6f445399a861cac69b447f85f21adc13082f30da20ccc29c8cb30d320c5c18c8c9302ae2f5c01982b708fd14e64388cbd0a72324c18f8cc68a73121ca228157078e2f5c2758cc10a7232e2438c31d198d1b46179810705e6012c1458657090e05740a984eb0212005c15286d10a1e2a52368cdef062e34f22d0c05b054e0be41d982f31962017c2bbcd310ad30c7c6f04539857e28da02fc1530665016e15382f907660bcc02d802b0066168402f8cb11812057499183171a61017e2d082f905a60c5c29c405b80b61a6408282a705f20bcc3c2805e8a171cac6fa405f87660a9c17c810500b6017c34c85a100b2030c155868104c232c46e682cd1946142cafa8dda8a1711f4409881d0efa1e4c0b28093039607446c5804903360e743958de280bf1a546f0869905e60b1c659850b1a65016e2b48105054e0be4179878507661b442b485a105561a0415382f91b9a0b3465184c9196234c40628b230d020bcc284850f18721abc6c5887d1102074440a87910002017c2488093029215dc02d91450f351b461558681054e0be41d982f3062e1b4443e8881102a1e4424785090b420164048813b10e20b1c0838cb090e3041c65946d185561b423c2c2d1058e37a4659872b00963fc46fa45a18b42302c1638c088b430b3c1698dcc8ad30aac34082a705f21adc13083b305e60c5c18c847f0a721abc43e8815091e14241698cb11a6201040ae92f68a730bcc6048bd717d2142e02584ac88ff1a0423e805d0da221ec43e88812046215c40a879115d615a4afa83430922024c04881af0a1617240a4879b0f4220dc29c847f0b411b4634086ae820b0a9c1d982f31baa59f402586d105560b4416982c71c26304c7148deb0066135402e8699062e34e40628153020a14241a18813103a408c3c98aeb07e6024a368c3b31baa59f402582a70d021adc13082f3050e534c1b08e291c5e1b446c996851c260dec7058785098e29d440987f105b61d923c2c6df0d0211f43c28a751026215c3538a2a8f0b134471346d1a9a638bc179804b1c520a1c1c9872b1c250a9e6fd87851bf226c46ff86d10766373c179838d18320b44703838d0d02131c143831105120034008804f008a32d432b865b1b1a303428a8e030af229d440990230fe22cb47038a21056e379415383ad078221c46fb4a219442439451147859bf626c46ff86810da2131c1d98dcf0f0a3064b3b8e0694eb00f482747858f0a0e6401e8d8c936326c46fc83b31b9e014c17996771c0e3fc46fd49b18766373c02982f30d1e0a3c1c68dfa932705a4ae946d18766373c17986d1181a264c15582c705a2380c6f28df9136237fc3478053051e59e41b080530d1e12ac2ba8bc3071236346fb802f03a205a4aee95d30f4d26c61d98dcf1326380c1638de50da2303402e82d11bf20aac179803309aa26c41b0872b1c0e4d9c1c48d8d1bee07440b480932ba61e3a4d8c3b31b9e264c1688e031bf23064b3c478587320e6c6c68e070f0a413a4c9ce030766373c1798993009e4d9c1438e07072659fa4c9c6d1181a0ecc6e782f31ff637fc26a80331b1a26c4b3e8cb50a2a4d844099023163600443c289670512381c32d8579132629d4596c36d1bee0d6c1d683c11bca29de02e8699056e0a5a53aca7714ea18cc9e249939b1a30346fc81fd03a20dcc4c9478587361e1258dcffb1bfe0a1c7f887859c0e15e43c249b19ff637fc340804b29a60a1c7038579209e37ec3c2c381071a37dc3bf8df88da30ecc6e782f3008a33e4a0b82d30d1a1a3c7038dff084e59f465a838107320e343684709a04a15e43bf442782ba1e121d9c2f305ee0bec65a8427181a05741d9858985aa0cca228c06703d202c21d9c2f724b209b46518451076600ec6c6839d2d290ece228836104da328c17b8427181a0bec65a868324b20bcc38487d30fba408c40795cb05760ecc26385890d5d0ece0ae804113620ecc05989fd802e04021d9c2cf1bca05740208101018e031469a8063249e0eb41d883b31bee37f420d907b048611ca4d8c15d00821e1678281008e1309dc15d8e028b131a4c34c933d1bc9114617b82fb196a109c606815d00822cb4b47925905e6041c08084510a423dec3b1845888a30bdc17d8cb505e6109c606815d020e0104080850124b2148c31b8458884f0bdc17d8cb50d0609b41798031084e38e42288ca305721c24b418d8d00923804afa84d310362c6c3ed8107020209dc00f850106e2068c29185891c0d1c26136845119460ae42138e3900620bdc34183612b721f6c40d968c8ca31424083445184da109c71c82f70d064964228836107220e3c1bc96931dfe5a746fb95d70af21b7c3ec87db0f0a206c38486c92049114613684271c7200c417b82fb196a1a0cae582bd09aa1144b498b1b0ca214244d8465189aa0af40188683091e206c44587db110227f435786510dfa1b2a58dc13b02a634d47008059280657d2228d25905e65a1a213c2f324b20bdcb4e84270396114477f81d11bf2161cb4983752bae1f4c3ee87f1101e2c6c1bc8df702d2576c1d6840d059a) (ReplayFast.packedGroup 6 0x154403f863511ba084432090cf10ca2404840871522c2165203fc575119211ec4a188dd0c3615449da8865215245c443390f3105e218c3a086a90d4a175410887b9140a1cac378859d00fd420e240848525b223744a186412106219431990810a4a03649a1466b8f6a2344497866b21b143de1288fec8cd712049c6891f0cd624fc703c55127de297643190b72c7519ae2088481090a19ac33780230cba1de41288fed12861c6417889370df6188c52e8e07124e0b6c31795a70a494366a4788e8a1432f149b38ec694af1d0424082110c56458c49b8bc51d8e05dc37790a1245929063ad90a924291ed6497874711ba1ed449f85550b9a187ca5847b58902121452b87790f6a290252bc481090617742734a4191ba249c072854f0276005401181031286120400e891f148224dc7408bc51d8e295c46c80b3073a021c5ee4da78c3e23726cfc5c3252d36766d38d9d06ce0dac6cf50d791ba420e49b8619042206048418640a19b0c646994ef99df2536a85cc36f1c11427636d811917f141863a69060a0f74cc437d9217113d41ae2ed858ea0c318f410c90f69173173445c4e818c5a506265fc5db197d369e6ce8da706ca0da4740504fa4b237525d3c46f174d40ce30586050b7d3fe635986830d9a3fe4a065027999e339417b8d06a0234f5c3214fb7ab52087a2dac5b50b5e1afc1748fb5885218527c4c30b10f53dde31a90e09dff013c1cc828694eb19e426a8a749c8b1a3491d4e4185fe505a71ec7bb22b938ee06293a1099d38e637194eb0e3138de0d18e25801a546a70cc0c52a1e133a418c8310a31385e1f991b09c1b4a0c37d92d09c07065c8b54e018e8e1dc46ffd0b9239937de06c898e9beb4d3c176866906b537c62ed90bd215e08647c495ad2301200e2308803223937be23590929bcb44ec4624ddb8b76151a6ecc4ef09d612648284d9582fe1894b194d8d8e1a4daa6b3cf992c8d350e30885229007200c0d78337219928de51b942c998f0394a168fbd043d32fe0cb8592967305dc59c4cb58bbe093c87e47b783561eda659c55527d9272e2a789ca994745444b74c19837611d4122481f8dde46e22f7c5ef103d3056105963f239d30362dc854097af4514421955a965b4f0c9b24b239d5e359c18b8ed4963718948d24af1847e04d2531d02728e529762e284890a9612c484e4a57804e00540cd94e6946f3ef48ae4a238bc24822103c20708892886062949893630344a8249958a0a151244cc6371f41224e37395aa910b37c415d8dcc90f70e6c4b34871a1b207521f7c1af07dd2066331872706ba0f7a3d3c04325c51e160628f728eff02bc275434380660d0a29dc0a904b1052e04384b10232154c0a591e30a751b4602181a08d6b173c98141db835e076a0d9c63303650ede87c83b68ca3176487090e7093a224a2b4c46f0ad11686312931a8b13144c4ae45778c521ad22b4c20b21ad124e249855114b9124e52b854d14a10ece36d91ba819b090406682a7a93204d202fc04d20d5015e1d982a705f2017c658805702a615da02bc3b3054e0be402f8cb100ae37640268dd5164e2c9417984ad020e04042908f7b09261d8c22a4493884257ca02fc05f00ae0a9c17c82f30ad2124c65f8e1700963fc471d872b1c6d124e2b4805f054e014c1798ff1092638f470c872b1c81124e1798ffb058e1a3ca0b8053051e0e041b082ab1fe240cc35b84931b2a39147068c171c3637c40e8802f02d219fc4c9805d110a1e3c3d3808d012606242ac86fb0d95124e1798ffb0d1e505c029828f07020d847f8903305f21e14155849318221cac60d44938d32135c02e8ad710f6220481187f10f220a5c16d8493076236443b28e20892738242498d8e8ad3017c02b82f32cfa3894709868f1ff6505c51d82ab058e304c7148deb0d32017471384d715ae21ec44090230f220a5c1d88e0b070e364c249c1d1005e024a02fc057054e0be41d982f300be375471282d11ff5017e02f8493197e3ed47fd4493871a28ec188868f1f6d017e65885691a62017c6e683191bc1017e166805e820b01348308af080b70134083844f08b20404290874d1ef5015e15382f90766041402b805b1bba0e3416883111985016e02b83b300b6377223fc261018601643be405b80b600cc03c8057020a1a0415382f905e6330c70d804b1fe2391423f90330732196c18882ab058e37c42c48e0d06ce0ec42d0819f21d6066c2ba850902ca124cac388128b4337c470d8e0d076239141b38079090e442c7fb8a6309a638f22c4c1711eee53bc0cd841b2546542223fc2f300963fc47228e1b006601e42438d9503fa07441b98579084e38341c0899520221652213c5790d0205a444c86c91031016e02b8105054e0be41d982f300b6109c60b82f3008a330c70d8ff12c22057472283990702365423f8e0c884f015c1d98ddc80b716246588c0905aa2dc202bc105054e0be41d982f300ae1354268842700b616261c682d106220a1c0228bd680b732c4604805b0b1114e60d1819b0a17176c87044278766109c02b84d11bb5109e02b84d5020a109c60c850b2c221cac608450bac22306a213c05709aa131c08282a705f20bcc1cd850b1836109c664450b80ae135426382a705f20bcc3958c111972109e1698045084d11fe2bc803d0d020bcc3bf86510925016e0ae8c1480af)))) (q (q (ReplayFast.packedGroup 6 0xe8a4ddc1bf2652523419684ad137616e4a2983d5106a1504639860f0c221414221950508b24bacaa749bb80465234036947927f614a49ad8fd5094e10c434882c707c1188611f815904b21de411f815916ae095412c93290dde177c22d810d26c208ce28486210c5208cc99e46218c4225bc4e989f713761564196923b0112271a310c9bf29461884421914d13d526fe28489f9137e55548bd8842a6c308fc0ac948d16ae095412c93291f02192c2ef845b021a4d847d0936aa70f0cb4041536b954218941198a10a6c308fc0ac948d16ae095412c93291f02192c7d089eca6531784994406d8c7618240364bc98a2a2f229adc541019a4b8a9a7c51317954b060ac806f2afa272406892e30a81008e00e8023025d48ce78e841b1b3945362e2914ca0670f241e59032846708cc4b989f5154a082c07296471fd61f342ac87a1046b2a74919814484674a0c45f88c51f921f3c1198235041616644f689f1242e1bec4f5857b09724b0299eca190cde423a994d2b31f621414a8250c18bc2430298dc5fd0a814bee269968aa5d70e6422382d706654b8e31d85ad0a7e1852968c63b07a618242a052b7819e04ba950c85b244531e62ac8c78a3b7340c8ed8d06a5370d847458f1d077e102278ecf1d256e36841b88dc2a52f2a742448aaea4b328b45528a9507ee55ca8edc50f1a0120f600c801f025d1a6e34d905c886b1acc4ae42758a2a09d2219c4350865205e8ed84d3102e20f4af8525387a24d6a928c171033948eeaa981152a6d488685b92c8a42f1becaad449189aa124290ac0332801455e31b9156a147188c8514275807e09d25a0c02d1681329e1828ca6a277170c89d41d78baa075a28dc6270a3548262e49666a3c7175c9e751db8d0257d28e9c1612a99415634190549b3f186c6cf51358ae644d23b2c36d0ec946ee0a7950ca157172485551b18a064aca8d2c04528f546161c09396a19f1d3c86740d581aa55128c0cfd70cc231ca34ec59f0d39444e31b9112a2e718cc9505171835e52da80ec65320393d6e31a8f5aa2af4b648ab4a4d8c662932114c5c7045144e6313929aa147171c85144e18ba21382523c1b5148d44d62d89476815b02b427750cf8e4a461285cc62d2a5d415e31a951e9d031dbc89c928a9c9b415c8ae4e3f8ab6562271ac0e50c4e4204854915d043e17d40bb90849c2f082cac04d8383764fac2b54d3580824c8a657c74f25d523de0e8809284eb1a2447b82748f2b013c1c9828681e303c43ca960a81e300dc289813f01e132a673d82b71c991fee31987fa994f0e3414482870cb2003c1774917a8a2245a5ebce3f0a2a38d25c9cca9195e0d9c653492f8d06503228dc54f0a35245e123821705d124561b490b88d53071ca81466f9432187637d8a148b233fb43179249172504c6128945c81c318940708185044101fe2c88943125e01fc30e8591128604c446c892f00fe237469a865d8fa2231ca924131927e24bc03f8591045619bc011865d003a3a0438c96730262250c49b88d10df6045c6c1854f0d51244e1a38bd105d9215623788549203171c2b384b117ad164646e877900fe24bc96c893f124e173427a854d0ff2218c41b811f24424bea03fc07f122224044748023003a16448578915231d170637d93a48b2323a448985c1034e0864867848111b2250c48488dd07e644d449b8bc50b223b1a48ac251026517064748219219e244c31e95130b8217742eb89151f1e23644a18909126e116c70b491584a2234446c8943121224dc48f88dd010e06bc928491391d218f40dd89131202177c8e595129203240449f491391d2240403f891500fe06ec31e85df290a093c33786650e521de448b8e811226193c864845b22a145ae1f39208a2c706bc8a25161a1c20e7c2c751598db64fb238dc177198d009e2408015004e066c38d8592a27706049c3490191d201fc488863f12021dec885c63520c1240631f877b0b9a24bc242856f2892249c46e89370ff221947e491bd120229146f78908a1b359b49c950d78db64b22867c639090a15bc3189412a107082c1194e07a7da474a6d3c863231e04349f64d798db63482568c17715a1350608f90a69a6b06ac10591da9a671b6c2358d7897a7187c8d248c982ee1bbc4644a5d81ca597a52bcd331a6a0c646a04a058df62902477c24d03764562464d17324a91cfe0d7873e8f731c540cd47b581fa149a335c6ad011231f2324c5db0c6a163a03fc07f125e19ac49f88d10aaa2974324466b8cd6236446e8a570ef2250a335c07f11a219ac49780150cde008c32e824f0bbe43f43bc88dd124e040c4a18e810a9e039449b87190df6348a335c07f11a224bc98488e880ff24bc335893f0e8e01fc92e93ff123e249c258854b09ea57da03fc66b127e1ed403f88ef11b20fec46e82510ef23fb44a1919b126d1ed64749673291e2362335c92f0cd6369c23d466b8aa2153448f892725b2250c3dc95910dde439449b447b8e8e1734a58407f925e1ed4468807f11b211ec49f8481271a381c48f447b8c72177cb0d967311d206eca89407f8f6a23444978481271a247c335807f127e11ec354ce57124d19060c0961688f71204337865d0a12152ca4788e90ef209444a18fed126e2f4c38c86fb1eb901fe240938d123e1544841892709024e3448f855121ae186c240938d123e) (q (ReplayFast.packedGroup 6 0x16965bf847d170a2e0c304856d0b5a17ec2d18b8109ce148c268850f156a29442478ab30d8a206c37b45878d2a2e222afc00516ea575cb058b1515b20e3c031443d971600145ba858716ed0ff60af825a875f1a64357433f86c20dd40318b1484eb00145ba856d06c20dac1ba8b73162a2e64201819e800b00145bb4263abaa1f7440781e38d5e001e26b8b80800b001413a8262800b2cac0028b6703c60cfc584830f02be041c2848b150076001c19982ab059e2af45c195d50fb62e0441f8b8909ae0504af8433f861e057c08385fb00de133c991804d1f41078e131800707ce16c42d18ad9006e078c55e82b9170657543ed879104ea2c5410181d116822c245958009067e0e144c9433f96f60f9c2d785b116e60f7c1d7899684eb09d45c141e383c60aec5c141e395b22e0c0028b6717120b3c2b68b85146200dc00395d50fba203c3c686950cfa15b417d86b30d5e1b3c263872b0a1212245c581e316fd09d61ce899284c715b4b4480cd971602363958b82800f0d841b7837106c62c545c58b7317060aec0318ad90ae6410c0668b7f000e2af2031c0492ac1001e5c28b8309aa0bec13a400587ce0a442af800506c20d8c2d2913516ee106c5b94005907a00141d88b730abe15c41d6857306be106c5bb4005800a2b6440b87d30fe2408c2af82ad07ce16bc2d88b830d32493c575800700c62af4584843d04d651e45b989d3067d001640b885d16fe00fc3ed87d30fe2408c2af82ad04ba001404640cd8ada15cc021838b034500165bb8b2b08fa206c0668b15000a26ec1fe8b8a800b0a441f385af0b620f845b983b1000a05a413187870822018c8388b08937715c42b9841b070a0d721fed0250a222e02066c56d0ae6010c1fe408d902e21745bf803f0fb61e443e987f10abe0ab414883e70ada16bc2d88abd00ba26ec066808d162a072c5bb819f073a0e0c5c583e116e640ec4e9c41108e926ee09e8b0900122caa42ec85d15b20ab45c089bb008e014455e8b1500ba050c06649bb8fba203c304856d0bf62e0c34c86af098e14a4253485d8fba203c156885d1705264e3958b8a90bb15b402686990d5e131c3958f811715205e40b883d8d062e1240bd5cf100b00ac018803b157a2c5421ac435165516961b0836317322dca2afcb7b06462e2221ec0410ade15cc062958e886b15b42b983fd83d606721a0c56d0ae656ca13ccb1903a22b0a119c5a30b490336157803106de074455d95ce817b123c21e855e80db050428788168047264c3c74009847e05645ab948d04aa09642ef864b265211dc23c81bf075a00241798333095a1de4201923f004620f438e94d5068e31cc03682032a0a0b3c0688c0d07c101b61799367073a3972011c2f3095a056412c825529ce07ac0cb83fd29da1164abe80cf1cb9002611f815904aa11e40df8b5704b24ca432585df0046523422d823329161de40668805017a000c004923f2a0a55f4097949929ce006c038850300da07b40cb92d10e4a19cc33a83fd12ba09e493c885c84f35234a7383fd08ee104423c8341185a09e41b883f7086a26ec51a427984f21f4c3f8833f1862287a4aed01726ba43821fec32d29da0b5a066c23f08f2056412a81bf16ae096423b8233291615b4994864b0bbe523422d877907fa201491f927929ce07b40cb94d9019a183c03692c10dc652940f5885d85ae21744fc8a6b14d2287c4b089d312b927e692c89bb12b9274e2ac89f893770fdc4aa8a03138638d4ad8495da3b6274c79285151e59217651a8aa5153a29cc35683f71e4d033640280230c765264066935b0866008409384210d1a0c4c0414805a91a0314a4c84fd02050ff60ac823f04b21de423c8255037e2d5c119948b2652192c0e5906f1d8e468c0f581ed07fa03149e584fd29310ff691f8477082211e4a4684a9202e19d41fe8341868234246818bdb199e341434dc69500620af426b939b1ee90d0634d83411cf2308473d89d309ae311234dcc631e6e3cc431084d72d010d061a08c6118be316c62e85130d663114356895c86830d044e9814312d50d067968f2f1e561a5415e905d280a3fe475687d30de21bf41e887f106823bea1fec477082211e4616885d0e560dc44dd803704f21f4c80983fd13f23d947b18c7d0d3657ac75f91e51dd50ff61b8803704f21f743c687d9100a1cac5f382b907f92f9e64285132882321a4ddc3710e562f8c6928d27057250347fc869b0fa61bc467087f106820f4467b485d886a21744dd8d2f17ce34a434a82b9281a135c9cd49bb8a263dc46468f6d057226ea42ec9f91ed2320c6918f67280a1a6c3e98ec3202655f4af580cf1dd910d64b5885d13f23da469184351ecd21766478d2f17ce34a469686950572135c42e4c8f828632346478c890d660aec4ae4c2d99aa1cac6168cd91d2e3a7c0a184d70a2625d266accd51d2630a474c81430a2625aa79cc3712c5d27e61558fd72c7211a415d8c2693a7144ca688f3918be3ccc73e89bb89ae501a310cd0b1e76144c7984233847e11e423b815916ae095412c93290c96177c22d810d0c421de441e83cb0802100c0369499018a14a44dd9487046526ee92c8a6a907b06fc4dd8333107a01b49fd935b1fae10c41f0483d995e06fc011883d291a16e4a29872707aa20d42a085052a0a04bc101801b03464bac33989bf8506) (ReplayFast.packedGroup 6 0x2a8c3108aac93f727ec3224bc9943e29ac5388a69179226427dbcff30a8d188638086209f4f173c9004b7f96fe3b5c81382f51cf917b609485450a8e18442f64ee79dce4f427bac60108853dc62ed81f128513db637187289ecf003400b81089e6f017434c93829e63169c2d486a29e5b1d342214f25890a3c92795c34d2079120e24184850a8201fa52fc74d28c5296606482ee94a71d341a7870d2bbe1bb2249c49314be29642ab8a529e4b120c2a4807e9df703aca934eed8c1e4fec9024ee7803e00440844ec38ada5962747c1870c4a3f0c8de40498092012c6ce4e7b8bb6382a702c0571c0939e609485449ce30ba4a2880d3048539363a382db08ca22be457918a9c6f13f49fd4e0b8c6a44845968f768b2b18d42ca4d239a4646141474db38266133c28091029a5f007c00881009a53003c6d94b4986ce2d22692c1eb0086066a691c6590cb6492c1774d198b6216bc1ef4d09808a0a1a1abc35906ae19a400f82ee9a07038ca934cf987f205fc2ea8fb699ef11847064ce98cae49ea442cce9110a37a2674cce91c360ab46ee4ce985620ad46e94ce19d4a0ac415b8c08981730241588c0a99ab02144c04cd38d3e50f2667c4651c1933167098e0b06c60d9c1b28e2f1baa4d746c94c8f88764dd42204c839c2637541b78d9290331d348d446a9a712071c12486a910323f5a512c6351f452636232846b1449262e4c584891319318e0de8fa698b70d3c3764c4582324442618ce4d23f530b61f6921e981b11ac8be418b831649525f3d14f27e12f5e31586fd0e764d5a5e9c63325612d0630085ff078e2d025e6d5a51c6d1496308860101f604a4292804702c52f2630d886a8d73219c42d88651f92172c35c8db69717080c0fe81bb04b12e2607287c310664b148ae4b85a1e645c40bb81d697070bb452482eb043a1852078c2fb01e12e065c08b831cbe0be46694b8385f60bdc6744b819a323a3c17a8ee696ff409c17c82fb1cb52dee7bd8c3896ef18d4a914b75880a59225b9c70111192dc67e092f296cf0e24a5d448f8d0200e42474b57819e04ca5a2d5c9130d2d061e08444965719f415e8f74962b054c267435186a21bb2584c057198a5a447024aeb8c66208256ccbd719812af638b90e695774ea40cf4ab5842218acab192549567175c9d444138826382a52dd323001a133a52ac00d25c1161e2c38c3494a30a6c1f14a1da14a2f4a4fcc18702fe269a4fbc00f2585274e0df8a6307c926eead6923c93271a7c1f248f791ee3be24a4c2650d1e4054921867291ef07b474547058b921c1243dc18313e121761fc81830e0236ea343c68707c920f6a438dc29037187c7384817802202d23d5c61f220d00d60b480350f56576a2c3c5871d6d20168aa81fe8fe3175c83c47db881e36d23c3c5db20f11bde0dd824f04891b460f690788d0f100c63f45a58816384a2c3c2bd1c9d15be2b996288abf13f496b923e811b02345e48bcc89db1a0caf486ce887b100410144358b5e16c4a1943af97762e843958bc0852f0a5c5e7433f96422f542bc8bca852f2f543958bac83c7111c04140cd8e562eea046c511269d00be0aa94d6804715b42b985b10b46580a003c5ad0b4613ba002c005168a001c0028b45011a008c43d8b768047033455e8005168a02349b38b15005e0aac16382d116ce2dd45c1805d0d32008c5bf84d511ee1e3c8118297075a0ec451e8b72804701740028b4526ce2c54017856d202a44842638361071223dc0118b72811b00145a28b8b03c60cfc168808c867f00145a28b8b0f2a02360468b7483c72e0c58a8005168a02345ba82d11ff62dfc2bc80cd157a00bc2b685ad0b4613542768a5503c6072c19f8ad900960a1c5c2836106f6109c5b9433f8ada295430485fb01b20cfc2928ab2867f03ac4fb41e38b5a168c06684ed157a2dfc26a86090ada17ec4a48b2b02be2b645c085250a222aca066c005168a001c0f18b75000a2d14a0b868d0199078e0028b4503c633e41c68b7683c700145a2800786162dda002c005067e2c52002cb2b00762e0c33e8007000a2dd40fa82d502c202e426383af16ce0ac434c939b03c50ebe0038161000a2dd40fa82d5017216b42d1856f008e139a1bcc67d05620eba19fc007008610d2131c4c701710976a0f95a2800f2af45c1800717062e041318abd00620af40f187dd101e19f40028b7502822c245c28ad704b9098e0028b75157a00c433e82bd03c61f6c3c887dd101e2e0426b809100b20174584825d96ce0b347eb86930d5d078e0f182f3107a3dd20f1c26303c62af415e8b8283c7201413182ab03c610f4343800516ea09742fd85a30ef22e0c3278587056207d42d28b67008e15ba131c263087a00145ba8b8516ee157c22c84550fa60e3c1bc84110fe22c543b28b7284eb17ec2d1815f0c9d098e3bc81e3887a1a1c3688787157a00c40f18b830b0e09d413141e38da2287437b8ad90f0e2af4018843d0d0e0cfc13b87dd101e2e0c2c381e28f0f1b440028b7505aa287437b8b7115b11bde17d8b848da31dec21e86ef0c1617ec3b68b85087a00145ba86090ada17ec5c182b1057a2d9c55e86d1162a1bdc020804715b22dfc29582fb0af2145452d46f7800a2dd403486f68adf15bc2b9826700d200a4306860916da02c40ab80d68da315b42b9838f03e21b4237bd1d31655))) (q (ReplayFast.packedGroup 6 0x17cc4178f7e917b3f5445e48698a9a21a49bd4593893a164a336c1bb049a42f431e82190e9a262cad686150cda141a434c8690c8d496602984ea91931e2446490e4a447525c99b9184a387121c8e14ad195a205128fec177043d479e317852892270ffc489516784a606ec85e92f500fe459a8e1c4f30a45459e8aa802903263eda888d5b50bd943b631b913e8ecb1d941d14ce1868e434c1ed94df1a320b9c34f940897a30b9c172867300521c9ca1149bf8e2626fa29dc53b2a9d2f360c9828107412dd63af83e28f3f111c3cf4b7185f632ea000d37f000126d65b8821e936701e47d8498b8252594a49ac1b124bd24c63af83e0916b064c2268281075522560e382449017149c29484972439201e2ac94ac8abf18bc2af479f84f62f443b2d1e707411d7e2df869f2bf51be6312875f24fa42aa36fd3550afd04de8fd81b5026d1b1601f84ec8d6b171444a469d83262dd234bc0411e0a040a194c119065117ae6708dea8a7b00640dc8806877b2f347db43b98d3e3f5a170c60d04850a5609488ba841b1124aa38fa2828f073c096802880f701ec4d38a1508de43b49b68aad0fa2231c9418779155d04e608c85d52332154c25887b1106e17ac8b1407b934e24d4498807b155a4444882919710c62a3c85b814702f22a04857918f148a043409c9535136905e6882886721e6216c43190b72296175423581af07e641f435a92af03ae1dc41dc94570dbe19e40bc87450d39051e55689a70baa2abc4d99239150242bc8c781398252096a03dc9a705c21de410c84110c7a2abc9678a6f101625bc14a8a81038e11c48c78347021a1d940a38a9900f62a843fb8aa70272020c22381d1a3ca4aca09cc0e50e76476c65686c9117e22d496487ed063a0bf203dc5dd155e4b3c5378411052a2a041a3873b126a24c449b89330c5e04e455389b30db622fc46088c3210242a442d88390f4201ec0418447087e47943058523248657f203dc62b0baa0bccac080e3077a1d743ad821f0be60834107867f0d8a1bc40e8853d00f61a5c39a414788222abc405896f052a2a048c7810d259e29bc1a38471038e021c37c89b313162a840a3879d0f3e476c42d80832446111c51891e507fe43468c3854093170d1c27e872327f616e4abf91868ecb1044557896f052a2a048c7810d259e29bc1a3847104324a0c45f86f915321d9455091db0106111c8f287f725662a9a3fbc6db0a9e49623b2c5dd12de24dc499862f02722a9cad286db0eca020c223843b05ca2d5c0328dd88ecb0bcc0718a5b1a351be646187a11182216c8c7810d068e11c4043814724462a84518862f07fe48bc39283bd088e2f448f291670e310ef64c58082852b1cec2ea846b035e0fcc94181db23fa230442d90f321f21cc48cc81d7077a0ee437c8765052a4ee43fb480ba5ea59bc4d98a81118206bc1f990f9238649ca170c9a70ef22a3c3a3846504222abc315880b259e4a0c04188bf118242048a790a921f243443ae92b1075a0cbc4b7915d044605e417052b181062a041f7832d146149ee072896ea4b351a4964524f82324a2a925c12500ed48f64fc85be8d83140c360523b8e4a0f7a5f3cbe7117d48b62ab847a9aef153c6bb520d8cba25ba900c00d2cc147b68c391e50a81166e27a86db0ee622fc2cd88c29c7f039471f51e58c1e184421f51dba1524204aa541db83b64b9c1f751858422562a8b8d15d22c352743dd514d901254aa8a4c553241944d6ade88ac8cbb082c1d3c65d2c8d00d623394af24620e9c45f87bb115a453c01a511181be27c2336c66d0051441e16d8e04a2070844ac040dfa32e037a170c67f0e820844aff93f1082e576c170933881bf037c4f84dbd849a42ba06fc0df151d32ce6de964681bf037c5509103222218fc3bd874d0c6e187c50a8219215e463c2e6824d021a19144b7886310ca42dc84091070ede17d4ac080830896455c6598aa69033112c40c5111a422285454085cd04321d3431b861f08d6191443190b70eea441e36d913f154d440e550912310c63fa4105846f22f6350408688bb154d2e9e071964081bf27c4547863f01be1dea4d9caaf21ae2a9a06fc9a701be18fc55089b3215e463c522825b021a04a40a8898f09e626d630f8a6f154e0fe436d91cd2676547443149b3934e441443190b7292a28524cec61f174d037e881899d01be2a0207bc0f723d9037e06f8aae933b26d431f89b324722672881caa1220627c44d38a81151e18dc9de8fbaa20727c44d38a81220a219c87986b514dd41c6071821ea0bb22748eb50258a06151201ac21127e218ac92a922d2686446c01a4e818db63a024c5c0e3028926264c5898892bb40944ae503d9e9e3a1417d8d10a0770ac4619502781aa10ca812d01722c11aa685786a89fe71b6c8a44fc381aa18524aed3c312ba52ecaec4fb78bbe093c0dd81fe979318bc41049f980e216b430a92e32c4918864c88a7114e6037c53045ed866217b4310832f02be04a497a85450bfa183c5248bc9010521ee4fc887b12fd2f2672e896728552c8e2ab93ee862f3b3c18b8d6493cb09342f646218bda09344f2815f0c4127ee17c8c5e8c430cbc22c8129231e0cc47db92f5117648942a28fdb0a8e10742fe85a717921da4ae884072752067c5918621130e21745184621936618844fd886710b6454c3568a988c43) (q (ReplayFast.packedGroup 6 0x52440e78a9b203e490c99c8aa322da2aa4a359263865e25c28b6c5332089073e2ed81bb127e24ec2708a330806519c931916d12e202740c7924f0052073c554523d8bb615b40dd863d127e24ec126897122ba2a8c3fd93391536493c2708aa914664fe47658403283e14cc11d83de820729c40818aad22860fdc1968a328207112c10c874d127e24ec2b68103231e36f4238923c820729c454183ed08d6086431e874d1d8618d422581bb127e24eca5686ef02065244a239513153651c4975818f1126051c06a8442aa2706eca2386352922176c10c893f1276131c2e88731113a42dc3ba86db1552455c0a3818f2ac9040e10c863d0e9a3b0c31a85db127e24ec12689712a262a6c93292eb15460394a358aa90a0a040c7d881f519f951ae36d854f023251aaa89c5d10e62227444f8837216e42049278771155217d48ab950fa2ba2a8aa86c3e90ef226a21f4c3e9010554262ed81bf0f0e439c39286e707bd536637d86ad1481432637d908e91d32a4c539909515090fa61f488e921922ac45389509152143264d48ab114e2285c8c7810d1b7a25c410c862b127e24ec37e90ad20ee2ab445688b726c242dc3d190d715522934096812b154600a407281950292156454d94c100a923a647494d92192299c5038a73042211943158cb514d6423c94186ef290e22fc837908102ee089c96880e512c143268648a0d2a122862864c24f21922a4c3a384650ee222fc7e491bd1fda2aba864c24f0bbe4fbc22d90c90c9d53664c888e9133e54244d548e9a9b2472c50391cb143218ac47288e90bbe1bf49f79077115a22dc85b87a3238e4b2486b91bd064e284c50a92d112a653b450880e5028a052403c85591f62283aa76c56d0ff606cc3918613269d53664c889852cde463c10c8947021a26ac31588d50dfa42b483b89a7115a22dc2eb90b70f46435c4d28a4d134603940a2814900f215647d889a087d30fa45588a8329b229c21f4c3e929d9542623293eea9db53b4a2d8a0b141a4254503545b88ea516c37b550388d629e2a2dc5df049e516aa76c99f132242544cb54dba90e423c5578a73210e2a12847c62b211d421e1f6914287d30cbca6d83e914162864a6c8a0687d332d4820845b07d229844b18a7d150a18a437e908687d3410422d93c907d20fb41f894b3865a287a9e4c97327de25821f4c24f0376582465a85df065a0fa2843d08729650fa620483e9279253ae0728a6a87d31024a2293c907d2039451654db935626444cb94d98c561bf4235908e94a31c9c52854d183924112a65d0af065e096a512c715144952de1a3879e8a77100c2ed853b22d909fe13f8690a96318dc44c9301247e3ff43b654af89123dfaa56c44b1f453c9603f81291e4948f6867844105ce48f2a52c18d29470d24933523d837618f491e4ad181c62b4410f54978a1e20ea213c03d084d52169f595baa8f7041c3198daaa8ef40e40c79050a8e71ab404482c2a8db07ac442523d8bb618d482b923ca8d30cb42044a2588962892a2bc5fd1cf1514e4cc84891335513e37f925e9acf359c3b85433a88e13cc08693be944313f445d8a2123cd50ae2e386fb0dbd4f2610293c91971508e05584eea6174c2c5e252e7a40a4b9aa0fc4fd1d964b7a91ec6730e4e48f28f1c7a723c5360e1268d82982b153c60a45b5989e16d2a0cc483289d26fe22689be94a7112452954138cee5102036c03300d950360a89322892319ec24840f1817e03c2a04c3e71df12b5e15b8ad68147153c0514b2b80622caa247c515091d316e3a78c5a9a6b053c69a54058712532a904c62524110b2603782c88ff7176c3fd5403899a585206dc02d01b51d663138758a80315d4b2745b58b6a0bb22cbc5b70b2d458e2ea9162a7e301e4b1c4e178c56385a9f7c62b28d94f5e8d183911c054f3e064957aa7971c9c29953c5a0a213ba9b5c62d23461c3c38b81970bae18e42b681bf08020d1c9b5843d212e264c7ce8069207d4ef63738786a7733decabd53b58baa216c879873123ba4cd29d4c789073a43929adc6c926b54e861a383ff07b60a6c14c903f11794c163939304a687086431685d70c7215b41a381c708e24dac4c992d78e9e49da299c5b90e4a14ca531c1b30c2608649a18254914727dc96088a30265264e96b8727132510f60df843c8da306fc31685d70c7215b44e98a6306aa1b441f14fb588563ed29cdd12121414dae329936b09994e5e38b849b1d8d0e161c1838520dd4e4e38b93f6a70744749bdd0b729694dd61a69266a6d70e3c1c8906ea6c3063c7ee535b8c5603ac3ac958aa6af27e460353559fd252d29a7cbc9098240fa9a1c62d0ada13f45e49391043603dcac9903ea67b18ac84090a923fa4212927c6db249d4ce69759636a66f09340dd90bd1162176c0cb91a3100a0dfc93346c185ce1b02765c63b0e4e3b2a343c3550d0d37de2798df704494ca62aa86db1c0d21a636d8868a5d714043c48495031e5712402c1bb049a42f44024687837e1a1c1ef52e7889a0dda78dcf1b1d9e0c7c6b252e1892a149a96bcfd5040e19ca968c2531fd94b164b78a3701bd4b0e0ca8202a4531b2407595a1195a17cc91447fb832a1fea960d5a51f214ac6a98821ea10f4204854908722b90ca636d8328a4fb50b46638a3724e621940bb85f5090e42a4acc875aa4e70394a168a3710ca) (ReplayFast.packedGroup 6 0xbcc22c8021020e2f4c3c4939b1fda1a1c6688d0f09f229cc53580fd1c2d13e613784f9154a28d42bb85591556430454e44f98dfa032a010c78904160084a43871d09f2293c8ba896e89f30bcc22c80e31a2e34bc9e88dc3019629cc0c38aae8197595c70b40219cae1e242ef90fd0c5e0bcc22c86390ada4e6c3fd86870efe51ec9918101018e032c27c802120de4fdc87285450f6a23dcb1a86eb29de22f421887270da11ed6536914914d11dfe07182f308b22b8c6688d0f0f6a1dfc539826f14691dfe91f8aab0aa62a7424a877e8f6b082c315873b1c2e1eec80d88508d0f082c527897322121ebc3d3868712c91e263da89908eb3009c3ac87790f112e96535848914d11e263c482f308b2521c38e8ba51c5d2f5e17981071a2e2f4e07180eb12d52e961278a07143242b450a47899fda0bcc127825312a6038c3bc87889403382c697947b0e921d343b0835d11ed1e26503862d08b22864315873b27de1bf455a875b08b6283445b87c3043e08940bb82090f121e1c83786e5087d1d664c28779132226ac315873b27de1bf43ad845b116e1f0c8e391bd134e3fb431689ab0c560bcc22c8251128e038cac09103043e08244cf817720de430c3f845698ff64ce207ec6c90eb1009e01380fd140215a45384a4788de291a2d0c46f0b41291e0d5820b268e41b2500d1ef0ad21de4539456982fe17541fc856891371cec83790850dde46823c4c5db277a439a1f4d55312e103f607e8a71004e082c7ca80fd010626a4197802707d225c43c490b515211e26115825912e218d42ed80830e9a112c599878914022a8a3c4c083045609642258635295a29c43c48a8326c206fca488971127e24ec99c8a470806257c44d4a479536571c519489b8bb624fc49d8a711c26080410283f702ee410c519821f013a03645e980288f130fb4041820b08da2b1452385e70f76470488d81771136174454d8789154630c493143e994e20fa455840fd8ef203f2236c46d21e1293eb3989609403443c44ec56d2771226e562905c81fb009c07e899114e6082cb3983a712c103f604180fd0f6a0fa4b398973113642d4549489b841659cc4b9889b154a257c8ae489b841659cc4b99175155e4d844a08943037e1fec44d86ef195e41bc0bb889d23ce036410f895faaa61eea44ec501243a4c14014489b9286082cb39897322ea2abc4a087fb26722a74aa9889d2aee0cb451a46878ada177c31c862d27de226c22d81ed0f0e41bc371868691d3554c456489b8c564fbc37e845b10ee542445b8177217d1ed61f489aa81fb03f404147afa46252d207ec0fd0f6a23a207ec7af01f91ed644d93ee8f5f0f9c20584090f5e1e9c236967327911ebe2ef820b0f5e250c4a08a8508da30c452794db154a1b6ca768aaa8f5f082c91586fd243e21dc2cc85d1115a29ec7f480af12be3ec453f47a7932e59cc4b145a58c5e0c3c91f459d8b2e081207ec0fd07da2a141f4c46f27dd03f607e863907d2177c196846f174a4fbca748a851caa28d21f4c9ab17ae265a07ec22b08f1009e01380fd0919040e1089161044503f6041802702061de450b85a50f4e072c0bf87af08160f9c20780fd154628043148a9107d22aa4094910d0f7642dc8af845b24490fa63a386290b3903f60e580fd2a0e4d245548a9b07d2532c54847af8f4e0fe43d7817f0f6a2a8c5008a910c5245848864a018c7a1d3410c844b08e2463c7618441025203523dac0fd2a0e2aa45008a9107d22a6c24a87b487d338d44c787470baa13cc23286db23120fa497e90f309ae074a500c0fd08963d6c6da47af82fe2a0c84a8a91150606bc31a93772959169608180270ef216943d3cd951559169608180270ef2285c04185a50f4e0f9c50081cb04b642bc548821112e21ebc8b88aa28f5f2a6c0bf87ae9403020c2d287a707ce072c12d90af152225c40bf808703a652743d847a782fe0fe431a81cb04b6384c6c8876913ee1e9c2ec90e1092a25c4551957b14011e9e0e5825b12e22a6c3d391368b4b072c12d8a83212a0fac548844b0b494d5e94c89550117022c4b45299810e0214515459d89ea08440bf910d0f761efc42890f30b3a4ec290ed3f7243948be879922ea47b03943778ab48f5f439424a87e70dde149cab380d90f5d48be23583e89c6b12bc258904b155129968799302804f040c0e7802715624b3c53841cf940e4b3c50c40278106072c532802700f6521c8558fc9113e1be49438a72804f073c539802714ce228ea4e94b4804f43dc4b08a730c5a175c0e59299004e071c10c918f215e11c491787f102ee228c5318a6b1c6a1ecc99a94b2839f4b3c87b897307f205fc91e8a9308ca0fa49da832d039d48f687b89730c5a175c0e59299004e071c10c918f215e11c491787f11146298c55280e5043e1efc87981d300f2021c7d88a9ca45f18b431c87250e9e4d5a1aac72506aa48ba532c1cb081648f403d819f290e1c740c090ab1b76211c459887714c95436a0f911ca47b175c316923d14e62984a33c73b08d61dc4a0fc081118148f691e92cf150948f60bf846b01020fa63df88c12905073e9678a34820754341f48779010629c450b8103152208440e78f95a2ea2ab20e7ca7102062a4484a8a830e8e0844232918b117e23044619081229e216c41c8f95066a18d42ed856d037618f449f893b247a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3adc72782bb1d513e5e7a58e8305f6343a7cacedf05ee3a0a4aec5d712b903be05f813d01dd07de0fb81e50b7d1bb61bd86ec97af005c00780b681ab03548138bd694772e244fa47538ea65374a7886eb074a28ea175c2f305d53c067808e8306d236fa77dc63d2cd539c6942824a96d701145b54e478a2a268a71ac02d012119269f18649081d1e5e5e08bb90af22c6207ac4c7095103ce18192f8800719dca0980f51116000c3cb80f29c1707d412d4df1806250c45954dd580de2d5a6e1d37f159536d61e785be9b571f744078aca9b2b195c1524d93a77655724e2c2b106f24e64b0540f581ea4004a2040ef8cee1454077497980be13aa4a5c94b12f2021c4e240ed817e04f40764d7995060a4c5194cf9823227ba67bc9e308ba278267ac9e3291e25fa618c947134202244c34be797ce045408f896c97cf254c08c8a1297af401c178417382e618525d1c46513c5045e4a7811713dd2e2637d89f096ef119c4cf439ba09a40da1ccc39b073257625b8cff50a4614a402684ab0cb21f5a502c73b14092cb60e38e7095c702545064ab380ae391a523c6290c562a92500c095143124fea648aa491e323c450849399272280c1f88a0a927b25044a190412c12093c0dd845b028e51ac55549398e76486c50a484d8c4a538442688470f8a22cc11385f5265d23de02b8d968bef159c90491c30bed20f637d89a6806b2ad437d80351429118688e846117cd1b462ef86d08fdb2a3c37d8a9283172864506818b14151f6e50c8a0d142a33dc50547598c56592a368c1bb21151b1e55283a712d508c64a980e514210086010848d039d008601380210362073c11887790da21b1a382c0571c551b460e582f307f20cc4519840f04de527c73a46c7804206c40bf823103960fe419887da8463009c01081b1039e1de40e5817f04610fa67158b711ba9073e01380210362073c3bd423185e625c412d80e31b2608c465d4355970639720e7c3e903960d540e783e914e61cec87b9219140d073e1f481cb039e0d560cf8a6f03021b1a0e7c3e914e61cec4b080e3267a22fc179862d03964b240e7817713ee496c10f80fd14d648fc36d8a6c839f1754539873b01c64cf444f85d70c5a072c83790790dde3e5c0658ab50e6229840e78a6707ce0d521f4c1cb0da205fc1f48a47039d0fa60bf81cb05e643dc1f489f724b643dc179939b0bae18b40bf81cb259e25cc2ea83f901c6334410f87bf10b61cc4377836b275633d21f4c2f32736175c316863920de1fc43728dab07d11b460cf817f0d8f1c7441e43e99b42370417d8caa836306c4246802705e6116217ec73b0e0908c64fb925a8363008401381b104620bcc22781cb05fa285c12b8cf9012a038c4b842fda15e46fc8c7423185e61de422c41b1804e00840d88a8302fe48bc0eb41b185e611643b481cb08160fe43188639089e1d346ca807b0ada175c9cd90e721c22acc0b78ec300be29245bf40d18bb64484596850a8043008401389a914e20fa455180d10da2285c10580eb22ea562c55687bb0f822b1491887ed15062a449b090b71fd224e449d893d08de429c6a0823129fe1dc4086811d02360c7c55481b10db21b543a182fd28321b1c015925e8da32a8c075824d037629c46188aad27d62b8a068c02700420fa455180eb14e226a4179810701a2096465d844f08b21dac3b487892242142ca938aac81a3009c1f4802101a22ab45388efb154503463688021135206ec4b883e9154624fc49d802705e6176c31a8e0b0eb2086406891ff04865244857845b28d62aa40a3818f28e255923acc2f3020e2a8c0758a711522113c108946f19a22a0c1378a33080633f41b1836f06e233d4655907517ad0346010802713520fa436880d10eb22a0a068caa30e9a18f410c8ec3231e03449b090cf0c6a176c2b681bb12e224fc49d89f90b7e0ecc3938aa90a0604b43398029032a2dda3acc74d0c7a08647618a7107da0bcc2ed8e0b0c6a041c4b88aa30c5229241d98aa916fe07b43ac90e70b1e01543778487153615642e88b89114e475a3acc5db03da07d47d895648da3009c17983e9020e008455180eb1562116491a43e980421d6450b88f7012a00843ac8a17041629c43688aad235e0fa43dd46d1804226a40138759142e25c43688a83037e23dc2ed80e32aa604543cd87bb028a55c410f48f78eb2008412c8a17041623dc53889a9004e45d45568a0112761fec2b6820b0c6e24fc3a68ba31a0713f48f4882097472aa44afc46f174635023acc02114e226a40138759155a257c8438a83215e2802618c1870c4a46f4843884d15061f14857822704222a424afca71155a093468189708eb300844d480270ff61d644af8ae3927e24ec50081bb1be1257e3ac8027004226a447b897101c60bcc2ed87fb0376257c31b926b153648fc55485531af11d66013802113521d6447b4a01ac862a423acc24d12e2038c17985db0c7a18dc538926b15361d645008d0f247e578a3acc56d089e1da4a2487c709fa05dc5548759043d257e31e947b2646596a47bc0210ef51d663ac87ba8f6b489c90b4759906e493a010c02700421d623c4ccb119922c241b58423196d1dfe071895f044900863bc80208da3082c562846d0f76179cac046879d0e0d8c78144f982e24f42010c7892ce60bcc22c802109f2521c38e8bd689f3) (ReplayFast.packedGroup 6 0x31d41908c3a86370c6c193c32704a2094c35689eb153a283c8f789a0864f3fb435680950722283c8c79558863718e47d485dd26de16ec2dc85ad0ebe30fc18d815f064e0ac41928bea864f2f6460e82fb18790c6ea23809502c71b6c509407d80fa1de418d81631f123bfc7fd906f09d60c9c2b185610b8a28d45188a2b0ba2188c50245c5a1e202244208a988ac315845778a2b09ae13547ae456181120afc1c843279ff613ac77f8f8920de18fc09d84b70ac20c9c6be831f064a3bac8068ebe864f3fec7c483271b0a36246bd867f292d0c9e7fd831f064a0c9c2e2900d1676107475d45c59dde01b477444b7896e164612882530d75158615f86ad07232a6454e82758c461bec2e3944c82c70c6c03e80830ef215840b1815f04ea3fb425b83910b8a0c7c19385911dd63d6420e8b468b8b353c6c282af05ee355c3be8d5e8b23057c25b82750b8a0c7c19282b90b221b3a420c6230f33171c50246cf8a623bbc7518ed500da1b3c77491411ffa22ec7798aab0df62a9a2c8c15f0efa1644762806d1d79171674c806d1d22164418f8e628b2301340af80f3149219642c89028896f025436d8a0325ea28ba1c8c2bd07224fc46a6877d063e39821c8c2bf056e0af47f684d7072235146a4877d0d9e351c54c8a9d063a59a21c8c2b7057a020c18f8dcd0efa38120b1c561063601f404187790c72058c128864d0c96094c22a86bb096e171418f83911a9d17163cc884105f63bbc5e785c490832bdc2e28cec8f332d6473185c594923ed225bc639057a0adc15f84b7160e35146a494e9079e0f343af44b78c720c7c19384b714921074215842916aa185225bce5b1c962ca472f4391993a0bec6c2431b80fa020c3bc856106363e2477f906f0de20e4457e815f0cb203cc55943919ff613ac77f906f02c6149c1298459071a17141c88f6b1a4e3dbc6e48f5f2cf63cd21c8c2bf09ae3cf454c86fb15390c6e2b0807d0ef20e440af82751fda1bc461f831b096e1df60648a49160a21842c881088637020c18d8f6b05ee3a6a378ca3514622bbc964862328410c6e16c8fed187e0af415f8d511d2a39fc26b86cf15322a7418d96688d9f18e47ef85dd08aa2d04a7443918ac201f404184830ef218e40b182510c9a192c129845508b202fc35d83911ed63a6c17d8d268d7728d44c389c323de280a1c8cc3f057a0afc1338b5f1cca39fca748b05083a10ac214842307220f3488f8992817f02fc17b82f51a5517167b28f691e5e0afc5774565a432327c0a18d808ac725544b9896f12d21cec2e2862329b1158603e833281db3bd467782fb1cc902fe74e82f919ad01f63bc863f05e60cbc1878301061601f405f921912aa25cc96488bf216e42a419e80ed096f3bc415e8e64867b25cc39d863f039e18ac223932f12ca52d44b740bf9b0e360464f8d5102860af44aa407d85e618fc03e91e9017e25544b981cf23861cec223856112ca0c9c10888ae80fb0c7c03e83190ac101f603e8d7d0286327203ec6bb04c21a542b18d7f1936353433b802d01820af459588ed146a501c18e87d30e764a0c03e90130efa215c45f95eb067a1bc425b456389ae050c64a82bd0cfa36ac59545618c72255436d896d1f66151c4b485a70b7616e42d686ad0ebe355a076c561018648640768e951eca37c469040ed80b203b466b8d2700620af426b8ab9165503b6061802d01da1e643c688410ac63dac74d86830a261adc367456389ae37c42b285131d3915866c38d81193e354406081431be102fe8f48c97017e14c42b08ccb19da0af426b89568ac300b407687991082158c2b084d70a263bba05fce611dd602fc6754c979ac2357c6ae8c970a26000a90cc141027a34828f4d1e919d6050464b51e9827a050c6ae51c3856e0abc731495792ae3f6c4ac51bf8356173c94a4f4398d23d0a6dac3cd1b6946862a58aa29dbb0c7c76e4c4398862f722a5c54b0aae153454b4491806612428bac54f0ab62aa205fc0bf1be13d261b78f14829f053cadf4f439e92319c26a8f429887310c17a8c22a2c30704ada5149802e4cb22a5ca9b0a962aa289bc5b10405446e4fe943c960b195c32c8b0505492dae12b8e2a93fb01140348b6b2bde02d2324d49300a60e549ae86488b7b00344fe42ed85e60bb226fc5bd09bd0c1e0648307264d443e76f93dd1a1d443618693269f07019c7c1415b82b638aa080c2f3020143c64b980891539350e3008d429c6b017471a50dd982632ec0a18e26a187408438a92dca17f0a241438659269940be2ff902e90f721ec4c850ad8c024372845c29314f941e60dd824aa0db0964382505d84b2413a13cc279174140de0ae8041294d3d1625e84ce9dcb3ad476f83191e990d669ef83589d0b057c827428f8d1e014c146832d051d393e7278eb71e2e0ab47424e899d120bdc7724d95801a3652754c06f162931a66348f4509ae3192634c4d109a631a218bc3171d513b867708f4ea04f057405c4e6b8cae1c7a6d6cc2318d60bdc6214da19b5a39ac1b28da09b5b0d8c1b78dac9d6f3adc7274f959f2a3d2a80dd01b1d0a308c15f8e74a037406c15c82bb18d1406e78b82bd18ad3ade15a82b11ce9161e75b858696c335c464c82fb1a950a8615082a3002e2d82770ce8505ee3b8275bceb705620adc61150019a960bdc6ad4eb79d0a31a41578eb69c9f)) (q (ReplayFast.packedGroup 6 0x42dc8e392830af6116c2438f8f09d616ac87e87a30e110ece2e3810d13562a141f9877d06624bd4a22840d146a2aac14991b282931de401389fb00fa18fc12880090c9a192c11e8149065a0c3c25b86390ada0ee43de830b061e0434241863f0f82073c31584470ac20ecc7d9812d02561694420889111d628b4514923d2a7122462ea83fb104e226c48d9190908323544cf953908ca166e377908e87671cec2cd83b3108228ac7408a2e9083209c61f86db152d0ece2b6863909d613bc24a85b90ebe0ecc5178a8d153e021423280e517bd0ece36d83b3187e28b22cdc9a5133e4dec86b45618c561cec2b089651f66119410888c912da166c4b547c19386253c4bf83fb104e4ed44f588c11f66435c4f747bd8c7e28d44d5897313ea0fec0e793b5088e23048c58a92896f255c25b838d92ae188c37d85c720ee281445b91c70af6121c2758527071a26243d1d165132512de51a89ab12e627d41fd8085039e18940c084470f7a084454941498906002412889fb08aa116404187a312ae210411c8251021a1cec25b8fb3025a04ac3e0889101c64cf43ce88bf028a052494188af010e246ca9c846b0e2e4d0c53d48af91aa26845318559134522464668a63232254cc5a047c184a2236c4a7897f13d654e404386ef0e2e30049a189e0896f1cec086962d11221f04071933d0f3a22fc0a288af096e021c86b8a96915f18e49b784eb097627e424d8fd48f83251c3e088bf1182476c040896b12c64e4c9a14891929e27bc4bf88af0fee4d0c9c989ec9083020c22c845504a2120c4a089ab12e627d407188911f66298c4204891810625cc4fa80e314b62aac36d83b31a362a94235939326862a123d1c10d0106171c3be89010c461bec39d88ed0dbe290445688b7116642dc3d191c710b615ec998848709d622447d0899301c64b540a2814909ae26824c9c9ed242e27aa480c94f25aa251a448c6fb0b8e188c2bd8487021a296c29387c1096e45940e689ef13da24044f547c1a1ae25b23bec9ab12e627d40c080e30c4a087c3df87c1108e1e842be8145090e021c2758a9c8ac325544a38533904e25a21cecc4b1689009e03e8779004e3fb41ce8331140202544db8a030cde285439d862b0b8e2904a15856102ee06044488984873b3fb409a8fb328b20e742ef864f0bfa1df4153439da6e6255c1c1873b0df6188c47688ad116e42dc8e3857b2a4a23c21c1cb8912e5009e03e84830ef219343258159026a3ecca46930d04aa002431f899305e60cb418585a5004e111c3788b892c3a129c57b843d080206fc1ce83830d2234641ef8ecb0a652bde5048b592505009e01389d7138627d44db89eb07ee1744a5e499382b2523409a825506661164a0686f1247e2e244c9961d15ed2e264fa8a19154a554c1058e3c96bf1cec85980cb13c12ae655c8a8096b31cec45f88c521521f3c47689f1142a47ec5404b5593c22cec53e4b41929e25ac59dc62b24512c3e6518972960f26ac8a889a68d9f1b3c5ed4b039432523c54949fb8bbe06ec7db824f0c9e0814300838f0dee114c22c847128d11df62a085bb239208141c78d288d9f27ec620407d80fa0cb43bc833108b2115404186cf080a177cb0486f10efa1cec2ef899301c618ac57b885f032e4cf42dd9085117e151c45b92c902c61f0c70b4af78c5619743378a15211e50ac23581772a9e282a568c73b0df623b406588ad02c6488255cc6fb0195264e39d89b72aa63e6c1d388ad034e17a483b885f17111df64fa8a1908de082c08a917b12be1e6c3dd8aab1bb62b42378c973129e254c237908f0dde1bec8dc896e8d9f01f419687790662115435d86f101061df4a2e86cf083a381418f8ab28efb1de403e832d0662115435d86f10c9a192c04184550d76463c38482190efa1cec2b188bb244a116c94188bf118242a44768957010227844bcd1db14f9255e03d89f091db188c99745638e76158c45780e3267a22fc94190d708d629fa457c9ef13c2507c86b45638ac617544f789e117121b6c1f993a48efb020c31c89f5150a038c3be8aab1f6622ec420ca9d020e587c552477d88aa427436d81191a66021c2b28b0f084225e454e470992fe26ac4cb80e30e7611ac941908f117e4cf441e46f1810609541908be70d9f18e469f8be91a7a2c0c02b8143149210ac2148c930c2a18bc08346bb92e6251c2e2918f12c60fcc23592832cd223044b7867f8bae18b404045c5928e253c12a8fed0ac74b5403d44b793560e464d089a507031cec740432792be2aaa001c13f00050c6e1938bf680fb1de403e831b0c7e0e044e181cf146a0ccc180844717de28a422d915f211e42dca5a8aee871b1ab41c883fb13410e063bc807d06360ccc1808381190e2fdc18f8c4887031de403e831b06660c2c18083810c7e1ab41c689eb153a2fbc0e7845b088e4a0c9bd8a88871b1ab44f58a9d07222fbc395845b211d0e0631c85dd09de16ec2dc85ad0ebe30fc193831f064a30ba193cbed05622faa18dc32f06363e2477f8ffb050a41bc275845508b20e341c08563064e12dc3784563990a300c63d8c8918ba314401e850f0e1115863568095141d0c6e197831a8643151c2a285a70bfa193a18dc45501060c8418d84b719162fe46158c810de203c47f6815f17c90c860418c8518522fdc17d82f717c631240af841d0efa) (q (ReplayFast.packedGroup 6 0x22fc85b90a9267a039419e446187ce0e3c44d43dd87b601a419680b0871b18fc01080cb0f69089e3e287bc83ef18fc010802727520cb405c41e38e76255c47688ad116e42dc8e391650317462c4cf40cb8c7e00840138cb51712062c820844708b6020c86480cb1541062e65a824f0bbe18fc010862b0e76045c4998a8f126e2a84108818b294a10043fa944302ee25bc8c580e523d622fa0c5c63f00421cec08b8a8f042232d455089371266177c3158a81223a118445f83352102062c0bb81f1031a089ca21927a83172a3c540911d1182216c49b89330376093c3689267080a28c48ce8a99014e027c01484752069045e47688b71166471c42d94e102ee1b441f3933081974a0c8ed88be806b00d44db80cb12fe06ac2ea802700f2045c8bb89d6822f00d44db80cb19ea1cec2238083022e27b431386c9226a1d7208bc035136e032c67a875512fe16844ab862d0bae1edc4f092d7004e3e742b681ab0baa237446d863927524e4c87e89eb14c6209c2f789c2819700d44db8755004e045c22989d70dfa59cc4a788dd11b61d5406589f1031627b4313893e831718b42ef8f9d0ada18e487e81eb26721e1c83786630e9e1b8cb1081f7269e1312065d673129e1cec0654117806a26dc46e818b0c5a468c377811713da189c83b88ad216e48c4562928313c6278422d936a822f00d44db818b0c5a468c3779673129e237446d93a913d6078c4f184470106045c9b5845b083e4a0c0d988c313de20e4927411783c6278c4a788dd11b627845af9109022e08240d941e3929e084c1d3418bace6253c39d89f1019723a447640358c7e06c43aa80350196072c2d0807b004e05847f640cb806a1d5401380cb130a02ac9ff825325a20e32065c035004e59cc105809511b2235432580cb0f5e267c2d281e281971cec04a820b0c561d541ee883d12ae111c3ad87590ace171c04188ad116e03ac42891c7134613cc2bd848727d100d63aa8035039609542d08fed00f500d601a8953130a032c31691a3032e1bbc5e2908f090e136c43a40cb806a1cec0c589850802177c4a9862b0c3a2854847875b0b8e01f422d88b702ee471c3fa857b0c96121c43a8447068e020c8c384e711e23e8456840358e7600d422380830416062c3aa95a101961b1c31685d71cae43f412a936b2346116c2cd40cb806a111c04187550996032c37885c489971bec90640358e7600d43d7865d12c900d610584cb006a42343ac896501ca2a2a01ac7550df61fb44b78aa101ca00d2265c20b0c5618bc265908d0eb61d6454788b701b2159c8f384f310a5132e3aa86fb0fda25bc01a930901b248fc553418b8eaa009c3d18953130a062c265862d2346065c3778bc5090e136e223808301c61cec472862b004e01e499e88230eb208249148a11149a4ea45098a0f0aa612c42e884da89971cec505862b0c3a285449c908f0eb6159c2e38275140a02bc45688b7076a132c507418b8fb6207c0c547a38f4e21c422380830eaa1e8a438ca0924564a0c53c87af16b11e9e4388447010618bc4578ab923461bbc91580cb0f4d2ae69158ab90f4d21c63178a0915ee3fb412a859b234517262e4818110e2087a5c4c1bb049e18b49eb42cb8596446a0e6c5670c4609d437d807d11da28140e688ad116e132e8a291c7099504c687e85ab0c5e4bd4098856b048a053c0238fe696ef05dc3684b5588b6311242ac85513dd2d0607b8526960f02545014b03812a261252dd119241129064cf911d132d03b61058a0c817f02fc07649fb966e38441ba8dd09327304465c813d1a6d26264b7870112c1119e2338952927f23a483b4901a9525342464c1af1509078e4c289a3133e082c9ad81e2915f265c9158984828f071ca3c8147048510ae2158fc29147126c8b640fd94fa03f45aa489191462a2a3e2c62d0bae43dc44888a30baa18b42eb862b12ca29e407283f301021f12448ca8b2a1a29f23dac9a321ee251c072862b0e764cf445f928308ca267c22387b5010521060e3856d11b62374921849b22da27bc2a7964c8f8b226c3df91fc8f83140407c91e68f7b267c9c18996886b25fc2ea88db1fda1cec22989d714c60fe437e8ff313dd09fe0e389f50c4a06042ea89410c5e18e42fb821908e2111cb378347010625cc071821f0f7e43cc42393350afe482451a86ef090e0ffc5288435195e09fc45e45f793ea18940c08a930e8e084411187bf0f8a211c2fb4383943259cc1c147b5a45203f607e92b08f47082c39d95a1127d0ece01089d712fe0ecc4f6477f8c7e26ac4fa8a19154a073c1058b03088e020cac5952d0f751cde85a8a93088e1dfc04145ef80fe17bc22d93a08bdf1cec8b785ef04161cda2f7c73b250645bc2f788c08efb1cec4f5820b24251b7e2d089571fda250c4a089f514322c0c1058a63064d16862d0873b00fa23b40c088ad2b7a26da2d0c9f50b42286225bc8d512fe26ac46c8985041612dc7f687af133e1696531856192be26921c6c0951402283c50a8a110e760e3225bc46f160d119e233896487bb2ddc58343b38dfa58c431383dc871b1ed447641498c4e2a8203ec5c70df6188c36f402780fa1de431f802713f605247f6838d065a0cbc18784b6871b27ec7f6895708aa020c85783b30ac20cc40a9838c8ac33fb44ab89011fda255c31186fb215e171c83b88ad116e) (ReplayFast.packedGroup 6 0x2a2c2ad9273091215e454485e1178e28a40a68079087a212c53c412b899611244b284cb0c6e213c2248a8f1f0a218c85b81bb089a1dc422d91ff049604342308a8d113213f491f804d02551186265884f08922a3c2e1855520210e36265844907661134041838d0b41032e06584cb089a020c10883b3109e4b147c2822390c6051e40485628197132c1d9884f071a108412682110c3e113404184490c8a218c43290b721024614112822301b205dca328461124e09340a380ca88c318dc2938b711ff62c221d9c4cb089210d44cf910510ca420430f844d0106009c1d9825b12ca038c112821f0a3608240bb818108b62a3c23082448767132c22484350766267a230c7150c6a16ac87343b38996112488288652102218c485890f0c3e1134041817914f2071c2308a8b01d6562c28d82090bea116ca4d83b30495118626584491216243c0bc8a79220a21947e490811222243431b84db151e4ea454490ef151a166c0c894a2886b1d1c265844d010611842c943b382522a320a3c38d08025294265884f0892051c46d89e313e227aca21861908f6169c2ab8551076627b20a3c61f071a132c20094a5089a020c2249643121a2a2421a94430a6a07f495185a7151a064c09481470c2215222d0c61f2c862a2429a89e51519166e27e923f272203da2c9d64312fd052e36d814a8ac71d1ca95451b90c6219485b90812cca1dc227dc52100bd137612b8ae289b70604904821f090e5612265c0270ef513162aa8a9e886b06fc21a446d922e37f2230d105229a218a22ac4651c9a17a47004435a17a3c948aa44218b8650d220fce531d820bec66f441784d24c9445043dd914200a4090825b20690ece82589ee873317643af438f87e246743568089114a1fa4161438da0720e3c4774385a1b6075a1c1d2ff24a90cf62ae855b1529026e115809a85fb06642ec859284ff3ef48c242278cae4da2109c401037e064c053820283c71d040f141f7909217cc41841e384222142042c085129602244c041d597a6020a042c1cb010a252a0a4c575030221ea09cc1eb285104c610989e2825750342944117a5de4aa2081d15f151501ae0358faa81fb188c0a440cba23a29f2052c747082d00d60c6947e804f009c03c863f006a1de44fa8943004202944d580cb01fa175c31690f71f3a25cc0818aa50732039408b812b150a4d0c8c787170d22126c972412b8c5a175c60080810dde1efc8fe906e822f18fc01a877913ea008405280fd019643dc0818aa512e62a4c1089170820725cc1c2862d0bae009c7ce89ab12864ea49c98a9d017202cc972806900d63eac55585530962040c549934302722a12081c7472a1a078c54240fd819600d43bc80a50c7e27d4010802700f2255c07e8aa502062a4c223808301d626ac4fa8181136a087c2e48a9d0f7e06bc2ee90f3108e2a140e9920908e20d1c1f384872b81040e4d589f50302189408140fd806a02944ab80cb0ef218fc4fa80211282250c013862f01fa08642238083022e094497a9597026243f45558a9d08b610842d5823309621b6ca194117819600d43bc80a5135618fc4fa80211286009c03c897301c609fc46485c881fb18bc2fb89aa819700d43bc80a513561b7c3bf40a5806a1de431f89f50042250401380cb171232d455280fd2c12111c988806522ce25cc49e80a5066503f665a8aa5148e093c2ef863f004225044a18a930422516ca5284010fea1f8c0bb845b231623143e1944323062c3a065c0350ef218fc4fa802112862864105967312e603f485a80cb1526179c312846d155e2a142b6936b0842107c5e4832681fb00d43bc83828197082c31f80210ef21cda01ac63f0eaa032c46e80fd12fe00d44eb83b305fa10d44ab4035822e032c07e897f11ba236c01a8027088e020c0ea89570bae18b487b894f03ee27b431386c922fe22dc45988330102146c4f089ef2686463c0958abd00ca46420fbc0cb006a03f4013897f022e07544ab90f7129e18b42eb84470106086446e88db272606cc9a1856283ab09d41f383f307f627844e18471059e425a08bc0cb01fa25fc2ea873b006a009c03c863913c6045c2eb862d21ee253c0fb89ed0c4e54344f08ba30ee222fc46090a9104a43cc83b90850dde05dc76381d303aa121c420872b0b3e13744f541f7819600d407e897f0eaa114c08b90f7129e0e1431685d7004e3e744f1873b275227ac05c80b325ca01a40358fab2a1a27bc4f085530962078e1ff8b5507b5045e39d89f111da22b485b8ba3250503f6065873b006a1d5465a89ed0c4e03f44eb84530dfa410427d907681fb032c39d80351712045c4f840cb806a032c0f1863f0042111c04181f721ee089c7f68bd30c5a175c0138f9d0c5601e439d838d267a17543d988bf08c24a44941845b01fa463c84b82cf005d089e01a80cb03c618fc0108447010607dc31685d7004e3e7487b87551cae4ea49c980b325ca4d0c0358fab0d76158c38441f78c56255c2e386fb00fa423c43b818108b622dc41991c703ee15ec4d18487091226842ee84e71f5e16ec4d28f8f0a3609444a341f78c5e255c37d85c70c5601f443b8181115a22dc85b91c70af6121c7d090d71349078e013803501961d5422a81e30c7e008487b81f7070a18b42eb8f9d0e7618ac113838d0baa2244230833d2506116c1ee433d8eaa)))) (q (q (ReplayFast.packedGroup 6 0x74e377910082cf11ac3b941039bea323a04cc10303a648445228099220a219c8798a2500f644ec37788190f0e13dc9898181198e258a04cc10303a6059c3aa863f0132448c433885b10ca20bc43190b704b642bc4cb89470b9a235c469821905e60294512807b08d61dc43ba85f50be21d0c36d89a522ae268c072855b26664a4c7bf902d2575059e31f809904b6040c4d590af181a265a04cc103242229144cb81d311b2235410c861f144a01ec11789a31bde269409480990d82551ca2b94ac8207074c0b38103133e29e42e7910507e641f44318867236e1bbc8a5885b21e605dc9578247066a0eec1968a28848f0ea4a9e83a4820748440b380a50c7e11d425a84f704b6040c9c4807b0e2a0ddc90187490e96091c1af9543082513de19781d2896b059c30f8887132d059e9089197133e12d488288652102218c85b863f038e074c197825b02ce259225ac6ef0e2a44ec5474167814a480c122845b0ee217d439c91a906ee2a2c52e8a8e820744144328fc92102218c108861f0ace44ecb2f92090dde03642438167216e1d1c428850d08ca040a259cf2511a1088e30f88f30912155c6cf84b3096a05ec28c86f30dfe13da0e9c1d30432088411192110e9a14741bb807a8a3b1d34882886721e6219484088630106029489d81810dde20043c380eb11e6597c2fa90b7293643ec53d8a7f0ee2116c2208a4925650f764bc8a848447074c111874d07ba0ddc4d343dd8e9a08844cb846b11b2235410c8083014a187c891886310ca452c85b882f0ee21dd42f886db134a455c4d180eb0a3a17f42818a491e5a110419a80cb130e0f7402b8fbb047e0264aa3451d9cf24acc4a394af13410f762f892930a3a156c2ab8487128e4e344d0422f88d61734052863722ae3eec4d286ef0db614d43ba89a1117e23047e4885b0af6212c243938d130d088e0e98221132e173491c89aa844311c43bf41d3a4221e8c052863d220a218c43290b703a6088c485890f122224340bc8a79038e0ffc3d5807b0ada08843d38a8884431c541ff81c7121a24448408083014a187c31f8535151a158c545822f01d6155c0bb81990322088496685f5090e1dc47bb845b0b52402c1ee47aba20a21947e4861f0c7e44ec0c092090dde121c3d58a89271a4c3c12d894d020e32e43958cc28f5714d44798a8d11322a2a2b1c6351132127c776876c8447218c40485630105074e3d191052422020c31e861f0446242c4878911121a28a40bc886b14f22a240e381d300f615b43d3d01f0bb2490c902837683a70fec43390f310ca3f240c0920903a6121c98a4223844644123d1c0832c86267a3c3d31314f91dfe10c80a525a51d961a5923a8ebb42a4476475184fa0eaa39bc6ef066a0e920f1c62b03c504e62ed8138890b18bc91f4461890a11822b4d2d90ad11c2605293de884f0db421346f1804e3c5236fc62d12b906c605281b08d9319dc56546c18ea21b02363c5e128451aee0528bcc8cdb0294a7a422f814a08ba30ec0a51ffd04ae388812a8bf30b3c81b45f7909e39ea1bbc0a506ed17be05290d28b930294b0645c5814a2b1a1d4c0a507510e9605283a4875702941d543a3814a0e8a1d0c0a5074111660528458889f02942274453814a114a031c0a500c5169605296108b4302947e74311814a0c422c9c0a50bf114f61348bd0888f111c6704525a0c219b20bccbb702f11206240894889bb02948c944dba356202a251c0a51709016e052805a88db02948894463814a2b82230c7fb25d5115630d8868889b02943b244498ae614f221ac2b71e6d081e3a8820687671424a00438d8996438a194c4cb16190b6e2358328852b04643fb427f8b6627e2112c62d0fe1032e1f891ac814b009c06580a513e5051e27e93911042085c10a852500510296265844d0106032c0138225109e2ab43128449152202944b8814722050296265844d010611240658027152202945519185028f051c3dd40a5899618dc355844d08920ba426580cb004e08944278aad0c4a159c2248a91089a020c16d9107049a285c23182110e8e029440687c31bee214a112c0270196132c4d4844915221134041874708ca54ac47c9223229e285c55188bf044a096cb1d82951551089616d846d220e2cb423a42138bc2084a095c4a30b29032e26580cb0892278c22684550105032e265844d0106112430f80cb02562834105827f12ca038c11287bb21023fa4432838d133e213c7c28a8e871b1eac544820b1efa533494e8a8b0f5a2a3213fc12b0996112413f884f151e170c0658a0d0416187c2268083071a2a2c7e9958a871b132c224812b01962834105861f0c6e448c4329081044a036491f895f151909fe095838c829b015c718412b899610d4427812b0422032c30f844d01064b147c288652102440c8fb89528257032c265844d01060534095884f23ee284413f8a148257053406584cb089a020c8fb8a11025626120a6c2110c3e132c284814d109e037c2b38f8510c62194840822501b2263c2799260829b132c10880cb0c3e11340418449004e095c0a688652102089406c898f1fea441a1c6c0cb0996112401384dc84ff42948c2414da20a2c0a095c27f2209032e265844d0106032c224838d12ca038c1d9884f151e170c0dd861f1f0a2194433886f2102216c3d28225043e08242fa81770256) (q (ReplayFast.packedGroup 6 0x58f435286d50e86215c041902d0fa609ec1388e8681ef026410c800b0c3e03dc4c584b3119a25a490880e90366172c427896b12c2155c321886510ce216c0ea918f12c6475c377810683ab187c005898b12d2172c10c88cd036625ac2ab864310ca1d3431e8635109e176c2b681bb25c616fc08386ef0e224d449e59556820f18d40e994ad03a903de04c800b0c3e03dc495891b119a15449f9965310c604348ac40f7813201fc005861f01d217b429a409981ee465c04c8107151a4c045458129a9ee38fa083c61f0a1a026207bd1970c3e02648e6886710b6219409d85cd121a4844488800b037618f4544855d020e15b442785db14ce138451480f702522a2c07281d30dde1c4438591d714f23b2c9d186730a063b0c1048a3683a7176c3e38f7702ee121c96641298bb618d42b681bb0c7a1fec27e93f927f614a477692df28f603e410a8029279a0274260940b00ed041e04c91971512157430f91cd10ce20944328fc9105e218c85b813b0b9a4844487890b00162a3c8de8a6701ee04a4545888f01ca367c479848914521bbc0bb8185080a19b411183ab020e136496e8d008253029454786371132121c80a923f0afa3ff40bb876d07561ce420095030ee103de8cb861f0b2902668cb890d2422002c30f896501d20264126884f048e1652074c00b01ee04a40e9898b01d1074e4b7896113124262074c00b01d223bc6de8331081103a60e9896f12c20b8407441d38016594cb2a8dbd021a116c28e822f0a6e29a48438a7a8253465c4b28a8f14ce450c1fb8331145103de9088755001602940948a4501ee262c2598fcb12c6074c4b484b90bc24c4428b93cd09de490495a45178bc2029c7d841d38b9a002c4c5846b1196233c10c87550c3e455c4b58d9f0aae122437986ff21364d7c2f288650db21b5441788730a2e14644448bd30d9903de00581292422291403f80f703a6258c4b687551f9611ac36d8de50ee903de03f800b2622086430f80f70326051c29ac96d0a6a25a20a3c1bb049a26ea07bc00b2622291430f80f7028e14d403f81bb0c7e25b454f824d217a45542a5946503fa28bc1f393c0828f2a5c54a8def14f503de30f8a450e9a002c31b81470a6a18dc03f93110e9a086405281bb12da093485e95ad22aa201407b946503fa08cc19788010106292438686491cb9051e03f9311043225a454b8a7b049a594c402846b0db6519408682330eea556451584f311820a4c9df90f92add04a68cb800b0376187c4888965151e093485e81d31512165409482430c0218343088613042a051c8aa8a8b11e605dc8e485488c431d941c645ed843206ec12690bd1b7a4fac45895ad290a00a4054931108111476005896f1b7a14722caca890a6a2a322b1c61f24f915562868aa68a3b2a0406f8def154d143608c932889ef155408c9010896b0b6c8d3816688c31184b1b43dd94fa212c51643bba032263a170d0472161026681c818f015623bc92e81bb049a4fac2ed90bd0131062e92e81d2815b263c3bd40999b0651dc0c580ad078e02620e9c0ab11de40e42f081bb049a42f47e68193031a10040e9422f94da421c53f41d38132062a0d6c60d017506a613582650745062e0149051249504861268c1881d3061c94640998c7a511417094e880b709ac32f82650ce21c641d1400b8132048489580e900b605fc31f800b04b6102c6c889f714aa067c30f881b236e4cec7d3896314f2069c03c8087288e29ec9db81328243026431f800b04b603a402d90af2422071c0bf861f220a206c433896510b60fe498392871f4e01ec3778079010e18d4544865121ca4edc22d8a8b21262a3202dc0e90c7e002c12d80990c7a251c2e69195224626ac431886510ce42dc8408fc910b646f44d3856d0c6a0484895840b14821cc437794ad010641c40718e1302ee32e402d8594824318fc005912310c642dc12d90af031503a604c899111f623fc1178099001618fc12d861f215e581453340dd8ada2baa005c3bb024202640e985cf220a218c4328867216e420442d90f307ba206c0bf93031206241c53c912b26764c1c92b8731035206b454086790dde1bd431a94ad0106470410f876f01ba03a400543dd8132074c09088ff11f608be0bc8a6083a70eec09080991322265c84a899f04321d340e9822f134611ac2e69087224644a44d3886310ca475c31a90b721021bbc3b894ad0bea562c04141d3813226440908997134a187c36d846b1bde14d43ba88c110b6173484391d703a6269a1ddc121013212d427b83bb0b9e4414431886510ce43cc9818a850e760f74a4d8a7e87bb4c0c5428fc515022414484821903660f74aca43bb89ee04844cb83bb135513de04c81210c7e188225ac4b509ee173c882881b10ce299453c44f7932e42544cf44b5932229845db8a6688ab2a5c55388f3153d0486090918f02b242ba090c121220a21948408863216e20dc30f8455103605fc983932b29562a3c2cf86ef09ee12d454644f78252489422d9482896b1b6c87790d515124394545400b80161b5436c887888ab0264090910510c642dc8c58a668243026430f88d511b212d48c790af021a0484092812902a2269436d84551c0e268c2a889a10a4e126424a8029033e0d4c93344b5a32e267a1ddc5cd1859091e12381c10bd9091e0949110845f18dc82585ad1041) (ReplayFast.packedGroup 6 0x17163b487c68927002c0104247832a1f1c31a81bf0a4a100c1f394910ed218e431e81950f8e1bbc31a85db27861b0c93287fb04b20cbc573863b0c720fd424989cf048e2752283c6611d96141a2e0cadb15a516569a0958a8b1f11bc4db45558536538a2a6c36b1ba5152e21b83e48a4b176c2924537819e292462786148a6b15b431980fb2ad113b635984ec8a4b0654aa8421d843a0b94796451d8362277228dc6330a15145e7e490812cbe2384904450d84164ecc9b645038c3e2ec2270c115023226e226cc5db20424f0ca5d850a89674804a7944a388d651aa245c2930232354a0eac17f0baa0fe40ea439b87360bc222ac0a1298505d60c78174888f0eac0b883a2884311ac3b884a311810fc639b925480ab02e401793d900a90f761fb9352874b069c7cd43839f4a4df21a2c6fb26324a0a123c61b26a1038639988a50fd20382117c8c102cd088e0bb906f0dde0e0a104c3932bb107564228f9f2539074e2e385c08367196c1ad416b87de11ac87c88c1250504e62ea81da82530d6c77c4111875604441d24113899a52fa088c3872ce100761a383db02220074a8841118bde0b9c172834725ae04441d083a30332064438b901c822317bc17285c5014a133414082830392111a083d0750f0603a410140f79ba20d946e940e98032205a070c3f1052651ca06ec0a51e55032e92883aa8133176c42f869d23f1025e1c5837f18c5024e0c9875080ff037426091f48017002c31e861f0132086403f85e10126025c908874d0c6a3b0c27980cb285a156c0728865105e0442065c00b0132086403f8093012e04ec90880cb203e18d488581bb0c3e248c2e691cd10ce216c2868a9f208a43049e583dd0dde52b419940cb8e9a15a4935844b170d025e049856d001601fc2f08099037618f4908874d2216213c31a901f0196142404b889d119a1734070896d208a43049e5895529d210244b195570526336c75685131d6103866f787f90a9a1b6c6d389628197032c04b896a819715a4aba88cc812f18d4932856d049a02ac92385248127002c03f85e10126032c04b80df285a156c43787a513664f5204bc07f0126032c0948f8510ce216c4328fc910c642dc8a585c300fe032c04c800b242203848cb8921124a430451691bd14d6291453e83dd08d60a4c1f891f10de61bfc3b8816b0d4e1d1404b40cb8126187c2aa921101c2024c03f8099001606ec30f85c31f0a218c4328867216e20bc7e4885b0a1a2a7c2ad80e5237a29b45228a7f08d61dc42f285f50a324ccc0bb8579178e032a070c093027601fc04c8219242218dc070915708964c5a070c50901be024c7c28863216e21947e4921110ce216c84085c300fe131c04c861f0a1a24a48de8a6d148a29fc23587710eea17d43a287430db2200407086ef0af61cb433d89768197212c517409380fe026410c800b0c7e03a41358013004a09a4466903903460294796877a80ff026410c800b0c7a187c07b807f0126176c065833d0c8e219441792110e9a18d476184f3020e0394088c519090e1c6c2c741078126484431a800b109e026488580f700fe032c19e81070b96187c323886710b621948408863216e248c53584e1145a044453e846b23ae1dc437785f5295a0822088c5db037642bc8c79361080604e496193cc820f187c19e864710ce216c432800b0bb615b410c81bb0c7a247c48d8a95242203940e9874d109e1bbc388870b1d8629a428185cd0ce6475c7658a7a819715b427e94492421024e04c800b01ee06ec30f84210c8a06cc963845b0126039428d409381ee02640058421020e0cf40d9918f03764b1c22d80930c3e191443787a510ce216c4329081154224844928a7d218a4d7c2fa87450e861b64070919d145a0cb404181d501c658f408881131f7e1ae40bd944e8127026400581bb03664b1c22d918f01ee041c19e92110eaa187c210864510de1e94432882f2102218c8a581cb232e2a6448c891d152a29ec07290c526be17d42f887450e864a4c36c80e126661464340818702f621cc32a885711121fcc3c786cd068a0bccb1e80cb03aa016404941b381ee041c19e80992422187c210864510ce216c4328fc9021a06cc0ea8e3f154246f45358a4514fa46741968a2c8367043471f8a948217061c4794107813203dc03f92110e9a04ec10c863709fa20842d6889922ae112c91f87fd0a9101fe07b861f00fe143431e81b301ee04ec04c82e124221d3431a800b0bb6227410c8ec309e6213c30f864710ce216c432882f152e2a7c53685cb01ca041c28c8cc10dde04e4398872d09aa042a03fc0f70c3e143407b813b05c248440d980990016213c30f864710ce216c432908103762a5c53685cb00fe463c9638a7f08b6475c86286ef0bea2064104d581010501fe005884f14da24ac10c874d0c7a3b0c28084ff0ff618d42ed856d0c3e191c433885b00fe04ec086827f1df6075440c86ef0e221c2c8eb86730e4e29fa0eac61f174e020a0d9c0f70366187c28641b38842187c07b8555036604ec17092110c8e21944178863216e026454b8455153e061c072848914da3dfc52285f121f629fa0d9c0f70c3e143430f80f702760b8432388651f92026490891bd0eaa21bc3d2886710b624b44948a9714da0294522880114fe1bbc8ce846b24d215ec35c872d145e4d7c86281850916))) (q (ReplayFast.packedGroup 6 0x1ae61b0802081ef1ae448a80f68d73363c6c883631b15042e01386b9146628c40858a2a8d73009c51980df2876280a358c50b22551a9e3528b4d17660dac5c646a58d4a2d245b146a586c60dc45ce469f88de26f234ec69d1a160dac679469d86c60dc467d41738ade05ca340c6811db20d8c766468186e20dac7644667861a3fea32ac30d058e2bf2329c6530caa3bf41b68f3a8ccb029469146558ca60dcc1b28f0e8ca7372c6d883671b7119461b883751b710fe61fc8d9a8c8f0c4c73343f99b4a0be465243139d3e0be466c41958c8e23f40ca88d507f2236c005938511c90656323819511ca19444a0864711fa236c47a91231266219484086530dde0c4a329d5b70f8d0c4e47286470c7e4bc448288db2246219c42d88631fd223f447a89330b9a0994012826704d61cc41f383f70ca623ac22d853b05ae420ca7f8d25064a0c4a328c8fd232a191a324c26904d60864796464791b624ec32388fd27de1de44a0464784d209ac49d802708b610ec232890c8c8b206404146438bfe4e522f6c48304d24c922f2d07529de1bac3b645c584b22c222abc4d118e90c4e6f48de706c63732184c3130611154627f85228a9711bc50645078ed24e2a1fad2dd07550f7e0bb85c487774b6c6ec42419f324a220a3c24d028e09042b541118802065c2ed8cbf21d20eac088944b202d0d5627184e50b7d0cbe6b28d6f0e5635d2196c711093e1a42123c93b032b002c46d417587960f1421d410784d24d1204ec015037e176c2b686650cce1c9c04e92430c0a181c0839361032a100c0ba844b05c20b94014829f048d0b8622083bf1e5905d625d8174832b027425d81950bee05d414d80af05ad06560838015013a15b42ed81bf248618149b081950c0e1c9c33286630cae0cb41e88246832b12ec3938665037e29441f1829f02ea112c08941758d8e0cca083c09d09761b1c2b685db037e490c31e8477284e50da04ec663109e065404e817505c2041c1ae80e90bda491a083c32f020e05d44278635013a136439386670cca00540df85db0ada1d349b0835507a210b412383130b7e3dec80443558e9a1c9c3328113053e130c12385be85c30cbc08387270cca00540df85db0ada18f42df84c305c21d349b0847102250b8600a81bf0ada176c393863d0b7e130c0ca809d016a05d44278ecb0cc653bc1ae82e104050cbe04e81950665041e04e81950666009c0ba884f013a06542ed856d037e3b2c331844b29de0d743e380e9248e041c12c82e1877e4b020bac09d032a176c2b681bf1d961c9c3338665002a0b844e983e50c7a180c303829f026a05d41998029065e0c3c18080d6865f06540df872705c20f942b685db1d96274c2d9863d07be2d74a1385ed16690b8604e81950666176c2b681bf0e4e199c3328657002a18d4170844b061e11dc31e85bf09861da43e3850b031e0eec82942e1865e0f1c39386670cca00540df85db0ada091c2df84c305c240fc8fa847685c300540df856d0bb61c9c19783c7048e16fc26186670cca05d4014821d08ee199c3328015037e15b42ed87270b7e130c014809d109e18d426c865706aa0c4c7bd8b7d0ec20b821aac661002a06fc2ed86350606550c826898f048607b4ab2432f813a065439386650cc6195c00a81bf0bb615b41f0869f0c0e2bd41998175065b112c29e8f2c813b0cb404e84030e4e06fc14d83e114a2106c227409d832a100c39381bf05360f84528884f249a027412387c70bee176c3b0947b06133974041409d832a1994333829b0bee100c16b809d0e4e06fc1f08a51109e49342b68663002a063ca7781eb00521d3412392371612020a123c5b30d4506561988247109e18d426c81bf0bb615b476587270cc200540ca87c72aca4ffc184876106aa16cc35086350ada0cbc5c18e5d07ea27444ea89cd0aa23b921aac1bf0b7e180c4c7430982be05748ea4195831e091c427863509b2198432b80150ada0cbc0ca84a90106142c3b0830915ce03cc5bc8b52861354a41aa42e18952142a123c6350cae00543b487c70a16063c82981958e4e199c33286ab00520a7ca90412b8256392c18f8d4482570c9418c8d4681ab0c2497c401585c206fc2b685db048e1c9c7658661109e004c00a86350a4a1b0c9e181950256100c3e3870b0bca155c63f800f0ff6141c31a856d06261d84178861501aa152a170c56d0bb606fc0078013002a1fec31a86c32786065409587c70e1617942ab8507048e524400692050c2a0b842a2815913910b862b685db001a18d40ca87c7109e155c009812b0e16005433993c30bca1ac417081bf0a4a100c1238c7f001e1fec1798f9d0eaa0cbc3bc81332822190c63e8f631d263fe47b2464397ea3a0c33e8b2b0fba1e343668f4a85c315b442785db037e18d429293c30806091c63f8f9d05c211a69f88469112e309a170c56d0bb606fc0078013002a1fec31a86c32786065409587c70e1617942ab850724ca14942018247292200444278643049e093463f82e10c6a15b477693cb0c2a086411d951885c30b848d046438c6a06fca4885ed065e155a283c5070ce61afc18945ed8ef209622abc5e50c6a49940df85db0a4a100c9e186c31f3a1fec4278779010640f42f689c3146628b451580eb0aae343a2f6d02b04de308c74185ed09ae2a522f6ccd11d0e144c74145e5832a) (q (ReplayFast.packedGroup 6 0x1d3431b82f30a6a13ec27f90e10d620c3c2aa8caf0d2219ca187c3612ba10c06214891883e703c4739872b1cdd03c61f3830f0d3a50240368f390d060d8c1b88d9d0d4a0c0424180c101e2358c0f98c55057224bc3e987dd20261e34af58f930822114a0f9d38700ca055c021836306e2535ca1f81e103e6131c1dc8ea7138a24ca078cf3906c60dc407882bb126503c60788f0a861f5024187806d86e20d8ca0483e7127e01242568d630d4a1164227874d1e720bdc766876b019210a402f880b1e223c2462a806d1e15236631a88d8927f0d8c1b883e70d3a0bec787493992720dc41b18b9e92732d941b38b4a8d3b1a7449c4117976a0dac5a7406b80d6045c059406b80ca01aa49ec20b0c3e580407d4939999a0d9c66c40bd89a200e433d80bc83d707ac12d40bd8a2202f249bc47107c924ce1b183711e1924a62328964924b11942a5410b81f6042c4e1492393f6417c6cc454d9c42153470447a583da095a1b4c3691d2e39b41b68da286d31e9478583691b8d1e961b583751b5d16d63058b990889037e07d943b01bd03de20e905881ab0cc40528195061e113c22c88a12cea18dc02b8307019210a420e842301ee202c2da94810f4a035407d80a5040e4e3c5888b37165d16d6166830f089e108c20e842901921164b3a8637014a102c2da80f307ca16c42db8206913b2fec60f40f7861e03ec02b80f70846227247bced51e660be4682451d86e623da229c75508a503ee05280fb004e1472490c18121563f0483840fb814a03ec4b089250996248c225800b0c3e448c071892110ca082c8ef40fb9246002c49080a501f6267453940fb924a112c052892300162484105912310c621947f490812b1629ac07d8d4114d924964948924925b002c4eb4929814a299c0528927a3ee275a492c9210016248e05289d692430294503491f8cee1a6415b86ae923b25fc4eb83eb13c10bbe17782190fe5117622e8a909233081c45749179e5a110423893fc90bb27fc4c1885d13b124563da824292234dd40e18474921f198427f87a2838b0714aca480393c225fc4eb880313c507161988841038a243c6a19618921f0cc4366c8410a4d0716198884104ca07140e086cc86a349bc1a886729147188c4fa480dac862a4a3fbc18d28c90e7e1cf940524cd132633d84d10d2a13222cdc67b09aa10d207dc0a5032a13f44518637131e113c2cd80fb0e9a15cc3fb47338c664fe427e939127f618ec3a887330a6a564a179c2f31019202e179880a921b0bcc52c490b85e6297a332c2f30cc9087617993d281070874041453785e614da088c2f30221041e0838082900b201404141138226020a00ec01d01050886179822089f70bcc27d490985e64bda081c2f30205077617981dc8f831f04041490785e642fa482c2f31609240e17993e48b7b0bcc2de490185e62bf2150c2f3054123fe179949e81a30bcc06845f785e617da47ec2f324b51d4e17987528d831b0404148fba95a020a35dc6bb010523e6a5b80828cdb19b404148f3944a020a3edc7db010514f629e808291d326fc04148b5916a020a470c2f32a5123761798d0891b30bcc77348d185e63d9a464c2f316f522f617990a091630bcc99348af85e62e0a454c2f31a69228ea83808291430bcc697435785e60d5a44ec2f3168d226e17991808f2b0bcc3ca45b585e616d244bc2f31dfd22461798e18910f0bcc7f844ad85e612b243dc2f3282d017e179805e820b0bcc082487985e6448243ac2f312cd1ece3d9808290e70bcca31487185e62922437c2f326c921ae179932290d30bcca28486185e64d9a429c2f32499212e17990ea90930bcc639484585e630e2420c2f31ff520f61798ff490670bcc7f7483185e62182411c2f31479207e1798c4e90330bcc7bc42818502020a185c30b0105112e2258082861b0c34041430f861e020a07fc0ff01050c16182808285ff0bfc04143038606020a173c2e701050c06180808281f303e4041427b84f6020a144c2f305110a2e179828a850f0bcc143433385e60cca174c2f305d10426179810885df0bcc17742838506020a22cc2f308b1113e179844e86570cac04142e585ca020a1f8c8a9246250540bb88ad07e11e7e3cf8082902f071c921480da4b6018c69486331ef5202e0ae81dc90133c643958f4e8d03169c2dd85b9126115ae07d856a89071a0472c8e6706ce396a0a3c483028d14d62418534820f120c083407f890601fa402c48316f9200624193cc8133120c04c41138906044a20bc483082d166e241859a8ffb120c48047fb8906228a3fbc4831a051fce2418e708fe3120c8b647ed890652123f1c48311791f6e24192e68f8b120c9a147c389064cda29ec4830a790836241820c8247120c09147bd89061f8a3dbc4832a8d1ed624192848f67120ca0145978906165a3d6c48329c91eae24195c48f4f120ca9c446d890611b23d2c48322e5049e24181268393120c0e447a389064b7a3ccc483207d1e3e24193a28ad7120c2b544f1890613c23c3c48324091dfe24191548edf120c8c844dd890613723b2c48320391d462418fd48e6f120c4504673890619ca014c48300511cce24186330ada552238dc6250f31188e31194248dff331487f889319051bce2d185b104091b5615e8dd28b3b120c0ae80fb0b391b362418b408d8f066c0cf80511eed) (ReplayFast.packedGroup 6 0x12540a58a68820f009c08387eb0d16115ca8b4107804e3c7477c819f02e24eba042c779074a009c20795d107ba121c0428495033e1c7478e808b13be428c4ed408b8e3a067c03d9487020d0216aca84a107ea02144a5808b1289128631f8020810b565404283f5804e565405c840f2ba2315a1eec027074a56541ee80b9081e5744284863f00423c5473a8f1318ae1a2441d894b09a633521eec62f0a461824aca86390bba08c21d2d02105ca1f04aca910d0a4d0b96810821d0a4d016e02d819480073abc66d8d531d5a3ac40018eb285534d5c6184235800a2ef417b8b50846313ac273913d0b723e0a112c62f10e2148c11280c9045b0134080422590e2479a093c779024d066655085591531052655285591539049e31f816b00aa521c38e8149024d041e20795d1020d052602a801d049e067c32580270c72052417f9387081e574478e89d7060648fca758d0a829321c42a085450b5a13044e48536824f015401394870e3a38ba083cdbb1e3a05244eb407f8042275a02ac01d004e18e431f856d0c5a175c3bc8fed049e01fc9e78107106a049c0cc81c70b7e1c9411289f714aa0bb4178918f02724e1c9d580550fd63eccae883c5039e27b44f589c30d5a3c9a0ccc779003a049c08388351fda093c01393ad0a8e04e4aa1416b839e253a09cc5410a8e08fc8f24127820e20d42eb862d003a01fc9e78fed049e1de42b680270c7209a40cc8547019e04b44e495430a6e08f411f876f0f4e049c31391e526ea2f149cf838920ce200424e8047270e05ac11682b30d5a268409c8a7a845b270c5158a2d130e2d1489941998bae18b41348abd03220664400854682d725cc4b1895502d6251a083c5d70c5a007403f8fed049e1de413485bb0b72130425c84bf020e183c43886bf0a7e141482692c7231e10b4154822d0ede422455e8672845b478c20593870c7e08d436f82e5039e270a083c4bf097213042dc85bb0bae18b400e807f279e3fb412787790ada009c31c863f04d2041c11682190866185412586bd103e1d3c21c82ff270e3f5c05c8937081a1374895822504623be43f5872b046a0b942358a2685cb1ab41594235839e27aa118ca1f1caa2982116c2f10d7a290c2a2410784d2003c00f80cf283101fe316826909fa148c9fc93fb09421c8c03f86bd0ea20bac3e082f0803b007427e8107002e5262083c4fd256e151200ec779045a00744f88a15241a2aba00ec779074a24bc134801d13ea26dc4a7858f2aa61cec08a88ad1f3642cc0d3859913c202644eb86fd07ba52849c389c28133522c31685df032e2af420087f10a4900763168779074a24bc2ef80270c7e291c00e8a1912a608c439d81cf032e46e455e8bc50dde1c3c2438ab516762834172859f020e22fc25f93fb105e13cc2a385192a0a3ecc49f401d84161de4523862d0ada0e94497863904d208d44b9846f24561ebc39d93ef1192258c4b295a112c213cc0df840126c20b9404c8433003908d63bc8a47074a0454072820b2aa6591c1d3846f0f361eec41687d1239e231c0bb8771178a17c424385190ab208d21d2ca1113da2a9432e896a845b15d41d2892f0bbe1de42e3822d143227d45528973148e082c0728e8f2c8e29cc3e487cd21023f243d091cf02ee25242bd86ef07ea201c54e43f58bbe3ecc7d781f507e925262438faf252d08b649785df004e0ecc116873b0df6171c4db82311f8a2ad45038a0d0b3e250e3ae88be8b3f292c9418a0b08b610041a391ec845b1cec37d857501fa171caa983a71f36210c2f9820b0b3e15ec4f6822d090e3ebc4f543b38e7625ac4a9894f2a4a082ca5c43a5925e177c3bc8fed0c9e17f41d983a512e6254c4b7846f10a10ece2dd81bd256e15221d2cfed0ef20e944f88a150cba2aba1d2c92f0bbe193c2fe8779074a28644fa8aa50416039408a8e8f0766220c5398a9d12862a4a1d2c3a5142219744f643a58df6171c49785df0c9e17f41d289b704623f141d98ab5140e283c5068943a6223ecc05392b500ca17b21d2c6fb0b8e250c2c7873b074a21424a1c20b01ca4a9c1d9817712864af495b92b4925f252412a8779270e0c8412a8fed12ae2534067948d20d254147d984a7125e1bec4ae8a1113da42444d1495d927e2b624a6c97312a6253c4a3846f030242ea4a4c2551292033c190494990e252624a1c65d13d524fe2ac893393d61974507492f953a2a9494b8973146a43c463c49199fb603a4a0c46c58d66143c36248d990e21512292c1970a4a539a428d66922d642ea313c7a70e2e1f12116c5d10e76189c2b39217108642dc4289145045a4a0a464c73b250645bcaa088be9097103c1a3840c8fa728ac2ac8a2c8e5733fc62c8f2125f63c7a358c00b13851a96062806f00511a763cc84428d232e6c1b28b208d0716a489245558b4644da29ac219089d13ee1a384010741114e1f684288857236446442f385e659d2214ca8300162782177c2591bc503c64b8800b129d0126a04844f03e60d9c0789409004e0d842148049215e44aa024d409004e096c22c83e71b3a0d840cf874d01e207cc1b3842904323b0c31a89f700921a94177831302b2399c20e922508550bbea0483e71b3a13fc1b38361032a0c4c29381591cce014420e82ee8853095c6f1404987ce3674352940906c2065402484591096113c52a819f283a))))) (q (q (q (ReplayFast.packedGroup 6 0x9654b80871349001e0098275196a000c017813b004e001c2428141270e0894137401384ea32d4001813b004e02e496d80b305a64e1c2de82250611001e017813b004e001c9c382251b5a31b45f882c7064a30d2003c275005e22ec001864d196a18bc00384610026154c41389a48027427454b400787ba1182001c5dd0006003c009400384ea00bc001813b0666177422a862f004a018402d89031f5a1de465a80270c72040428082170a4658dc24b93db000e08d408280850e3a052c7ca81411b5a0b5408c885c810b1de419482d507fe4dbc2dd84bb0e6e1d4423a400784ea1de465a8003027600bc19985dd08aa18bc012806102021404b1b93db0a46125c10b805b12063eb4013863905a221ec9b78007097604143a8875329aa33e419740618ef2009c8568527205e0c2488a84970932099443d828f00524dbc1cf85b909760d4202dc0030bba04ec02d85010026040202dc003005e3eb413a8779196a08ac31785090c7e148cb1b848700f600840308181043d0096438852927ea3f62001c77904ea32d49c380850f821774017813b0c72004c001918f038e02ec0c88025061a0f9c02d40bb8ada4b8424a8230804b09d400181c7005e463c2ee87c100261de465a9387010a04ec31c8191061a3f6402d81ad025608c405d8497004a19c438c819d075104ae2d685710682139c1d484970e3102ee7d6813b102e08c424b80bb01620a94014926702ee255c095897f24ea27d2095c957047611a461f84a1038614c418c812b06360af46af423b95de28d437c8986838711a461f84a10a6204ac5f682bd1aad02ee76d80bb07521c9438c41ad838e09ac1df83c50fe606b439b405b80b6070c19483a1092e0d24a9d41c386823b6c92893d90d0213ba0c8c0270c72479c293902f0c1213fc82683090902447c1a58725072a24c2001c5dd0f82004c3bc8275196a4e1c042802f1f5a04ec284840d073a064400c801b097a4f142739439092a125c76d8329221a479c30480bb1c72255c00181c30476122c250423b805e3eb43bc8a2f15de04646b441c3932e466c54240039386278414980028027004c00883ba83234e1c13a8779196a0e7420680850f8200bc2ee813b0c5e18e405884eb09de55b424384970b7616e42d684bb00b61cdc014823b08ea24443f1817718b61bbc4ab90a324e218944fa414580f627a2017c381270e0e043e08275047e08e411e8cb5027618e4042802f050603fc1868fd90c9a0ed424281450ada0ee480784bf11d61184400812d149a06443d3926703860dfc1ce898d18b112fe61f84bf184a31d426dc2b1186d12fe191831d185d0ed69808f4509dd051613a813b0ef232d41c0802f050603fc7ec830d01b2021411f8239021a12140a283b5097e3aa41ee8468897f18bc3bc80270abe44fca78865f08760d344004461945e154c51543dd84ea1de465a84610aa60f74250895688c309d43bc8cb5153a0f744ab84611341128655589a508c30fec8cd43b58f3a3f244e1807b146a45944c3402fa5b600ba141d02f04ea08e409d862f0506177413f84ee85070e0413a8cb5047e0ed42938239047a121480a91e70bae09d465a80850506099427f8609205e04ec317863905fe0ee413f8c0708c249dc393867288c310341ce8c4118660c5462c43b5a3ce13fc317923f04ea32d404287c10276009c18482692b4a0bc48f2834710960ed42428cb5010a0d84284839d18c22f6c6108c5f006e13b21dac5dd1bb10e0613a8cb5027618bc013846110d60e0401786cd076a0c2425082690cc219a426d44a190d6212418443b5827621ac294900509fe0ed4242c13b05510ed61768c42870304ec13a846110d608e411f83b5070218bc013864d0a4e14a4280887102660c2422a9014843f038c10f8fc1241101864bf89a511a6235c03089aa88c30e0409d8e2487bb27bc2a989ea876b0e0409d8e250ada04ec31780270c7221ac1da861509fe0f742208309117a210468682c71746038c66e831519cd0f762b68639115d0ed609d886b205d0e0627e813b0c5e0e04242838d809a148a1c0c4fd0c5e21ac2944275870204ec510420f89fa1f04a4c41cd8bba3eb425c84ef23761212035c4fd0c5e01aa0c2c73b0ba607320bdc361039d018637d85c70aea159c39d862b01c61c6c476884d211e09d43ac88ad116e22cc0bb818502f60f9c2f9820f216e471c964857b0dae1b4c33d806112ee1b7437083350719018641b9147255a01841da87810f150e9603d82551fd90e063bc838114360e941c0877914310e963bc8aab048311bc36d82410ee90e0609d8be7074a0e041ee865d13de163c39d84578ee21b6c12043f5813e4b6c01443dd8bbe43f43bc88111426239486b8461117e19bc8548876870324cc09d8be707020f7409a80270aa635b21eec65d14250e064f5838113dd0e9609d877904aa3fb492483a5270e089402b895717ce0e4437d89210b1e228a1d2c255249202e409a8be705522fa2137cd5b1ae635c417b8d4b058e0c646aa414b9ab6052c6b882f71a95052e169828f09d5041e03b802881173dec4584085804e0e9404284a1011625ec4e083fb081e39d480d8f171e323adc17d8b6d19f9022e2508085074a009cae8840f1cea09bc4e14085874a18bc3bc80270c7e5654ae8840f010a149c91f810702d6275c045899114da) (q (ReplayFast.packedGroup 6 0x2b7c5608b171756145426a8183135905a60b483eb07220c4456e439186ca0ec458943118ada0e0480a8b95157e2e5c28a84d5135905a62b68381202a05a4188818306ca514c5ca43118ada0e0480a8b1d163e2adc28a84d5150d05a62b68381202a2bb4566818328a503ae2aa85af0b620f845b48b9117420ec413c856d070240544be899b28a603ac5764077861a012c132860d0c1615cc2d685b100c6110c1c9900d01921964014887b095a01da066c30d02d2018c4308bc1007a03345d04297807a0a5a0b4c30d009615b41c0901506220cfc4438168862303540b44107861a012c132900d019221b4434865910f6041a06ac03d004e0c442d280d50aaa0ff20b4c30d009600f42b68381202a16bc2d88ba10f2e2ee45c88bbb0d1a534ca85886f0caa3e1c561827907c22da426a83b1133100f61c882d106220c3402584ad177a0e4418682d100960a2c32c8311043a0dec1c9890d000a1e54a69856d070240543cb8bc117222c645dd8b0b02d22ee4213803d0396409c561403d88fa00f4248847f10250e4e306860b01e6110a1c8c2d107260eec07d830b1f12169447f83dd0722115c07d85710ae616b42d785b10b460e942e4841b06b60f040028ae9062a2b521c8c56d070240542b8857317960e44564833f179e0d6c1e084d516de0adc51c445787760b441c9830b050e003caf6865905f20bb400243dd91fe03ec2b8857306ba329c1c883a505f200121ddc3930ada15cc1dd959b07b90eee2b8856d07750e4e0528393072a0f762fd856d07024054304852b07b90e0622b83810ada4b7430485fb0cce14a2203c5ad0b5e101a22bc5ad0b460b4c2774447814a21e418544338006096a203c6a312b50f765de856d07ba1e5c55043dd95ca14545dc43bb8d1a1c7a1dac41b0add0e965668b0106da2b721c8cb2117aa0db45cd43818b5a168c2734351860a111c0b88ef900290d2e7348b4b03e50cbe6648cb106d632da194d34b00290c9e1d48e8b00290c161d58f1d00290b8601381b10d3d0a6e6fe8e33063e34ea141cd8d0ec909d603c8513028631a44ba426f9e320be467e414d829a37cc18a8e0484a3015ca67423b9f0602c2083c5b10b5a15cc0834231a00235c2117cf4f18d60afc78c422d8bf2529c0228308845721c421981b390e221cc80382e880ff0a1c14480110365005603f8015125a281a00ac015024711bc1154015845a258400a8a71024629cc1178a0721ee4bd4b378a6f14da1b6c012912b03a508be0918a730e76005453889d708de082c5278991035645ba091c48d002b275c1168961032a002c503929f133a082c4c88a73045e29bc978895f14c229b49b0801502465062117c9d70016281c237822d133a29cc3a6820b01f63e1443188651fd23f248418d41021a29b47ed88bb174a151453585fd224d08b603f8a67125a249c503422baaa6218c8e685e90bce359a112c6ef11f5087e0019674842f17343fc420f8ada176476587fb1f5d076624a90e5034a407c38584ff0ce5073632c890e838716cc34041af8e9a0b820d6c0330b3506a60528406834f06543c7415182a21e1201fc03f2b05064613386a4830b199418240838896020a049c4050125052e0d48194825716840ca411184d61b9c33940bb8c5a2852059c78901f502161ff88f880d70a6c4fe406188e217ba02dc11f08ad00be2ff8f74804b177c12781bb2082116c428401390a2116c8ff4003804a000c4a7802f0e76009400981cb000618bc3bc863f25aa25bc1d2816b2726016c27e896d00c22594a5a90b712524a0a030c5d70f8a258c040822e80b7000c01287790c5e004c01792d512de18fc0b593930bae072c1d2805b2c8625943e2946712c5016e00180250c5e004c01792d512de175cb1b8969104e4e1c4aa402f804a000c3bc8972804b004c0e5862f0ef2009401789f500b6255c0c0862508de143406c820b12be5224555884309fa296a02dc779005e004c01289f504162504a478a930e660c9a017c013039600bc4ab92d5002600940d5873b0456016c4f581cd10a9016e0d591172b3900be01280130356467c39d802f11b6278c3998854805f00948f78012804b18bc00981cb0ef218e431f802512ae15b42eb90f7136e23940e793930662280c1fd8827141e1f9c7c6849521ca069c50585510e1e490c33940258026175431787790ace00944fa8a190302565c97a9595153a2aac258802f150a0fcc0d791630e7e1ec442181d909aa4822017d66f1019009631780130c72009401782510432565487e85a30b563e3ca23845b0a6e015c311402fa5aa26da012c62f00260094acb89b70c822832012d2d5030a27aa009c0030ef2004c65a89471356235412890f712fe43f44d385ab0df6423c22d82450ad642b2009c0130ef212dc00187790c7e4ffc4a9894f02d625cc91589632c0e1bbc37d811112dd004e0018013004a4ffc4a9894f0416257c107896c804b004c001862f130a251cad3897f247e082c2b04013800632d4aca894680071de413a8cb5000643f492485ab002626ac4bf802f004a267a017cfed199e269a012d447021a51641c84013800649247f6877904ea32d44ab8013153a4b544f540139fda255c924813b004e021c7138c130aa601ac4f792d51555001e1168522800700bc45d800304ea32d40138013000e319c01281191ad9) (ReplayFast.packedGroup 6 0x3c44a3877902d5026604c877901e102664a7809912de03c4005897302f625840138025128e0604990919b2176258c1f3845b231e0d1c2f79097230e47942a08dd48133253c00580f101320ce44b280212396251c238918f0432175c316856d0c7a17bc1a387c5019e081c38b89131d8e255424d85328133258c078877901310ce6078894f09261de40b58947049e483a04cc0f11fda093c4a389730bae18b4a33405b80b6253c4b9807d000602644b183391fda25ba19cc0250671026603e863f129e25cc0bd8961241e472c1d9896e80b718fc4a7897302f6258439d88cd049e254c9158963037e000c1d9846f00b625bc04c896c82d710440b588bf210242dc4a7821112e652d458d896e8447254c4a3894f04464a7c4b84223929e082c0d58779236a25ca0b5c92922bd01f6111896312ca25cc3a0894f042201f44b880f104b24634ac892c5241e258203ec965129e088c4b1807d0676254c0df89730c560844466800312d605ac04c896d09ea119c464416b8c7e05aa19dc24f1fd901f631f822312c6253c4b9896512de05ac706807d08022ddc233422392ca25cc3a0894f067a088c19d896f2c2e41ec476817707ce22b43688fe908be254a111c973129e251c1f98223233625ba111c94712e60cf44a7862b0422088c1c2433d92e203c48658952867725944b9894f1fda093c4a9935508bd0ce69158952862b18a40728c15014605dc416930a8623011492c42f98bbe10f2073cbd301cd0b7e5068a2912ca2a244558a8c85bb27d451d89ed01fa4f1a082c5e109d613bc2d98104857f01dc1d08014834f1b940d382b5813a1c7a157ca950a9e2a5a14bd175154509e654f92351555039e4a780e713d909d620083a2825310241a881290029030606080f084df09bc75182af189109be15e82b1185d09861308ebb055e31d2130c2bd09b506c60d88e8c84bf097c63282751e8d097e97d851118de2ffc2bc8aa084a30adc6e641b19ca20adc61241a19d123d420c1c25907d105fe12d83e882fb1f4c4aa41698746005209ec3f707da289a083cc09057e3772077c0db04b103ae02b8e0515660c7c69f40db8d6228ca06ac33d15f1033624989f32b1a27b2060d5e50aba427a047c2b5057e3072046cb7f11ee030404686cf0b4a33f417c8ece811b030406d8b7f0066135404680cd05f2123c750881d1d9e0b1c3c980a501f6225c1448da90cae3f5c6ac813d00b203bc0bf808e819b336c1638cfd014a0a246ca8286811b030406d803308fa19dc5bf825f0d3201740668a77075a023467286b7062a0b7467e8cff01f620cc06a8cf2811b030406d82b705f2023456b8ed281b72dfc06d82f91da2111c76740db96fe3404672844704dd03363f2880f09aa247a060cb7f1dae341c13080c11e3203ec2d284470d9e3ca426a802d08fa19ec0668f3b1f12218415582c71b723ac402e80eb0fc2036c40a817d092103ae02e869904c229dc1d682df10463bf406ac3390676497a066cf19088e3ca433d80fb014a1bbc066889705120a1c6dc86530cae003453a807f10260eb48118a77054a3ac2066cf1901f611f413082c71d621a6438086f50922204c16f8856811b135443e8881102a1e441a180e71c6901de6d09516807b01940144023804600f40468077004e096c8578953128e24f44a7407780ee254c0468023128e1c0c4b1408d8046253c046800b01f6254c4b9943b12de448c432908107be2162046c023232a03ea01ec965007a01de01380f0807b119c4a987470046140c4a74023804e06c44a840058702023400282d302ba3c148864005811a012c01e807702be001401380a50046096a002c08d061a00f4002855510c20eba002c08d0682001401e856d070240545dc8ac304f22eec26a89ae80ef0234186804b007a15b42b986f3019a0684430838700ee0a5c0838056819b00f4379808d061a00142b680cd06622d6c12889a6819b00f4046830d00960014379856d134e3f64128408d800a15b41c090150ada18242fd852b154202345768afb0a1e2bca002c56d0ae6033407580cd0ada0e0480a800501aa0e243cb40d58ada0e0480a80050f2e1a347f1400582d2033401e856d070240542b885730b5e16c4052830b01aa17241da835b000a0f8c17c82c715da2b3443a8579160105a6066856d070240542b88169067e1a347f241698ada15cc075c04f070e068a066c03d019a2eb45cd80eb01f60c2c348836710c22f52075cbbd019b18242fd856d07024054066852b0c1603ac163900d000a05a40c1935d0eda2b945dc82c726ba145455286fb1781060e8068005058e05a430485fb0ada0e0480a852b007a0c440c18ae486234034163803d070208b48d2816128f9060e2b68381202a15545dc82791c8d05a607d830b112e3e2417c83a481d715b42b980eb009e05a405281a282d305a42d785b1007a0f8430485fb0ada0e0480a80cd0a562da45c88ba107622b945dc8ac30a2a2a1c26a8bba82d303ac01e85a505a64d741d740eb8c1217ec2b68381202a0334295803d01d616945dc85af0b620f84572851517422e445b483b114f903ae30485fb0ada0e0480a80cd0a5603ac1858ae5019a18242fd856d0702405429580eb061600f413c85fb0aaa18242b68381202a14ac7238bb881d700f42aa85af0b620f842b68381202a03ac07d81691752))) (q (ReplayFast.packedGroup 6 0x1b1a045c63d04b60ccc86c81bb03de0b5c03780cd273d01b629a863d089e03ec052802702be59d412d833305e601b491990d911520b5c2aa88211d5101b6002808a80bf012429a863d089e018c3b1876b0ed2017c00281f680bf1074211863d01f602943538d9d040e212412585ab00bd01262278063009e1d8c3b5876901f6009c12c815f00da01240468423017e1a9c06f40bf804e09640af80d101190126024806d009e009c12c816102be018c3b480fb014a02fc07b887901d503de07d80a505ea0dc419e837307f205c40d1805101d713ac1fb810a817f01b422780630ed203ec21180d10d4e02fa068c0a5120d02fe22787630ed61da407540498ed21dac3b18063089e009c027825902be0564036856d014a095c06880df0f8e05dc2ed80490a1601440c78195283203ac5c080bf0b1e0b8499f816281d703ec211893903ed037e07d808d0846045c0fb406d809e009c06f4063809e009c031806d01bf0cc412c406d809e01b412685350ec61da406f967501d616f487680f716ae41e206fc04f00da0934011844f03da18f403182d505a21d8c3b5876901f6041421181f705de0da40a183a480db01b422740b388ca2a42036c04f014a009c12d8159231e102a031c04f066605642278063049a463c0d4406387ce013c3b480270f4a095c3e381c101f61ae406f8298809f113c031804f000a2c92027c18508461d8c3b5876901f6013c03681f6809f061402780630ec61dac05281f7164e0cc447f406d965e2c441b68b42809f013c3b480fb00da02cc02b80c911fa22c449140b380da018c02787630ed6029402b80b308461f5c593883d02e5038e00c84cf22c101b6027876b0ed201b419982c705a21694052887901f6015c059814d0676038c35f852b01cd038e0fe80a51092113c20e83db0072264c071891c829b029440c8057029a0bb2036c063009e1d8c3b58057164a2c9c036418580ae013a059c4230309018e02782f7089e0a2402782f71c0a02cc22787630ed61da413680fb1246018c0fb8b4306d62cba144c4231c0902ce227804f05f609b43b480b280ff0b54199404f809e1d8c3b5876901f602947248b3f167a377c1ba836b1b2e383c1448b091ef613e403f8845089e160c90342898846113a03fc0a509f2142c832404f8ed61da403f804f05a23872027ce49014a21e407d837306ce365c707804f02e214e210ec05d0fbe29da0a6c9f70bee34a203fc14d00fe390a0a6c13b066501fe22780a5043a225c3b480fb0512108c03f841b06720f040a64339811a147472442898ed203ec05288dd112e0ce443c834109aa0a2433a8657050e00ac00682a5086a37ca1a0cf611b8a0db47834339991a30141b68c5283b317640ec849523b10c4e4bf800b135104c606d8d7900160a4a076c131042203b2098c131136d0bd6323833905ea0bec77b42ef913a2fec62a837517f9037e06f820b0b29070607d802706c501b60fb844e80bf07040dd8aba8093112c3b1876b01f648cc20d841d00922dfc02f833302be015a024c0fb09060d0c35380a5032a009c024833d00da0c4c177834108550d961f689e086c727c483f89f2869703ec10891f7142a3e147de91ae86770cec5c943439272045a0f9c54d067a378c1b1893903e5045e08b8b8e8683057c2ce42938526278219fd08b14590c562a78314867b0dc41b3834a86770cec67d83651a150cee1b9836d19e50a6607d8027142e26dc47a8a14819b0cec14c918f061211640ac8039021a0294013876b019a48fcb1585288677113c184433999e20bdc696410586660b44584833305a2009c22c844f0ed202fc16680fb04b607b40828369083e106c1918b80820b11643b4876b004e096c0f683330806079c168844f0e9a171401185350b820b5407d81050672002420d8ce317f605040a18c9106da328219cc0270b8a0294011844f258e04340664105804e096c0f681f903ce029491f85290c121404082841b25824b1c1ad827f0dd2584a082c0a5032a499c6ec833881d70ccc16882d508b2113c3a680fb014a009c2de96750c6e03ac31e853505e644fc58a918f21b2102c20d962706d207e419c84ef0b5a041219cc027018103ae2de825929e603aa180cf6d0dc639aa165c02901a62fca130c7110e160274339422383920f9202fc74d01f602945d78bad1cfa1da43b58f3b0ca20dac77e842302e210945bf805f08564f4428d906283ef1074211830083631bbc336416b81ca18a435a92f3091207da08ec4c307a5046e1ff835e821f308c626836b18dd01f67d185e480b709840d84039807225bc02d89710046253c03e82590c3e254c8f9896502d647342e692f110ca219c4b1908110b6483c4b0919512e618d43a6876d0dde557c39840398236258402d89711f0a21947e485c30c32232c467894f00fa061c4a98829111a15f401c8707021d046e02d89710b86186408d89632416088a08dc16b00b625c430c811b12ca47cc111411b929e016c4b88f8510ca3f2430c85c308020d1c22685931196233c005825912a60b2c0bb8829111a15f401c8685021f082c7c288631fd2186423790a7218e53fc087811d02361d143a186d912690b2e1a384010fea51f40fe82cb29c5088e03e895280b71de402d816b80fa088a04cc56d09fa4fe49fd87a280fb03c43bc816b013201f20b5c09912ca) (q (ReplayFast.packedGroup 6 0x35c400080bd2cea008c6b880011e9622ec0a0853112d902f60118091860607ca037c0231d0e01bc1844075898e2f0a037c02304d235c468980011e9604fc298806f18d63d3c05e8f47008e01d478c82bb064a3ae4167891912b101d6011804700022ef45df82d508a224644ac82b11d72334c27294a680df008c6b88f4b1a263d3c33e8695057a135c6c94059864a35c2019c3251d7100060118001038a31ac02c8f471e96134c275803302a6344c2888a948067008c019833100de3d44152866100b23d3c7a38f4b027635c429880bd1a260c7c0798ee280df008c0e28c6b00b23d1c7a584d3006601bc6b8807509d63d442a38531152d016601181c518d600cc19880010276056c7a795950cce054c7438d711e9600c415e867d00b2135c0488793101e1abc34988d1054907ce18f8ee282b7008c7a7802300660cc40ad8d712b2a210444d830882b7008c0e28c6b1e96135c689802d066204ec02c959510823a1c15e867d0122370c7a8403380463ae40198c6b02ae35c41928f508067008c01982b71e9d00ce01183310066056c7a784d71e9500ce0118033006200b47a38e870cce344a0adc02300ba0cc409d80910f26203c7a781ad06f210d410e8f471d0e19e402990211ea60e545b394c68003008c10381c518d6056c7438f4b000604ec7a88f4f0d2a135c15e867d03e61abc0e58000840f008c0ad8e87038a31ac00183311e9e0af406d41c580460584715415bab2a008c0e28f4b0006142409d815b18d60cc417288411e8e149c01984d3120207cc7a786570cea072c21a92151d7208bc20082a282b70714001815b015207ca0adc02302b61b320f9c02316d5060e44689c682ff008c780411b804638a2075c0230e09034e0de8f8304050046011810f209e008c00896750006043c82e825b037618f41998235114203ac0268521020221ac0638f7b0496046c193843101a5046e011801101d60134b3a8003021e417443582311f2a07ac6d6814101e103ae00896750c86008c00880eb2ce9043e01180112cea032440f80eba3520356001877a81a7008c19383050dd6046c1ae401180460c2457380110ef23e5c049c00310e2013c02a92b30a8a00e40a481990df601b4434845b00a101b684782dc809f000c027405190e200742a08545043216ec2d685370c960912027c02301ce09e436d8d148023008c184887115ce0044027805105d221a443980d30ef63b0c9ed9079030501460118011009e01b4028837d061210dc0b88871066605fc0c181bb012641e40f984171baa019416b405180460c24027806d086e10e4008817110e22b9c3bd91a91d86068c7cb8051008613ac06a803880db008c8b48fa30ef5013e0118333061203ac174842d02d240f403f82ed0cb2207c0088ae702fe06a420280150ef6043c8d4806d26c63e5c275804f09ae25a2075c02300220ccc18480d3019e03ac1038169209205fc0c1962703d60b5a103c3ff080627da075c023003e003c008833315ce0c2407581690ef601b40bf84050345040e01183e881d710b4b1182ea8023008c182807f06660c9c184887115ce05fc0c181bb080a100c00a885306ae2e6421c8437258e185406788490206196400892c123623e5c3bd90ed27ce1f1c075416980463be40b441f7854e13f409a40eb8046097c0758d1683e709a42a09419098217b20f6c023209d0706011967c836f176c3618596835307b412d419b89e2090c1e48474830b09bc6e74027804e06120c7ce771d560ac479141858566061481d8c20830b0af465441739c361b546084107820e374a0a6c19b0a36068a01ec041018a00f208bc15d0665042e4f681b713e10416331865b0f0e46a207dc5a9263903dea24825481d733441ba8caa81bf007c43881b3103e086c30a40d19412033667b800b08ba10a205fc0a5050a3d5426a8f58814b029463884d71ead02962698556811f0d34014408b8e161c44339406d8ada18d41154063a5ba492480a405fa70e103a027c32f0286303c604836b1835012639d87471525009e15982bb011d008e2658023014a124c02f804f00460124185876901f6029401393872b2a270c207825b0d5222141e881f280bf0124027844b014a017c401404f804602942498049270e009c011804900c610a407d844b13c60cdc02789c313c633dc88e88c105260eda031c02303760124013804f089602940ca80fb00be27cc4f185cd00c6270caca80f1174646248c586ad118227ac42d915313e215a410789ed28d627ba031c049270d013e011804901f6009c1fb938701b5008e0118049004e095c22580fb014a4e1c23b840f061e249470a4023809e012401389f3136e5654091802280bf0294249804908960294027802100be018a027c04908961da407d804f014a008430f8049089603b48ad404f82ee061c3e3804e80c7267c8fb898480bf03ec0528493103624f4506404f814a009c4f88a8f155a124c1a5404980c6013c3b1876b0ed20294227804900be01b4046808b02b209348c7912a81171da402780630092017c3b5876300da022c2d2808d0a6a113c07d80a5004e096c19985f7058e02fc238849306c902fe0dd80fb014a009c22295af040614b4229408b811a14d422780fb014a009c17a8371067a0dcc20d83f902e2349405f833301160b5c06685b4817f0564126824b0b56) (ReplayFast.packedGroup 6 0x4c47598ea1063e354a038c0230e9a017c10d8441032a0c2407f80190d3a191403795a718ee10cc01180c280bf008c32286ef00de0c24ad3807101d2041412a805f1906275c4c8896100f642445034105804603a4322807106120654402806f01fe03e4ad38105020e3e0408e85df04b2350c01181af0185047601181bd1a8606bc10080032835041e01181bd18c64af42f09051035e05d4a179514820b008c32280710e9a0412074c0230c8a01c43a680e9020b11e4b2240e980460c240ca864500de01c43a680e924de0982079c0231d06008c7a440e98046569c12a801500be320a061cc83002901c6011874d0432245a037c023061203fc03780c30c7a01c40ca81a320c655840748645043207347968261112503a601180c300e20c240378003012203fc0d190630bb60cb40ca9561270e03a406d83f701e618f406694e9081211d40c740e980460cb40ca91a9020a04a404e803680e3000c01180c300de0c240748247004646a432192030c8a03fc07c95a70f6a201408381a903360df4122807108ea09d481985830339041e0118805029a03e407f87b52352190c3a4874b0c16480c32293870c7a569c0b48709020e127c2c187db023a1d92083d5b301b6056cb13824b03d60f4401340e980460e2c1cb8715061203fc03786ef270e030c0bb80f901b203a4402814d020e002c0c1802301860c2407c80ff02ee01bc377871501d2008c061830900de20140a680ff00b206ec1c5839701f2569c3b0926f0f6e056c0b281eb07ea090c5e18d4282cb008c26180c3061203fc03780590376009c801829f1786350c79684750495056e754814f004d053627e84c1025a1522083caad13e62aa431285c70db64ba422640e9803624ec005888d11bd0316011845b08762822061c023061201bc06188052b4e000c12c80ff0c6e0314074810700b20e5cafc8bc2820f008c31b806f0612569c0018259018a03a428f9387018603e48d48645020a1d2c23b82a70a8a04bc08384130a960a6a083c0230612569c28f80f9054e151407f837d06b202f43b28497022e08b408382b90576305a097c47729f22f9c69d411797ce295a074c023002a410c03e934a818b008c9c380c30612569c001825900de03fc07c80c50346418c00a814d065a03a4079c261034e49ba074c02308121bfa062c02311324e1c12c86431a8646a4231847700b241d420987ab05bd030e061802304ce006c18495a7000609649c388eb227a07c444240c380460654133826b00360c24ad3800304b201bc07f80f90a121d540358645099a01641cb8ff708f101be001806e817b387c6fc831f1a6d02464eb800b14e101be011816f02e23cb40b6857300320c2407c95a70a121d54035863d270e01bc04881332582458423a81a904b607bc49883d9004e036a048c0230c6e0c24ad387550a1203e400c817102de3cb40358573270e01bc410876102d24c040d4807f031a0ca203fc0230552304a037c01903d603a48b09301099d01ae0118259025e11dc209854b1bfa375c7188d3b0d6e030c17140598f720672020d3110efd00de3c3877a8063008c6368c6717ba1acc2c4400180463d4401b8041006200041638332806f008c75c804100020ccc011805900463d2c0358c6b00623d3c26b82d11e3201bc02080370122344c0168319043a0c8c77183b100fd02460118041006201bc0358c6b1e9e06b47a38053095901be011806b18d601047a58031028605046898d71009612b2035c041006200040354041804600c40378e2b05fe0024020406f804600c46b8831f00dd01fe79f8f03085a21a2035c2d3066500de011803100d600dc037c2ff1dc500de011803680d70aac0008332806f00dc18f8d70806f008c01b8c6b00623d3c11782b71d72403416480419dc60c7479f403780460aac0188001177a2efc0208023006e00c2020cfd700d6511201bc2ab00020ccc17f806e806701344844031804600cc74380011e9600c46358065006e0104b0782d500fe37047a7803b0cfa1a5493687dd101e1abc26384d1016a011c7a3404180460aac7438001177a2efcb078f4f05623ae41338fd7288a311c35083c7078236d43d681fb061202e46ea81d12a8500de0118e871e3200dc15d8f4e806f008c0208e87006e370401d8033006231ac78c80bd00ca3d2c0008f4f0cfa1a54aea80150fb21f741d587a9101e1abc26384d11e8e011c34584ab25de17b42ba81cb02ca0622020c0231d0e00dc6e0803b025600cc0188c6b1e3202f47a580010612010401e81651e9e19f434a95d5002a1f643ee83ab0f52203c35784c709a24b947a381cb0d1612ac2ba8188806f008c7a78023006600c46358f19017a3d2c743867d0d2a00dc3ee880f0d5e20240488f52806f008c743827304ee00dc4548d12817b008c0328e8706c21a1c1b781951b82010c0b885ed007a0c22048c023098e13445e18f468063008c743803100463d2c7a7867d0d3501be75c83191dc500c60118e8700623d2c01980011e9e19f434a82bd09ae1abc43e87d5102a57541b0833301223b8c1848319018a3ae4166806f1e3102460118f4f00022ef45df80cf109221a443886590cd2004415382190a6e1d9c39085750b0a12447a3406f86de23f46e04033804600cc6b8809100dd00ce01180bd18d601bc6b88117059e00ca05ec02300de)))) (q (q (ReplayFast.packedGroup 6 0x8c7274235804608d211cc0231b5908c60118b608273008c09c422f80463b82116c0231f2900be011802e843b008c34e421b8046406a10ac0231f2d081e01191a883f7008c86e41f9804652c20fbc023240507ce01191e483df008c81e41e780463cb20e8c0230f6507160118e8a835f008c78e41ad80463e8a0d4c0231eb5069e0118b868343008c82b419d80462b9a0cdc02316f1064601193e0831f008c9d3418980464e2a0c2c02322d1060e0118b5282eb008c68841718046345a0b7c0230ed905b60118d6c82cb008c7a6415b804631b20a7c0231ae505160118f40827b008c716412f80463342095c023061104760118c22822f008c6df411380462cca083c02308810416011843e81ff008c75a40f98046343a07bc02317b903c60118cba81df008c63340e980463552071c0231bd503860118c34819b008c60940c3804635aa060c023193102f60118442812f008c76f406f8046356a035c02317e1017e0118d3880572a6c00589ea8033002c55440078046006411a8309000600ac2c986370a121d547ca81a11dc2000433b86b30d962224445887f107e017c008905d06661d8400382ab1ef6147c364880b1e85017e0118309027605740a98dad0462135caf8402b804600ac00c8e850611016e01185868077008c713402b8046006477080230032000c82e8023032a0064008876124de00ec0d0833305563e5411a83090c6e1424003851f00b600340158db309923b74118405b80460c2431b8019046a00443b0863d1ef60402003c63d1ef6001a01dc02309fa4fec04594b08033008c9c3805f23521814305920300760064037830901fe03e4ad38003064e0c14135806b2836096c0f381f91c161fcc1dc80ef00b62e8c00580b280d7025c3da824480bf4e1c011876100760064037830901fe03e4ad3800324de01ac05e81bb018603847c8824b1176017c3068d43057e382c0fc80cd032a376406040cd8c7a1c542008ffd019a53a46ec805b11d5038601180030c6e08e413f913f029e4b04754900300be0afc0608401019a016c06d40c1802a03040bf40dd909e098420440c3837647fc1248d4301864afc7c085db03fd030e2f09301029e07fa05ec023000600ec00c830901f2569c12c809783ee025c232829a812f008c2a58e2280bf1b9c02f406b8046000c18480f92b4e096c04b81f700d622ec5b68116812f008c00183092b4e096c3b0926f0076006403780ff01f203649c48097057e104c207896515221c5400585cd296205144f3861909ed025e373809706be1e0c389828280d7008c00183092b4e096c3b0926f0076006403780ff01f214240fb88bb025e01ac3738097017a57441ce871306921d9204bc37f081d01ae011825b0eaa0afc0358413081e103400d854b0e261c34339829f00b501de1fd897e80e7195c33182b480bf0d7c3c1871306fe0a0a01fc023078e0f4415f403b8046006403783092b4e18dc001938708ee00ec00a929b0ec249bc01f80770f06494c10a913f01c6008c72780ee807f008c9c380152536065423a81c70006569c1df83c7081e499c0bf8261100a52c428380091c1651d4060403b8046006423a8af508ee4e1c001806f061203fcad3803f07420c9c933840107960f1c3b0871304b600ec40280b10bd623aa01dd26f003600ea01fc023003211d457a806f061209ac1a483bf07a20f5440283050ec21c4c937803b88da101c79880728033008c03783092b4e19143778019007600fc0048003270e096412d82190c9224445228f2d100a419c04b805f0522030caac80f101de0e3c21440c380463c6a02fc25900be556407880ef01c210a202fc023062d00fe01186450e2a1d3407f95a701ba10ec08984410c1a184407b80971f02350a01dc02300321914037803b06fe3cb421d8219007e13ec23c403f80461d3400c864500760dfc21d800324de3cb410c83092b4e184430687130e2a01bc5298593007e16a42d585e326024e1c0d28b29026a3cc41aa867311d62f9c61f90cd030900fe011864500321c5401d837f1e5a086418495a70c22183421d85930e9a03fc07c926f270e10340ba83c7296200fc11d82a717ce23ac752831b057a34c201fc0231e5a18343a6869d00e61eda01dc0230c8a006438a806f061203fc284875502560e841a68347100a017c1d080910076373c6f0831d1bad00ee1b080c3007e00ec15582ad073a07f404b80691f0237b2061c0230fba1e3400090551bf500ee13894550076365a048c0231c25017e02f807180462cc202fc0230c6e0c24ad3806f0c8a00642c98a530e260e84095834d100a017c21783470e9a18543f1851f00e2130c273938701720aa41ce8c1080e7130c2df80730d4501c601183090032164c31b806f074210bc52986450e2604ac3f1834d068e03fc79885ab032249fa02fc42f025606f4a3e820103fa1f8c0348f308033008c3a6806f061203fc0ca805f00321a741a9807101864e1c2044071804601c402f874d032a0c2407f80190d3a0d4c32286e70c6e15cc10d882100de569ca1786150a3e41ac04881f923a61c7c275865706021122048c0230612017c10d874d0882065407f80190d3a0d4c23c802300e218dc037830900be086c3a685732b4e50bc30a851f20d61104004819501fe006434e83530c8a1b4404886e70e3e195c9c39073027a) (q (ReplayFast.packedGroup 6 0x1c60018fa90056405c038830d043e0574011407180063ea480b800500e218e40d982571f5200ac190804f25ea058423b8925014901c67d4802b000a099431c9595270e00e400986ad0112151c2d385bb0b721d7c0388045123101c66438bf7064a30ea02ec55902d501663569500806f02d40328918805b3a9415e8250804f00b402e804d018e009c01b8840804f00b402e80c7009a0404016805d009a184c303860d0c02000c243815d02be0cc43bd8207000e1bbc0d9822b01be10dc04a8219142e173401383e70e62227c7e48db7142a0ddc2c0858b23aa103a013c013004e097c150805929be4bb202ed0ad005900de1988100805b02b4198800100e21a3c05682ab006e000c0488259049600ec078900d1c82038c06681fb023604f402e802d09ae039a048c037205e01c443c85930306014c13280ad00060354103898f039a1edc1bb839510c20e24280901524ce1ed40148bc701420a7404880fb07c1024612d8131012102b64208071806e000c09588710159015e0b08102806f148403880370d56015c420815f103e07b20cdc26729d207243af4113847208b426b822e80af0cc401bc0710006044c132868f006e044c42080030d1e0c1c0cd8879009a0b44163887b20b640544358057032e2e2a02bc25b00ae2accaf38df28337044c420868f04ca01c400182c71e6200da089c04d1fb2001c06a40718a3e01342908233022616b42b9856d030608d403882690192004419980291ffa0284277407180e2044a0c1c56d07024052038c15f00e1044e28f85210c2a044c2c98879009a060c7ec819a83bf09ec1ff83aa80ff02e403f417d804613ac0154139843211c41a38104826310a41f983128103004c098838e80c30224009402b82fa2a7409c81df010226840dd806112d200ac12985df13d6246c9f7885114d22a6431687c28273283c030896900560204b3989a0810301844b4802b0272283c04090f7153102064f581810ace020454a802b00c225a409c8a0f25ea2a5c27a817d153a459442181e3151259bc98f8a7a83bf01844b4802b08ca11ac544966f14f504e60be8a9d03561df2040c003005501864f581df141e124c015800300c22a5c36d811903be283c54a82af09464de453d88391186435c54e918b148a2a22030c0611532077c507802b0ef22a7439d808114f61d7444f88bf2662462c3b883e71512116c8578347230e04e2040c06115322a7437d89eb08d6423a030c02b1fda079c0be8a9d13d600ac31f817b14d21cec0ef8a0f027601540308a4b23161dc453d8a8908b617ba030c02b049e26842eb862d13d6230485b8081296a29ec0308a8883cf05f454e802b152e000c14a8a9483bf27ac10583a7153a05f63bc802b953600ac50781df153627ac30f802b141e05f48f98a8882fb2a6c4f5802b141e187c8e68863216e05f4a4a89a082fb2a6c4f5802b141e05f44ce8a9c82fb2a6c4f5802b141e187c8e68863041607cc0be8fe91a82429c438824082fb05f45348347153627ac0158a0f0c3e47344318fe9041617bc0f3845b0c22420c6a08241821a151454b41f382fa29a46c69311080206fc1a38a9b13d600ac507861f239a218c7f4820b1236020c35d88e9005214f46a090a703ce2a5c086939c82fb2a6c4f5802b141e187c8e6886710b617348ca935911ea2a744d08a990e9a18d40b786ef0e620fdc5158b390a75047e9c8879881df0cc400940db823e0902012cdd5212d004e00980db140628cc4e1802501de261c00980db140628cc9788a271386448c4328fc910c6187c8f98a29041605f451891bd143e10041a38fe91a82429c517810d0a8e16b40e1417d8026036c5018a331386187c8f98a290e9a448c4318fe925e2289c0778987041623ac31a809d02de022c6a090a7145e043481240ef8026036c50189c31466072c04d91bf022a2552012c99d1469004e00989c3004a28c40c08273145e18fc3bc8a3502f6287c0e58641233642ec51483e7073a116c1a381f321a100964e18273145e18fc3bc8a3502f6287c39d80250026072c4758fed04aa09d40be80250026072c47589c312aa1de451a873b0c7e05ec50f8273145e3fb412a827501724a64077427584ea071c10742758396289c206842084e7000c516802512aa1de414a8a3482d706040b5417d800605f2138c1bb049e177c428946108b60f9c3de4013930e177c3bc8a3504e255ac7f68601146209cc50181bb002509ce01289c30cba2552138c9c30ef228d4012898712aa093c32e8a02804b1de400189c3145a09c42c88a31146a1cec5778b0725ea28bc139821114520094b378987073a466a139c5c70ace18ac3ab91d1113e210c398955b21560f9c51588ef130d09c62c88fec82e31d343bd4149852e156c26240e7a7021b22062c9ed00162a8a049c00301ce03e2027c04f00721de400180930256099419982d105a60b1c7d99017117a039c0a4819904e201b40b8854108b6391438e850507b6031413e839f005204b42a34271898216e42dd826501ce05240cc806d08b60f8c0b88e450e3a031413e8fc7073e00a2049c7790c72024a0ccc1490df60662027c779009d044e0af8112831b06e40c6820284df18d447d426b84ca09a4003402380463d0a130c02306a1097e01182be84af008c887407d804601f2094c0230251092e011906c8493) (ReplayFast.packedGroup 6 0x27ca025c00f0c6a18dc02e92dd009618c401c805f00560ccc16984ea80bf15742ac8aa280bb18dc007967502561d9c087404b8096036410a805980020b4c0078332809718dc0079675042a003c19986372cea18d496e82d31a3a2f8468f84eb0095015eae18478808716b42dc85a7037e100402181c32b862dd2024c00f007227d49088ab100062a940028aab0a9e03945238049090e01647dc404993ea484455880051556000c5528039009201742a78bc502ee473c02b87ba80bb48445588003154a001455584f50072153c0304049807201744fa92111562000c55280051556153c27a8a47155e159c02f89ab28be060400a804900c317d49654049a39e1eec3df91d121e61ce402481d702722a1202fc0910c021bdc22d946a80bb27d49088ab100062a9407280051556286410580a3182a272c18a87bb105a210c0bb8079155e597cb2e91bd0ace171c4d58487252e00542ef82f909d22a14257813680b320b402bc8372989013e00981770361010e0cb853a80631784015400fab2a0164018800f02fa05840e0400fab2a003c806800102c2055c09e80e3064a017a007d59500b2003a018d59500b20cc4420800f80ae00060be805d009e0ccc000800f0255000602e804f06660aac01c800110e2003c10a806105f6010c0184061825e050c08e400f85560b1c00740438072003c0ba80f909ae010c01592b31ba9010e0a0804280bb009cb3a804f80b20cc4420802702560174027805b001d017619880130ada0cc4420819d0256009c02d821b054220c448283cf079a0e64254404f90622414814404d86262612019c3950411003e077801302fa4e1c013800f0056405c019804d000208540f784d700b900ce80b92790021003e0be9387004e00e40278061006607ec004800f276e176424e81352b4a115411e841702560b44046400f80c600340078133000a430412d4063a5ba40a4345801080c305f49c3802700720184b3a92dd042a08c40a0813f01ed01869db85d908aa01b40be9387004e00e40be806100d6018c2b2406d82fa4e1c0139674809f0f9c02780ef007205f40388333004e0b5c43c92dd202e4edc2ec84ef08aa16ec42f806b00da224403080630282053a036c03904b607ea035c0ff02ca0c6404b832516ae05b2027c0ef0006004c9c39675009e024a031c0390282050c07480c10632013439e806e80c303840ad832500d50176018811c80ab01541d5405982be0574aca80eb02fa03240268027021101561e283a880a33fb4031404b89aa00aa022c4b90055010e0a180c0803b058c00e4023800a000c54f80db142100767f68779012a285450c873b12864b22002c01d0072565400e8039000a008c01b887102ae151201bc15d0255007601b802b097204ec011800500060114095801d00864c6c04840458bba12e4ae68382808704ec0118055008609a401b802b0bba12e4273804729ae2462021c0370056177425c813b000a000c273928f0d1600449c34037898e04ec01b81cb004602e40259386806f1744263813b004601e40028003008a177c02593870d2e004c09586ad04d2049c00e824f012217f401b8541008612bc3fa86d107ce1cd445287e91fc20b0c20a8559067d012e002821f009e0852022c4c70276598c05c89a30ab20182011c0231f6600aa011c02301121de4022804b003a02444ab8039000618e402e80fd00da1bec22d8059244a1ab4009938700a221a2044c023009600740938039008a09a400185fd0c0218c42a085452566169c2dd84c1019e00ac325824508b601fc4ab806d00bb27d4552805d135501fe7db9179032600a2036c5d112ae1bec1a2806d0d5a01c69c3801280c308549c34059947e08a424489a3030227b2025c04b0c96012c2fe92b3005618c497a8003012a280450880bb242e211c45991392b29012e011804b10e25652025c5410a8a169c0ac864e808b3fb401180552b2a056446c4023800a000c09580231fda057c7d990b902a226547b94023800a04ac00180231f664502011c0052a7e00ac3bc80230e3a33a408983612a7e00ac002812b000656549c38039008a480400982a50d5a01642348c3f18521b1464240238ef254fc0158003004656549c38039008a004c3568c89033231f2022c03900c200aa011c005025600440a9815f06410016025802b000a0114001862d25ba008a022c0050bfa151403282d3000a0114025802b0c5a18c430b8003002602dc05a86ad2ce64bd433788f1147e02ea025d4c1000b01c4002808900963ecc4d892b280970014038803900964e1c044807f2ad60024a46801304ca000c0159017006e53f405f846f142101fe12a807e8113012c9c38091011101fe7ef807e8123093cab5408980e200140448fb30622535a044c071000600ac80b80b9004501c6aca804b80e20014198815710823ecc025407186660b4c7d9800306660b4c80b804b804600aa002c07104da000c7d4802b01221de4002959505fe4e1c01c86df00261ab4044804b0142118c3088544814358248c780b9081a0e7462e404b805600e400980890d5a00541fb82c50fd22294a43872e800b00140258545009e21c412b400580e202440018fa9202e00ac002863925ea0cc4050804500450286132828b050e196445784630c22047a025c091000a000c31c804b11c20c32048c60f0a89))) (q (ReplayFast.packedGroup 6 0x225409a802782324dc2012c401004a17ba011caad0016267450a401d818a284200cc0190ef20124007829500710066001801900721de402490d7117e42a400e8aa121ee008a00ec0890ef223b4024401980de0064015924f1072230c86b40198046000c0088019215e3fb45458ccf1541006601180030022093c4d190d700fa22fc85b8fc922ca01eca5a93970f8a2a2a008c037002214bc013801d0072000c3bc804900320a5453e4019806e009c00c940f049e06ec008852f003a00e40448167096a230c0098839249e00ac0578fcd1fda0ef200cc037002214bc013801d0072000c09a801908f204645058a1108d635da00ec5df0c7e094c3bc864f2ce617fc300817b002a007412985df037656b409090bd034e010403f402780320244013861f002211ac6ff92b8804f00640488011006e24ec50b846b25722304461885b0fde009c00982db00724674015818b081223ba013c0370032285c0dd893b0122009c01c824d01524a0485e81250fda2ab484380150fee0b040a3402780220064048846b2572230c41c8a17006e128c92780c5005602bc2758027270d006606d8011802200ac03880931552006453f912f1425024e98080370bc21dec7d7801b1f6102462148a0a80e3004401587790092001453f80370bc211ac0388a130376093c7f68851154d01c6044803723c259cc01c40118122024c0388429001e00440408038802311ac263804b00020124315873b250622fc8548cad0eb6031437780270022149c45882d31e0902069c3808080e302545058a1708d6172c04b804b2252467403840979416285c91c8048812b11e404a8a830ba2025c5518063036a11bc08a8237095e1c8a04bc46f0a12003c01c825901ca045469d84b319790256105861f1966018a049caa9003229fc2e5912d1425024601b8003000a2a7c495809100724b443bc8aa72ce601241388a128123000c0028a9f0ab2039409d80370122093ca078e3b01e102460018005153e039409d8a7f08d62f9c509820b1fd5022639d806e80db153ca62403780c600dc046803700da0c4c2148049009617540ed8070806f00dc037c779009100de01b800514fe11ac4d292831182216c879806f1f1647740eb403780da1b6c01b8997062611ac0018775134622fc25180390ef243dc024807b0e761d7201bc06d001600dc541800314fa1de4024873b052a00e487b807b1286435a01bc6db08d61dd446090f907de004c04480370091022623586db0eea2304044867f011b1d543bd40898db601ec1f981d280db02240468093013600e408a8091013600e408a81b523f6567c3e589a921e601b48cc802a812702345058a1711c6239c0bc8984811b1de4044c00f04aa00e40448003000a04d45f384791a7611ac5058a7d0aee29fa044c00f0072022408a808d0123265c8df8a82811b003c01c8089041601248fd87ff0f92004c8408e17270d022601c80491416285c4c2907d21ea1bbc337802b21ca17642b18a1080fb268c9678a6a80df072c989895680db17540eb9313260605dc8988aac80d70c0c186800680c7003c01c40618ef6012c091805fab2a00e202cc0db13dd007e96e90170bb2014c34793e704ca006c01b90c302de416c3c3401b808e006c00f868f25ba405c9f3884f015e136202ac0f3022d007e00d8047003e3f44345927927ce40a427284e30ec202ac4278195015e004c01c809f0ef2015402c820128e203740398835287a052495240598ada16dc0db81b9059604aa02ac0ab015e004c2b681e503ea50bc6698248803f007c2fd860b02dd007e00d801f00aa07a40f083aa80ab006c023801f109e129c05780132052196c32b859306aa1ca4a1e840128da015200fc1950036011c00f80590156027c9be8029025615cc02f816f27ce02bc32d8aff025209840f88fdc80bf07dc2ff86050e9a0e6a02cc01b255618d47b8805f0f8d007e007804b003e4e1c782401f808e007c00d8059034607c431a805f80fa05a202cc04b008e007c00d87c72052196c00a81af038a0d741ad83bf0e9a074200dc00f006e004c00d8059248a01a42078248806f012c9c3401b80b2011c0258593003612a493c92ab034207dc2b686350e9a00dc195966322920e6c0954037808e12a432c8bd701720bc401b401b8b26016402384e509c6006c2fd863527ce1c4c02f82d5081a018c1d48edb001e02c200dc059008e006c814806100d60b54206406b808e016427284e3003640a4030871302de182c2c983ff00c60ea40078edb2489018e1e283c280c31c4c02fc0cb0745006e27184e50b2601642b6901f06ee1c543a687490036052c30e87090f0e490c39383d70d45006e1bb901f0ada13942c982d5001e011c00d823b081a1c9c3c3401b80360b549224059a02e4b742ec80470d1e4f9c0c1826505a6430c146816f03ee06b4aec859300661e1c00795e129ae08ec393839d00b21de40f5405984ca014448a80d108e63852025c059001e017c030821510e2003c0258fd9071a59d2030c0072cea064202fc05f0006017c030802b001e00e42a9855d0096009c7d08aa880bf0184015800f0072017c030802b001e00e42a98559000a2a7a030c00f00c2009c0d2852709d614040ee40618ef2003c199803900ba59d401c804b17a6052431d90c12362096c56781c1121622ba02ec9ed0ab6) (q (ReplayFast.packedGroup 6 0x446d4055800227ba020c00113c100960b88104800f018c0358003000e263c03d82270352149c0128e37002a012c00e807f00824e1c147840900a9001e003820700d640ba003c003002a18dc0ca800700d6149c4c7923f0d1601d427f811101160184029817f003a018a010c04d007500762a98078800f000c025938700d6018c293898f051e0094011801d0c12180c27f85010222001c3718195002601f4018819b00e600a40dc802100b501ae025806a80ff010c01d407d8002275c0cf80430311004601885db0071003e0078011005101ee2fe860f02dd01e62ae8aa88017002c0154077800227ca039c00d1f0600aa038c00113d9017e0008076806f00042c7401b806e006c015403d89fa017a010cf830b7e00f4010406f8002278a030c68b0071017e0228548807b04ec01e4057827602c2027c13b04c5013609d8258808704ec12d402d80f200b2020c073094900f626380b48073131c255402b89de00aa01bc4e70055009624a802a80471264015402189c600aa00ec49700550066272802a8023027c015400f814e00aa006c4bd0055002e25d802a800f065433940018002001c0068a07001e01240059195142d003e0008007001e002c50b91971419003e007863500960004003800d140e23940058a170032284c0088027009a4414433885b044a4a1a007c001000e28540008007001a281c0c3800b16e6285a006c00b000e000450b800d009a008407680250002001c011800f0032284c31d88e5003a07dc04c401d800e008407680230022003c025800b0002285c006804d220a219484088e50032284c00e8037203e40c417e87db02ee1c9c8e787fd007100de0058001003a001c0108a0d142e187c916802a8043008c007804b04de002c00080210bea001c50b800d009a009650e8a148047003c00580070002285c006804d220a21947e486ef0e2a42ac50a40218022001c000800f0096002c50b800d009a4414433885b10ca3f2443190b70b9e187c4798021142a0fec042801280431dc4398845b0dde07dc8e2400f80161dea006c001000e003450a8011080206fc0058a170c3e239400c8a13004258145069311068e538c00780490096363404188e90d761b04014829f0ce500860058001000e003450a8a17002210040df861f11ca00645099605141a4c441a3800f0092012c6c6874d11d21aec29e8463005e18343608ecb0419003e3aa88b922fa05dc22d8620801b004420081bf000e00640008a130c76002c2ed8e03032e096421e81550086151a000c00b08de00dc0088025037e008431d820b000e0104007804902f618ac94183a7119229c445f88c5007213cc20083f11f921f3c54890a7068e04342a485a70b7216b4021800d004602a4000879e801f00440058021004a00dc49d820b007a1eec0078039022a220c548874d004e07e4a874041927617442e3802b041e2ab201ec04b2aa6017a01bc00b00c1009e04e804b0e9a433c0d086c10ce50096005809b0072048c00589a90356026c01c8115253a1f2c879854300261f4446387c91f92075453885d5002211bca4795250ee22a4402485e7009623cc042807a8043006400580611551002e3bc8005001500365ba80571261002e005800700320044509800d134a06fc1298fed154e11bc012400d8092001c00c91ef1425002e0028039000e0064509820b074e0122003c0190022001c249800b12560084546966f231e472c2388221068e17bc09c8a450e9e26940c28b57019e37541738049001a425c111868307ce0ffc393919b002619cc5538827272e00aa010c00700de0064005800708ca008487b8e0d154d008600c800b08ca08440108a9f007259448ae40258bbe1de442880488043000c003400b800a001e3bd804b048e00640058aa90022071c00780390926291454882110e8e462c45f88c11f9220940038021294a213c55685670c4a20ac27992b50056009455192f32ab6223c027402580960534402898e8043096c0128243018a180430981f71f5a226491f83771ff9001e3bd800b00220064554800f09262914548918b117e3f248a7908111821d1c10880b30072012c00389a904b6008455191cf0a2e05dc55687152062077c01592a10025008609680392602226401592ef010e0332003c00b148a2a44108804b048e1004a52884f00422004556802b05021aec45a83350dde1064aad82d9000e0312012c00b1352096c28b8243155a1c540fb4021a94a084c4004019802214bc00c800f00720464012802108b6009c09a962d047e071c00584710db62a443bb946b117e230446180c51f92216c41c928b00561dec31b816f03b21bbc55685c721561cc4312857f13520f9c5114027801e00e408c86db029d008600780390032008401b8259004d00de010800f0072046400c80110016463c05980c28043003c29781350016009400880370272008201bc019001e14bc09a86db001602cc0a240258c26003c00c852f002200dc12d8259001600f483c804101661d3401281ce808300f436d8144807b003c01b86db007204642978af1029d00de309860f0e7217fc0078039023200642978011006e116c02081352b4a58b400586db0ee651ac45f88c3018a3f2441c928b005614a4b1b8643099e00f45568487241226a42f0825c8083003c0138038806f003c01c852f0022) (ReplayFast.packedGroup 5 0x3000201640314003800201c40318007000a015403e86db27da218c001821700ed000e000807100c601b441c88c301121dcc22d846500050016000800500ee0024038861b00c60084003847b011a0124025800b01020102005c001000a01dc0388b2310ca3f2402d8027003e020c00a4009800a01143bd8001000e00c400d4007800201c4031807f0ef20124002829500a9000e00b80368003000c3bd800704d618dc03585290a0201ec27f87b70096000409580110012002c9c38003215a018c009804300be003c006817306fe0e5c206803f0049003e0318003000e09ac31b806b0a52140403d84ff0f6e012c000812b002200240058043270e004c29380230c12164c00c805d00ae01cc44287270819002e0188029001e002a004c04b270e000c31b806b0a5201ec91f852700c600240238013003a19aa013c02700dd0096012806e80534c44037401f948a01ba00bd04100dd004620882f080030004293400d9d4a00b460540098d16018407a8715000d0006147800d00124b740088fed00ea0014000400d80120032008c00925ba09ec031801300be0044021862d00661bc400280710a9e0152008c009003e01443bd400d803e1dea004c00300c600341868009008607ea004c27b001a013c029805700ca00f400b800904ca42b4021891500f2249423b8d3a801b0c340068011000600bc132902f0a5242b4280800f006a0e24103877a802300bc34780530072468c377827b109e000c00980490d5a174439688a721be55e403b400d80061a3c029801104f6003401c8197010e07f410181bb009a018a006c02904f6014c017868f00220c3417f852924de14040064029861a40ba006c2650056002c2dc800d0ce600a40c694930dd900be31786370ef5002613d80530d1e060c13280690076004418682ff00ce17f4300802f0c66063c1bd8387068e00e4988859329d2002406b8085001e137c0694009801208040dd846280cf0bfc01d93110d1e014c008806300d209ec2c9818304ca16340148067037a000c0268219017a0dec1c483872346080c01c800e80cf1a3c029801104ca00a40de8067001e00e40438e0280cf07fca7d82048077019c031806904f60c3417f800300a61a3c021803b007218cc91f801d00fd00ee9378265215a00ec05e834f068e19cc00580cd1e6205040a194451925019e031806904f6014c02b806700ca0c3417f90ad020e02f41a38003008649fa043d49329f643a2042c21d222a023a034c74d01a90176034805680b301c402e854f000a0152000c00100b10176000805c81070004085407d800233e203cc00109c101d6000881080b7)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41489 : (runProg 6 (evenMask 217) (s41489,get4 s41489 0) p41489).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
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
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2073 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 29] [40] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 39] [40] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6233 := (m.poolC false [15, 17] [40] 0 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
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
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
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
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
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
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h16 h23 h30 h32 h60 h63 h64 h78 h87 h88 h96 h120 h124 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u119 := (R u128 (R u120 (R u88 Z2875 88) 120) 128)
  have u118 := (R u128 (R u120 (R u88 Z2881 88) 120) 128)
  have u116 := (R u128 (R u120 (R u88 Z2884 88) 120) 128)
  have u104 := (R u128 (R u120 (R u88 Z2886 88) 120) 128)
  have u59 := (R u63 (R u60 (R u43 Z3005 43) 60) 63)
  have good : Claims4 f s41489 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3578,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z614,(R Z5181 u78 78),Z614,Z614⟩,⟨Z1442,(R Z6758 u104 104),Z1442,Z1442⟩,⟨(R u109 Z2317 109),(R (R Z7326 u16 16) u104 104),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z152,Z3799,Z152,Z152⟩,⟨Z926,(R (R Z5666 u32 32) u96 96),Z926,Z926⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z6871 u104 104) u119 119),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2528 49),Z7451,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4432 u32 32) u96 96),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u88 Z1123 88),Z6094,(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨(R u109 Z1925 109),Z6994,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u60 Z2962 60),(R (R Z7699 u30 30) u104 104),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z472,(R Z4912 u78 78),Z472,Z472⟩,⟨Z1338,(R Z6426 u104 104),Z1338,Z1338⟩,⟨Z2195,(R (R Z7160 u104 104) u119 119),Z2195,Z2195⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3652,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z693 u16 16),Z5344,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1496,Z6783,Z1496,Z1496⟩,⟨(R u45 Z2334 45),(R Z7360 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z177,Z3860,Z177,Z177⟩,⟨(R Z983 u87 87),(R (R Z5762 u32 32) u96 96),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1775,Z6899,Z1775,Z1775⟩,⟨(R u113 Z2617 113),Z7491,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z328,(R (R Z4557 u32 32) u96 96),Z328,Z328⟩,⟨(R u23 Z1165 23),(R Z6218 u118 118),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z1987,(R (R Z7024 u104 104) u119 119),Z1987,Z1987⟩,⟨Z2997,(R Z7742 u104 104),Z2997,Z2997⟩⟩,⟨⟨Z509,(R (R Z5012 u32 32) u96 96),Z509,Z509⟩,⟨Z1354,(R Z6534 u30 30),Z1354,Z1354⟩,⟨(R (R (R u43 Z2225 43) u47 47) u59 59),(R Z7193 u30 30),(R (R (R u43 Z2225 43) u47 47) u59 59),(R (R (R u43 Z2225 43) u47 47) u59 59)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3696,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z764,(R (R Z5454 u32 32) u96 96),Z764,Z764⟩,⟨Z1516,Z6808,Z1516,Z1516⟩,⟨(R (R Z2456 u47 47) u64 64),(R (R Z7386 u16 16) u104 104),(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩⟩,⟨⟨(R u1 Z200 1),Z3883,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1012 u24 24),Z5990,(R Z1012 u24 24),(R Z1012 u24 24)⟩,⟨(R u107 Z1828 107),(R (R Z6926 u16 16) u104 104),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R (R Z2731 u118 118) u119 119),(R (R Z7553 u104 104) u118 118),(R (R Z2731 u118 118) u119 119),(R (R Z2731 u118 118) u119 119)⟩⟩,⟨⟨Z360,(R (R Z4582 u32 32) u96 96),Z360,Z360⟩,⟨Z1276,(R (R Z6284 u16 16) u119 119),Z1276,Z1276⟩,⟨(R (R Z2043 u104 104) u119 119),(R (R Z7065 u16 16) u119 119),(R (R Z2043 u104 104) u119 119),(R (R Z2043 u104 104) u119 119)⟩,⟨(R u45 Z3115 45),(R (R Z7773 u30 30) u119 119),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u107 Z551 107),(R Z5075 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1388,(R Z6594 u30 30),Z1388,Z1388⟩,⟨Z2242,(R (R Z7261 u30 30) u118 118),Z2242,Z2242⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3756,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z5588 u32 32) u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u63 Z1585 63),(R Z6845 u119 119),(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨(R u113 Z2511 113),(R Z7417 u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z258,(R Z4168 u78 78),Z258,Z258⟩,⟨(R u23 Z1057 23),Z6064,(R u23 Z1057 23),(R u23 Z1057 23)⟩,⟨Z1863,(R Z6954 u116 116),Z1863,Z1863⟩,⟨(R Z2916 u59 59),(R (R Z7600 u30 30) u116 116),(R Z2916 u59 59),(R Z2916 u59 59)⟩⟩,⟨⟨(R u88 Z396 88),(R (R Z4828 u32 32) u96 96),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1307,(R Z6340 u119 119),Z1307,Z1307⟩,⟨(R Z2073 u56 56),(R Z7103 u118 118),(R Z2073 u56 56),(R Z2073 u56 56)⟩,⟨(R u128 Z3185 128),(R Z7828 u118 118),(R u128 Z3185 128),(R u128 Z3185 128)⟩⟩,⟨⟨Z593,(R (R (R Z5128 u32 32) u78 78) u96 96),Z593,Z593⟩,⟨Z1410,(R Z6725 u104 104),Z1410,Z1410⟩,⟨(R u107 Z2277 107),(R (R Z7304 u16 16) u119 119),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3589,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z618,Z5247,Z618,Z618⟩,⟨(R (R Z1461 u96 96) u124 124),(R Z6764 u16 16),(R (R Z1461 u96 96) u124 124),(R (R Z1461 u96 96) u124 124)⟩,⟨(R u109 Z2322 109),(R Z7343 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z160,Z3813,Z160,Z160⟩,⟨Z931,(R (R Z5708 u32 32) u96 96),Z931,Z931⟩,⟨Z1742,(R Z6876 u116 116),Z1742,Z1742⟩,⟨(R u49 Z2532 49),(R (R Z7458 u30 30) u119 119),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4476 u32 32) u96 96),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1129,Z6118,Z1129,Z1129⟩,⟨Z1943,(R Z6998 u119 119),Z1943,Z1943⟩,⟨Z2971,Z7716,Z2971,Z2971⟩⟩,⟨⟨Z483,Z4943,Z483,Z483⟩,⟨Z1342,(R Z6438 u119 119),Z1342,Z1342⟩,⟨Z2200,(R Z7165 u116 116),Z2200,Z2200⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3660,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z697 u16 16) u30 30),(R (R Z5363 u32 32) u96 96),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1500,(R Z6788 u116 116),Z1500,Z1500⟩,⟨(R u45 Z2338 45),(R (R (R Z7365 u16 16) u30 30) u116 116),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z184,Z3866,Z184,Z184⟩,⟨(R Z988 u87 87),(R (R Z5769 u32 32) u96 96),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1780,Z6907,Z1780,Z1780⟩,⟨(R u60 Z2642 60),(R Z7522 u30 30),(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨Z335,(R (R Z4561 u32 32) u96 96),Z335,Z335⟩,⟨(R (R u23 Z1173 23) u24 24),(R Z6240 u16 16),(R (R u23 Z1173 23) u24 24),(R (R u23 Z1173 23) u24 24)⟩,⟨(R (R Z1993 u104 104) u118 118),(R Z7029 u116 116),(R (R Z1993 u104 104) u118 118),(R (R Z1993 u104 104) u118 118)⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7750 u118 118),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u43 Z516 43),(R (R Z5016 u32 32) u96 96),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1358,Z6542,Z1358,Z1358⟩,⟨(R u107 Z2229 107),Z7217,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3712,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z775,(R (R Z5466 u32 32) u96 96),Z775,Z775⟩,⟨Z1552,(R Z6813 u116 116),Z1552,Z1552⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R Z7393 u16 16) u118 118),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z3934 u32 32) u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1017,(R Z6014 u118 118),Z1017,Z1017⟩,⟨Z1838,(R Z6930 u16 16),Z1838,Z1838⟩,⟨Z2754,Z7578,Z2754,Z2754⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4745,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1283,Z6306,Z1283,Z1283⟩,⟨(R Z2048 u119 119),Z7072,(R Z2048 u119 119),(R Z2048 u119 119)⟩,⟨(R u109 Z3137 109),(R (R (R Z7782 u30 30) u104 104) u116 116),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u107 Z558 107),(R Z5091 u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1392,(R Z6630 u104 104),Z1392,Z1392⟩,⟨(R u43 Z2246 43),(R (R Z7284 u116 116) u119 119),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3761,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z5608 u32 32) u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u23 Z1589 23),(R (R Z6851 u30 30) u116 116),(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u113 Z2515 113),Z7434,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z264,(R (R Z4216 u32 32) u96 96),Z264,Z264⟩,⟨(R Z1089 u87 87),Z6070,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R Z1885 u104 104),Z6963,(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨(R u113 Z2934 113),(R Z7613 u116 116),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4859 u32 32) u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1315,(R Z6366 u30 30),Z1315,Z1315⟩,⟨(R u45 (R u43 Z2114 43) 45),Z7135,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u128 Z3197 128),(R (R Z7840 u104 104) u119 119),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨Z599,(R Z5142 u78 78),Z599,Z599⟩,⟨Z1415,(R Z6732 u16 16),Z1415,Z1415⟩,⟨(R u45 Z2301 45),(R Z7310 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3620,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u45 Z628 45),(R (R Z5269 u32 32) u96 96),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1466,(R Z6769 u16 16),Z1466,Z1466⟩,⟨(R u109 Z2326 109),(R Z7351 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z164,Z3830,Z164,Z164⟩,⟨Z936,(R (R Z5712 u32 32) u96 96),Z936,Z936⟩,⟨Z1755,Z6884,Z1755,Z1755⟩,⟨(R (R Z2574 u116 116) u118 118),(R Z7469 u116 116),(R (R Z2574 u116 116) u118 118),(R (R Z2574 u116 116) u118 118)⟩⟩,⟨⟨(R u23 Z303 23),(R (R Z4516 u32 32) u96 96),(R u23 Z303 23),(R u23 Z303 23)⟩,⟨Z1138,(R Z6172 u16 16),Z1138,Z1138⟩,⟨Z1956,(R (R Z7004 u30 30) u116 116),Z1956,Z1956⟩,⟨Z2989,(R Z7730 u119 119),Z2989,Z2989⟩⟩,⟨⟨Z495,(R (R Z4981 u32 32) u96 96),Z495,Z495⟩,⟨Z1346,(R Z6498 u30 30),Z1346,Z1346⟩,⟨Z2204,(R Z7178 u16 16),Z2204,Z2204⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3675,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z747 u16 16) u47 47),(R (R Z5376 u32 32) u96 96),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨Z1505,Z6795,Z1505,Z1505⟩,⟨(R u109 Z2358 109),(R (R Z7373 u16 16) u118 118),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z188,Z3875,Z188,Z188⟩,⟨Z993,(R (R Z5781 u32 32) u96 96),Z993,Z993⟩,⟨(R u43 Z1789 43),(R Z6917 u16 16),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2681,(R Z7527 u118 118),Z2681,Z2681⟩⟩,⟨⟨Z348,(R (R Z4565 u32 32) u96 96),Z348,Z348⟩,⟨(R u120 (R u88 Z1246 88) 120),(R (R Z6258 u16 16) u30 30),(R u120 (R u88 Z1246 88) 120),(R u120 (R u88 Z1246 88) 120)⟩,⟨Z2006,(R Z7053 u16 16),Z2006,Z2006⟩,⟨(R (R u60 (R Z3075 u59 59) 60) u64 64),(R Z7757 u104 104),(R (R u60 (R Z3075 u59 59) 60) u64 64),(R (R u60 (R Z3075 u59 59) 60) u64 64)⟩⟩,⟨⟨(R u43 Z525 43),Z5030,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1362,(R Z6560 u119 119),Z1362,Z1362⟩,⟨(R u107 Z2234 107),(R Z7244 u118 118),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3718,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z812,Z5473,Z812,Z812⟩,⟨(R Z1567 u96 96),(R Z6834 u116 116),(R Z1567 u96 96),(R Z1567 u96 96)⟩,⟨(R u49 Z2495 49),Z7403,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4012 u32 32) u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 Z1026 88),(R Z6040 u16 16),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1849,(R Z6937 u30 30),Z1849,Z1849⟩,⟨Z2759,Z7590,Z2759,Z2759⟩⟩,⟨⟨Z381,(R Z4763 u78 78),Z381,Z381⟩,⟨Z1290,(R Z6314 u30 30),Z1290,Z1290⟩,⟨Z2054,(R Z7079 u119 119),Z2054,Z2054⟩,⟨(R u109 Z3151 109),(R (R (R Z7791 u30 30) u118 118) u119 119),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z579,(R Z5095 u78 78),Z579,Z579⟩,⟨Z1397,(R (R Z6676 u116 116) u118 118),Z1397,Z1397⟩,⟨(R u60 (R u43 Z2250 43) 60),(R Z7296 u16 16),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3765,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z904,(R (R Z5612 u32 32) u96 96),Z904,Z904⟩,⟨Z1610,Z6856,Z1610,Z1610⟩,⟨(R u113 Z2519 113),(R Z7440 u118 118),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z270,Z4284,Z270,Z270⟩,⟨(R Z1094 u87 87),(R Z6077 u104 104),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R (R Z1889 u104 104) u116 116),Z6969,(R (R Z1889 u104 104) u116 116),(R (R Z1889 u104 104) u116 116)⟩,⟨(R u60 Z2947 60),(R (R Z7624 u116 116) u119 119),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4863 u32 32) u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1322,(R Z6392 u119 119),Z1322,Z1322⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z7141 u30 30) u118 118),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R (R u63 (R (R Z3234 u47 47) u59 59) 63) u64 64),(R (R Z7849 u118 118) u119 119),(R (R u63 (R (R Z3234 u47 47) u59 59) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u59 59) 63) u64 64)⟩⟩,⟨⟨Z605,(R (R (R Z5151 u32 32) u78 78) u96 96),Z605,Z605⟩,⟨(R u60 Z1422 60),(R Z6739 u30 30),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u45 Z2309 45),(R (R Z7315 u16 16) u116 116),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3553⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3637,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u109 Z660 109),(R (R Z5275 u32 32) u96 96),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1492,(R (R Z6775 u16 16) u118 118),Z1492,Z1492⟩,⟨(R u45 Z2330 45),(R (R Z7356 u16 16) u104 104),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z172,Z3848,Z172,Z172⟩,⟨Z970,(R (R Z5755 u32 32) u96 96),Z970,Z970⟩,⟨Z1770,(R Z6892 u30 30),Z1770,Z1770⟩,⟨(R u49 Z2579 49),(R (R Z7479 u116 116) u118 118),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u23 Z310 23),(R (R Z4553 u32 32) u96 96),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u23 Z1161 23),(R Z6198 u30 30),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z1965,(R Z7012 u118 118),Z1965,Z1965⟩,⟨(R Z2993 u124 124),(R (R Z7737 u30 30) u118 118),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z505,Z4993,Z505,Z505⟩,⟨Z1350,(R Z6516 u116 116),Z1350,Z1350⟩,⟨(R u43 Z2214 43),(R Z7186 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3380⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3684,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z752,Z5384,Z752,Z752⟩,⟨Z1510,(R Z6800 u104 104),Z1510,Z1510⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7379 u16 16) u118 118),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z192,Z3879,Z192,Z192⟩,⟨Z1003,(R Z5968 u16 16),Z1003,Z1003⟩,⟨(R u107 Z1815 107),(R Z6922 u16 16),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2693 49),(R (R Z7535 u30 30) u118 118),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R Z352 u87 87),(R (R Z4569 u32 32) u96 96),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1257,(R (R Z6269 u16 16) u104 104),Z1257,Z1257⟩,⟨(R Z2020 u47 47),(R (R Z7059 u16 16) u30 30),(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨Z3105,(R (R Z7763 u118 118) u119 119),Z3105,Z3105⟩⟩,⟨⟨(R u107 Z542 107),(R Z5066 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1383 u59 59),(R Z6574 u30 30),(R Z1383 u59 59),(R Z1383 u59 59)⟩,⟨(R u107 Z2238 107),(R Z7253 u118 118),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3733,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z827 u78 78) u96 96),Z5481,(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨(R (R Z1571 u78 78) u96 96),Z6840,(R (R Z1571 u78 78) u96 96),(R (R Z1571 u78 78) u96 96)⟩,⟨(R u113 Z2507 113),Z7412,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z247,(R (R Z4084 u32 32) u96 96),Z247,Z247⟩,⟨Z1042,Z6050,Z1042,Z1042⟩,⟨Z1858,Z6944,Z1858,Z1858⟩,⟨(R u63 (R u23 Z2805 23) 63),Z7595,(R u63 (R u23 Z2805 23) 63),(R u63 (R u23 Z2805 23) 63)⟩⟩,⟨⟨(R u88 Z387 88),Z4792,(R u88 Z387 88),(R u88 Z387 88)⟩,⟨Z1302,(R Z6330 u116 116),Z1302,Z1302⟩,⟨Z2062,Z7097,Z2062,Z2062⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z7803 u104 104) u116 116),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z589,(R Z5120 u78 78),Z589,Z589⟩,⟨Z1404,Z6717,Z1404,Z1404⟩,⟨(R u107 Z2270 107),(R Z7300 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3493⟩⟩,⟨⟨⟨Z141,Z3774,Z141,Z141⟩,⟨Z908,(R (R Z5653 u32 32) u96 96),Z908,Z908⟩,⟨(R (R (R Z1623 u87 87) u96 96) u127 127),(R Z6863 u104 104),(R (R (R Z1623 u87 87) u96 96) u127 127),(R (R (R Z1623 u87 87) u96 96) u127 127)⟩,⟨(R u49 Z2524 49),(R Z7447 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z283,(R (R Z4332 u32 32) u96 96),Z283,Z283⟩,⟨Z1105,(R Z6084 u116 116),Z1105,Z1105⟩,⟨(R u45 Z1899 45),(R Z6988 u118 118),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u60 Z2957 60),(R Z7688 u30 30),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨Z460,(R Z4905 u78 78),Z460,Z460⟩,⟨Z1334,(R Z6416 u30 30),Z1334,Z1334⟩,⟨Z2175,(R Z7149 u119 119),Z2175,Z2175⟩,(R u128 (R u120 Z3304 120) 128)⟩,⟨⟨Z610,(R Z5163 u78 78),Z610,Z610⟩,⟨(R u60 Z1429 60),(R Z6745 u119 119),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2313 109),(R Z7322 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3579,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z615,(R (R Z5198 u32 32) u96 96),Z615,Z615⟩,⟨Z1447,(R Z6759 u116 116),Z1447,Z1447⟩,⟨(R u109 Z2319 109),(R (R Z7327 u16 16) u116 116),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z154,Z3800,Z154,Z154⟩,⟨Z927,(R (R Z5667 u32 32) u96 96),Z927,Z927⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6872 u104 104),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2529 49),(R (R Z7455 u30 30) u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4473 u32 32) u96 96),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u88 Z1124 88),(R Z6106 u16 16),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u109 Z1930 109),(R Z6995 u104 104),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2963,(R (R Z7701 u30 30) u118 118),Z2963,Z2963⟩⟩,⟨⟨Z475,(R Z4914 u78 78),Z475,Z475⟩,⟨Z1339,(R Z6430 u116 116),Z1339,Z1339⟩,⟨Z2196,(R Z7161 u104 104),Z2196,Z2196⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3653,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z694 u16 16) u30 30),Z5346,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1497,(R Z6784 u30 30),Z1497,Z1497⟩,⟨(R u45 Z2335 45),(R (R Z7362 u16 16) u30 30),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z178,Z3861,Z178,Z178⟩,⟨(R Z984 u87 87),(R (R Z5763 u32 32) u96 96),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1777,(R Z6901 u16 16),Z1777,Z1777⟩,⟨(R (R Z2626 u116 116) u119 119),(R Z7496 u116 116),(R (R Z2626 u116 116) u119 119),(R (R Z2626 u116 116) u119 119)⟩⟩,⟨⟨Z330,(R (R Z4558 u32 32) u96 96),Z330,Z330⟩,⟨(R u23 Z1166 23),(R Z6233 u16 16),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R (R Z1990 u104 104) u118 118),(R Z7025 u104 104),(R (R Z1990 u104 104) u118 118),(R (R Z1990 u104 104) u118 118)⟩,⟨(R Z2998 u124 124),(R Z7743 u116 116),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z5013 u32 32) u96 96),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1355,(R Z6536 u30 30),Z1355,Z1355⟩,⟨(R u107 Z2226 107),(R Z7196 u104 104),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3397⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3707,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z772,Z5456,Z772,Z772⟩,⟨Z1517,(R Z6809 u30 30),Z1517,Z1517⟩,⟨(R (R Z2457 u16 16) u47 47),(R (R (R Z7388 u16 16) u116 116) u118 118),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩⟩,⟨⟨(R u1 Z206 1),Z3884,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1014 u24 24),(R Z5994 u30 30),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u107 Z1830 107),(R (R Z6927 u16 16) u116 116),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2742,(R Z7555 u104 104),Z2742,Z2742⟩⟩,⟨⟨Z366,(R (R Z4584 u32 32) u96 96),Z366,Z366⟩,⟨Z1278,(R Z6288 u16 16),Z1278,Z1278⟩,⟨(R Z2044 u104 104),(R Z7066 u16 16),(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨(R u63 (R u45 Z3117 45) 63),(R (R Z7776 u30 30) u104 104),(R u63 (R u45 Z3117 45) 63),(R u63 (R u45 Z3117 45) 63)⟩⟩,⟨⟨(R u107 Z554 107),(R (R (R Z5078 u32 32) u78 78) u96 96),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1389,(R Z6612 u116 116),Z1389,Z1389⟩,⟨(R u43 Z2243 43),(R Z7263 u30 30),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3758,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z5589,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u23 Z1586 23),Z6846,(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u113 Z2512 113),(R Z7418 u116 116),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z261,(R (R Z4213 u32 32) u96 96),Z261,Z261⟩,⟨Z1067,(R Z6065 u30 30),Z1067,Z1067⟩,⟨Z1867,Z6960,Z1867,Z1867⟩,⟨(R u113 Z2921 113),(R (R Z7601 u30 30) u118 118),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z4839 u32 32) u96 96),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1309,Z6342,Z1309,Z1309⟩,⟨(R Z2074 u56 56),Z7126,(R Z2074 u56 56),(R Z2074 u56 56)⟩,⟨(R u128 Z3188 128),(R (R (R Z7833 u104 104) u116 116) u118 118),(R u128 Z3188 128),(R u128 Z3188 128)⟩⟩,⟨⟨Z594,(R (R (R Z5138 u32 32) u78 78) u96 96),Z594,Z594⟩,⟨Z1411,(R Z6726 u116 116),Z1411,Z1411⟩,⟨(R Z2294 u124 124),(R Z7305 u16 16),(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3591,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u45 Z622 45),(R (R Z5248 u32 32) u96 96),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R (R Z1462 u96 96) u124 124),(R Z6765 u16 16),(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,⟨(R u109 Z2323 109),(R (R Z7344 u16 16) u30 30),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z161,Z3816,Z161,Z161⟩,⟨Z932,(R (R Z5709 u32 32) u96 96),Z932,Z932⟩,⟨Z1745,(R (R Z6878 u118 118) u119 119),Z1745,Z1745⟩,⟨(R u113 Z2556 113),(R Z7459 u30 30),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z299 u78 78),(R (R Z4513 u32 32) u96 96),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u88 Z1132 88),(R Z6134 u30 30),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1949,Z6999,Z1949,Z1949⟩,⟨Z2978,(R Z7721 u104 104),Z2978,Z2978⟩⟩,⟨⟨Z484,Z4944,Z484,Z484⟩,⟨Z1343,Z6442,Z1343,Z1343⟩,⟨Z2201,(R Z7173 u16 16),Z2201,Z2201⟩,Z3327⟩⟩,⟨⟨⟨Z35,Z3668,Z35,Z35⟩,⟨Z724,(R (R Z5373 u32 32) u96 96),Z724,Z724⟩,⟨Z1501,(R Z6790 u119 119),Z1501,Z1501⟩,⟨(R u45 Z2339 45),(R (R (R Z7366 u16 16) u30 30) u118 118),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z185,Z3868,Z185,Z185⟩,⟨Z989,(R (R Z5772 u32 32) u96 96),Z989,Z989⟩,⟨Z1781,(R Z6908 u30 30),Z1781,Z1781⟩,⟨(R u60 Z2643 60),Z7523,(R u60 Z2643 60),(R u60 Z2643 60)⟩⟩,⟨⟨Z341,(R (R Z4562 u32 32) u96 96),Z341,Z341⟩,⟨(R u88 Z1239 88),(R Z6242 u16 16),(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨(R Z1994 u118 118),(R (R Z7031 u118 118) u119 119),(R Z1994 u118 118),(R Z1994 u118 118)⟩,⟨(R u60 Z3067 60),(R (R Z7754 u104 104) u116 116),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z5019 u32 32) u96 96),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1359,(R Z6550 u116 116),Z1359,Z1359⟩,⟨(R u107 Z2230 107),Z7238,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3713,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z776,(R (R Z5467 u32 32) u96 96),Z776,Z776⟩,⟨Z1554,(R Z6815 u119 119),Z1554,Z1554⟩,⟨(R u128 Z2477 128),Z7398,(R u128 Z2477 128),(R u128 Z2477 128)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4009 u32 32) u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1018,Z6032,Z1018,Z1018⟩,⟨Z1840,Z6933,Z1840,Z1840⟩,⟨(R Z2755 u56 56),(R Z7584 u118 118),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4752 u78 78),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1284,Z6308,Z1284,Z1284⟩,⟨Z2050,(R Z7073 u30 30),Z2050,Z2050⟩,⟨(R u109 Z3139 109),(R (R (R Z7783 u30 30) u104 104) u118 118),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z565,(R (R (R Z5092 u32 32) u78 78) u96 96),Z565,Z565⟩,⟨Z1393,(R Z6638 u118 118),Z1393,Z1393⟩,⟨(R u43 Z2247 43),(R Z7288 u118 118),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3762,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z5609 u32 32) u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u63 (R u23 Z1590 23) 63),(R (R Z6852 u30 30) u118 118),(R u63 (R u23 Z1590 23) 63),(R u63 (R u23 Z1590 23) 63)⟩,⟨(R u113 Z2516 113),(R Z7435 u30 30),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z267,(R (R Z4274 u32 32) u96 96),Z267,Z267⟩,⟨(R Z1090 u87 87),Z6072,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R (R Z1886 u104 104) u116 116),(R Z6965 u104 104),(R (R Z1886 u104 104) u116 116),(R (R Z1886 u104 104) u116 116)⟩,⟨(R u113 Z2937 113),(R (R Z7618 u104 104) u116 116),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4860 u32 32) u96 96),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1316,(R Z6368 u30 30),Z1316,Z1316⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z7137 u30 30),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u128 Z3200 128),(R (R (R Z7843 u116 116) u118 118) u119 119),(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩,⟨⟨Z602,(R (R (R Z5148 u32 32) u78 78) u96 96),Z602,Z602⟩,⟨Z1416,Z6733,Z1416,Z1416⟩,⟨(R u45 Z2306 45),(R (R Z7311 u16 16) u30 30),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3632,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u45 Z634 45),(R (R Z5270 u32 32) u96 96),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1477,(R (R Z6770 u16 16) u30 30),Z1477,Z1477⟩,⟨(R u109 Z2327 109),(R (R Z7353 u16 16) u30 30),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z165,Z3835,Z165,Z165⟩,⟨(R u23 Z941 23),(R (R Z5715 u32 32) u96 96),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1756,(R Z6885 u16 16),Z1756,Z1756⟩,⟨Z2575,(R (R Z7474 u104 104) u116 116),Z2575,Z2575⟩⟩,⟨⟨(R u23 Z306 23),Z4532,(R u23 Z306 23),(R u23 Z306 23)⟩,⟨(R Z1146 u118 118),Z6178,(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨Z1959,(R (R Z7005 u30 30) u118 118),Z1959,Z1959⟩,⟨Z2990,(R Z7734 u30 30),Z2990,Z2990⟩⟩,⟨⟨Z499,Z4982,Z499,Z499⟩,⟨Z1347,Z6504,Z1347,Z1347⟩,⟨Z2205,(R (R Z7179 u16 16) u30 30),Z2205,Z2205⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3677,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z748 u16 16) u47 47),(R (R Z5377 u32 32) u96 96),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨Z1506,Z6796,Z1506,Z1506⟩,⟨(R u109 Z2360 109),(R (R Z7374 u16 16) u119 119),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z189,Z3876,Z189,Z189⟩,⟨Z997,Z5790,Z997,Z997⟩,⟨(R u43 Z1792 43),(R Z6918 u16 16),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2682 49),(R Z7528 u119 119),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z349 u87 87),(R (R Z4566 u32 32) u96 96),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R (R u88 (R Z1248 u87 87) 88) u96 96),(R (R Z6260 u16 16) u30 30),(R (R u88 (R Z1248 u87 87) 88) u96 96),(R (R u88 (R Z1248 u87 87) 88) u96 96)⟩,⟨Z2015,(R Z7054 u16 16),Z2015,Z2015⟩,⟨(R u60 (R Z3076 u59 59) 60),(R (R Z7759 u116 116) u118 118),(R u60 (R Z3076 u59 59) 60),(R u60 (R Z3076 u59 59) 60)⟩⟩,⟨⟨(R u43 Z530 43),Z5042,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1365,Z6562,Z1365,Z1365⟩,⟨(R u107 Z2235 107),Z7246,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3719,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z821,Z5474,Z821,Z821⟩,⟨(R (R Z1568 u78 78) u96 96),(R Z6835 u118 118),(R (R Z1568 u78 78) u96 96),(R (R Z1568 u78 78) u96 96)⟩,⟨(R u49 Z2496 49),(R Z7405 u104 104),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4081 u32 32) u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u88 Z1027 88),Z6044,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1850,Z6938,Z1850,Z1850⟩,⟨(R u63 Z2801 63),(R Z7591 u104 104),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z4774 u32 32) u96 96),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1292,(R Z6316 u30 30),Z1292,Z1292⟩,⟨Z2056,Z7085,Z2056,Z2056⟩,⟨(R Z3153 u127 127),(R (R Z7792 u30 30) u118 118),(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩,⟨⟨(R Z586 u16 16),(R Z5096 u78 78),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1398,(R (R Z6680 u116 116) u119 119),Z1398,Z1398⟩,⟨(R u43 Z2251 43),(R Z7297 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3769,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z905,(R (R Z5615 u32 32) u96 96),Z905,Z905⟩,⟨(R (R Z1619 u87 87) u96 96),(R Z6857 u104 104),(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,⟨(R u113 Z2521 113),Z7442,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z271,(R (R Z4329 u32 32) u96 96),Z271,Z271⟩,⟨Z1095,(R Z6078 u104 104),Z1095,Z1095⟩,⟨Z1890,Z6982,Z1890,Z1890⟩,⟨(R u60 Z2949 60),(R Z7625 u116 116),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4866 u32 32) u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1323,Z6406,Z1323,Z1323⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7142 u30 30) u119 119),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R (R u63 (R Z3235 u47 47) 63) u64 64)⟩,⟨⟨Z606,(R (R (R Z5152 u32 32) u78 78) u96 96),Z606,Z606⟩,⟨(R u60 Z1423 60),Z6740,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2310 45),(R (R Z7316 u16 16) u118 118),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3559⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3639,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u109 Z663 109),Z5296,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1493,(R Z6777 u16 16),Z1493,Z1493⟩,⟨(R u45 Z2331 45),(R (R Z7357 u16 16) u116 116),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z173,Z3854,Z173,Z173⟩,⟨Z971,(R (R Z5756 u32 32) u96 96),Z971,Z971⟩,⟨Z1771,(R Z6895 u104 104),Z1771,Z1771⟩,⟨(R u49 Z2588 49),(R (R Z7480 u116 116) u119 119),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u23 Z314 23),(R (R Z4554 u32 32) u96 96),(R u23 Z314 23),(R u23 Z314 23)⟩,⟨(R u23 Z1162 23),Z6204,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z1967,(R Z7013 u119 119),Z1967,Z1967⟩,⟨(R Z2994 u124 124),(R (R Z7738 u30 30) u119 119),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z506 u78 78),Z4994,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1351,(R Z6518 u118 118),Z1351,Z1351⟩,⟨(R u43 Z2216 43),Z7189,(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3392⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3690,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z753,(R (R Z5433 u32 32) u96 96),Z753,Z753⟩,⟨Z1513,(R Z6801 u116 116),Z1513,Z1513⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7381 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z193,Z3880,Z193,Z193⟩,⟨Z1004,Z5972,Z1004,Z1004⟩,⟨(R u107 Z1818 107),(R (R Z6923 u16 16) u30 30),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2694 49),(R Z7541 u116 116),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z353,(R (R Z4570 u32 32) u96 96),Z353,Z353⟩,⟨Z1258,(R (R Z6272 u16 16) u104 104),Z1258,Z1258⟩,⟨(R Z2021 u47 47),(R Z7060 u16 16),(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨(R u63 (R u45 Z3108 45) 63),(R Z7764 u118 118),(R u63 (R u45 Z3108 45) 63),(R u63 (R u45 Z3108 45) 63)⟩⟩,⟨⟨(R u107 Z545 107),(R Z5067 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1384 u59 59),(R (R Z6582 u30 30) u116 116),(R Z1384 u59 59),(R Z1384 u59 59)⟩,⟨(R u107 Z2239 107),Z7255,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3735,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z829 u78 78) u96 96),Z5482,(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨Z1572,(R Z6842 u104 104),Z1572,Z1572⟩,⟨(R u113 Z2508 113),Z7413,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z251,(R (R (R Z4150 u32 32) u78 78) u96 96),Z251,Z251⟩,⟨(R u23 Z1044 23),Z6052,(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨Z1859,Z6949,Z1859,Z1859⟩,⟨(R u63 (R u23 Z2807 23) 63),(R Z7597 u30 30),(R u63 (R u23 Z2807 23) 63),(R u63 (R u23 Z2807 23) 63)⟩⟩,⟨⟨Z390,Z4793,Z390,Z390⟩,⟨Z1304,(R Z6332 u116 116),Z1304,Z1304⟩,⟨Z2064,(R Z7098 u30 30),Z2064,Z2064⟩,⟨(R (R Z3181 u30 30) u64 64),(R (R Z7818 u104 104) u116 116),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R Z590 u16 16),(R Z5121 u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1407,Z6721,Z1407,Z1407⟩,⟨(R u107 Z2272 107),(R (R Z7301 u16 16) u104 104),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3495⟩⟩,⟨⟨⟨Z146,Z3793,Z146,Z146⟩,⟨Z920,(R (R Z5663 u32 32) u96 96),Z920,Z920⟩,⟨Z1678,(R Z6864 u116 116),Z1678,Z1678⟩,⟨(R u49 Z2525 49),(R Z7448 u116 116),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z286,(R (R Z4429 u32 32) u96 96),Z286,Z286⟩,⟨Z1114,(R Z6086 u118 118),Z1114,Z1114⟩,⟨Z1913,Z6990,Z1913,Z1913⟩,⟨(R u60 Z2958 60),(R Z7691 u104 104),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z466,(R Z4908 u78 78),Z466,Z466⟩,⟨Z1335,Z6418,Z1335,Z1335⟩,⟨Z2176,(R Z7153 u116 116),Z2176,Z2176⟩,(R u128 (R (R (R Z3313 u96 96) u124 124) u127 127) 128)⟩,⟨⟨Z611,(R Z5166 u78 78),Z611,Z611⟩,⟨(R u60 Z1433 60),Z6749,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 Z2314 109),(R (R Z7323 u16 16) u30 30),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3585,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z616,(R (R Z5212 u32 32) u96 96),Z616,Z616⟩,⟨Z1453,(R Z6760 u118 118),Z1453,Z1453⟩,⟨(R u109 Z2320 109),(R (R Z7328 u16 16) u118 118),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z158,Z3810,Z158,Z158⟩,⟨Z929,(R (R Z5670 u32 32) u96 96),Z929,Z929⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z6874 u116 116) u118 118),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2530 49),(R (R Z7456 u30 30) u116 116),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z296,(R (R Z4474 u32 32) u96 96),Z296,Z296⟩,⟨Z1126,(R Z6108 u16 16),Z1126,Z1126⟩,⟨(R u109 Z1931 109),(R Z6996 u116 116),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2965,(R Z7703 u30 30),Z2965,Z2965⟩⟩,⟨⟨Z477,(R (R Z4927 u32 32) u96 96),Z477,Z477⟩,⟨Z1340,(R Z6434 u118 118),Z1340,Z1340⟩,⟨Z2198,(R (R Z7163 u116 116) u118 118),Z2198,Z2198⟩,Z3324⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3654,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z695 u16 16) u30 30),Z5352,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1498,Z6785,Z1498,Z1498⟩,⟨(R u45 Z2336 45),(R (R Z7363 u16 16) u30 30),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z181,Z3862,Z181,Z181⟩,⟨(R Z985 u87 87),(R (R Z5766 u32 32) u96 96),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1778,Z6902,Z1778,Z1778⟩,⟨(R u60 Z2636 60),(R Z7517 u116 116),(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩,⟨⟨Z331,(R (R Z4559 u32 32) u96 96),Z331,Z331⟩,⟨(R u23 Z1167 23),(R Z6234 u16 16),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R Z1991 u104 104),(R (R Z7027 u116 116) u118 118),(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨(R u107 Z3041 107),(R Z7748 u104 104),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z5014 u32 32) u96 96),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1356,Z6538,Z1356,Z1356⟩,⟨(R u107 Z2227 107),(R Z7198 u118 118),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3708,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z773,(R (R Z5464 u32 32) u96 96),Z773,Z773⟩,⟨Z1518,Z6810,Z1518,Z1518⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R Z7390 u16 16) u116 116),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z221 65),Z3885,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1015 u24 24),(R Z6005 u104 104),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1833,(R (R Z6928 u16 16) u118 118),Z1833,Z1833⟩,⟨Z2743,(R (R Z7557 u116 116) u118 118),Z2743,Z2743⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z4733 u78 78),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1279,Z6298,Z1279,Z1279⟩,⟨(R (R Z2046 u104 104) u119 119),Z7068,(R (R Z2046 u104 104) u119 119),(R (R Z2046 u104 104) u119 119)⟩,⟨(R u63 (R u45 Z3119 45) 63),(R (R Z7777 u30 30) u116 116),(R u63 (R u45 Z3119 45) 63),(R u63 (R u45 Z3119 45) 63)⟩⟩,⟨⟨(R u107 Z556 107),(R Z5079 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1390,(R Z6620 u119 119),Z1390,Z1390⟩,⟨(R u43 Z2244 43),(R Z7274 u118 118),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3759,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5596,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u63 (R u23 Z1587 23) 63),(R Z6849 u30 30),(R u63 (R u23 Z1587 23) 63),(R u63 (R u23 Z1587 23) 63)⟩,⟨(R u113 Z2513 113),(R Z7420 u119 119),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z262,(R (R Z4214 u32 32) u96 96),Z262,Z262⟩,⟨Z1076,(R Z6066 u30 30),Z1076,Z1076⟩,⟨Z1878,Z6961,Z1878,Z1878⟩,⟨(R u113 Z2924 113),(R (R Z7602 u30 30) u119 119),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z406,(R (R Z4849 u32 32) u96 96),Z406,Z406⟩,⟨Z1310,Z6344,Z1310,Z1310⟩,⟨(R Z2075 u56 56),(R Z7128 u30 30),(R Z2075 u56 56),(R Z2075 u56 56)⟩,⟨Z3191,(R (R (R Z7834 u104 104) u116 116) u119 119),Z3191,Z3191⟩⟩,⟨⟨Z596,(R Z5140 u78 78),Z596,Z596⟩,⟨Z1412,(R Z6728 u119 119),Z1412,Z1412⟩,⟨(R u45 Z2299 45),(R Z7307 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3595,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u45 Z625 45),(R (R Z5258 u32 32) u96 96),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R (R Z1464 u96 96) u124 124),(R Z6766 u16 16),(R (R Z1464 u96 96) u124 124),(R (R Z1464 u96 96) u124 124)⟩,⟨(R u109 Z2324 109),(R (R Z7348 u16 16) u116 116),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z162,Z3817,Z162,Z162⟩,⟨Z933,(R (R Z5710 u32 32) u96 96),Z933,Z933⟩,⟨Z1746,(R Z6879 u118 118),Z1746,Z1746⟩,⟨(R u113 Z2557 113),(R Z7463 u116 116),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z300,(R (R Z4514 u32 32) u96 96),Z300,Z300⟩,⟨(R u88 Z1133 88),Z6140,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1950,(R Z7001 u30 30),Z1950,Z1950⟩,⟨Z2979,(R Z7725 u116 116),Z2979,Z2979⟩⟩,⟨⟨Z488,Z4946,Z488,Z488⟩,⟨Z1344,Z6494,Z1344,Z1344⟩,⟨Z2202,(R Z7175 u16 16),Z2202,Z2202⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3671,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z736,(R (R Z5374 u32 32) u96 96),Z736,Z736⟩,⟨Z1503,Z6791,Z1503,Z1503⟩,⟨(R u109 Z2356 109),(R (R (R Z7367 u16 16) u30 30) u119 119),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z186,Z3873,Z186,Z186⟩,⟨Z991,(R (R Z5774 u32 32) u96 96),Z991,Z991⟩,⟨Z1782,(R Z6911 u104 104),Z1782,Z1782⟩,⟨(R u60 Z2648 60),(R Z7525 u104 104),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z344,(R (R Z4563 u32 32) u96 96),Z344,Z344⟩,⟨(R u120 (R u88 Z1240 88) 120),(R Z6244 u16 16),(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,⟨(R (R Z1995 u104 104) u118 118),(R Z7032 u118 118),(R (R Z1995 u104 104) u118 118),(R (R Z1995 u104 104) u118 118)⟩,⟨(R (R u60 (R Z3073 u59 59) 60) u64 64),(R (R Z7755 u104 104) u118 118),(R (R u60 (R Z3073 u59 59) 60) u64 64),(R (R u60 (R Z3073 u59 59) 60) u64 64)⟩⟩,⟨⟨(R u43 Z521 43),Z5021,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1360,(R Z6554 u118 118),Z1360,Z1360⟩,⟨(R u107 Z2232 107),(R Z7239 u30 30),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3715,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z808,(R (R Z5468 u32 32) u96 96),Z808,Z808⟩,⟨Z1563,(R Z6830 u30 30),Z1563,Z1563⟩,⟨(R u128 Z2480 128),Z7401,(R u128 Z2480 128),(R u128 Z2480 128)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z4010 u32 32) u96 96),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u88 Z1020 88),Z6034,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1841,Z6935,Z1841,Z1841⟩,⟨(R Z2756 u56 56),Z7586,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4757 u78 78),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1286,Z6310,Z1286,Z1286⟩,⟨Z2051,(R Z7076 u104 104),Z2051,Z2051⟩,⟨(R u109 Z3141 109),(R (R (R Z7784 u30 30) u104 104) u119 119),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨Z568,(R Z5093 u78 78),Z568,Z568⟩,⟨Z1394,(R (R Z6658 u104 104) u118 118),Z1394,Z1394⟩,⟨(R u60 (R u43 Z2248 43) 60),(R Z7293 u16 16),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3763,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z883,(R (R Z5610 u32 32) u96 96),Z883,Z883⟩,⟨(R u63 Z1591 63),(R (R Z6853 u30 30) u119 119),(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨(R u113 Z2517 113),(R Z7438 u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z268,(R (R Z4275 u32 32) u96 96),Z268,Z268⟩,⟨(R Z1091 u87 87),Z6074,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R Z1887 u116 116),(R Z6966 u116 116),(R Z1887 u116 116),(R Z1887 u116 116)⟩,⟨Z2942,(R Z7621 u104 104),Z2942,Z2942⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4861 u32 32) u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1317,Z6372,Z1317,Z1317⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z7139 u30 30) u104 104),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z3209 u118 118),(R (R Z7844 u116 116) u118 118),(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩,⟨⟨Z603,(R (R (R Z5149 u32 32) u78 78) u96 96),Z603,Z603⟩,⟨(R u60 Z1417 60),Z6734,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2307 45),(R Z7313 u16 16),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3633,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u109 Z657 109),(R (R Z5271 u32 32) u96 96),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1489 u30 30),(R (R Z6773 u16 16) u104 104),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u109 Z2328 109),(R Z7354 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z166,Z3837,Z166,Z166⟩,⟨(R u23 Z954 23),(R (R Z5753 u32 32) u96 96),(R u23 Z954 23),(R u23 Z954 23)⟩,⟨Z1768,Z6886,Z1768,Z1768⟩,⟨(R u49 Z2576 49),(R (R Z7476 u104 104) u119 119),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u23 Z308 23),Z4536,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u23 Z1159 23),Z6182,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z1962,(R (R Z7006 u30 30) u119 119),Z1962,Z1962⟩,⟨Z2991,(R (R Z7735 u30 30) u104 104),Z2991,Z2991⟩⟩,⟨⟨Z500,Z4985,Z500,Z500⟩,⟨Z1348,Z6506,Z1348,Z1348⟩,⟨Z2206,(R (R Z7183 u16 16) u116 116),Z2206,Z2206⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3679,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z749 u16 16) u47 47),(R (R Z5380 u32 32) u96 96),(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨Z1507,(R Z6797 u30 30),Z1507,Z1507⟩,⟨(R u109 Z2361 109),(R (R Z7377 u16 16) u104 104),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z190,Z3877,Z190,Z190⟩,⟨Z998,Z5794,Z998,Z998⟩,⟨(R u43 Z1793 43),(R Z6919 u16 16),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2687 49),(R (R Z7533 u30 30) u104 104),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R Z350 u87 87),(R (R Z4567 u32 32) u96 96),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1254,(R Z6262 u16 16),Z1254,Z1254⟩,⟨(R Z2017 u47 47),(R Z7055 u16 16),(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨(R (R u60 (R Z3077 u59 59) 60) u64 64),(R (R Z7760 u116 116) u119 119),(R (R u60 (R Z3077 u59 59) 60) u64 64),(R (R u60 (R Z3077 u59 59) 60) u64 64)⟩⟩,⟨⟨(R u43 Z531 43),Z5045,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1366,Z6564,Z1366,Z1366⟩,⟨(R u107 Z2236 107),(R Z7248 u30 30),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3434⟩⟩,⟨⟨⟨Z87,Z3721,Z87,Z87⟩,⟨(R (R Z824 u78 78) u96 96),Z5475,(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨(R (R Z1569 u78 78) u96 96),Z6837,(R (R Z1569 u78 78) u96 96),(R (R Z1569 u78 78) u96 96)⟩,⟨(R u49 Z2505 49),(R Z7406 u116 116),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4082 u32 32) u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 Z1032 88),Z6046,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1853,(R Z6941 u116 116),Z1853,Z1853⟩,⟨(R u63 (R u23 Z2802 23) 63),(R Z7592 u116 116),(R u63 (R u23 Z2802 23) 63),(R u63 (R u23 Z2802 23) 63)⟩⟩,⟨⟨Z384,(R (R Z4789 u32 32) u96 96),Z384,Z384⟩,⟨Z1293,Z6318,Z1293,Z1293⟩,⟨Z2058,(R Z7086 u30 30),Z2058,Z2058⟩,⟨Z3158,(R Z7797 u104 104),Z3158,Z3158⟩⟩,⟨⟨(R Z587 u16 16),(R Z5097 u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1399,(R Z6694 u118 118),Z1399,Z1399⟩,⟨(R u60 (R u43 Z2252 43) 60),(R (R Z7298 u16 16) u30 30),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3771,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z906,Z5617,Z906,Z906⟩,⟨(R (R (R Z1620 u87 87) u96 96) u127 127),(R Z6858 u116 116),(R (R (R Z1620 u87 87) u96 96) u127 127),(R (R (R Z1620 u87 87) u96 96) u127 127)⟩,⟨Z2522,(R Z7444 u30 30),Z2522,Z2522⟩⟩,⟨⟨Z273,(R (R Z4330 u32 32) u96 96),Z273,Z273⟩,⟨Z1101,(R Z6080 u104 104),Z1101,Z1101⟩,⟨(R u45 Z1892 45),(R Z6983 u30 30),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u60 Z2950 60),(R (R Z7627 u118 118) u119 119),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z455,Z4868,Z455,Z455⟩,⟨Z1327,Z6410,Z1327,Z1327⟩,⟨Z2155,(R Z7143 u30 30),Z2155,Z2155⟩,(R (R u63 (R (R Z3236 u47 47) u59 59) 63) u64 64)⟩,⟨⟨Z608,(R (R (R Z5155 u32 32) u78 78) u96 96),Z608,Z608⟩,⟨Z1427,(R Z6742 u104 104),Z1427,Z1427⟩,⟨(R u45 Z2311 45),(R Z7318 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3560⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3641,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u109 Z664 109),(R (R Z5317 u32 32) u96 96),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1494,Z6779,Z1494,Z1494⟩,⟨(R u45 Z2332 45),(R (R Z7358 u16 16) u118 118),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z175,Z3858,Z175,Z175⟩,⟨Z972,(R (R Z5759 u32 32) u96 96),Z972,Z972⟩,⟨Z1772,(R Z6896 u116 116),Z1772,Z1772⟩,⟨(R u49 Z2591 49),(R (R Z7483 u118 118) u119 119),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u23 Z317 23),(R (R Z4555 u32 32) u96 96),(R u23 Z317 23),(R u23 Z317 23)⟩,⟨(R u23 Z1163 23),Z6206,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z1968,(R Z7016 u104 104),Z1968,Z1968⟩,⟨(R Z2995 u124 124),(R Z7739 u30 30),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R Z507 u78 78),Z4996,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1352,Z6526,Z1352,Z1352⟩,⟨(R u43 Z2218 43),Z7191,(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z3393⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3691,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z755,Z5435,Z755,Z755⟩,⟨Z1514,(R Z6802 u118 118),Z1514,Z1514⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R (R Z7383 u16 16) u104 104) u116 116),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z194,Z3881,Z194,Z194⟩,⟨Z1005,Z5978,Z1005,Z1005⟩,⟨(R u107 Z1819 107),(R Z6924 u16 16),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2725 113),(R Z7547 u116 116),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z354,(R (R Z4571 u32 32) u96 96),Z354,Z354⟩,⟨Z1273,(R (R Z6278 u16 16) u118 118),Z1273,Z1273⟩,⟨(R Z2022 u47 47),(R (R Z7062 u16 16) u104 104),(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨(R u45 Z3111 45),(R Z7766 u119 119),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R u107 Z547 107),(R Z5068 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1385 u59 59),(R (R Z6586 u30 30) u118 118),(R Z1385 u59 59),(R Z1385 u59 59)⟩,⟨(R u107 Z2240 107),(R Z7258 u30 30),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3739,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5483,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u23 Z1583 23),(R Z6843 u116 116),(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R u113 Z2509 113),(R Z7414 u30 30),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z255,(R (R (R Z4152 u32 32) u78 78) u96 96),Z255,Z255⟩,⟨(R u23 Z1045 23),Z6058,(R u23 Z1045 23),(R u23 Z1045 23)⟩,⟨Z1861,(R Z6950 u30 30),Z1861,Z1861⟩,⟨Z2893,(R Z7598 u30 30),Z2893,Z2893⟩⟩,⟨⟨(R u88 Z391 88),Z4802,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1305,(R Z6336 u118 118),Z1305,Z1305⟩,⟨Z2067,(R Z7101 u104 104),Z2067,Z2067⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7821 u104 104),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R Z591 u16 16),(R Z5122 u78 78),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1408,(R Z6722 u30 30),Z1408,Z1408⟩,⟨(R u107 Z2273 107),(R (R Z7302 u16 16) u116 116),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3496⟩⟩,⟨⟨⟨Z148,Z3794,Z148,Z148⟩,⟨Z923,(R (R Z5664 u32 32) u96 96),Z923,Z923⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z6869 u104 104) u116 116),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2526 49),(R Z7449 u118 118),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z289,(R (R Z4430 u32 32) u96 96),Z289,Z289⟩,⟨(R (R Z1119 u24 24) u30 30),(R Z6088 u118 118),(R (R Z1119 u24 24) u30 30),(R (R Z1119 u24 24) u30 30)⟩,⟨(R u109 Z1918 109),(R Z6992 u30 30),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u60 Z2959 60),(R Z7693 u118 118),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z469,(R Z4909 u78 78),Z469,Z469⟩,⟨Z1336,Z6420,Z1336,Z1336⟩,⟨Z2177,(R (R Z7158 u104 104) u116 116),Z2177,Z2177⟩,Z3317⟩,⟨⟨Z612,(R Z5170 u78 78),Z612,Z612⟩,⟨(R Z1434 u32 32),Z6753,(R Z1434 u32 32),(R Z1434 u32 32)⟩,⟨(R u109 Z2315 109),(R Z7324 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3586,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z617,(R (R Z5237 u32 32) u96 96),Z617,Z617⟩,⟨(R Z1460 u96 96),Z6762,(R Z1460 u96 96),(R Z1460 u96 96)⟩,⟨(R u109 Z2321 109),(R Z7330 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z159,Z3811,Z159,Z159⟩,⟨Z930,Z5672,Z930,Z930⟩,⟨Z1731,(R (R Z6875 u116 116) u119 119),Z1731,Z1731⟩,⟨(R u49 Z2531 49),(R (R Z7457 u30 30) u118 118),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4475 u32 32) u96 96),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1127,Z6110,Z1127,Z1127⟩,⟨Z1939,(R Z6997 u118 118),Z1939,Z1939⟩,⟨Z2966,(R Z7714 u118 118),Z2966,Z2966⟩⟩,⟨⟨Z478,(R (R Z4942 u32 32) u96 96),Z478,Z478⟩,⟨Z1341,(R Z6436 u118 118),Z1341,Z1341⟩,⟨Z2199,(R (R Z7164 u116 116) u119 119),Z2199,Z2199⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3656,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z696 u30 30),(R (R Z5353 u32 32) u96 96),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1499,(R Z6787 u104 104),Z1499,Z1499⟩,⟨(R u45 Z2337 45),(R (R (R Z7364 u16 16) u30 30) u104 104),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z182,Z3863,Z182,Z182⟩,⟨Z986,(R (R Z5768 u32 32) u96 96),Z986,Z986⟩,⟨Z1779,Z6906,Z1779,Z1779⟩,⟨(R u60 Z2637 60),Z7520,(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨Z333,(R (R Z4560 u32 32) u96 96),Z333,Z333⟩,⟨(R u23 Z1168 23),(R Z6236 u16 16),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R (R Z1992 u104 104) u118 118),(R (R Z7028 u116 116) u119 119),(R (R Z1992 u104 104) u118 118),(R (R Z1992 u104 104) u118 118)⟩,⟨(R u107 Z3045 107),(R Z7749 u116 116),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z512,(R (R Z5015 u32 32) u96 96),Z512,Z512⟩,⟨Z1357,Z6540,Z1357,Z1357⟩,⟨(R u107 Z2228 107),Z7200,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3710,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z774,(R (R Z5465 u32 32) u96 96),Z774,Z774⟩,⟨Z1550,(R Z6812 u104 104),Z1550,Z1550⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z7392 u16 16) u118 118) u119 119),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z225 65),Z3886,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u88 Z1016 88),(R Z6012 u116 116),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1837,(R (R Z6929 u16 16) u119 119),Z1837,Z1837⟩,⟨Z2753,(R (R Z7558 u116 116) u119 119),Z2753,Z2753⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4741 u32 32) u96 96),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1281,Z6300,Z1281,Z1281⟩,⟨(R (R Z2047 u104 104) u119 119),Z7069,(R (R Z2047 u104 104) u119 119),(R (R Z2047 u104 104) u119 119)⟩,⟨(R u63 (R u45 Z3121 45) 63),(R (R Z7778 u30 30) u118 118),(R u63 (R u45 Z3121 45) 63),(R u63 (R u45 Z3121 45) 63)⟩⟩,⟨⟨(R u107 Z557 107),(R Z5082 u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1391,Z6624,Z1391,Z1391⟩,⟨(R u60 (R u43 Z2245 43) 60),(R Z7281 u104 104),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3760,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z5598 u32 32) u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u63 Z1588 63),(R (R Z6850 u30 30) u104 104),(R u63 Z1588 63),(R u63 Z1588 63)⟩,⟨(R u113 Z2514 113),Z7421,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z263,(R (R Z4215 u32 32) u96 96),Z263,Z263⟩,⟨Z1077,(R Z6068 u30 30),Z1077,Z1077⟩,⟨(R (R Z1884 u104 104) u116 116),(R Z6962 u30 30),(R (R Z1884 u104 104) u116 116),(R (R Z1884 u104 104) u116 116)⟩,⟨(R u113 Z2928 113),(R Z7608 u118 118),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4851,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1311,Z6350,Z1311,Z1311⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7132 u116 116),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u128 Z3196 128),(R (R Z7838 u104 104) u118 118),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨Z597,(R Z5141 u78 78),Z597,Z597⟩,⟨Z1413,Z6729,Z1413,Z1413⟩,⟨(R u45 Z2300 45),(R Z7309 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3613,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u45 Z627 45),(R (R Z5268 u32 32) u96 96),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R (R Z1465 u96 96) u124 124),(R Z6768 u16 16),(R (R Z1465 u96 96) u124 124),(R (R Z1465 u96 96) u124 124)⟩,⟨(R u109 Z2325 109),(R (R Z7349 u16 16) u118 118),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z163,Z3823,Z163,Z163⟩,⟨Z934,(R (R Z5711 u32 32) u96 96),Z934,Z934⟩,⟨Z1754,(R Z6881 u119 119),Z1754,Z1754⟩,⟨(R u113 Z2558 113),(R Z7464 u118 118),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z302,(R (R Z4515 u32 32) u96 96),Z302,Z302⟩,⟨(R u88 Z1135 88),(R Z6158 u119 119),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1955,(R (R Z7003 u30 30) u104 104),Z1955,Z1955⟩,⟨Z2982,(R Z7728 u118 118),Z2982,Z2982⟩⟩,⟨⟨Z489,(R (R Z4956 u32 32) u96 96),Z489,Z489⟩,⟨Z1345,Z6496,Z1345,Z1345⟩,⟨Z2203,(R Z7177 u16 16),Z2203,Z2203⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3672,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z746 u16 16) u47 47),(R (R Z5375 u32 32) u96 96),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨Z1504,Z6793,Z1504,Z1504⟩,⟨(R u109 Z2357 109),(R (R Z7368 u16 16) u30 30),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z187,Z3874,Z187,Z187⟩,⟨Z992,(R (R Z5777 u32 32) u96 96),Z992,Z992⟩,⟨Z1784,Z6915,Z1784,Z1784⟩,⟨(R Z2651 u56 56),(R Z7526 u116 116),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R Z347 u87 87),(R (R Z4564 u32 32) u96 96),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u120 (R u88 Z1243 88) 120),(R Z6252 u16 16),(R u120 (R u88 Z1243 88) 120),(R u120 (R u88 Z1243 88) 120)⟩,⟨Z1996,(R Z7034 u119 119),Z1996,Z1996⟩,⟨(R (R u60 (R Z3074 u59 59) 60) u64 64),(R (R Z7756 u104 104) u119 119),(R (R u60 (R Z3074 u59 59) 60) u64 64),(R (R u60 (R Z3074 u59 59) 60) u64 64)⟩⟩,⟨⟨(R u43 Z522 43),Z5023,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1361,(R Z6556 u118 118),Z1361,Z1361⟩,⟨(R u107 Z2233 107),(R Z7242 u104 104),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3428⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3716,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z810,(R (R Z5471 u32 32) u96 96),Z810,Z810⟩,⟨(R (R Z1566 u78 78) u96 96),(R Z6833 u104 104),(R (R Z1566 u78 78) u96 96),(R (R Z1566 u78 78) u96 96)⟩,⟨(R Z2483 u104 104),(R Z7402 u30 30),(R Z2483 u104 104),(R Z2483 u104 104)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4011 u32 32) u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1021 88),(R Z6038 u16 16),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1847,Z6936,Z1847,Z1847⟩,⟨(R Z2757 u56 56),(R Z7588 u30 30),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z380,(R (R (R Z4758 u32 32) u78 78) u96 96),Z380,Z380⟩,⟨Z1287,Z6312,Z1287,Z1287⟩,⟨Z2053,(R Z7077 u116 116),Z2053,Z2053⟩,⟨(R u109 Z3150 109),(R (R (R Z7787 u30 30) u116 116) u118 118),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z573,(R Z5094 u78 78),Z573,Z573⟩,⟨Z1395,(R (R Z6674 u116 116) u118 118),Z1395,Z1395⟩,⟨(R u43 Z2249 43),(R Z7294 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3764,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z894,(R (R Z5611 u32 32) u96 96),Z894,Z894⟩,⟨(R u63 (R u23 Z1592 23) 63),(R Z6854 u30 30),(R u63 (R u23 Z1592 23) 63),(R u63 (R u23 Z1592 23) 63)⟩,⟨(R u113 Z2518 113),(R Z7439 u116 116),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z269,(R (R Z4276 u32 32) u96 96),Z269,Z269⟩,⟨Z1093,Z6076,Z1093,Z1093⟩,⟨(R (R Z1888 u104 104) u116 116),(R Z6968 u119 119),(R (R Z1888 u104 104) u116 116),(R (R Z1888 u104 104) u116 116)⟩,⟨Z2946,(R (R Z7623 u116 116) u118 118),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4862 u32 32) u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1321,(R Z6386 u118 118),Z1321,Z1321⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z7140 u30 30) u116 116),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R (R u63 (R (R Z3232 u47 47) u59 59) 63) u64 64),(R (R Z7846 u116 116) u119 119),(R (R u63 (R (R Z3232 u47 47) u59 59) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u59 59) 63) u64 64)⟩⟩,⟨⟨Z604,(R (R (R Z5150 u32 32) u78 78) u96 96),Z604,Z604⟩,⟨Z1421,Z6735,Z1421,Z1421⟩,⟨(R u45 Z2308 45),(R (R Z7314 u16 16) u104 104),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3635,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u109 Z659 109),(R (R Z5272 u32 32) u96 96),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1490 u30 30),(R (R Z6774 u16 16) u116 116),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨Z2329,(R Z7355 u16 16),Z2329,Z2329⟩⟩,⟨⟨Z167,Z3847,Z167,Z167⟩,⟨Z960,(R (R Z5754 u32 32) u96 96),Z960,Z960⟩,⟨Z1769,Z6888,Z1769,Z1769⟩,⟨(R u49 Z2578 49),(R Z7477 u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z309,Z4548,Z309,Z309⟩,⟨(R u23 Z1160 23),Z6194,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z1964,(R Z7007 u30 30),Z1964,Z1964⟩,⟨Z2992,(R (R Z7736 u30 30) u116 116),Z2992,Z2992⟩⟩,⟨⟨Z501,(R (R Z4992 u32 32) u96 96),Z501,Z501⟩,⟨Z1349,(R Z6514 u116 116),Z1349,Z1349⟩,⟨(R u43 Z2212 43),(R (R Z7184 u16 16) u118 118),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3680,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z750 u47 47),Z5382,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1509,Z6798,Z1509,Z1509⟩,⟨(R u109 Z2363 109),(R (R Z7378 u16 16) u116 116),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z191,Z3878,Z191,Z191⟩,⟨Z999,Z5962,Z999,Z999⟩,⟨Z1807,(R Z6921 u16 16),Z1807,Z1807⟩,⟨(R u49 Z2688 49),(R (R Z7534 u30 30) u116 116),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z351 u87 87),(R (R Z4568 u32 32) u96 96),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1255,(R Z6264 u16 16),Z1255,Z1255⟩,⟨(R Z2018 u47 47),(R Z7058 u16 16),(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7761 u116 116),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z533,(R (R (R Z5063 u32 32) u78 78) u96 96),Z533,Z533⟩,⟨(R Z1382 u59 59),(R Z6572 u30 30),(R Z1382 u59 59),(R Z1382 u59 59)⟩,⟨(R u107 Z2237 107),(R Z7251 u104 104),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3436⟩⟩,⟨⟨⟨Z88,Z3722,Z88,Z88⟩,⟨(R (R Z826 u78 78) u96 96),Z5476,(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨(R Z1570 u78 78),(R Z6839 u30 30),(R Z1570 u78 78),(R Z1570 u78 78)⟩,⟨(R u113 Z2506 113),(R Z7408 u119 119),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z244,(R (R Z4083 u32 32) u96 96),Z244,Z244⟩,⟨(R Z1039 u116 116),Z6048,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1856,(R Z6943 u119 119),Z1856,Z1856⟩,⟨(R u63 Z2804 63),(R Z7593 u118 118),(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨(R u88 Z385 88),Z4790,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1301,Z6320,Z1301,Z1301⟩,⟨Z2060,(R Z7090 u116 116),Z2060,Z2060⟩,⟨(R Z3179 u64 64),(R Z7798 u116 116),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z588 u16 16),(R (R (R Z5117 u32 32) u78 78) u96 96),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1400,(R Z6715 u16 16),Z1400,Z1400⟩,⟨(R u107 Z2269 107),(R Z7299 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3491⟩⟩,⟨⟨⟨Z139,Z3773,Z139,Z139⟩,⟨Z907,Z5619,Z907,Z907⟩,⟨(R (R (R Z1622 u87 87) u96 96) u127 127),(R Z6860 u119 119),(R (R (R Z1622 u87 87) u96 96) u127 127),(R (R (R Z1622 u87 87) u96 96) u127 127)⟩,⟨(R u49 Z2523 49),Z7445,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z277,(R (R Z4331 u32 32) u96 96),Z277,Z277⟩,⟨Z1102,(R Z6082 u116 116),Z1102,Z1102⟩,⟨(R u45 Z1898 45),(R Z6987 u116 116),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2952,(R Z7628 u118 118),Z2952,Z2952⟩⟩,⟨⟨Z459,Z4870,Z459,Z459⟩,⟨(R Z1333 u30 30),(R Z6414 u30 30),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨Z2170,(R Z7146 u104 104),Z2170,Z2170⟩,(R u63 (R (R Z3237 u47 47) u59 59) 63)⟩,⟨⟨Z609,(R Z5159 u78 78),Z609,Z609⟩,⟨(R u60 Z1428 60),(R Z6743 u116 116),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R (R u45 Z2312 45) u47 47),(R Z7321 u16 16),(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,Z3561⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3649,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z692 u16 16) u30 30),(R (R Z5342 u32 32) u96 96),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1495,Z6782,Z1495,Z1495⟩,⟨(R u45 Z2333 45),(R (R Z7359 u16 16) u119 119),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z176,Z3859,Z176,Z176⟩,⟨Z982,(R (R Z5761 u32 32) u96 96),Z982,Z982⟩,⟨Z1774,(R Z6898 u119 119),Z1774,Z1774⟩,⟨(R u113 Z2616 113),(R Z7484 u118 118),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u23 Z320 23),(R (R Z4556 u32 32) u96 96),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u23 Z1164 23),(R Z6214 u116 116),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z1976,(R (R Z7022 u104 104) u116 116),Z1976,Z1976⟩,⟨(R Z2996 u124 124),Z7741,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z5002 u32 32) u96 96),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1353,Z6528,Z1353,Z1353⟩,⟨(R u43 Z2223 43),Z7192,(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3394⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3694,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z758,(R (R Z5444 u32 32) u96 96),Z758,Z758⟩,⟨Z1515,(R Z6803 u119 119),Z1515,Z1515⟩,⟨Z2435,(R (R (R Z7384 u16 16) u104 104) u118 118),Z2435,Z2435⟩⟩,⟨⟨(R u1 Z195 1),Z3882,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1009,Z5986,Z1009,Z1009⟩,⟨(R u107 Z1827 107),(R Z6925 u16 16),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2726 113),(R (R Z7552 u104 104) u116 116),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z357,(R (R Z4572 u32 32) u96 96),Z357,Z357⟩,⟨Z1275,(R (R Z6280 u16 16) u118 118),Z1275,Z1275⟩,⟨Z2035,(R (R Z7064 u16 16) u118 118),Z2035,Z2035⟩,⟨(R u45 Z3113 45),(R (R Z7772 u30 30) u118 118),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R u107 Z548 107),(R Z5071 u78 78),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1387,(R (R Z6588 u30 30) u118 118),Z1387,Z1387⟩,⟨(R u107 Z2241 107),(R (R Z7259 u30 30) u104 104),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3741,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z5489,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1584,(R Z6844 u118 118),Z1584,Z1584⟩,⟨(R u113 Z2510 113),Z7415,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z256,(R Z4166 u78 78),Z256,Z256⟩,⟨(R u23 Z1046 23),Z6062,(R u23 Z1046 23),(R u23 Z1046 23)⟩,⟨Z1862,(R Z6953 u104 104),Z1862,Z1862⟩,⟨(R u49 Z2902 49),(R (R Z7599 u30 30) u104 104),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z4803 u32 32) u96 96),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1306,(R Z6338 u119 119),Z1306,Z1306⟩,⟨(R Z2072 u56 56),(R Z7102 u116 116),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R (R Z3184 u30 30) u64 64),(R (R Z7824 u116 116) u119 119),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨Z592,(R Z5125 u78 78),Z592,Z592⟩,⟨Z1409,Z6723,Z1409,Z1409⟩,⟨(R u107 Z2275 107),(R (R Z7303 u16 16) u118 118),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3498⟩⟩,⟨⟨⟨Z150,Z3795,Z150,Z150⟩,⟨Z924,(R (R Z5665 u32 32) u96 96),Z924,Z924⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z6870 u104 104) u118 118),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2527 49),(R Z7450 u119 119),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z292,(R (R Z4431 u32 32) u96 96),Z292,Z292⟩,⟨(R u88 Z1122 88),(R Z6092 u119 119),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u109 Z1924 109),Z6993,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u60 Z2960 60),Z7695,(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨Z471,(R (R (R Z4911 u32 32) u78 78) u96 96),Z471,Z471⟩,⟨Z1337,Z6422,Z1337,Z1337⟩,⟨Z2178,(R (R Z7159 u104 104) u118 118),Z2178,Z2178⟩,Z3318⟩,⟨⟨Z613,(R Z5172 u78 78),Z613,Z613⟩,⟨Z1441,(R Z6755 u30 30),Z1441,Z1441⟩,⟨(R u109 Z2316 109),(R Z7325 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3575⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41489 ok41489)
