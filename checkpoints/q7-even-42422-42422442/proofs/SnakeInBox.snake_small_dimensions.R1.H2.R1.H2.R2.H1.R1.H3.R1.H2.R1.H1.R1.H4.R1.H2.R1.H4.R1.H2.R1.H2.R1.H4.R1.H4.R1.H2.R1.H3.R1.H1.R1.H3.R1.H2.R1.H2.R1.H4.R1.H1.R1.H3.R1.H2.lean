import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
private def s42511 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408201) (lf 57349) (lf 57349)) (node (lf 123708011454623) (lf 7822131135164449013776) (lf 123708011454623) (lf 123708011454623)) (node (lf 7181279307) (lf 140746615840776) (lf 7181279307) (lf 7181279307)) (node (lf 1049465172316979368) (lf 936825693676109836) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 79791760605869319544422404) (lf 3391869) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 128104447402121) (lf 7527136356769936703512) (lf 128104447402121) (lf 128104447402121)) (node (lf 14027448521) (lf 122608298491966) (lf 14027448521) (lf 14027448521)) (node (lf 17248936145) (lf 12617777208) (lf 17248936145) (lf 17248936145))) (node (node (lf 87420906365067) (lf 1143997876692082712) (lf 87420906365067) (lf 87420906365067)) (node (lf 103366039732372) (lf 9371954882630858309662) (lf 103366039732372) (lf 103366039732372)) (node (lf 729173) (lf 12617146424) (lf 729173) (lf 729173)) (node (lf 2072701) (lf 936856480001851440) (lf 2072701) (lf 2072701))) (node (node (lf 14295408773) (lf 918841539252813888) (lf 14295408773) (lf 14295408773)) (node (lf 1630403) (lf 7822320312737077985344) (lf 1630403) (lf 1630403)) (node (lf 876645) (lf 747685508200841224) (lf 876645) (lf 876645)) (lf 3178773))) (node (node (node (lf 1335435) (lf 3424597) (lf 1335435) (lf 1335435)) (node (lf 1400995) (lf 1135001673762045968) (lf 1400995) (lf 1400995)) (node (lf 59928820162573) (lf 882782498349154316) (lf 59928820162573) (lf 59928820162573)) (node (lf 16846250155) (lf 87970460073998) (lf 16846250155) (lf 16846250155))) (node (node (lf 110512261177481) (lf 138551552344099) (lf 110512261177481) (lf 110512261177481)) (node (lf 103915460059277) (lf 9371873814539030609944) (lf 103915460059277) (lf 103915460059277)) (node (lf 696403) (lf 122608164306980) (lf 696403) (lf 696403)) (node (lf 16846315699) (lf 140750240350270) (lf 16846315699) (lf 16846315699))) (node (node (lf 9346855575561) (lf 954870333990141982) (lf 9346855575561) (lf 9346855575561)) (node (lf 4362543129) (lf 9371810772940340330536) (lf 4362543129) (lf 4362543129)) (node (lf 1007691) (lf 122609506680912) (lf 1007691) (lf 1007691)) (node (lf 9335178535360133824700) (lf 140751447654456) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1302679) (lf 927851487487967304) (lf 1302679) (lf 1302679)) (node (lf 117111478853765) (lf 9298167925027583557696) (lf 117111478853765) (lf 117111478853765)) (node (lf 1597603) (lf 846767998537875464) (lf 1597603) (lf 1597603)) (lf 3522845))) (node (node (node (lf 11074084997) (lf 3440993) (lf 11074084997) (lf 11074084997)) (node (lf 8412490009117514285188) (lf 9298113855443775946768) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8707854107422429315212) (lf 1004417075643023374) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906676941) (lf 855771900063236116) (lf 15906676941) (lf 15906676941))) (node (node (lf 11476770955) (lf 954870333050617872) (lf 11476770955) (lf 11476770955)) (node (lf 16040583339) (lf 900814494077878302) (lf 16040583339) (lf 16040583339)) (node (lf 9003002018649834406084) (lf 1099000915765919782) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1135041812513980628) (lf 8781397866791225835556) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 114908697059469) (lf 918841537642201128) (lf 114908697059469) (lf 114908697059469)) (node (lf 8523358271) (lf 9298167911833444024360) (lf 8523358271) (lf 8523358271)) (node (lf 9224371956932425629850) (lf 1044942872669478980) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17249067201) (lf 1153049061109858372) (lf 17249067201) (lf 17249067201))) (node (node (lf 720660063086346376) (lf 1135020368882270286) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 15503843527) (lf 9298113888429124780108) (lf 15503843527) (lf 15503843527)) (node (lf 16443613413) (lf 882808890184990728) (lf 16443613413) (lf 16443613413)) (lf 3162411))) (node (node (node (lf 11208302727) (lf 3342701) (lf 11208302727) (lf 11208302727)) (node (lf 31339370061863) (lf 7084306412609045069848) (lf 31339370061863) (lf 31339370061863)) (node (lf 1712209) (lf 1062972117538930708) (lf 1712209) (lf 1712209)) (node (lf 17114718443) (lf 1044925284241702948) (lf 17114718443) (lf 17114718443))) (node (node (lf 112711552868493) (lf 864780748853870616) (lf 112711552868493) (lf 112711552868493)) (node (lf 1369129474381381648) (lf 7822320294045380313118) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 1777875) (lf 116011630624816) (lf 1777875) (lf 1777875)) (node (lf 1693418338862694456) (lf 1044926379994841126) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 10403094675) (lf 116559775957027) (lf 10403094675) (lf 10403094675)) (node (lf 175926223028272) (lf 954875282731991116) (lf 175926223028272) (lf 175926223028272)) (node (lf 1843297) (lf 140753462091886) (lf 1843297) (lf 1843297)) (lf 3326211)) (node (node (lf 1288081174635470862) (lf 1144052852273938467) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 128106595147973) (lf 630578720192692232) (lf 128106595147973) (lf 128106595147973)) (node (lf 15503777959) (lf 1152999579327774732) (lf 15503777959) (lf 15503777959)) (lf 3359035)))) (node (node (node (node (lf 155655) (lf 3539273) (lf 155655) (lf 155655)) (node (lf 123708011454609) (lf 774711504548462608) (lf 123708011454609) (lf 123708011454609)) (node (lf 13893214411) (lf 122606285062156) (lf 13893214411) (lf 13893214411)) (node (lf 7315742795) (lf 1071933684510556172) (lf 7315742795) (lf 7315742795))) (node (node (lf 92918464454791) (lf 3506557) (lf 92918464454791) (lf 92918464454791)) (node (lf 1044928033423917192) (lf 9298023787849274884120) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14027448465) (lf 122609506451536) (lf 14027448465) (lf 14027448465)) (node (lf 17248886993) (lf 127554087092280) (lf 17248886993) (lf 17248886993))) (node (node (lf 9731956871) (lf 94568603738142) (lf 9731956871) (lf 9731956871)) (node (lf 1098981675118133396) (lf 918828893258481704) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 6510288921) (lf 114354779979832) (lf 6510288921) (lf 6510288921)) (node (lf 208915598884972) (lf 936846584397103154) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 2080579607) (lf 954868685058244672) (lf 2080579607) (lf 2080579607)) (node (lf 55530505183301) (lf 7600977398250670227520) (lf 55530505183301) (lf 55530505183301)) (node (lf 106994141370981130044981282) (lf 103364831543304) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3293463))) (node (node (node (lf 1089541) (lf 3359063) (lf 1089541) (lf 1089541)) (node (lf 1315106069458231330) (lf 7600923328666862616592) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 12249124497688531386380) (lf 1044957718492545036) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 68726792478797) (lf 1044923084010487822) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 7379454313395251101828) (lf 94567663951888) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 130304812884133) (lf 9298167903037351002136) (lf 130304812884133) (lf 130304812884133)) (node (lf 1745107) (lf 1044957720103157796) (lf 1745107) (lf 1745107)) (node (lf 7852679253) (lf 1098992669026058320) (lf 7852679253) (lf 7852679253))) (node (node (lf 44531361898505) (lf 1008913529518686238) (lf 44531361898505) (lf 44531361898505)) (node (lf 172627486720042) (lf 8265042157312772997160) (lf 172627486720042) (lf 172627486720042)) (node (lf 1810635) (lf 130856850522222) (lf 1810635) (lf 1810635)) (node (lf 14093884496544902398014) (lf 936856487249707076) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 31337759301653) (lf 1144024269602144328) (lf 31337759301653) (lf 31337759301653)) (node (lf 8412670172896167502018) (lf 9371864833728054919240) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047258181) (lf 74770549178376) (lf 7047258181) (lf 7047258181)) (lf 3473695))) (node (node (node (lf 13221601413) (lf 3539297) (lf 13221601413) (lf 13221601413)) (node (lf 10847144904496058220550) (lf 9372080975723843518480) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 61028331806735) (lf 140752454795278) (lf 61028331806735) (lf 61028331806735)) (node (lf 15906480301) (lf 140748226986004) (lf 15906480301) (lf 15906480301))) (node (node (lf 7453250302387237781643) (lf 1134986279256612880) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16040386703) (lf 1008900885134966814) (lf 16040386703) (lf 16040386703)) (node (lf 9003002017000365523092) (lf 122608164356138) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 974951) (lf 1044925280483147812) (lf 974951) (lf 974951))) (node (node (lf 88520417976457) (lf 1008913530189774888) (lf 88520417976457) (lf 88520417976457)) (node (lf 12953575583) (lf 918839888643194944) (lf 12953575583) (lf 12953575583)) (node (lf 14832804045) (lf 1099000917779185732) (lf 14832804045) (lf 14832804045)) (lf 141304224555201)) (node (node (lf 972865490711134344) (lf 1008922877850550356) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1646665) (lf 9372081008709192351820) (lf 1646665) (lf 1646665)) (node (lf 16443547813) (lf 7674701293364533772296) (lf 16443547813) (lf 16443547813)) (lf 3326251))) (node (node (node (lf 7305658333200028598407) (lf 3482023) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 31339370061861) (lf 8264898033328603856920) (lf 31339370061861) (lf 31339370061861)) (node (lf 53331750412361) (lf 122606687879206) (lf 53331750412361) (lf 53331750412361)) (node (lf 16040911055) (lf 936839992696242214) (lf 16040911055) (lf 16040911055))) (node (node (lf 918828891648401546) (lf 918841536568459288) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1990835) (lf 7822338308443889827870) (lf 1990835) (lf 1990835)) (node (lf 1777815) (lf 127550328823856) (lf 1777815) (lf 1777815)) (node (lf 2056315) (lf 936852087995236394) (lf 2056315) (lf 2056315))) (node (node (lf 1677893651) (lf 123156846370912) (lf 1677893651) (lf 1677893651)) (node (lf 141300197744801) (lf 954876382243618894) (lf 141300197744801) (lf 141300197744801)) (node (lf 193520556818512) (lf 630578717843881992) (lf 193520556818512) (lf 193520556818512)) (lf 3227913)) (node (node (lf 88521357582479) (lf 5829855753602429288464) (lf 88521357582479) (lf 88521357582479)) (node (lf 128107668906181) (lf 122606285029384) (lf 128107668906181) (lf 128107668906181)) (node (lf 7047274537) (lf 87970325856268) (lf 7047274537) (lf 7047274537)) (lf 3350935)))) (node (node (node (node (lf 1204357) (lf 3457357) (lf 1204357) (lf 1204357)) (node (lf 1008911880453079184) (lf 9297915697060171284496) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 13893197963) (lf 76971384373260) (lf 13893197963) (lf 13893197963)) (node (lf 7449960491) (lf 140750105968652) (lf 7449960491) (lf 7449960491))) (node (node (lf 110512261111943) (lf 3408255) (lf 110512261111943) (lf 110512261111943)) (node (lf 1400875) (lf 7822320290746845429784) (lf 1400875) (lf 1400875)) (node (lf 15101206733) (lf 130856850292846) (lf 15101206733) (lf 15101206733)) (node (lf 140753462198480) (lf 104466222415934) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 10671480971) (lf 878307491057238046) (lf 10671480971) (lf 10671480971)) (node (lf 104465551376534) (lf 1135001675372658728) (lf 104465551376534) (lf 104465551376534)) (node (lf 15101272277) (lf 130856849883192) (lf 15101272277) (lf 15101272277)) (node (lf 141304224719069) (lf 127555966140472) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10256524826167014998022) (lf 1008913531800387648) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 97926681115943860034904130) (lf 9371864829330008408128) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1876131) (lf 1098966279136378888) (lf 1876131) (lf 1876131)) (lf 3473689))) (node (node (node (lf 1409392645) (lf 3359067) (lf 1409392645) (lf 1409392645)) (node (lf 11611218085) (lf 9371810759746200797200) (lf 11611218085) (lf 11611218085)) (node (lf 130306155323589) (lf 140746884276236) (lf 130306155323589) (lf 130306155323589)) (node (lf 1639378441399468108) (lf 846767998940528654) (lf 1639378441399468108) (lf 1639378441399468108))) (node (node (lf 1138699) (lf 864780748316999696) (lf 1138699) (lf 1138699)) (node (lf 1062952877763674276) (lf 7084306415907579953182) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1744981) (lf 140748494888996) (lf 1744981) (lf 1744981)) (node (lf 13724936101522781798484) (lf 140753327358060) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 44533509398541) (lf 1144021518340046878) (lf 44533509398541) (lf 44533509398541)) (node (lf 1414197357364789290) (lf 9298077839840896450600) (lf 1414197357364789290) (lf 1414197357364789290)) (node (lf 2056415) (lf 1004410481794383934) (lf 2056415) (lf 2056415)) (node (lf 9445881521099733975230) (lf 1062963873886077008) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10330573011789929414664) (lf 1008918479804039244) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 8412670172895966150788) (lf 9371900862525073948744) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315693605) (lf 140746615554056) (lf 7315693605) (lf 7315693605)) (lf 3195173))) (node (node (node (lf 7231862348606289805445) (lf 3342691) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1368199) (lf 7379409281792660979736) (lf 1368199) (lf 1368199)) (node (lf 100949364644900102929465414) (lf 1004396185324437524) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104127393965) (lf 936830091722686484) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1140957189) (lf 1143993478645571600) (lf 1140957189) (lf 1140957189)) (node (lf 130853293572238) (lf 7527136360068471586846) (lf 130853293572238) (lf 130853293572238)) (node (lf 974931) (lf 1044957720505810986) (lf 974931) (lf 974931)) (node (lf 2089207) (lf 140748494667812) (lf 2089207) (lf 2089207))) (node (node (lf 720655664502898824) (lf 1144021519011135528) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 140200686117023) (lf 1135012670757371968) (lf 140200686117023) (lf 140200686117023)) (node (lf 794719) (lf 1098992666072997968) (lf 794719) (lf 794719)) (lf 3187075)) (node (node (lf 86871821664394) (lf 1144030862041055299) (lf 86871821664394) (lf 86871821664394)) (node (lf 44535120437257) (lf 9298167932724164952142) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449927751) (lf 8781587002582412951560) (lf 7449927751) (lf 7449927751)) (lf 3309873))) (node (node (node (lf 40133315338245) (lf 3408249) (lf 40133315338245) (lf 40133315338245)) (node (lf 57728185999397) (lf 900814493675225112) (lf 57728185999397) (lf 57728185999397)) (node (lf 44535388905489) (lf 14966587440) (lf 44535388905489) (lf 44535388905489)) (node (lf 1958095) (lf 10737877040) (lf 1958095) (lf 1958095))) (node (node (lf 17043571204107) (lf 1008895936929988632) (lf 17043571204107) (lf 17043571204107)) (node (lf 16443220147) (lf 7822347315643144585246) (lf 16443220147) (lf 16443220147)) (node (lf 1826967) (lf 134155384815664) (lf 1826967) (lf 1826967)) (node (lf 1040507) (lf 114354578456624) (lf 1040507) (lf 1040507))) (node (node (lf 5704425477) (lf 138551552737404) (lf 5704425477) (lf 5704425477)) (node (lf 1153027620231151776) (lf 1008922876307046484) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 141302345441441) (lf 720654014831771656) (lf 141302345441441) (lf 141302345441441)) (lf 3195149)) (node (node (lf 8191210140627843104910) (lf 7379382255796850196496) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8560262142083443769540) (lf 122604673761288) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 13282128667113555558440) (lf 936836692819181580) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3506497)))) (node (node (node (node (lf 1204359) (lf 3440975) (lf 1204359) (lf 1204359)) (node (lf 352291) (lf 918828891647868944) (lf 352291) (lf 352291)) (node (lf 42336231399437) (lf 103363488931852) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906726059) (lf 9002947933666353479692) (lf 15906726059) (lf 15906726059))) (node (node (lf 92919001325701) (lf 3539327) (lf 92919001325701) (lf 92919001325701)) (node (lf 1053936882281627786) (lf 7822338305145354944536) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 123709085524113) (lf 1004396186398179364) (lf 123709085524113) (lf 123709085524113)) (node (lf 7986896947) (lf 130854501482606) (lf 7986896947) (lf 7986896947))) (node (node (lf 13892706439) (lf 927848736225869854) (lf 13892706439) (lf 13892706439)) (node (lf 135252682260630) (lf 7600923341861002149928) (lf 135252682260630) (lf 135252682260630)) (node (lf 15101272217) (lf 122608298721342) (lf 15101272217) (lf 15101272217)) (node (lf 9445872513900345131228) (lf 936856480001851448) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1253527) (lf 1135014321366990912) (lf 1253527) (lf 1253527)) (node (lf 117111747322053) (lf 9371873836529263165504) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990891) (lf 846766899026231304) (lf 1990891) (lf 1990891)) (lf 3391773))) (node (node (node (lf 4630683653) (lf 3539291) (lf 4630683653) (lf 4630683653)) (node (lf 15369314469) (lf 9371864802941729341456) (lf 15369314469) (lf 15369314469)) (node (lf 8707854109071898132676) (lf 122605076348942) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127639757) (lf 103363622928398) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 2885804043) (lf 927848735286345744) (lf 2885804043) (lf 2885804043)) (node (lf 12819194023) (lf 8264898036627138740254) (lf 12819194023) (lf 12819194023)) (node (lf 12544308436063486623764) (lf 122608164323366) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 139104664461525) (lf 846768000416923684) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10035389090457605750792) (lf 107213927809064) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 16980091053) (lf 9371873823335123632168) (lf 16980091053) (lf 16980091053)) (node (lf 1728667) (lf 1099000917376532542) (lf 1728667) (lf 1728667)) (node (lf 17249067261) (lf 140753864458356) (lf 17249067261) (lf 17249067261))) (node (node (lf 10330573028832560971784) (lf 1144026463994478659) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 4899528711) (lf 7822347340931912024140) (lf 4899528711) (lf 4899528711)) (node (lf 15906709733) (lf 936823494652919816) (lf 15906709733) (lf 15906709733)) (lf 3162407))) (node (node (node (lf 4764803079) (lf 3178861) (lf 4764803079) (lf 4764803079)) (node (lf 26940786663461) (lf 8264852997332330070040) (lf 26940786663461) (lf 26940786663461)) (node (lf 8191291231262545068174) (lf 1004407180440879124) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 69826438291535) (lf 90170691289124) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 112709673787531) (lf 878294296514854936) (lf 112709673787531) (lf 112709673787531)) (node (lf 1369129474381381648) (lf 9298023791147809767454) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 974919) (lf 14965735472) (lf 974919) (lf 974919)) (node (lf 7986815033) (lf 91263223595046) (lf 7986815033) (lf 7986815033))) (node (node (lf 936836693155233928) (lf 107215270019136) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 17114325151) (lf 1008916279237279816) (lf 17114325151) (lf 17114325151)) (node (lf 1843423) (lf 140753058463827) (lf 1843423) (lf 1843423)) (lf 3252619)) (node (node (lf 19059081228) (lf 1144037459110920227) (lf 19059081228) (lf 19059081228)) (node (lf 99135164195684672269221896) (lf 9371954912317672259668) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638257863) (lf 720654015100207116) (lf 15638257863) (lf 15638257863)) (lf 3227955))) (node (node (node (lf 40134926016521) (lf 3506553) (lf 40134926016521) (lf 40134926016521)) (node (lf 57727649128457) (lf 1008900884732313624) (lf 57727649128457) (lf 57727649128457)) (node (lf 123709085573325) (lf 12617777235) (lf 123709085573325) (lf 123709085573325)) (node (lf 16040960233) (lf 134151156957232) (lf 16040960233) (lf 16040960233))) (node (node (lf 43432789811215) (lf 1134990677303123992) (lf 43432789811215) (lf 43432789811215)) (node (lf 12684927125) (lf 8265096195010743402526) (lf 12684927125) (lf 12684927125)) (node (lf 9076798002143725928598) (lf 122608164421682) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16980599019) (lf 114361826410544) (lf 16980599019) (lf 16980599019))) (node (node (lf 14295408787) (lf 139651064365182) (lf 14295408787) (lf 14295408787)) (node (lf 1597507) (lf 1144037462198173792) (lf 1597507) (lf 1597507)) (node (lf 9445746397716005191840) (lf 7674485120582419595272) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3375377)) (node (node (lf 106113677910169) (lf 9371630615761105649680) (lf 106113677910169) (lf 106113677910169)) (node (lf 8560262142083443769480) (lf 1004417075240370184) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638241481) (lf 1098966279404814348) (lf 15638241481) (lf 15638241481)) (lf 3227973))))) (node (node (node (node (node (lf 90117) (lf 3424585) (lf 90117) (lf 90117)) (node (lf 106113677861009) (lf 8264852992934283558928) (lf 106113677861009) (lf 106113677861009)) (node (lf 5167996939) (lf 1004380791624548364) (lf 5167996939) (lf 5167996939)) (node (lf 1925227) (lf 140746883989516) (lf 1925227) (lf 1925227))) (node (node (lf 79791760605869320014209030) (lf 3416479) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 128104447385737) (lf 7600923333064909127704) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912858284177) (lf 107762877620292) (lf 114912858284177) (lf 114912858284177)) (node (lf 17248919785) (lf 104464342564920) (lf 17248919785) (lf 17248919785))) (node (node (lf 9731956875) (lf 1144021517937393688) (lf 9731956875) (lf 9731956875)) (node (lf 134153036513444) (lf 9372080983420424912926) (lf 134153036513444) (lf 134153036513444)) (node (lf 5973385241) (lf 14966816824) (lf 5973385241) (lf 5973385241)) (node (lf 68727732084845) (lf 1044949469739221040) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 954846693886673028) (lf 927847087293972544) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1663171) (lf 8265042170506912530496) (lf 1663171) (lf 1663171)) (node (lf 942181) (lf 765699906710355976) (lf 942181) (lf 942181)) (lf 3227925))) (node (node (node (lf 1597579) (lf 3473749) (lf 1597579) (lf 1597579)) (node (lf 1466531) (lf 1144008873016803344) (lf 1466531) (lf 1466531)) (node (lf 59928551661581) (lf 1004410478438940684) (lf 59928551661581) (lf 59928551661581)) (node (lf 15772246187) (lf 103364831592462) (lf 15772246187) (lf 15772246187))) (node (node (lf 110512261243017) (lf 878285499884830736) (lf 110512261243017) (lf 110512261243017)) (node (lf 130304812884139) (lf 8265096191712208519192) (lf 130304812884139) (lf 130304812884139)) (node (lf 680003) (lf 1004407181514620964) (lf 680003) (lf 680003)) (node (lf 9224480056519836713138) (lf 936856485370658884) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 26939175854093) (lf 1008893184392323102) (lf 26939175854093) (lf 26939175854093)) (node (lf 3825541145) (lf 7527172394363048755240) (lf 3825541145) (lf 3825541145)) (node (lf 1558312547588390986) (lf 127558315638888) (lf 1558312547588390986) (lf 1558312547588390986)) (node (lf 9445872510601273245884) (lf 140753058463800) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1237127) (lf 954873085252239432) (lf 1237127) (lf 1237127)) (node (lf 125908377247941) (lf 9371954901322555981888) (lf 125908377247941) (lf 125908377247941)) (node (lf 8929278100447367282850) (lf 7674593206973476683784) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3359007))) (node (node (node (lf 13221568645) (lf 3473761) (lf 13221568645) (lf 13221568645)) (node (lf 1324080283297005574) (lf 9371900831738748370960) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 8707854109071898083468) (lf 1044957718626762766) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906676909) (lf 882793497827508244) (lf 15906676909) (lf 15906676909))) (node (node (lf 10403045515) (lf 1008913528579162128) (lf 10403045515) (lf 10403045515)) (node (lf 16040419471) (lf 918828892587393054) (lf 16040419471) (lf 16040419471)) (node (lf 8117540287063797563540) (lf 140752454991910) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2023543) (lf 1153012775078117412) (lf 2023543) (lf 2023543))) (node (node (lf 88520417992841) (lf 927848736896958504) (lf 88520417992841) (lf 88520417992841)) (node (lf 69823350956063) (lf 9371954888128416448552) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101305045) (lf 1044957722250641476) (lf 15101305045) (lf 15101305045)) (lf 141304358772929)) (node (node (lf 7969714099905612644488) (lf 1144027568137027662) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 13893165191) (lf 9371900864724097204300) (lf 13893165191) (lf 13893165191)) (node (lf 15906676933) (lf 936852085713534984) (lf 15906676933) (lf 15906676933)) (lf 3195179))) (node (node (node (lf 13355786375) (lf 3162479) (lf 13355786375) (lf 13355786375)) (node (lf 26940786663433) (lf 7379454317788934766616) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535523156041) (lf 140752454844436) (lf 44535523156041) (lf 44535523156041)) (node (lf 16040943823) (lf 1098968479770247204) (lf 16040943823) (lf 16040943823))) (node (node (lf 112711552835717) (lf 878307490654584856) (lf 112711552835717) (lf 112711552835717)) (node (lf 1466419) (lf 8265042151815214858270) (lf 1466419) (lf 1466419)) (node (lf 1827033) (lf 122608700391472) (lf 1827033) (lf 1827033)) (node (lf 13872483031964266987576) (lf 936852087726800934) (lf 13872483031964266987576) (lf 13872483031964266987576))) (node (node (lf 12013707411) (lf 116559775957059) (lf 12013707411) (lf 12013707411)) (node (lf 1441187619047669808) (lf 1008918478260535372) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1585320401457315920) (lf 140753864745076) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3350935)) (node (node (lf 88521357615255) (lf 1144052854756982908) (lf 88521357615255) (lf 88521357615255)) (node (lf 110514274869385) (lf 1004379691844468744) (lf 110514274869385) (lf 110514274869385)) (node (lf 9076870068535266164902) (lf 720657313635139596) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3391803)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293515) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 864779649745617040) (lf 7084306408210998558736) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 15772262603) (lf 1004392886252634124) (lf 15772262603) (lf 15772262603)) (node (lf 7315742763) (lf 140746884055052) (lf 7315742763) (lf 7315742763))) (node (node (lf 110510650499207) (lf 3539325) (lf 110510650499207) (lf 110510650499207)) (node (lf 1044928033423917192) (lf 9371810764144247308312) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 123709085556937) (lf 127554087092307) (lf 123709085556937) (lf 123709085556937)) (node (lf 1153052362330144976) (lf 129753110380600) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 10671497359) (lf 864777994168983582) (lf 10671497359) (lf 10671497359)) (node (lf 134153036398740) (lf 927836092513239080) (lf 134153036398740) (lf 134153036398740)) (node (lf 729161) (lf 122609505796152) (lf 729161) (lf 729161)) (node (lf 1711436586065756268) (lf 104466221613112) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1677910023) (lf 954868679756505152) (lf 1677910023) (lf 1677910023)) (node (lf 42336097181701) (lf 7822338327135587500096) (lf 42336097181701) (lf 42336097181701)) (node (lf 1925349) (lf 936836692550746120) (lf 1925349) (lf 1925349)) (lf 3375385))) (node (node (node (lf 872488965) (lf 3424599) (lf 872488965) (lf 872488965)) (node (lf 10773348921001831055364) (lf 7822284257551779889168) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12249124496039062568972) (lf 1062972117002059788) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 68726792429645) (lf 1062937482520002574) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 7379454317793297612932) (lf 94568939913232) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 130303739076749) (lf 9371954879332323426328) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728707) (lf 1062972118612672548) (lf 1728707) (lf 1728707)) (node (lf 8389566565) (lf 140751448309840) (lf 8389566565) (lf 8389566565))) (node (node (lf 44533509398543) (lf 1134996726899245086) (lf 44533509398543) (lf 44533509398543)) (node (lf 172631513350194) (lf 9371846801737359360040) (lf 172631513350194) (lf 172631513350194)) (node (lf 2056413) (lf 134155385405556) (lf 2056413) (lf 2056413)) (node (lf 14093884496544365527102) (lf 1044942878306795588) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 31337759301641) (lf 927853686511222860) (lf 31337759301641) (lf 31337759301641)) (node (lf 7822338331541218279556) (lf 8265069196502723313736) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047258149) (lf 103363220209672) (lf 7047258149) (lf 7047258149)) (lf 3490079))) (node (node (node (lf 11074183301) (lf 3162467) (lf 11074183301) (lf 11074183301)) (node (lf 1384615) (lf 6198817661073102192664) (lf 1384615) (lf 1384615)) (node (lf 61028197556295) (lf 122606285127700) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104127590605) (lf 7674584206371291693076) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1155085) (lf 1135014318145765392) (lf 1155085) (lf 1155085)) (node (lf 16040583311) (lf 1135001674701570078) (lf 16040583311) (lf 16040583311)) (node (lf 974937) (lf 1004407181917274154) (lf 974937) (lf 974937)) (node (lf 17114783987) (lf 140748494602276) (lf 17114783987) (lf 17114783987))) (node (node (lf 114908697043081) (lf 1135014319756378152) (lf 114908697043081) (lf 114908697043081)) (node (lf 17114341567) (lf 927847087897952320) (lf 17114341567) (lf 17114341567)) (node (lf 16980353237) (lf 140750642372676) (lf 16980353237) (lf 16980353237)) (lf 17248821441)) (node (node (lf 972865490711117960) (lf 1135023667417153620) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 40136939708425) (lf 8265096221399022469198) (lf 40136939708425) (lf 40136939708425)) (node (lf 15369543845) (lf 7674728314962298044424) (lf 15369543845) (lf 15369543845)) (lf 3178801))) (node (node (node (lf 1122313) (lf 3342709) (lf 1122313) (lf 1122313)) (node (lf 26940786647049) (lf 9297915701458217795608) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535523123217) (lf 122606956314666) (lf 44535523123217) (lf 44535523123217)) (node (lf 1958119) (lf 140748629737510) (lf 1958119) (lf 1958119))) (node (node (lf 918828891447050372) (lf 927848735823216664) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16308920467) (lf 8265060166213724373022) (lf 16308920467) (lf 16308920467)) (node (lf 1728663) (lf 127558314950704) (lf 1728663) (lf 1728663)) (node (lf 8523849851) (lf 103366038798384) (lf 8523849851) (lf 8523849851))) (node (node (lf 5704425491) (lf 123156845822019) (lf 5704425491) (lf 5704425491)) (node (lf 141300197728417) (lf 1008919577772163150) (lf 141300197728417) (lf 141300197728417)) (node (lf 123709890896033) (lf 630578718380752904) (lf 123709890896033) (lf 123709890896033)) (lf 3293449)) (node (node (lf 105014166282383) (lf 6198790635077291409424) (lf 105014166282383) (lf 105014166282383)) (node (lf 128106595131529) (lf 1004392885984198664) (lf 128106595131529) (lf 128106595131529)) (node (lf 7047258185) (lf 87970325921804) (lf 7047258185) (lf 7047258185)) (lf 3375425)))) (node (node (node (node (lf 1335429) (lf 3539277) (lf 1335429) (lf 1335429)) (node (lf 1008911880453030032) (lf 9371702673355143708688) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 8634004080183119200394) (lf 122604942131212) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7181262891) (lf 7674728317161321299980) (lf 7181262891) (lf 7181262891))) (node (node (lf 84122371432581) (lf 3441023) (lf 84122371432581) (lf 84122371432581)) (node (lf 1342130965958639626) (lf 8265042148516679974936) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 123709085556881) (lf 17181179987) (lf 123709085556881) (lf 123709085556881)) (node (lf 140753462165712) (lf 107764757299268) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 113810124955787) (lf 900827138461597726) (lf 113810124955787) (lf 113810124955787)) (node (lf 135252682358950) (lf 1144008874627416104) (lf 135252682358950) (lf 135252682358950)) (node (lf 14564368585) (lf 134155384815672) (lf 14564368585) (lf 14564368585)) (node (lf 141304224719037) (lf 129754989428792) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10268893331) (lf 1135012667535654947) (lf 10268893331) (lf 10268893331)) (node (lf 97926681079912863791333380) (lf 7822347334334842257472) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925351) (lf 140748226887688) (lf 1925351) (lf 1925351)) (lf 3490073))) (node (node (node (lf 2483134469) (lf 3391835) (lf 2483134469) (lf 2483134469)) (node (lf 95119098552453) (lf 7822320286348798918672) (lf 95119098552453) (lf 95119098552453)) (node (lf 114912724033677) (lf 140752454778892) (lf 114912724033677) (lf 114912724033677)) (node (lf 16980484331) (lf 103363622862862) (lf 16980484331) (lf 16980484331))) (node (node (lf 1006739467) (lf 878307490117713936) (lf 1006739467) (lf 1006739467)) (node (lf 1062944631225090188) (lf 7527028273677414498334) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 64327135043605) (lf 140752454975524) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664576213) (lf 140753864228980) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 44533509398537) (lf 94569274605603) (lf 44533509398537) (lf 44533509398537)) (node (lf 12953559213) (lf 9371864816135868874792) (lf 12953559213) (lf 12953559213)) (node (lf 1826971) (lf 1044957721847988286) (lf 1826971) (lf 1826971)) (node (lf 9445881521099197104318) (lf 1098992670905106512) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 10330573028832560988180) (lf 1135019269370642508) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1630279) (lf 9298167929425630068808) (lf 1630279) (lf 1630279)) (node (lf 7852564549) (lf 846774595607740424) (lf 7852564549) (lf 7852564549)) (lf 3227941))) (node (node (node (lf 1105927) (lf 3178857) (lf 1105927) (lf 1105927)) (node (lf 1892519) (lf 7526983234382605828120) (lf 1892519) (lf 1892519)) (node (lf 100948774286038799349235726) (lf 122605479002132) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9298226494919463764140) (lf 7674728321559367811092) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 5167521805) (lf 1144021517400522768) (lf 5167521805) (lf 5167521805)) (node (lf 130854635782286) (lf 7600923336363444011038) (lf 130854635782286) (lf 130854635782286)) (node (lf 679959) (lf 1062972119015325738) (lf 679959) (lf 679959)) (node (lf 2023655) (lf 936852087592583204) (lf 2023655) (lf 2023655))) (node (node (lf 7674566190327676371080) (lf 105564659515427) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1564831) (lf 1144019870012129344) (lf 1564831) (lf 1564831)) (node (lf 778319) (lf 140751447679056) (lf 778319) (lf 778319)) (lf 3195139)) (node (node (lf 19059081228) (lf 1144030866671910996) (lf 19059081228) (lf 19059081228)) (node (lf 57729259970569) (lf 9371954909019137376334) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927719) (lf 9002947931467330224136) (lf 7449927719) (lf 7449927719)) (lf 3326257))) (node (node (node (lf 40133852209157) (lf 3424633) (lf 40133852209157) (lf 40133852209157)) (node (lf 57727112224777) (lf 918828892184739864) (lf 57727112224777) (lf 57727112224777)) (node (lf 53331750395921) (lf 10738098232) (lf 53331750395921) (lf 53331750395921)) (node (lf 17114718443) (lf 12617777200) (lf 17114718443) (lf 17114718443))) (node (node (lf 43431850270731) (lf 1008913529116033048) (lf 43431850270731) (lf 43431850270731)) (node (lf 12013838485) (lf 8265069173412979130398) (lf 12013838485) (lf 12013838485)) (node (lf 2023623) (lf 17180549168) (lf 2023623) (lf 2023623)) (node (lf 1007723) (lf 127550328602672) (lf 1007723) (lf 1007723))) (node (node (lf 10182981044251920580612) (lf 139649520484387) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1153027620231151776) (lf 1135023665873649748) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 141302345375905) (lf 639585917098639368) (lf 141302345375905) (lf 141302345375905)) (lf 3244301)) (node (node (lf 8191210140627843072142) (lf 7822104113566684741648) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 7969930299079227113608) (lf 103363220594696) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638257865) (lf 1044923083876270092) (lf 15638257865) (lf 15638257865)) (lf 3522881)))) (node (node (node (node (lf 1335431) (lf 3457359) (lf 1335431) (lf 1335431)) (node (lf 417827) (lf 927836090902626320) (lf 417827) (lf 417827)) (node (lf 59928551710733) (lf 122608164110348) (lf 59928551710733) (lf 59928551710733)) (node (lf 16846282987) (lf 1153035863212032012) (lf 16846282987) (lf 16846282987))) (node (node (lf 110511187370117) (lf 107215269134371) (lf 110511187370117) (lf 110511187370117)) (node (lf 103915460059301) (lf 9298077831044803428376) (lf 103915460059301) (lf 103915460059301)) (node (lf 14027399313) (lf 122606552743972) (lf 14027399313) (lf 14027399313)) (node (lf 16846332147) (lf 17181409440) (lf 16846332147) (lf 16846332147))) (node (node (lf 13892837519) (lf 954849988058570782) (lf 13892837519) (lf 13892837519)) (node (lf 1107989973884518550) (lf 7822284270745919422504) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 14564270233) (lf 107764756668484) (lf 14564270233) (lf 14564270233)) (node (lf 9445872513900345131196) (lf 1062957271447273528) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10671546515) (lf 1144019869408149568) (lf 10671546515) (lf 10671546515)) (node (lf 125907840344261) (lf 8265096213702441074752) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925315) (lf 7674584199774221926408) (lf 1925315) (lf 1925315)) (lf 3440925))) (node (node (node (lf 4630814725) (lf 3318163) (lf 4630814725) (lf 4630814725)) (node (lf 11611185285) (lf 7822347307946563190800) (lf 11611185285) (lf 11611185285)) (node (lf 8117504253868195217548) (lf 122605076414478) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104127639725) (lf 936852086116188174) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 5033287691) (lf 954842291477176336) (lf 5033287691) (lf 5033287691)) (node (lf 11476983951) (lf 9297915704756752678942) (lf 11476983951) (lf 11476983951)) (node (lf 119311307415701) (lf 1004410480183771174) (lf 119311307415701) (lf 119311307415701)) (node (lf 16980549861) (lf 7231871364596804927524) (lf 16980549861) (lf 16980549861))) (node (node (lf 10035389090457605734408) (lf 864783498371137576) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 138551351550124) (lf 8265096200508301541416) (lf 138551351550124) (lf 138551351550124)) (node (lf 2056395) (lf 140752455188542) (lf 2056395) (lf 2056395)) (node (lf 141304359002337) (lf 8560226106682844512324) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 88520954929289) (lf 1144026468625399884) (lf 88520954929289) (lf 88520954929289)) (node (lf 13893181639) (lf 8265069198701746569292) (lf 13893181639) (lf 13893181639)) (node (lf 16443580645) (lf 1044909887320424456) (lf 16443580645) (lf 16443580645)) (lf 3211559))) (node (node (node (lf 2617368583) (lf 3195245) (lf 2617368583) (lf 2617368583)) (node (lf 31338833174565) (lf 9297870665461944008728) (lf 31338833174565) (lf 31338833174565)) (node (lf 8781650092566125297806) (lf 1004410478975811604) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1648386740300103782) (lf 90170691354660) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 112711552835723) (lf 94568200822808) (lf 112711552835723) (lf 112711552835723)) (node (lf 167130062790696) (lf 9371810767442782191646) (lf 167130062790696) (lf 167130062790696)) (node (lf 581655) (lf 12617146416) (lf 581655) (lf 581655)) (node (lf 7852597305) (lf 103365233475622) (lf 7852597305) (lf 7852597305))) (node (node (lf 936836693155217544) (lf 109964250415176) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 1581121) (lf 1135017068803883080) (lf 1581121) (lf 1581121)) (node (lf 1827023) (lf 140753059438696) (lf 1827023) (lf 1827023)) (lf 3260675)) (node (node (lf 1302559) (lf 1144037461594194016) (lf 1302559) (lf 1302559)) (node (lf 99135754527523827993837576) (lf 9372081013107238862932) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15638257831) (lf 639588116121894924) (lf 15638257831) (lf 15638257831)) (lf 3309875))) (node (node (node (lf 40134926082057) (lf 3187075) (lf 40134926082057) (lf 40134926082057)) (node (lf 57728185999369) (lf 1135001674298916888) (lf 57728185999369) (lf 57728185999369)) (node (lf 14027448525) (lf 12617777247) (lf 14027448525) (lf 14027448525)) (node (lf 17248936173) (lf 17181179952) (lf 17248936173) (lf 17248936173))) (node (node (lf 43432789794827) (lf 1135014318682636312) (lf 43432789794827) (lf 43432789794827)) (node (lf 16443220133) (lf 9298113863140357341214) (lf 16443220133) (lf 16443220133)) (node (lf 1777753) (lf 1004410480989077554) (lf 1777753) (lf 1777753)) (node (lf 17114816755) (lf 129754989428784) (lf 17114816755) (lf 17114816755))) (node (node (lf 10268876933) (lf 900825489529700416) (lf 10268876933) (lf 10268876933)) (node (lf 565315) (lf 1144052855360962684) (lf 565315) (lf 565315)) (node (lf 9445746397716005126304) (lf 7674512142180183867400) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3440913)) (node (node (lf 123705863954585) (lf 6198817656675055681552) (lf 123705863954585) (lf 123705863954585)) (node (lf 8560262142083443753096) (lf 1044957718224109576) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15638241449) (lf 140748226920460) (lf 15638241449) (lf 15638241449)) (lf 3293509))))) (node (node (node (node (node (lf 155653) (lf 3457353) (lf 155653) (lf 155653)) (node (lf 123705863905425) (lf 9297870661063897497616) (lf 123705863905425) (lf 123705863905425)) (node (lf 5302214667) (lf 1004384090159480844) (lf 5302214667) (lf 5302214667)) (node (lf 7449976939) (lf 103363488710668) (lf 7449976939) (lf 7449976939))) (node (node (lf 79791760605869320014209028) (lf 3441021) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 92919873962120) (lf 7822284261949826400280) (lf 92919873962120) (lf 92919873962120)) (node (lf 15101206735) (lf 114359947386960) (lf 15101206735) (lf 15101206735)) (node (lf 15906709713) (lf 107762877497400) (lf 15906709713) (lf 15906709713))) (node (node (lf 113809185431691) (lf 878294296917508126) (lf 113809185431691) (lf 113809185431691)) (node (lf 134153036513428) (lf 864785697729937448) (lf 134153036513428) (lf 134153036513428)) (node (lf 6510288969) (lf 122608297689144) (lf 6510288969) (lf 6510288969)) (node (lf 1711436586065756268) (lf 140753058463792) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1237015) (lf 927848738507571264) (lf 1237015) (lf 1237015)) (node (lf 1613893) (lf 9298059838636526469184) (lf 1613893) (lf 1613893)) (node (lf 876647) (lf 87970057420808) (lf 876647) (lf 876647)) (lf 3277077))) (node (node (node (lf 1597587) (lf 3490133) (lf 1597587) (lf 1597587)) (node (lf 1351717) (lf 7379562399781945344016) (lf 1351717) (lf 1351717)) (node (lf 12249124497688531386436) (lf 936825693877698572) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 9224444023324234301610) (lf 882793497424855054) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 6198790635083801870468) (lf 878288798419763216) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 130303739125901) (lf 9298113859841822457880) (lf 130303739125901) (lf 130303739125901)) (node (lf 942163) (lf 1004410480049553444) (lf 942163) (lf 942163)) (node (lf 2007157) (lf 140750643003460) (lf 2007157) (lf 2007157))) (node (node (lf 44531361898509) (lf 1008895937332641822) (lf 44531361898509) (lf 44531361898509)) (node (lf 1405158271937216536) (lf 7600959370658021179432) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 1827037) (lf 129754989428819) (lf 1827037) (lf 1827037)) (node (lf 2089087) (lf 936853188714823742) (lf 2089087) (lf 2089087))) (node (node (lf 1253401) (lf 1008916280780783688) (lf 1253401) (lf 1253401)) (node (lf 117111747289221) (lf 9372081002112122585152) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876069) (lf 846770197561163784) (lf 1876069) (lf 1876069)) (lf 3408159))) (node (node (node (lf 10000375941) (lf 3490145) (lf 10000375941) (lf 10000375941)) (node (lf 1324114368224616482) (lf 9298167898639304491024) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 1695823) (lf 1062972117136277518) (lf 1695823) (lf 1695823)) (node (lf 16980484301) (lf 936836693356052500) (lf 16980484301) (lf 16980484301))) (node (node (lf 11476787339) (lf 1134986279256350736) (lf 11476787339) (lf 11476787339)) (node (lf 12819161231) (lf 927836091842150430) (lf 12819161231) (lf 12819161231)) (node (lf 9003002018649834406036) (lf 122606955397162) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 974963) (lf 90163711967268) (lf 974963) (lf 974963))) (node (node (lf 114908697059465) (lf 1008898681950502947) (lf 114908697059465) (lf 114908697059465)) (node (lf 8523341855) (lf 9372080988917983051816) (lf 8523341855) (lf 8523341855)) (node (lf 15101305037) (lf 1062972120760156228) (lf 15101305037) (lf 15101305037)) (lf 17249050849)) (node (node (lf 972865490711134356) (lf 1008922871206674467) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 15503777927) (lf 9298167931624653324364) (lf 15503777927) (lf 15503777927)) (node (lf 15906676901) (lf 1044938476770623496) (lf 15906676901) (lf 15906676901)) (lf 3244331))) (node (node (node (lf 11208351879) (lf 3285391) (lf 11208351879) (lf 11208351879)) (node (lf 57727649128487) (lf 7527028270378879615000) (lf 57727649128487) (lf 57727649128487)) (node (lf 53331750412365) (lf 122606553661476) (lf 53331750412365) (lf 53331750412365)) (node (lf 1958123) (lf 140748495519780) (lf 1958123) (lf 1958123))) (node (node (lf 774698310208405636) (lf 900827138058944536) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1378164161560985618) (lf 9298059819944828796958) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 1777863) (lf 114354779979824) (lf 1777863) (lf 1777863)) (node (lf 1693418338057388088) (lf 1153049059096592422) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 7748434236364146507923) (lf 116561320181844) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 175926222979120) (lf 1135019267827138636) (lf 175926222979120) (lf 175926222979120)) (node (lf 1585320401457315920) (lf 5239505895649074839560) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3547567)) (node (node (lf 88521357615247) (lf 1144052852273938499) (lf 88521357615247) (lf 88521357615247)) (node (lf 128107132035269) (lf 1004380791356112904) (lf 128107132035269) (lf 128107132035269)) (node (lf 1908841) (lf 7674512144379207122956) (lf 1908841) (lf 1908841)) (lf 3506491)))) (node (node (node (node (lf 1106053) (lf 3375437) (lf 1106053) (lf 1106053)) (node (lf 1008894837821472912) (lf 7822176171160722800656) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 13758980235) (lf 1004393985764278284) (lf 13758980235) (lf 13758980235)) (node (lf 8255299691) (lf 936852085981970444) (lf 8255299691) (lf 8255299691))) (node (node (lf 92919001325703) (lf 3359103) (lf 92919001325703) (lf 92919001325703)) (node (lf 127554691580040) (lf 7527172385566955733016) (lf 127554691580040) (lf 127554691580040)) (node (lf 14027432137) (lf 127558315409512) (lf 14027432137) (lf 14027432137)) (node (lf 140753462198504) (lf 134151156957240) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 113810124972175) (lf 864780749256523806) (lf 113810124972175) (lf 113810124972175)) (node (lf 12819259559) (lf 954857690277511208) (lf 12819259559) (lf 12819259559)) (node (lf 5973286937) (lf 127558314950712) (lf 5973286937) (lf 5973286937)) (node (lf 208915598835820) (lf 107764756545592) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 2080563219) (lf 954870336271843392) (lf 2080563219) (lf 2080563219)) (node (lf 55531042054213) (lf 8265060184905422045248) (lf 55531042054213) (lf 55531042054213)) (node (lf 1990885) (lf 1044923083607834632) (lf 1990885) (lf 1990885)) (lf 3408153))) (node (node (node (lf 2483101701) (lf 3473751) (lf 2483101701) (lf 2483101701)) (node (lf 10773348921001831055364) (lf 8265006115321614434320) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12249124497688531337228) (lf 1071979316256817164) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1639378441399517284) (lf 140748226936846) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 7379454317793767399558) (lf 94567664214032) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 130304812884109) (lf 9372080980121890029592) (lf 130304812884109) (lf 130304812884109)) (node (lf 1990867) (lf 1071979317867429924) (lf 1990867) (lf 1990867)) (node (lf 8389566549) (lf 1062977066146562152) (lf 8389566549) (lf 8389566549))) (node (node (lf 26939175837705) (lf 1135014319085289502) (lf 26939175837705) (lf 26939175837705)) (node (lf 172631513350186) (lf 7822338313941447966760) (lf 172631513350186) (lf 172631513350186)) (node (lf 1810587) (lf 17181409363) (lf 1810587) (lf 1810587)) (node (lf 14093884494345342271550) (lf 140750643232836) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 31337759285257) (lf 954875282128011340) (lf 31337759285257) (lf 31337759285257)) (node (lf 8412634141899923931268) (lf 9371873840927309676616) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852630117) (lf 936823494652854280) (lf 7852630117) (lf 7852630117)) (lf 3522847))) (node (node (node (lf 13221666949) (lf 3228003) (lf 13221666949) (lf 13221666949)) (node (lf 11342766215) (lf 774706007527112728) (lf 11342766215) (lf 11342766215)) (node (lf 61028197556239) (lf 1004392886789505044) (lf 61028197556239) (lf 61028197556239)) (node (lf 139104127590573) (lf 936830091722620948) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1140957195) (lf 1143993478645309456) (lf 1140957195) (lf 1140957195)) (node (lf 104465014505614) (lf 1144008873956327454) (lf 104465014505614) (lf 104465014505614)) (node (lf 729111) (lf 1004410480452206634) (lf 729111) (lf 729111)) (node (lf 2023667) (lf 936838887815708708) (lf 2023667) (lf 2023667))) (node (node (lf 114909770817677) (lf 1144006672784883747) (lf 114909770817677) (lf 114909770817677)) (node (lf 12953575583) (lf 954868685662224448) (lf 12953575583) (lf 12953575583)) (node (lf 16980353229) (lf 1044957723055947856) (lf 16980353229) (lf 16980353229)) (lf 1157564759124213952)) (node (node (lf 10671579283) (lf 1144030862041055267) (lf 10671579283) (lf 10671579283)) (node (lf 57729259986953) (lf 9298113889528636407886) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449944167) (lf 8560226073697495678984) (lf 7449944167) (lf 7449944167)) (lf 3211569))) (node (node (node (lf 40133315338247) (lf 3252619) (lf 40133315338247) (lf 40133315338247)) (node (lf 57727649128485) (lf 9371702677753190219800) (lf 57727649128485) (lf 57727649128485)) (node (lf 53331750412305) (lf 10738098224) (lf 53331750412305) (lf 53331750412305)) (node (lf 17114718415) (lf 93469226237994) (lf 17114718415) (lf 17114718415))) (node (node (lf 918828891648401540) (lf 954852741401444376) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12685041829) (lf 9298077834343338311710) (lf 12685041829) (lf 12685041829)) (node (lf 1827015) (lf 129757338239024) (lf 1827015) (lf 1827015)) (node (lf 8389615723) (lf 12616925232) (lf 8389615723) (lf 8389615723))) (node (node (lf 1677893637) (lf 123158389948512) (lf 1677893637) (lf 1677893637)) (node (lf 106115624304800) (lf 1135020367338766414) (lf 106115624304800) (lf 106115624304800)) (node (lf 141302345474209) (lf 846753704886501384) (lf 141302345474209) (lf 141302345474209)) (lf 3326217)) (node (node (lf 8191075032088930599054) (lf 774702708455309328) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 128107132035209) (lf 1004396184519131144) (lf 128107132035209) (lf 128107132035209)) (node (lf 7047258153) (lf 103364831576076) (lf 7047258153) (lf 7047258153)) (lf 3408193)))) (node (node (node (node (lf 1597573) (lf 3359055) (lf 1597573) (lf 1597573)) (node (lf 303139) (lf 864785696119324688) (lf 303139) (lf 303139)) (node (lf 1679437) (lf 1004400582834143244) (lf 1679437) (lf 1679437)) (node (lf 16846266603) (lf 1153029266142167052) (lf 16846266603) (lf 16846266603))) (node (node (lf 92918464454789) (lf 3473791) (lf 92918464454789) (lf 92918464454789)) (node (lf 11611234443) (lf 9298059816646293913624) (lf 11611234443) (lf 11611234443)) (node (lf 14027432081) (lf 17181696160) (lf 14027432081) (lf 14027432081)) (node (lf 140753327947984) (lf 114361827065936) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 13892706443) (lf 918823944785068062) (lf 13892706443) (lf 13892706443)) (node (lf 135252682358934) (lf 7379562412976084877352) (lf 135252682358934) (lf 135252682358934)) (node (lf 14564368537) (lf 17180549176) (lf 14564368537) (lf 14564368537)) (node (lf 141304224653501) (lf 130854501072952) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10671562903) (lf 1135012670153392192) (lf 10671562903) (lf 10671562903)) (node (lf 97926681115941660810297348) (lf 8265069192104676802624) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990887) (lf 738665108900970504) (lf 1990887) (lf 1990887)) (lf 3522841))) (node (node (node (lf 4630618117) (lf 3440987) (lf 4630618117) (lf 4630618117)) (node (lf 125905692598437) (lf 9371846788543219826704) (lf 125905692598437) (lf 125905692598437)) (node (lf 130306155323533) (lf 122606285078542) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906726093) (lf 936826793187737614) (lf 15906726093) (lf 15906726093))) (node (node (lf 2885787659) (lf 900827137522073616) (lf 2885787659) (lf 2885787659)) (node (lf 1062952877763674252) (lf 7600815249972386922526) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 12544308436063486623812) (lf 122606686961702) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16980549875) (lf 747687701318516772) (lf 16980549875) (lf 16980549875))) (node (node (lf 10035389073414974177288) (lf 94569275613224) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 16980123837) (lf 8265069178910537269288) (lf 16980123837) (lf 16980123837)) (node (lf 1728715) (lf 1062972120357503038) (lf 1728715) (lf 1728715)) (node (lf 9445881518900173848766) (lf 140751448539216) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 84628054252196339615170568) (lf 1144026463994478627) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 5302198343) (lf 9371954905720602493000) (lf 5302198343) (lf 5302198343)) (node (lf 7852564517) (lf 7674647250169005228040) (lf 7852564517) (lf 7852564517)) (lf 3309861))) (node (node (node (lf 1006706695) (lf 3211625) (lf 1006706695) (lf 1006706695)) (node (lf 15503515783) (lf 7600770210677578252312) (lf 15503515783) (lf 15503515783)) (node (lf 100949364644900102929432590) (lf 122605479067668) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1957999) (lf 9002947938064399990804) (lf 1957999) (lf 1957999))) (node (node (lf 9887797105876965343236) (lf 734173610880778264) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 130854635749518) (lf 7822284265248361283614) (lf 130854635749518) (lf 130854635749518)) (node (lf 778311) (lf 1099000916034355242) (lf 778311) (lf 778311)) (node (lf 7986913385) (lf 140750106165284) (lf 7986913385) (lf 7986913385))) (node (node (lf 936828446616682632) (lf 105564660326464) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 2089151) (lf 918844286689706056) (lf 2089151) (lf 2089151)) (node (lf 1040479) (lf 1062977070374420584) (lf 1040479) (lf 1040479)) (lf 3219847)) (node (node (lf 2326548) (lf 1135030262339436640) (lf 2326548) (lf 2326548)) (node (lf 57729796874249) (lf 9372081009808703979598) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040927463) (lf 1153049057083326472) (lf 16040927463) (lf 16040927463)) (lf 3162419))) (node (node (node (lf 22541666230281) (lf 3449251) (lf 22541666230281) (lf 22541666230281)) (node (lf 31339370061833) (lf 927836091439497240) (lf 31339370061833) (lf 31339370061833)) (node (lf 53331750363153) (lf 14161281080) (lf 53331750363153) (lf 53331750363153)) (node (lf 17114718439) (lf 114359947362352) (lf 17114718439) (lf 17114718439))) (node (node (lf 17043571204103) (lf 1134990677302861848) (lf 17043571204103) (lf 17043571204103)) (node (lf 16443138213) (lf 9298086841542593069086) (lf 16443138213) (lf 16443138213)) (node (lf 1630359) (lf 17181696048) (lf 1630359) (lf 1630359)) (node (lf 17114833147) (lf 17180327984) (lf 17114833147) (lf 17114833147))) (node (node (lf 10268876947) (lf 139649520787582) (lf 10268876947) (lf 10268876947)) (node (lf 140750441922720) (lf 1144030865128407124) (lf 140750441922720) (lf 140750441922720)) (node (lf 9445746397716005191888) (lf 639585917635510280) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3293453)) (node (node (lf 8191210140077751713934) (lf 8264825971336519286800) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8560226109437932765320) (lf 122608164077576) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638257833) (lf 1062937482385784844) (lf 15638257833) (lf 15638257833)) (lf 3547567)))) (node (node (node (node (lf 1597575) (lf 3375445) (lf 1597575) (lf 1597575)) (node (lf 1351843) (lf 954857688666898448) (lf 1351843) (lf 1351843)) (node (lf 59928820162629) (lf 950363984375562252) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943819) (lf 1153049057351761932) (lf 16040943819) (lf 16040943819))) (node (node (lf 92919001391241) (lf 112163272884259) (lf 92919001391241) (lf 92919001391241)) (node (lf 95119232770189) (lf 9371864807339775852568) (lf 95119232770189) (lf 95119232770189)) (node (lf 15101206673) (lf 1004400584444756004) (lf 15101206673) (lf 15101206673)) (node (lf 16443662515) (lf 882809991307231294) (lf 16443662515) (lf 16443662515))) (node (node (lf 7600770206283894702214) (lf 954852741804097566) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 35737953443865) (lf 8265006128515753967656) (lf 35737953443865) (lf 35737953443865)) (node (lf 680011) (lf 122608701374532) (lf 680011) (lf 680011)) (node (lf 9445872513900345000124) (lf 1071964470836232248) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1237139) (lf 1144021520621748288) (lf 1237139) (lf 1237139)) (node (lf 112713432342661) (lf 9298113881832055013440) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925283) (lf 8560027915313891016712) (lf 1925283) (lf 1925283)) (lf 3473693))) (node (node (node (lf 9463472261) (lf 3375457) (lf 9463472261) (lf 9463472261)) (node (lf 15369347237) (lf 9371873810140984098832) (lf 15369347237) (lf 15369347237)) (node (lf 8707800064226900869260) (lf 103363623149582) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 130307900154029) (lf 1062952875682791438) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 5033517067) (lf 954852740864573456) (lf 5033517067) (lf 5033517067)) (node (lf 16040419495) (lf 9371702681051725103134) (lf 16040419495) (lf 16040419495)) (node (lf 134705007206597) (lf 1004417077253636134) (lf 134705007206597) (lf 134705007206597)) (node (lf 16980549845) (lf 8560036937906308562980) (lf 16980549845) (lf 16980549845))) (node (node (lf 79724190736521) (lf 878307491728326696) (lf 79724190736521) (lf 79724190736521)) (node (lf 1564735) (lf 9298113868637915480104) (lf 1564735) (lf 1564735)) (node (lf 1663131) (lf 936856480203276356) (lf 1663131) (lf 1663131)) (node (lf 141304359002305) (lf 9002947964452679057476) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 88520954912905) (lf 954876383787122766) (lf 88520954912905) (lf 88520954912905)) (node (lf 15503794375) (lf 9371873843126332932172) (lf 15503794375) (lf 15503794375)) (node (lf 15638241477) (lf 140746615619592) (lf 15638241477) (lf 15638241477)) (lf 3227943))) (node (node (node (lf 9597689991) (lf 3244397) (lf 9597689991) (lf 9597689991)) (node (lf 22542605918217) (lf 9371657641756916432920) (lf 22542605918217) (lf 22542605918217)) (node (lf 8781650092566125265038) (lf 936830091924209684) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1648378493627318350) (lf 103365100175396) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 95117487743109) (lf 94568201084952) (lf 95117487743109) (lf 95117487743109)) (node (lf 167129056083984) (lf 7527172388865490616350) (lf 167129056083984) (lf 167129056083984)) (node (lf 974871) (lf 14966816816) (lf 974871) (lf 974871)) (node (lf 1693418338862825560) (lf 1044926379994775590) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 1543675923) (lf 112163273670732) (lf 1543675923) (lf 1543675923)) (node (lf 35738356228145) (lf 1144024268058640456) (lf 35738356228145) (lf 35738356228145)) (node (lf 2089183) (lf 1071986468652433516) (lf 2089183) (lf 2089183)) (lf 3293443)) (node (node (lf 1288081172555022350) (lf 1144037459110920259) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 99135754527527676485877768) (lf 9372081019704308629600) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040911015) (lf 846754804666581004) (lf 16040911015) (lf 16040911015)) (lf 3326259))) (node (node (node (lf 79790579942186610048679940) (lf 3219847) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 92919941079177) (lf 1144008873553674264) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912858316945) (lf 14966816928) (lf 114912858316945) (lf 114912858316945)) (node (lf 16040960209) (lf 103366039699506) (lf 16040960209) (lf 16040960209))) (node (node (lf 43432789794823) (lf 1143997876691820568) (lf 43432789794823) (lf 43432789794823)) (node (lf 16443220117) (lf 9371900839435329765406) (lf 16443220117) (lf 16443220117)) (node (lf 6510288981) (lf 1062972119552196658) (lf 6510288981) (lf 6510288981)) (node (lf 17114816747) (lf 130854501072944) (lf 17114816747) (lf 17114816747))) (node (node (lf 117108257235077) (lf 900827140743299136) (lf 117108257235077) (lf 117108257235077)) (node (lf 614467) (lf 7527172407557188288576) (lf 614467) (lf 614467)) (node (lf 9445746397715736690848) (lf 1153002877594271752) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3457297)) (node (node (lf 106113677910161) (lf 774706006990241808) (lf 106113677910161) (lf 106113677910161)) (node (lf 1663051) (lf 1062972116733624328) (lf 1663051) (lf 1663051)) (node (lf 128108474212521) (lf 1153012773467504652) (lf 128108474212521) (lf 128108474212521)) (lf 3342661))))) (node (node (node (node (node (lf 90119) (lf 3490121) (lf 90119) (lf 90119)) (node (lf 123708011454617) (lf 9371657637358869921808) (lf 123708011454617) (lf 123708011454617)) (node (lf 99740291179273090748661770) (lf 87970326142988) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8255283307) (lf 936825693676175372) (lf 8255283307) (lf 8255283307))) (node (node (lf 84122371432583) (lf 3473789) (lf 84122371432583) (lf 84122371432583)) (node (lf 127554691580068) (lf 8265006119719660945432) (lf 127554691580068) (lf 127554691580068)) (node (lf 123709085573265) (lf 114359947485264) (lf 123709085573265) (lf 123709085573265)) (node (lf 17248919761) (lf 114359947362360) (lf 17248919761) (lf 17248919761))) (node (node (lf 87420906365063) (lf 94568603475998) (lf 87420906365063) (lf 87420906365063)) (node (lf 134152365310100) (lf 900814494748966952) (lf 134152365310100) (lf 134152365310100)) (node (lf 794713) (lf 122608700391480) (lf 794713) (lf 794713)) (node (lf 208915598884980) (lf 140753863868464) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 1677910035) (lf 954868679756480547) (lf 1677910035) (lf 1677910035)) (node (lf 46734412161093) (lf 9371846814931498893376) (lf 46734412161093) (lf 46734412161093)) (node (lf 942183) (lf 87970057486344) (lf 942183) (lf 942183)) (lf 3293461))) (node (node (node (lf 7158066364012550996100) (lf 3539285) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1315073083908046852) (lf 7527136352371890192400) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 12248998395249496195084) (lf 1004417075508805644) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1941613) (lf 936836692953399310) (lf 1941613) (lf 1941613))) (node (node (lf 7379382255801213173892) (lf 878294295977984016) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 103915460010125) (lf 9371900836136794882072) (lf 103915460010125) (lf 103915460010125)) (node (lf 679955) (lf 1004417077119418404) (lf 679955) (lf 679955)) (node (lf 8389566579) (lf 1044949473497514064) (lf 8389566579) (lf 8389566579))) (node (node (lf 26939175854089) (lf 1008893184392585246) (lf 26939175854089) (lf 26939175854089)) (node (lf 4228276267) (lf 7822320299542938452008) (lf 4228276267) (lf 4228276267)) (node (lf 1810643) (lf 129757338894444) (lf 1810643) (lf 1810643)) (node (lf 14093884496544902529118) (lf 140750240579646) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 13745439023113) (lf 1135017070347386952) (lf 13745439023113) (lf 13745439023113)) (node (lf 125908377182341) (lf 7822338331533634011208) (lf 125908377182341) (lf 125908377182341)) (node (lf 7315726437) (lf 7674611221371986198536) (lf 7315726437) (lf 7315726437)) (lf 3440927))) (node (node (node (lf 11074117765) (lf 3514795) (lf 11074117765) (lf 11074117765)) (node (lf 10847144904496058220550) (lf 9371954874934276915216) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 44535523139599) (lf 140747018493966) (lf 44535523139599) (lf 44535523139599)) (node (lf 16980484269) (lf 1098966279941685268) (lf 16980484269) (lf 16980484269))) (node (node (lf 13624500363) (lf 1134996725959720976) (lf 13624500363) (lf 13624500363)) (node (lf 16040583335) (lf 954857689606422558) (lf 16040583335) (lf 16040583335)) (node (lf 9002984002601856041108) (lf 122606955462698) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1040503) (lf 103365099257892) (lf 1040503) (lf 1040503))) (node (node (lf 114909770817679) (lf 1008898681950724136) (lf 114909770817679) (lf 114909770817679)) (node (lf 1581247) (lf 900825490133680192) (lf 1581247) (lf 1581247)) (node (lf 16980386013) (lf 1071979320014913604) (lf 16980386013) (lf 16980386013)) (lf 17249050817)) (node (node (lf 972861642219094152) (lf 1008922871206674499) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 8486430125394151096454) (lf 9371954907919625748556) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443547845) (lf 140750105935880) (lf 16443547845) (lf 16443547845)) (lf 3309867))) (node (node (node (lf 13355835527) (lf 3342703) (lf 13355835527) (lf 13355835527)) (node (lf 57728185999399) (lf 7822176175558769311768) (lf 57728185999399) (lf 57728185999399)) (node (lf 44535523155985) (lf 116009618112550) (lf 44535523155985) (lf 44535523155985)) (node (lf 17114718439) (lf 103365234393126) (lf 17114718439) (lf 17114718439))) (node (node (lf 918813498284261508) (lf 918817891967852568) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1466515) (lf 9371846796239801221150) (lf 1466515) (lf 1466515)) (node (lf 2023641) (lf 122609505796144) (lf 2023641) (lf 2023641)) (node (lf 1693417238545760312) (lf 103365501911082) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 1220629) (lf 123156845821987) (lf 1220629) (lf 1220629)) (node (lf 106115691421857) (lf 1144026467081896012) (lf 106115691421857) (lf 106115691421857)) (node (lf 193520556818520) (lf 720652915320127496) (lf 193520556818520) (lf 193520556818520)) (lf 3178761)) (node (node (lf 105014166282395) (lf 1144052856904466556) (lf 105014166282395) (lf 105014166282395)) (node (lf 114912455598217) (lf 1004384089891045384) (lf 114912455598217) (lf 114912455598217)) (node (lf 7047274569) (lf 738678309214519308) (lf 7047274569) (lf 7047274569)) (lf 3522875)))) (node (node (node (node (lf 1138821) (lf 3391821) (lf 1138821) (lf 1138821)) (node (lf 1008911880453079192) (lf 8264898028930557345808) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 15772278987) (lf 1004396184787566604) (lf 15772278987) (lf 15772278987)) (node (lf 7449960523) (lf 1044938477039058956) (lf 7449960523) (lf 7449960523))) (node (node (lf 110511187370119) (lf 3383707) (lf 110511187370119) (lf 110511187370119)) (node (lf 127554691563656) (lf 7600959361861928157208) (lf 127554691563656) (lf 127554691563656)) (node (lf 114912724066449) (lf 129757338665068) (lf 114912724066449) (lf 114912724066449)) (node (lf 130857723298000) (lf 17181179960) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 13892722831) (lf 864777994370547742) (lf 13892722831) (lf 13892722831)) (node (lf 16577355943) (lf 1008900885806055464) (lf 16577355943) (lf 16577355943)) (node (lf 729113) (lf 129757338239032) (lf 729113) (lf 729113)) (node (lf 141304224719085) (lf 114361826410552) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 2080563207) (lf 1008911880586788928) (lf 2080563207) (lf 2080563207)) (node (lf 46734143692805) (lf 9298077853035035983936) (lf 46734143692805) (lf 46734143692805)) (node (lf 1876163) (lf 1071944681372106760) (lf 1876163) (lf 1876163)) (lf 3424537))) (node (node (node (lf 4630585349) (lf 3539287) (lf 4630585349) (lf 4630585349)) (node (lf 1315106069256880132) (lf 9298023783451228373008) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 112713566560397) (lf 1099000914021089292) (lf 112713566560397) (lf 112713566560397)) (node (lf 1639370194860933196) (lf 846766899428884494) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 7379454317793767399556) (lf 107213927612432) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 846771849111306380) (lf 774711505487986718) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1728659) (lf 1099000915631702052) (lf 1728659) (lf 1728659)) (node (lf 7852564565) (lf 140753058922600) (lf 7852564565) (lf 7852564565))) (node (node (lf 44531361882121) (lf 1144003926154002462) (lf 44531361882121) (lf 44531361882121)) (node (lf 172631513251882) (lf 8265060171711282511912) (lf 172631513251882) (lf 172631513251882)) (node (lf 1827019) (lf 17181696188) (lf 1827019) (lf 1827019)) (node (lf 9445881521099734106334) (lf 1044949475376562256) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10330428896601853558792) (lf 954875284275494988) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8412670170696942895236) (lf 8265096218100487585864) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315693637) (lf 1044909887320358920) (lf 7315693637) (lf 7315693637)) (lf 3178789))) (node (node (node (lf 13221798021) (lf 3309923) (lf 13221798021) (lf 13221798021)) (node (lf 11342766215) (lf 7084261376612771282968) (lf 11342766215) (lf 11342766215)) (node (lf 61028197523471) (lf 1004393986301149204) (lf 61028197523471) (lf 61028197523471)) (node (lf 130307497500845) (lf 103364025581588) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 5167489035) (lf 1144003925214478352) (lf 5167489035) (lf 5167489035)) (node (lf 130854635782310) (lf 7379562407478526738462) (lf 130854635782310) (lf 130854635782310)) (node (lf 680007) (lf 1004417077522071594) (lf 680007) (lf 680007)) (node (lf 17114783975) (lf 1044925280483213348) (lf 17114783975) (lf 17114783975))) (node (node (lf 114909770817673) (lf 1144006672785104936) (lf 114909770817673) (lf 114909770817673)) (node (lf 17114341567) (lf 1008911881190768704) (lf 17114341567) (lf 17114341567)) (node (lf 1826911) (lf 1071979320820219984) (lf 1826911) (lf 1826911)) (lf 3162371)) (node (node (lf 10671579275) (lf 1144030864524427348) (lf 10671579275) (lf 10671579275)) (node (lf 57729796874309) (lf 9371900865823608832078) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274535) (lf 8707800026287440527368) (lf 7047274535) (lf 7047274535)) (lf 3244337))) (node (node (node (lf 40133852209159) (lf 3375481) (lf 40133852209159) (lf 40133852209159)) (node (lf 31338833158153) (lf 864785696656195608) (lf 31338833158153) (lf 31338833158153)) (node (lf 53331750395977) (lf 14161281072) (lf 53331750395977) (lf 53331750395977)) (node (lf 2089199) (lf 103365502828586) (lf 2089199) (lf 2089199))) (node (node (lf 1171471) (lf 954870333587488792) (lf 1171471) (lf 1171471)) (node (lf 12685041813) (lf 9371864810638310735902) (lf 12685041813) (lf 12685041813)) (node (lf 2023647) (lf 130856849883184) (lf 2023647) (lf 2023647)) (node (lf 1024123) (lf 107756703383600) (lf 1024123) (lf 1024123))) (node (node (lf 5704458261) (lf 138550009159804) (lf 5704458261) (lf 5704458261)) (node (lf 140750441922748) (lf 1144027566593523790) (lf 140750441922748) (lf 140750441922748)) (node (lf 123709622460577) (lf 7674476113383164837896) (lf 123709622460577) (lf 123709622460577)) (lf 3178765)) (node (node (lf 8191210140627843104918) (lf 7084234350616960499728) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 128107668906121) (lf 122604673695752) (lf 128107668906121) (lf 128107668906121)) (node (lf 7047028777) (lf 882793497290637324) (lf 7047028777) (lf 7047028777)) (lf 3440961)))) (node (node (node (node (lf 1138823) (lf 3408207) (lf 1138823) (lf 1138823)) (node (lf 319523) (lf 900814493138354192) (lf 319523) (lf 319523)) (node (lf 59928551710789) (lf 122604942196748) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906726091) (lf 8560226075896518934540) (lf 15906726091) (lf 15906726091))) (node (node (lf 110510650499205) (lf 3506559) (lf 110510650499205) (lf 110510650499205)) (node (lf 15772000427) (lf 9371846792941266337816) (lf 15772000427) (lf 15772000427)) (node (lf 15101206729) (lf 1004393987374891044) (lf 15101206729) (lf 15101206729)) (node (lf 7852679219) (lf 127555966599272) (lf 7852679219) (lf 7852679219))) (node (node (lf 10671480967) (lf 918841536971112478) (lf 10671480967) (lf 10671480967)) (node (lf 135251876954262) (lf 7527136365566029725736) (lf 135251876954262) (lf 135251876954262)) (node (lf 15101272265) (lf 17181696056) (lf 15101272265) (lf 15101272265)) (node (lf 139104664527037) (lf 17181409336) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10268893319) (lf 1135012667535679552) (lf 10268893319) (lf 10268893319)) (node (lf 97926681115943859833552900) (lf 9298086860234290741312) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892547) (lf 738665109437841416) (lf 1892547) (lf 1892547)) (lf 3375389))) (node (node (node (lf 2483200005) (lf 3490139) (lf 2483200005) (lf 2483200005)) (node (lf 11342749829) (lf 7822338300747308433424) (lf 11342749829) (lf 11342749829)) (node (lf 130305886822541) (lf 1004392886386851854) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906726061) (lf 1044913185855242254) (lf 15906726061) (lf 15906726061))) (node (node (lf 5033271307) (lf 918841536031588368) (lf 5033271307) (lf 5033271307)) (node (lf 1062952877763625100) (lf 7822176178857304195102) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12544182333624451366932) (lf 122606687027238) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16443662549) (lf 747687701855387684) (lf 16443662549) (lf 16443662549))) (node (node (lf 10035389090457605750796) (lf 94569274826792) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 139101174472877) (lf 9298086847040151207976) (lf 139101174472877) (lf 139101174472877)) (node (lf 2056403) (lf 1071979319612260414) (lf 2056403) (lf 2056403)) (node (lf 9408965512754617893054) (lf 140753059151976) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10330573028832560988168) (lf 1144026466477916236) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 6912811079) (lf 9372081006510169096264) (lf 6912811079) (lf 6912811079)) (node (lf 6778560549) (lf 103363220275208) (lf 6778560549) (lf 6778560549)) (lf 3326245))) (node (node (node (lf 2617319431) (lf 3342697) (lf 2617319431) (lf 2617319431)) (node (lf 1384489) (lf 7822131139562495524888) (lf 1384489) (lf 1384489)) (node (lf 8781650092566125297862) (lf 122608164175892) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 69826438324303) (lf 765702107344224292) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 95117487743115) (lf 878288798956634136) (lf 95117487743115) (lf 95117487743115)) (node (lf 35737416572945) (lf 8265006123018195828766) (lf 35737416572945) (lf 35737416572945)) (node (lf 778263) (lf 122607492284464) (lf 778263) (lf 778263)) (node (lf 7986913337) (lf 1153049058962374692) (lf 7986913337) (lf 7986913337))) (node (node (lf 936836693155233932) (lf 105564659540032) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 17114325151) (lf 954873083708735560) (lf 17114325151) (lf 17114325151)) (node (lf 778271) (lf 1099005867393450088) (lf 778271) (lf 778271)) (lf 3227907)) (node (node (lf 2326540) (lf 1135030264486920288) (lf 2326540) (lf 2326540)) (node (lf 99135754527527676485877828) (lf 9298167936022699835476) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16577798375) (lf 1153055654153191432) (lf 16577798375) (lf 16577798375)) (lf 3195187))) (node (node (node (lf 40133852274697) (lf 3473785) (lf 40133852274697) (lf 40133852274697)) (node (lf 57728186064937) (lf 954857689203769368) (lf 57728186064937) (lf 57728186064937)) (node (lf 114912858317001) (lf 14966587448) (lf 114912858317001) (lf 114912858317001)) (node (lf 17114718415) (lf 127554087092272) (lf 17114718415) (lf 17114718415))) (node (node (lf 43431850270727) (lf 1134996726496591896) (lf 43431850270727) (lf 43431850270727)) (node (lf 16443138197) (lf 9371873817837565493278) (lf 16443138197) (lf 16443138197)) (node (lf 2023575) (lf 122607492333618) (lf 2023575) (lf 2023575)) (node (lf 16980599027) (lf 104466221613104) (lf 16980599027) (lf 16980599027))) (node (node (lf 117108257235091) (lf 139649520484419) (lf 117108257235091) (lf 117108257235091)) (node (lf 140750441906336) (lf 1135030262943416416) (lf 140750441906336) (lf 140750441906336)) (node (lf 8302034753247350751392) (lf 846754804398145544) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3293455)) (node (node (lf 88521357598865) (lf 9297843639466133225488) (lf 88521357598865) (lf 88521357598865)) (node (lf 8560262138234951729288) (lf 1004407179635572744) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 128108608430249) (lf 1071944681640542220) (lf 128108608430249) (lf 128108608430249)) (lf 3178821)))) (node (node (node (node (lf 1204363) (lf 3391829) (lf 1204363) (lf 1204363)) (node (lf 1368227) (lf 1008900884195442704) (lf 1368227) (lf 1368227)) (node (lf 44535388872717) (lf 1004407179904008204) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943787) (lf 1153055654421626892) (lf 16040943787) (lf 16040943787))) (node (node (lf 110511187435657) (lf 123158389325859) (lf 110511187435657) (lf 110511187435657)) (node (lf 130303739125925) (lf 7822347312344609701912) (lf 130303739125925) (lf 130303739125925)) (node (lf 8265082710607389065360) (lf 122606552809508) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16846348531) (lf 1098982773421408318) (lf 16846348531) (lf 16846348531))) (node (node (lf 1187857) (lf 954849988058832926) (lf 1187857) (lf 1187857)) (node (lf 4362543145) (lf 9298023796645367906344) (lf 4362543145) (lf 4362543145)) (node (lf 1007699) (lf 114361826435152) (lf 1007699) (lf 1007699)) (node (lf 9445872513899808129212) (lf 140750642249784) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10671546503) (lf 918844288233209928) (lf 10671546503) (lf 10671546503)) (node (lf 125908377215173) (lf 9371900858127027437632) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990851) (lf 1153011673687425032) (lf 1990851) (lf 1990851)) (lf 3490077))) (node (node (node (lf 10000343173) (lf 3408225) (lf 10000343173) (lf 10000343173)) (node (lf 15369281669) (lf 8265096187314162008080) (lf 15369281669) (lf 15369281669)) (node (lf 8707854109071898132620) (lf 122608164126734) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16980484325) (lf 87970862792724) (lf 16980484325) (lf 16980484325))) (node (node (lf 9597722763) (lf 954842291477438480) (lf 9597722763) (lf 9597722763)) (node (lf 12819193999) (lf 864785697058848798) (lf 12819193999) (lf 12819193999)) (node (lf 134704470204565) (lf 1062972118746890278) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443547861) (lf 8707610890496253411364) (lf 16443547861) (lf 16443547861))) (node (node (lf 88520417992845) (lf 900827139132686376) (lf 88520417992845) (lf 88520417992845)) (node (lf 4362592287) (lf 9371900844932887904296) (lf 4362592287) (lf 4362592287)) (node (lf 2056347) (lf 1004417079266902084) (lf 2056347) (lf 2056347)) (node (lf 17249067233) (lf 1153035866970128452) (lf 17249067233) (lf 17249067233))) (node (node (lf 119307280490633) (lf 1008919579315667022) (lf 119307280490633) (lf 119307280490633)) (node (lf 13490512007) (lf 8265096220299510841420) (lf 13490512007) (lf 13490512007)) (node (lf 15638241445) (lf 855787292420718600) (lf 15638241445) (lf 15638241445)) (lf 3309863))) (node (node (node (lf 10134560903) (lf 3309933) (lf 10134560903) (lf 10134560903)) (node (lf 57727112241189) (lf 774711505085333528) (lf 57727112241189) (lf 57727112241189)) (node (lf 8781650092016033906830) (lf 1044957719029415956) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1648386740300103758) (lf 936838893184614436) (lf 1648386740300103758) (lf 1648386740300103758))) (node (node (lf 112709673787525) (lf 107213927677976) (lf 112709673787525) (lf 112709673787525)) (node (lf 167130062790672) (lf 7600959365160463040542) (lf 167130062790672) (lf 167130062790672)) (node (lf 103367511432038938879508502) (lf 122608297689136) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1693418338862825528) (lf 103365233541158) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 3422724115) (lf 113262785298510) (lf 3422724115) (lf 3422724115)) (node (lf 175926223028280) (lf 927853684967718988) (lf 175926223028280) (lf 175926223028280)) (node (lf 1826975) (lf 1099008066416705644) (lf 1826975) (lf 1826975)) (lf 3318163)) (node (node (lf 1288081174635470870) (lf 1144037463741677664) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 99135754527527676485861384) (lf 17181696083) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16577781927) (lf 7674485122781442850828) (lf 16577781927) (lf 16577781927)) (lf 3309881))) (node (node (node (lf 79791760605864921497911300) (lf 3375485) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 128104447402149) (lf 7379562404179991855128) (lf 128104447402149) (lf 128104447402149)) (node (lf 123709085573321) (lf 104464342736958) (lf 123709085573321) (lf 123709085573321)) (node (lf 17248936169) (lf 140749435043890) (lf 17248936169) (lf 17248936169))) (node (node (lf 9961593089371192508422) (lf 1144003925751349272) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 16443023509) (lf 9298167906335885885470) (lf 16443023509) (lf 16443023509)) (node (lf 5973385289) (lf 140749434413106) (lf 5973385289) (lf 5973385289)) (node (lf 1144052860663513322) (lf 17181409328) (lf 1144052860663513322) (lf 1144052860663513322))) (node (node (lf 14295441557) (lf 918839888039215168) (lf 14295441557) (lf 14295441557)) (node (lf 1614019) (lf 7600959383852160712768) (lf 1614019) (lf 1614019)) (node (lf 843877) (lf 738678308946083848) (lf 843877) (lf 843877)) (lf 3522833)) (node (node (lf 123705863954577) (lf 7084261372214724771856) (lf 123705863954577) (lf 123705863954577)) (node (lf 5302231115) (lf 1099000913752653832) (lf 5302231115) (lf 5302231115)) (node (lf 15638012073) (lf 103363488645132) (lf 15638012073) (lf 15638012073)) (lf 3375433))))))
set_option maxRecDepth 524288 in
private def p42511 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x37460e781ee845700ec1154dcb8a920e6426145e18642143c0db45df8bc2177c27c4dc98da21cc26d6c7390e69369e02280ea9b470a5c2d14d7b90f235e642387928faf1f543d747b98f9e0b7a122cdad0012366c6bd82448c5b16f41f08600848b1f046d687d71b9203b46da83271b4e091415d8d790c5a35bc09187b38f6221f43e682dc8c5b1f5c6e480ed1b6a0c9c6d382211b8636b40048d9b1f960a847bf8dcf0c0616c43dc87b10f6621f443687cd10ba18b43808dcb05b60d6c19d47b99b5a00246cd8d7b0f8109163eb8dc901da36d41938da71b5a00246cd82151b4609647d58d79058637442e987b904893eae6d680091b36368c12c821500b61ee41214f7f8442030415082988faf1f5c6e5c0091b3636b46bdc2691b711f5e0048d9b042a1f5c6d182b9058e0b146d38dd11af21f0c3e287f790da1ecc3e047d78fee369c0048d9b0f82091c3d78d7910f60b2c3eb47f7858237442e98faf0f731ee443d87af0f8300246cd8215044e08a4014803b006e00cc2d885b51b9635ec6b78dcf1ba610dc7bf40ed8fee368c07687af10f61f043dc8db90012366c6d68269042a3f9c12282431b4e16147d547f78fee372407687af10f61f040048d9b042a0ae416382c51fe6369a7e5c61901820a9414c47f79b7236b41ae80091b3609a43fb80ec8e2f0b647e587b0845b1c5c2e0865281db370c6dc80091b3636b4134822c81d303a400780ec845b00246cd821505e20bbc6e98d7b0b6a00dc1164ff39ba235e43e1c6111fe5091e02d82150f86091c2bf858504523fbc7f947c3842a1ee43dd887b10fa1ebc3e182290b023fca7c5c4e509ce3e2a7f9c0b905253fc62a184c49fdf3eb43d747fb90761fea7f1cfc70f5d3f6e2eb85a290d70efc01347f78f623f2c16d47d79ba2174c3088fda8ee3181431647638a2613e23aac6370b451d460268f7e88871d8c43540099b860bec6e987f7001236e413f844280131d446d18da704321fdc12b80090ee236d412287bb0eaa1f5c6e187511b4e086417c8d7b02be0b9434b8fe29fb708643dc87c1048e3eae00382928ee30bb46e1475990fa1dc2004c5870fee1d446d18da70432095c6e182ed05f236d46bd800902be001c7d540098ea2368c6d382190fee095c2c2858705261f0c3e287550eb21eec3ec800904853eae1728fab04853efe3a7800a8ea31fdc12b8dad1b721d441ae8dc31b920be417d82ed1af6374c6da815f0d2e086c7df8da305ca1f5c3aa87bb1fb609127dfcdb91b5a1d441ae82b91b911d467f787510f721fdc12b8fe71f7d3fbe3fb82571b5a3fb63e582da9fd7048c16c4fe984960a323a9c75300153f6e2e98fda9fcf085c12282430ba6016c6e882c31af10ec61bf843707613f961bd85b309660e5a7f1c2fb1ba53f863c1886d0ee53f7e28984c48fef1fdc6e14fdd8f021f5643d87d48ecb1d943ca4fdb858237427ecc53b087d3f5e3ec886d0f893f5630285cd0c5a162442c887b10951c6e38d852b0e453f4e2a484c89fa30dfc1d84fbb8c5a3ee616d8fcb10b51fde7dc8dd3043a36e43fb8047054e3eea3fbcd6f1fa23e8c6e58fb91ba616cc17c8d7b00620dec25982ed1b6a36e43fb839702be36b47e987510f021f2c0b980d306460c8416c4fd385f235ec1768db502be3ee46e9869704363f4a3fbc15f0d2e086c3fb87511fa71f541724fd185f235ec1768db502be3ee46e9869704360a6c1548da71b9e182c7e7c0b505261f143ac87d905c93f2630582191f913f363b88fcb90fa1f327e4c0b5084618bc42c87510f820a4a430c76310c13f1e43d87b890a3216431747bd8eb21ef230bc5890ec6214230ac6150c2e15027e2c35d05b53f0e3dc887b0f9509562d1802704aa168c01386d31f83068c18c4fbf8496368a7dec87d0f853eee12085bf08853ee617d8dc29f6f3eb43b74fb586fe013c2e583ac9f670dfc02785cb075d3ec630c82989f5f085c122478782e61d7e3af87869f5b21ec3e04fab8f763ea643e87d69f4f086c0044dcd8a9210e2221c6db1b99002600482e4887b110c294843c9f4b103421f477590761dd23fcc86d0ff13e8e10e804f0b9609027d0c85d1f3f21b43d94f9d8b6200dc1174f9b8c46031c14c4f9985861a3a426c759109a16227cbc7c110f621627cac5430a2215da7c9c88f0f453e462e383a89f1f170c38c4f8d8d3a16ec3604dd79b7a1b6c6eb4f8b8ab215c42b7872f0a76115a7c4c8771f0f21a44024f858ab2145c24c85769f071564254851109f133862ac8479081211621f4c55b1ebd0f861f483e109f1307e6718ce109f1307660e8c1f09f13e0632581f507f7073c01343f587f613941fa4f7f86fe12fc2e383b08c3b187430d85409efb146c0e34f7b8a3607227bcc83f1eef220c40f4f75839e03227b9c4b71ee3074c7b7c82110ea1e6a7b6c1d30aca3dae3cc8f69910620fa7b3c3ff084d3d96208845e9ec705fc0e34f6189ba135c39444778ab60eec204847708b13d7e1dd845c9ebb0eec2ac847f08b13d6e2ac848b0a8a15d27acc40908713d5e0db8f558f46223c3c54f538aae1bc40f08f518e521eac42388968397072c27481c08c9b182c316464b833607340fa46398c72192c2d1463b8c7619342d14f4f81460fda7a6c55109fa159a7a5c473084d3d262a884731e8f14242b14f45842a08aa7a1c04501cd) (q (ReplayFast.packedGroup 6 0x2c24069846f08362824291810d099e114c585510583821d1c0e0910386920cd41b850ff894243b635684b898f712a435e84c489af143c356905083832c1426b8b1121fe297c19081c106761bbc74d8c7b220641c63638341206d135e58290ff14be07042ac907109ae2abc6c38b0d0a224402834cff906c5361e0c48321126f143c0b7906889af2c1487f8a5f0642070426b8a09126e145c58380ad00ee361a49bc55920e2440226bc1c1160a43fc52f83210a1e43b42888b0d02de07543cc88830fda1e3444881b309ae24da881c73f162544063a28578a1ff07042ac90710a3215e40cc8745162207140b3817f161a43de28090f38d5a402a7fbcff706c143b60e090710ab212742bb41c1960a2c3c2a890bb107a211444788470f4622343f881c114be0c8449b9061155d24de2af81a121e60d7c0f783410a7e43b20e0cb0f0aa22c1485d8845108e1fc441f88830f3220f444787a321ee2abc0e08a0903ae0cfc0f0893382460d823b7c66f0aba1b446d6474f8cde1cda0e0c11f0332154458290bb108221d4401883f11061e6441e888f0f46141c499893721fe07540eb80cb006207040e2806b013e14545838b0d02d60cfc81781e109b6063c07780b30016055c3a7846110f60f643b7838701a943fe2a890bb21fb20fc441879921f7059c0ea50f78332154485d883f110622043cc883d111e22342af81d503ae059c87981f3021628240698b0921ee2c4482786a50d5a2c3487cc51520f143de2af81990aa242ec41f88830f32075c0ea8167107a223c44690f303e607bc0858a0901a62c2429e80cb033241c40e081c500ba146c054804321eb191422050f3867a0d5c58986c70de21ca2838d0710a86151c5868b110a021ab4805905102ce297c878c199215314640e25071960a2c3c2a890bb107e21144208883108e21d43cc87f10f1e41c450490f114be0c8485485e106ca04b40eb50f1a0e22c3c2a890bb107e220c4408799033243c4504854d161243ae06981d6a0e32c3c2a88b052176210443a878f108a211c3f8883f11061e6441e888f0f4643ac52f832121521784035835f067a4124557907103b941262968525209142a60c2818921522aba875cb0f0aa242ec41f888311021e640cc90eb21e32c440ea8167038a145458690ef8d5a413a876cb130cde1b4439b50eb8aa242ec0cc884110ea200c41f8883103e141c49c854d0a962c2458684a121d2059c0e281cb0a3601ac0498b07075611bc1c38e8507be1b6c25a50e98aa23ffc85d50e7813e3dea854c52d0a4a42a2872c5590e9642da871cf7710e143860498087004d437e0d08519039207140bd90a0a1bb1b1c80d50db8aa2141c80347e391061f8a86cc8710dc1435e05f80269053223c41484dea1ab1b2c36785a2a1a321d486850d38ab2125c28b8574a1a321042b347f38fea1fca867c895103721a440d50cd8c8a125421f50cb82de1ab480a50c9874e009a863c6f50e61431603b81b6a1871af42a5871ca18305bc0d950bf81d2034c6fd50bd8812115a84cc4a90d7a426285dc5070acd42e639490410acd42de24e857aa16b1d242a38578a16705fc26250b1868a403a857c34706e142b6244845ca15713641ee50a986a607ba853c545092215d2852c4db0361428e1c38ea29f571bac1a281d51f56403a850c55f0692427c02e81f2a13f157c1a4904b1ba242760e68026a137141423a8564a133152c2625097823607d284ac10b042541663f587f1111e211c3d1884520b2077a7f8c4a91fe1424e81c81891092077c3d6c7f50f5942462a284930aed423e29f871ca11b142481c81b321172104844c8750f1d421e44188810e11421626f878b111e20a27fbcff71119420e3368456a1030cf41ba507f8aba0d440f7853f0e61413682687a2a0fb1bf437d85a2a0f7043422c50798952152426250778952131283ac399098141ce06581d6a0e303bc837c1d701960542836c4a9098141ae4238844a0d306cc833c1d520cb3ff43c64fcb83123f2c0ef50639eaa06ca830c189205d02be0cf83bf09f102b6056800d015d417e2ae83590e6141762ae866f06b21cd282dc7a3111e1fac1b05059899a159a82bc35516254156337872ea0a7155c0ee80f90cee2c2a828c16f20171284805504f8dde1c1a333c6610cce168a823c555208d4136447883ca01f1554807504b8abe0d24824c1a103dd411e2b3883d111e403e3d1888d201d41160e7810103d9405628184a12029410e1af8845108e1fc280bd017103d410641e903f911e223281ec12103a540ee2a686450e3d40461a19010a05740ac3cf50398a12159a81bc729111a223c81ac7eb06bd40ce1dd83f8a063220c440502f8aae0cfc0ef502d904a40ae42388890e0d40a606980771acd409e1ef9025903e408e4418800904321d4410502185e20c5280fc4a109fa12e480ecf791e99406e2aa86eb1fe61ca480cc881202f220c4485015897206cc809c81f11061e32808c5550dd63fcc44088830f4a2244807c1df09ba1ca2806c83d0acd402e25c9009904221d43cd81d4a00f1c1c2b38f699ed22202802c1990389400e35287068f57211c3d55001867a077a7ffcf6b03a93ff644187989ff7211442388789ff31e8c7fbc88f0fd53fd60cc86d106293fce37587069fcf01042df82409f9707543d18fab911e1e5a7cac5591f29) (ReplayFast.packedGroup 6 0x76c89f850f0646456c3c687910f26220c43488470f32201443c917f0e761b943638b52a2ff29bc287913f0a8e45fc2889129169945fe53785590af215d410584610932121c5a38b4b00f645f61da83dca2f714642a385590af215d41028815942a11842ab90d3090a12448bc8b4716962d243ff80f9076a0ffc4478814a2f3434c2428b4722362d2a8bbc21d060545d62a6854b16920e1c5a6515d8606457418251738dca09e42f051718fb61d76005883b0eb9424e2ab9092955f1af4557516f831206ca800c5570d8613748008314a2db032c0aa516b80ea06da6caca2301a62d9a13dc27704e209ec6ca51698942059c25c5167942a1a1c3229165969203a406984731be1458e50a90bf1691458641f915f91061e640eb50b3867a42ca8aec04b0481456e0c48323162145660cc8f7aa2af1b0c8aac19909f1454e0b380cb03a52c4e283855703120c8c5895151968e11a42378b4b1692191420484390e32171c34a86910cd218028a7c3bb2105453628d809f02b6056405f80eb009201141f984f503853f7e43988751fbd452e4238824a293156485b5147957e15640e085190af215d410289fd05ae1184869848509222b045628ac300f2446c0698809027645163fa877e902b20542295143911e20528a0c07500f229c20dcca1700f627b20d7c1b9099a06ba89fc5470bde2d1c89ec74521a542ce2ae90b2a277123421e5139836642243f75075895241d2899c4a91b95446e2f7850b00f20ed423583dca183012407250b38e723722829c39f09813f7e3f7836496272c443c78875108240e2588c1b3036e059c0b7807b169a2d1c586c4a90a961af47ef4b058a064302557c4a90a9642ca504c1950abe07dc0f681c9038a04045044a5f85760c62504c17521c1177624083e8838307042ee8559161a2c14103820904020d9c1b58a5f14122abc0c491331622446c81b8b130da2414c39a50378dde1b1c81b5133960a0cd45864b0b9eaa077a582cb05161a17742ac833b16162c4c368873b0dea4152894c16f03a9443e25490b286270c4c4404b0d8bba15640e08b0d16261b448948207041208043a1834b218e297c5048aaf0e6a2c440c4911b20a7414c3d1888f0f2e21fc8875129960a44a452f832122662abc89bc33f226b06247fcc35f1ff240ba899cb0d1626177439f8b0d162644c6368905ca2532c145868b130bba07040fd8aaf067e0d5439f8f26a24340c43f64b0d8bba07043638b0d040e080452f8aaf221b0624882c6f1206f0d147a84fd38e960dba7a8c5551ea12c3e2879104961b2c14585c6c70aaa0d043788729111a223c3cb87eb0bba070483883610642297c0fd8205155e28247a98b098246075a583c50f094205bc35684b91273438c37049358aaa40da3a7c17f224117760e0893512722c3c2a885070e9e3f4c1b3836b221a2c4c2ae86d1218e1cd43988b110caa14ac29b86e921b6159c35286ad107a20fc586888f1106205441887991102443c38484e90a2607540eb8319160e059c2ee84c920fa0e8c584841b08de148c33684cf08a22c2a886c6f10e9e07047e9836b06ce2c3c28385510ace20f441f888f110642c43cc8aaf03aa075c2af81fd034207e40b38a0914be034c0b78b09161a152419a84a91622436c35290790992139c2898319160e02b412980770c5a375c6ea4fd38e9e2c3c7e98b130696431c58885070aa2159c41f888311021bbc3cc86d10aba443c0ea84e121b6059c35286ad06162c347d1910d09913f4e587874f0a0e15440e08567107a20fc44788830f3244a458886eb21622abc86d81d503ae07f435286ad02ce28241858b0d01a63e8c2548fd3161143b6250816f21d944be8958305225b1adc35f85a2a25706040bc8026a2532c3c3a785070aa2159c41e888f111a1b1c3788729067a447a893c4f509e60c52892c54b0e41448e06981d2a23f1d1c1b7474f8e9e447c19d511d8da244462ae90578dea0d5488e474fa2221b442ae9057161e15440e090bb107e220c3cc888103aa059c88f8b11209e1ab43528b0d2242083c10981a1021607d429f874ea24312a428a830b1f46131a88fd1110da2157482b86f5223b1ce43985111961e2c142a88b130d8e1bc41a09110a0af415c19e8b0f2233154436386f122231ca4446888f107a42ea85cc5510dd642e2882c1b31af61b820e0d1050ab2070488c8b112236444452f84d7161a150c3a58578a22f1e5c0eb5111a2322c448829117223644440e089351272066486f81c5155e059c1778fab1fea2c4a88dc5110a322c3426b8a5ea233445c19a81c0a22f44140e09111222d0c4e441887086230c4427b8312a22f1d2c1b851158f3e211c444511382de062480a50aba1561b727a8cf5103bd431e36890c6a2230d1c0e0510583822c3c28385510ace20f441f888f11061e8c3cc8881220a2abc8588b130da20d2c8638b110dde1c1c0ea86ad02ce2c348848a5f0312077c3a09080a21f1b441a590c716221bbc38386ad161a12a40ea81670d4a1574262910d8e8214ac398510b8e820dc2884c199220f14540e250c78aba1cf486350b18de242c2882c1c10a0e15442b3883f110622043cc883d111e20c440a89351272157c0d08349209607cc824853901de441458886ef0e121c1c0ea81d70d4a1ab40b38b0d098a1324273851306322c1c032909f074a))) (q (ReplayFast.packedGroup 6 0x157c18f91910a8e15d45898491015a03a48388a7d16ba288c6ca807b05ae35a28c8d19116b1469618f85510a0e42ec7e78845108229f45ae884710ea01ec2f788790f1e466e8bf81b69b4f04dc6d3911d2335467e31985a2a33707048cf8745063e466c8ce91a50381466e18f874523353d7e3388f5ea33f467c2a390d2a33f0c7c8cf919d234b0c7c2a885072176211442387f123473f3c1af91a1867e2b328cfc31f2337466c8ced07116f1466e18f85510a0e42ec42288470fe20d9416b91991f9e288a8ccc1f7013e126c0858158a1671bd48594da7a23a369a8cbc46316c546563228719228f1ad435d86669b4f070409b8da7228e2d748c9c31f20e315548385147826e07048a387452321451e0e08137232215642a385751412118424e8485228e155c18f919320e31bc4838519394462dbc16b80f9027144062ac8547220146465bc85ef0a160c7c36386f10682463e372886f22f7223c2aa888d0e5145e63a28a089b4f44746d3515b8bde456a82ac55d20a9369e6d38b5d22cb141c7e74da78aa214147e7897912ea0c7c85d8845108e1fc41af8365067e0b5c5668a231b4e2c427e7c5510de20d042b3883d107e223c44187e1111a1e64195832d0e521cac0ea81d70436057c34c86111f9d1f6643687d8a2b73fec372513f868a411e82384cd09963d4285bd1651429425e0698df09b4f12540fb81950abe042c0f681cd039e43840e18da702a12c460fb81950abe042c0ac81ed010e024c0e683fa961706542af852d021607b209bc1c1026e2c445a7874516162d4c37a913f0efe2afa585c1c1026e2c445a787450a8e29bc28785550de22f845898abf22b606241a28b0a97c329bc0e090d3168e01ec191850f142a02b484b9179090a12443ff8b4b169203a444783ff01a620c45f08522a12f15642ba8511169a12840b781af0f161e34447888310621e6440f852303a612dc1fe80cb01a60e1421d8b48962715640ff90b6962329bc5888b531f622c4c55f4fb18dea1ce43bf4b1194de15842a883230a1e255437886c721a240e455f883d108a21040d0855f111e211c43a90971062223443c878f0e521c9c37286e116220cf432a85e50bde1a942698b470a463ec41098a1503e601d408d81af169605bc1ff8b4d1692144c83a4fb18abe042c24d81f505a61a3c0e78fb0826f45ec09b8745169d04de8bd8137157e434439c8b52a2f704dc55f81c1231e45ec5a7413980f204e28c7cabf21a2462c5a9518d8aba19b41dd84810e5e115c20790d50bf21a4a8c5c6f50aba1b4482a50d18a0e1bc41a29046826f04dc5a9873921a1461e0ca81f7230d41ee2af83bb090641ea8c3c55f06ae461a2f6c55f0bd9434609b8b531fcf1bd43bf4dc98bde01e41c383de955f1454557477f8abe0d5c6e4468b8abe14b42f6c35903dd11368a187fe826f070434587450d8e1bc42aa8195169e141c84b85ed1fce28542b3883d1082212444788750fea20c444688030efe1c9c32a90d1168e146c09b852309422abc5a64137a3260ff432a8f5f16960ffc2268b490c8a10fc065846d026e09d409a4f5f8abe3d7a868c5070bde01e423a83dd231a133c1fe85229fcf1bc42aa819503ee462c394888d111e20f42b18fe708c2157c4aa895908de11a45a48b4b0c8a043420481ed08b210fc0e681cf078632c606f80268bdb1b1c2838cb1032a425c378855512a6255c38086e50dc217942f785ed0d4a2d1c8688a150ace20f441f888f110620c4446880f0e4e463c230848d09022d245a580d307fe148c21484a51fa9463e32a918e9ebf046c7af518f942a17943478645169203a406984731c0d434628d86f10aaa06540fb918b0936027c39483f903860fd444683bb02ce0e144478b4b103a20f42b18465169241d45a6900d894212da345ca090d162d3a7f3d0e7168d32c62aa8c01a1a221ca504c55f0a8e14640fd85788d171b1c3788555032a0704283909718021a2c5048a150ace20f4447888d0e4e195465891909e0b034c5a44cb18a0e159c4208875100621144238879107e220c407883d111e20c40ca8cf322a23c1429186dd0d0a4654352806b00f209bc38d8b471d960be47be4a098a0e1b1c3788555032a157c0fb918b0e522234447883d0ac61184504468b8d8e141c37885551962223c44687290e4e462c32a8a150ace20fc4228883108e1e6443c86e50bca17bc5a3868b091a35668758b488d1728548c7868a9963141c2aa900c9803141c36386f10aaa25540e08567107a20fc4228841111e220c423887510622234407887910061ca4393865522a21b9413a8269231628548c891950a4635646588fe7180146561fe918d168e464e246848116920ffc5a55191942a1a448c7c645169203a406984731c354636283855f08ea446c1ee8b4b0766046c22f518b832a07dc8c451518bca17bc349868d168e11842468627093612045a48a151696034c1ff84289413282428d8b4722a211a429f8b4b021a07b2504c461032a25544ac81c91412027c29f9150a313157c19e9187821607ca84bc6f10aaa157c296854d0a962d245a684a10ace20f44478831111a148c39483ff067a425c5a55139a2720d928c2c5590af215d48c1c49d041546062ab83630fd61fbc44788750f4621cc0ef917f89ba1b923bdcffd0fd904e688d8139100621d43bd513f94de) (q (ReplayFast.packedGroup 6 0x131e25484c688270e0c20943ab86fe0eaa1d6c37f075911662ad84588afb15642be43c787020f1a14cc2210531116e2ad845a88af156c22b445d8ab6117222fc55b08bd1cde2ae87368e5f157439747338aba1cca6cdc0091b3536d60768db483e7157c0f941ed8abe07b20f7c55f03dd07c62af81f08e63157439847358aba1cd2245c5170915431e1a590c69f3708847cd4f5b8a2e3d6a325c55f0c9537262388dc8a2b7003c08e5151834244ee1a981f58abe07d288bc627070a032c211913b169143b61de84f8a1170eec24183f89e8f14242a881b721163d1a85ec409087d429e12985e2a10700f4052503788c2123424090371691414e378872903424622822c4a90d72414a359c6b90d66199a260c5ef098118ce31990d4a073175c30047238c7e1aec39150238ab60eec27c500797c22afa6e5c6eb16a530063f187a497e707140e4817721c12f862af904491030e141f948798c4e10f23d1c7a3111e445a245c5590a8a122c2bb484583323df240fd14b111120162ac90a68f330ed47b383d92046203a3c9c4ff07ba0f7c1d984d9076a0e1c3938b4b1692195423d90bc898b154480341b5826e2d440e0856314de13140da8b4d0a22144c5a78b470f1f154481c88451082211c43a88790f1e1d3a0dac815103e220c41f81b5168e145c5a786e38aa240e20dac32300f617bc0da44c1895201ec28783231802137426c81b70f221e4c4348847100a21e41ed86e7070a1a9426044c58f32158c53784c5026e2d4439f86e321a6150c26b8b4c8dc704dc5a884c50aba1e6439f86ef067607042b18a6f06462d1c03d85ef036a2d342a18575093a02b45f98be0836b143c0b788150dc6207c26e88830f1a06d2371c50f0d5a205487186e28f3304dc5a8856314de2d3c2a89039107e220c40f8815169a12a40e08845108e21e442088750f1e1d3c5a388810f3220f444788312106084c24d833b0dde07540eb870902ce372c5a4841b0842347c29150b18202041c0135083826e2d442b18a6f0aa240e441f8883103e20545a684a9038221144238879108221d43c7874f168e22043cc883d111e20c419d86ef03aa075c63c87090a46059c20d8dcb1691205628790ec8e9f143c191807b0bde466a2b1c4c5026e1d3c27284fb0a32145428d8b4f169a2d1c5a886ad094215442ae86ef0e0e220443f8883111e20fc41885630a46118423483fd21062d2a3a7c74f098a157409b8b5112aa25640e0873f102a14ac2a18545169a2d24250833b0dde45442be8205142a03a40698e0d2162119c8c68b4aa2a312742428497142a2d2c5a3855307fe446c29187ff111e20c2858cb49169a25645a385ef070e11c470b8e130b7a0ea23a7c74f169d159e2a885668e9f04dc5a8888d169a0cec41286a50e9d40de7b38b4a911b1ab4412c6ef21b5131609b8b5103822d4c2aa86c7098a29bc191850f160e2d3441285110a262d3c5a3915b207120965a986c7026e2d442628a6f03820c8c5838b4d0952143c37588250a8622347c88abf03fe285403a909902ce46d27c8c189206d35ee441879903b13006254850f064617bc60086e509b621dc43c8869108e20143c983db035e0e140b384c29803143c191807b0bde06dc6bd86e4911b3e447ca849d0922125c3448a15169203a45a380d30bde37ca412c4c514de143c0e0832316a61b1c09b8b510dd615545a7874d207220f441f8845111e220c423888d101e21e439386e50caa4542262cb530d8e04dc5a885550382131427d85190a2a146c5a78b4d168e1ab42f78c010db9131609b8b5116a61bac8d88b4f067620945a684a90a8646f40fd8abf21623eac447816710fe400c26251bd8ab215dc24e8491142a2d2407480d31bd9209636386eb0aaa128428086ad0e0e22044448883108e066444888250e5212e41a28167157e46ee0fd81c4a01f151423c8438882f128437585550e52403c448888f1106207443f8833096a1c142918385082e189c1fe8439169146e60b3900aa36b131435291b4902b15642bc857503f6081440a8abea36f1b1c37585010d5a46d637088711106220438351b390e21b727c8c55912b215e42be85430a8a127424b8b4d169203a450a8b470d5a0e1c0698e151f22387a8d8c13716a22d4c375833b21b61a94356874f169946be0bf9108a35b155c0c481dea35711a48be51a7908a211c3f8831f06c946960b39076a33f059c0e2519d8df21bdc2d151958a5a14fc390480390ea200a25bc4a102de07547b784b6a0af01ec18e91a29b4f422c0d74d958c7e467a404c655059d04de09b81c11b2a138c27390571b4d1e563ca83d90fea20227e7c7390dea15348ca4da789f6369c28b851b0a260c7c8ce85511f9e29f45ba90bb232305bc7ff47a18fea1e826d3cda7234a4644288831f20e229f45ae8b7500f6468e0b79099a0ce06ba6d3c4fb0a3214548c885511f9e25e44ba8b5d16ea0c7c85d85ef107e21144208883108e21d43cc87f110f2200c0ea91a306ca1b9437384b305ae136451183d708c22c426cac1370382369c6ca911d227a0c7c84c919ca27b151c89e5099863e154485d9071107e29f4441879903aa059c0b7909916e936560e081371b4e365488e91a5234e46948c88547230936567d88d94a353151c5894d959b4e04dc0e091a51b2a469e3a291909b2b070409b8da7234a) (ReplayFast.packedGroup 6 0x6cc5a6816702da05a42a586bd0936122424a84c9168e2d2c5a4838500de0ed47b383ff019e0f5c21284510eba217c3b846b194de2d445a791a9107e40c47fe883d0aa2040419d86ef1a02075c384882b092a106c5a445b38eba20c2080ca6f0a1e474c08086b103fe151c55f81890b6646b43d390890362059c0b78b4d0a2231ea358ca6f169e46a441f8ffd0d6207523e0c6f10e511e2612b84b90d521b6c1ee8b47014236d43e087d704351ac65378b4f0d6246a44208803041e04048e9850f036a25544ac816702de2d342a586bd20ee13242728513070a2d1c1ec83df076a42b436d8b4b1f6a374c0868459060e022404a84110daf0b9c01346b194de46a44209089100604048e9850f036a3d1c0d784db02ce05bc5a686bd0a9613246dc838501420f645a34101a3a604040ff8abf020e2d3428887451ec5041e53781890aae01ac28784a102de42345828107168e16cc8d687a50f5a3ddc80684b907961b5c3c445b3867a0d145a9873b2391110e3688730820f128453781890aae151c28785170aea1cec5a986c7068a46b43d287a71eee1d8480683b31101040603591d30e0229bc287811f036a095c4aa8959169e083c2a891a9107a20fc4209143101e200c7668b4d0a9604040d586bd020e06048f38b530d8e1ac45a38e4b09ca12ec22183cd07960ed479d8f3f169619fc086845c888720a462e84a519ca35442d984429c972d1c836838518ba42b47da914f0bf60a3a62ec82907ae1b6c6a846b18a2617fc7a9410794de06ac0d681b5107a01ac287811f04ae31748458e4d099239545a382e10dae01cc3e788291f3e42b41138fb51c9504067668b4d14de2d3c107806b0a1e25544ac86b1034e21a406581551ca2041c08046b1836a474c7668b4d14de2d3c8d48841211220e441e855100d6143c0d9816721162d1c6848f210e722d4c36386e5079a20a2221c6b105c2110c3e951eb8b7a0eb28f3c1a106ae1b447e088730203040489551e38a2641da766ca6f169e46a44209089107e3ddc41e855100d6143c08f81b5094205bc80684b9070a00bc3548ecd03561b5c41483cb1e132d1c2ff83f49d9b29bc0b781b504ae2c140c38e511de20b843e78f9f0fb2089c10d8ecd05e63c228bfd0891072143c8bf8b04a3a729bc5a891d323ce07fc55f818923c647a6287816f102a404e80981b0a3cf474c0da895512b2083c0d091e70e9a0d5c3688fc1062a03b40a1809510e5479e19d8f34a3cb092c16a51d396a229bc8e981ff157e47748f1cb4d0a2247547b151e184960c627e0c24f1f81477e89383f2a38f471c36e51dd89ae29ba8e9ca6f23a6476e0d691d9969e3ffc8d451d79ffa07528eac73f1f222d4a846c78b0f1a3e4c7fe908ca3a70cec787508b907e203c41e91430a2617fc845913307f20fd45a58b4907660e141ff845320b2109a8e8c49b09122d1c5a583b5239f0f742f28fe8a39b20d43c051cb8c3e0a628e4c6d10dea1cc28e3c4d907ad47162288b4aa38719b48e0c6f50e5d1d7e3af87d0a37f0ffc22851bd85e609fc18b514fa0da41dc0c083aca17701341d647738ee60352856c3b3076a2d2c08690a18812116284fc3870362404c806509b84960c42846c7f503a64166077916c9f9708e411b8fd08ee71d5c3b94fbf87760fc27cec16720f13e0601f804309853dce0d1806309f13db63528167098d3d8e2a185749ea70fe41fa908b07660e141cc8b4b16920ffc232842508a2372631386550d1d36b60ce802683bb154c0ee4bf38a2a2fca09cc46b0271223e0d0909e91070684850487d8aa2423243dc5571f9521d62a8905890e7157c7c0486d89423dca434c5511ed9219e27f8dc890cb0d147a948638902453a42dc55b2159215e2a8909a845716dc115484f8aa242ea057c55f015d1dc62d38770909715746d64847842a3e72172c5151ec507862ab81e08487085c121421b84360b92149c21905250e4e1bd8392872b0dec1ca439186f60e421cbc37b072d08a610a8228845f085411744538aa6114a25cc4a1097112d625084b48ad315442b447298aaa1ca23fac55703b91cae2aa872a8e4f155439344558aa61152228c55308a1089e10a82268fcf1fd43f3482d908e20b23cfc8470f3d201e42388068eaf21b43ab478390da1e0a3b4c86d0ed11d4e43e87528f6321f43d8483b90fa216a408c86910211df6434877c8ec321d43b0483990ea21ca405c8831015203e441880e9057223c41547e1911e1f823f4c7e910cd20de3f488568ffb1fa43fe44079076101a0c8c83b03211dde41d87768ed720ec3b5478590ca1e122c4c87b0b1120d643d8fbe906721ec431458990961622418c84f0b11148e41c8522905f20d4291482d906e148a415c8310a45202e419852289bf20b426f4789905e137a3b0c82b09bd101e405840683231e240c8400b8ec2002a3adc75b00151d5e3ab800aa36b1b1c88251b18b9e092610b824883bf155c0ef51a98a1215962a88564a0eb144c2a49074a33706540f7472d8aaa1cb2822c54b208942462ac9090a31b1d148d44f5f89023d7a6e8c55f1ba1439610490e4a16b156485a4fe580723f923e1c2190f853d962ad8f6487530dfc1d443af86fe0eba351c4ad0d450596257816484830874120457b8ab215ea2bcc5590af115de2ac85768aeb15642ba44c989521322261c4a90985)))) (q (q (ReplayFast.packedGroup 6 0x436636386eb0ffe20047c3903f206221dc86c479194de143c0378a15168e01dc8168b4d23de1b1c3c884c302ce47d683381b08f23068425486eb14de01bc50a8b4700ee25544ac838507461e440d8816720ee1adc8fa83b3076a13e45a586d30812115c33185a2a3eb29bc0378a15168e01dc8f9c3d9100247c6818904ea3df1b1c3758a6f00de285403b850f0d4a41dc8368167070a1e440d781b10db6136c1ee91eda3ae20023c8c78b0f2240fc7c3872707b219541d983b51aea2d2a816c6eb0d5a40b440a51e78e7e135c2ba8511169920ee5378545082a06d412b895512b20f2428b85ff21a61cfc5a9883b169a44cc83a839907e20efc1de88558d7e1adc89585a3081a18d421c483b8d8e1bac28786ad102a20747bb8821207e21c444287270dba1c142e686050b4e17c4317883b10a9476e2f2868ea3b31bac8eac6c70e4d474e01f80a6a3a30bc418851c9807a10ea8d8c3df204b409425a4e4d833a39320eec7a703b946960378212a277136c36d81b6a25b1bc485cc6c70e5142b61c2843ca13f1a948d2509d81de44ea845c3871cd1401e36390b89b6b0ed42294d6b80120a3a083c043075501be03784611ad6041c6da90ad169201bc0da8461020e29bc6b58f95169a2d4482c8b4708c62d2c40a881d1f2642740ac815700d602548f480eb030a06248035059814217fc0ad815907ea012405f80ea820f42b45a48d6b00de118453781ff157e062482c8547227a1d145a385750a1a14445a6816f020e427a82ccd6b03fe2afc537818900de11845a8908b0a8641626d6c1a31b5942b66b5806f08c229bc2a290ad1f2a42442bd8b4d09f61d1439f8b5116a61ab440a86c70dd620747bb8821207e21c444290d98e4e1b7438286550bca189c3474dd39ba62072856cd6b0a8a01bc23081b514de25544ac81ff157e143c8458b510c8a1d1434a85750bf617d4288919d169a1c640b786a52015422e03784611ad629bc0c4908b0aea144482ccb4d102a47a479d881d00d63e4c82c87f4a1174754537507b821e116a79dc16f1ee220526b5c06f08c206d45a78d6b169211bc2328b471696028479d9053821e056279dc06f169e35ac5a4846f168e11840da80a10bfe0fd42328b4b041e41ec086841102aa01240754d6b969e01bc2308a6f1e762d1c2348b4b0812414c845806b1ad62d44322854d087e04f47a94d6b881214244aa89591ad6159c0b3816f107a2d347c9909d08b2116c27283c10cc644b483c509d81de043455f908d83121fd2845c50902b203bc0868abf03123912829c06f169e3cec5a3846916961024230820f021a3d4e338845a9e7706d45a7806f08c229bc05085ff07ea0e141cc8b4d0a123d3441f8f771e1305bc8064e698d5a3d3472fcf79096939162b3883d1ba73e4c3fa4d6b8a1235ac077810d157e06240d88f550fe935ae22d86550cda2d4c3758567107a210481f90890e4e13740d84c87a01a31ee7bb883f0acd1c5e40888228a3f40347bb82e1907e1592037c2e1093a01ba0a2c82d112d01be03791d914dd01be170806f036a29bc4aa8959190e01ac04480950142051438b8b4f0a1246a44208803168e422441e8551036e31ec5a8848916960ed41ee86d90db620a428f90da990f0b8424a8c8699cb066c0134c8794de2d3c17091a91082200c28481b523a20b8403781b514de06b4747849b0d122d1c744828f07a63ed47424c5d8d8e1e2637587288e2f06140c48abf17c242740f643cb8a7a117a1dcc06b07b10b8603783b91f2a2d34672811f036a39141708d8b012a02840c18b47033a058c1e5831709ce42446b543cb84ae0a0413e8e751d4e397c2f5871704510b860da806f07723e545a68ce51c8a01ac17085470a8a2d445a486ad1d521d4475183871e110b865378c5d035601bc1dc8f95169a3394643850309423e142bd8b4700e60b8439d810716a62afc36390531122224c7bb876107964032170c1b500de0ee47ca8b4d19ca391412b8b510d5a3aa417f8e5f044e1ec43e682e087730ee43c48b4d14de2d3c284806f036a39148d4883d10823e4c81f90891cd22afc0c48dd31d9b01ac0d84e69830215444aa895923ce2d4c3639052877329bc5a785090aa2317403781b5035a06a46c580a1168e46a40b6883d07721f3c1704e558d7a1322170c11f04ae0b8473a43b9990a095c7cf87bd044e397c141827d1d4e39a436c91b1077220a2726c2e702c9392e2e383ac8f1329bc62e8ce5169e14240da8565107e21047bb880321123b340d884db030e1e226e9c8690fea032c07781529b6b151c3a2857a9aeb102422b4d6b96920eac8514d518a061ab425c90151eee137486c4ce582de29ba62ec06f1d0d220607787f48203066c0b2406f82021274537888100de04040a78b4f235220fc4208ffd100631740ea8c7b8a1e059c0b78b4d0a961af435884c90a260e145a383d9076a12245a54c5d969e2d4419d88251b8e1b6c3448dc4910301bc080814d029e051c08f849d036a095c537895712a62d3c8d48f471082061c0c59089035e05b46d48d6b1aea02cc3ae87d105c101be080849d00dd217e35e906c80df29bc8ed806e8faf13247da830a80df040424e806e8d63059c63d406f820229bc5a791a9107e3ff4358806f034f069c0ea406f8e0246a44209089100620fc407883d2286143c4ab8953160a) (q (ReplayFast.packedGroup 6 0x42da7f3c0670146072a757c1b50bfe019c0518b4f169a13f47568eaf02ce3c145a48fe7142a40de069847310d13f9e2ff849b07ea0a3c0268fc18b963f42782c5ff00ce028c27e848d07ea0e146434eaf80ce028c7be4ead8a3613d40ca83f909360842753c3011f1a0c2a723c4f7039135ee0ca81c894df136c229486388ca46fa23bc19900cd01be19e873080cf29bc0378a1500ce11dc4318b51242e151c89e8745168e15e42bd80770a2211842488485169a2d245a580d3070e1e62431c47714de01bc50a8067036a47745a68f950a22150c2308497092212142bc8b47169203a45a5868900ee143406987991ace0e147c0906d0986029c17f885380c20a1a358c73b1fcd11de0378a15169e11dc5a686b108ea48642898b468d6311dc5a688530a962d3c537850900de285403381b5235220f4420903f100642243588863168e01dc0d881af09b6137488e83d907ba2d4c1c286db0d7a3644723906d007e1bc42738ea7014d218e3588a6f00de28545a791a9107e11dc5a6885310c635ec5a448638a26152c322848d22660e6443146b194de01bc50a8b4f235221048448803107a40fc23b8b4d10a6152c2848067036a059c35884e70a261af45a384c900ee0e1489d83d91b22136488e804316a6029c3788ea7a3fe3f02429ca6f169e48348d48fff14de2d445a7806f142a48348d488412112214c5a38077100620fc7fe8477169a059c412913b03ae15247824853969e2d44537806f142a48348d4883f101e019c0da8257079217fc7538b49216e03a406990371be637ec2d486870d021d346fa8df70e4a18a42e685f110a620cc32d4d7b81a635ea753ca6f169e46a423b8b4d0a2643f48994477969e019c0378a1524363a9c230847508da42dc5a38b4b0c8a153423b8409087e10e405f839d01c93a9e537816f094214240378a15235220fc4208f771006422425c900d1d4e2d1c03b90a5035d3a9e537911d16a60e1403791a91082422403381b50bfe48740d786db1d5e3a9c8b3848d1d5a03a488b8df2a43b06d42ff8a6f235220fc2a8806b07ea12042468b4b16920ffc378880aa43729bc0b78b4f0a122d4490691a9107e3ddc87f521980de28540da846108ea11cc2368b4716922d2c2ff83991f7d429636d90a4a42f143c5375215870a109a813c387204e4032909c0f910c924e649c84b8a4230d148d6520f80920eb2906c46100de285423a847308da2d1c5a48b4b0776482e20492098ce2115a867c451219e1c9a903cf81051d481684481dca4071d94445520189ee07ba8f7c1a123dd404e80984b8a3ff0cf439451f190060f62852c3df07ba12cc85251ef86a607ba033c06700de084c2b58a6f142a47c45a3807708c214342428b4b09222d240698799070a15bc1c38b4d20da03a426182fd23de38428fec167098544ee28686a509920e141ef913b07b147ee26d81b6a3f314ec22051f180ce01bc24b8212a3df019c0378573042547b602180a6a3cf032c22051a58da20d5c39b518b826a04ec07b80f322d30b6c3e8c75d0fa1436621490c190221e7282fc6f520bd421602e80a69c2f206c3d44dcf8d4a45a23fbc6eb0e4d18c626e86e089bf17941fb406780de285453791a500ce44f43a281a9169a18c45a480e902de034c26f463180de46940338e170a8e1d142ba84e714de285489e8b4700ee1c040da8257082a191484286310fee366e021803d08791fde03781b5014e0d4c7e046319b36373c2d886310fee21727e7c6f51f9e1cba842c06f04153d8e29d843f1c3710e402483ae9c2f151c3a2857509ca44f45a38a1508e211ac5a48b4b0c8a1024670843f087202fc8604de586a60c426e4c5fd1fa1218e21c843d081a011407248558816168a41dc6cd05d21a8a3c8c73b2315137e5a68b4900de28545378b4700ee11c41c38d6f1bca384c01f83aa835314447b1406780de28548d28b510416019c5a480d301d21e445a981a90a8615b45a68e1b08e220ec5a341a996a24694037820b00ce2d240748a1501a606a45a38471067638320d4cb490f222d4c0378a150ab206d44aa89590a2e17fc41d8b4d095206840d4846716960eec81183f10d9a1b4c1cf844f90aa168a0d4cb4900de2854069855514de143c36381b50bfe137c0d086eb1ade309470b8e070db6386435f86b7089e06a46f282fd1c19113e25481b50bfe15540378a1514de113c26183f102ce0ecc84281b0889f25544ac838507c613e436985a3089e2d2c42ac40f0cc6115a227c5551ece2034409903f10524514393844f0269137e0378a1514de01ac1fc84df077606ac5a584671c0d137e1fc83f507660eec1c28b4b08ce30947b3881109bd20ee0da85ff14de1b1c37586ad102a2074410903f110a1c9c6e487048f2301bc50a80d30ab229bc39f91e71c3614a42388467168e218c5a540678a8a1564537883b23ce2d4c8168b4d0a2229bc5a3806f142a01dc8168b4d0d8e1e442358b4b10aa019c1d281810985019e20486eb12aa25648f880668daf044c07240678e4e1ca432a833d08ae116c033912702261b5a42ac50f0d4a41dc8368167070a419c0d881af09b61b6c8f683da8f2329bc5a3806f142a01dc8168b4d0d8e1bac28781b512aa25648f78791030a136c86c83d9070a130c8368855067a47de39491f1a3e2224242ac2f7062a0c44369824f10a9) (ReplayFast.packedGroup 6 0x14642b1c545092215da20bc06700da14644aa895902ea05ec01381b5011a0722192c06d00ce08140fd8a15157e105c2b181a908c21f7c5a480d3064a2d1c2428f1916950c960368067040a28543ef8b4901a6105c2b181a908c20c942a381fb157e146423f8b4b01f20ffc409816703a629be3cb8f932286255e53787f49027130c1c2842710261e840eb47df882e01b42b184910351158e192874500d9105e03683250a8e019c0fd8abf040a285428c8b4d227a1d145a388050aea2d24074848501a60e1c5a58e1501f20eac6f0800d22b50c96033806d0a32105c2a1856303323eec7e784c320ee071c2e38f81075a1054033806d1e96158c0fd8abf16a21cfc5a9851903323f3c0e3806b082e150c83b86a509860e147dd8b470a161bac12b86c70aae081450a81a512ae0d147a8872909a6136c4488893112e40c4405883910061eac38286090dc20f640f0832508d603c420387de9f9f105c0bf80669f77019c7acc0a305c93d2e03684170a86019c0fd8abf040a285428c81a9100a434c230848516922d1c5a580d31e330ffc07c83b508a611de8af8816882f019c0368b5103f62afc5a684770d4a140478c85730ada105a78cc06700da06d41028a150a3220145a480e901a63c6405184970bfe146477783f50ea23f9a78ccb49169a2d1c1c38e150b8e0ea2777c5ff092e0fe25a7c32b0fce222a23bcb4d16a201b45a7856d0d5a11da5a7c06700da2d345a881fb157e140435684770ae6105e39f8b530d8e0d1420b447780ce01b41028a150a3220145a480e901a6387a036cb4f00ce01b428a847702fe0712757c1d51d5b3dac2b34e8b81f2389a5a7c06d00ce2abc5a74d598c8a18fc1d64b4f80da019c23b817f16a206d47458b47169e14142b3883f20623ff4033806d0a2a071c04e8a15209e019c28a86a520f23562745c1b500ce01b42ff80a31d5a0b92704c1990391381e1dd8456908b028c4224db99072200c8e346338c7e18ca63dc3ff1055254e02483aa905313dc0e247938a7a10fa36bc0f903c1183e1da91be8a3f13f423783870a3d10b663d84b8876f0ebc2e1843e80db01b40b38b4f169a064627e8f4d107e3ff47bb900d032212e21c7c1f501f7044408b802680db3abc5a38b4f169a13f4033806d01f62d2423783870aca20fc4208f77100612d40e5806b07be17bc36d81c101320eac74240fb9e3201b47578b47169e019c322854d01f6118423a8469142a2d2c2048f1b087e01241d785bd0b9606d404e82890d1e0b240ac40fb9e321534322806d1d5e2d1c5a78b4d09fa019c4ab89530aca20f441f88411092450c7bb8803228a10b425a84b9070a0e3c78d8b4b076a072c03580fb07ba28542f7816b2316032c22083fd076e114c07c8abe885b2d3c5a684fd0aca2104401883d207e3c64322870100da3abc5a3855100ce255c4aa895312b21abc35481cb00d611dc0e284e309ce3c745a986c70de21c9c3c98fd50db63a2a201c0ef079b11ec2048f5281f7445c033406d9d5e2d1c5a78b4d09fa15447a6883d107e210442491431ffa3ddc8a280fb142a11d478c806d032212e41088839070a45d41c38b490c8a3c6c5a583b51006446c1c784a112ae25544a989590abe05ac1db84410196462c03583d31dde1b7427386c71e3a2d4a1dbc067032a0ff429e909d08a5064625981d480e347e4390406d969a2d3c27e8eaf168e3d3441f8f771082200c07d8a1508ea3c64407895712a6403425a86af0d5206441ef83d700e201b41d983b5076e2d2c1e68b4902d6034c7a58403080216ca1e6c6450a9a11ec2048f1b0422116421f80490dad06465a68b4f09fa3abc5a38f4d107e3ddc07d8a1508ea3c6425a86a90d5e1c04407895712a61b6c0c88b4901d2034c2168e0b1c0e3f543408e0883232d345a784fd1d5e2d1c7a6883d107e3ddc420880301f6285423a8f19096a1b5436d86a90d5e403425086450a9a08440c883d907660ed45a5847b08123c6c6dc8459087e010c36b419183b6179c81f855100ce06944ab895512a62564035806d079a20a40c2815d038e139c78e8b530de220ac0c887270c1e20c278ec7391f9d3c6e23d8f589e332d3c5a68f4d107e40c48778b5090a316244284eef80ce3f9c0e3818509d6455c3b048698c1220aa3fbc0790bde42aa2f5c6550fed03ee5a68b4700ce07dc55f81b5013a22345a88fe701f61184234846f16962d2420486450a9a10fc09f845881f72d347a68b51036a2104401883d1f262d1c27e85eb01f62d241c383d709b60ed43fa8b4b01de1836338885a81f73d344208803107220f48a18f9309fa12842a8895712a6191424a854d1dde0f5c1c2838f071a10f421c80cb07fa1024434882b169612cc0b5845108a603ec07e86dd0c1a002c36486c50c2d3bbe26d83b50fea2d2c6b5c0ef214117ae0338b51013a095c41f8f77107a450c5a38b4d0bca17ac147823704720ebc6b58b49070e12d436d8f1f1e323bbc39c84890d0e1a045a98b4b1e363c7432b8fba9ad71794033809d0c8a12542a684390d1e35ac1fe84090caa0f348e25167879e17941e98d6aa22f02740da50b7813a072a852c6270881416608d81f49fcf139427a81c69e0b06143fa4eaf969e2d3427e81b50bfe3abc7f381671e0a2d2482c84610936159450a80e9107e034c6f98f7709721b6c6f55059a0b2))) (q (ReplayFast.packedGroup 6 0x147422941b38a1e06ca93ec1f30a7a13d422f527b824e114a93cc549099149de33787350e66139c367852b098641dc2e3907ca4eb1044013513388ba116c27a90b18a7a07d21fdc513226501160228049098507c693390b1033f499c0f981f1033e0fea939c1030212009a938c0950112009a41bc0a102b117c62f888370f6d496e0fe925aa4df1bc4910526d8a7610e2935c4e909ea0fda920c0a1248149a682691a8980330041955267839a066c0f74101839a0402932c6e106261c328ffc0d123fd498e41f86e2a4c300f40734b0f8d4a2c3a92fc6470e3d3bbe28b8eee99cb067c672524d8a8a493292ec5010a162a4283fc74320fd496e1a69201821607ca83fd2010af2139c274907ea40314b42958351240249661a88730a4af0d340f952558cde1a327e7c5451f9d494e28b84990af9494607780cb0f471e8c3fa524f90721b92926c4930af5492e3778708a493145c24b857ca48f046c0f84b078d8e2c1a922c34f0e69490e14c82c30dfa1cda920c5ff09360fd291fc647056d176628385d8a47b191c15850638312418c8d6523b809a3f422ecc5010a1e2a8a2ebc5d90bae13e28e3c5bb238d48869108564a01b0e1c8065239903e3fca91bc6e11ff73fec2b252358a1e20e484486e509ba06ca919c0f912b145a61c38716a15712142bd4fcf892215ea7dec5170af1384e7de87cc92b337646b8812d1c411f061dd848107f10646188813b85e60a12078c067032229dc3e0820904022874563895900ce431c5ba913d16ae01dc286854703121d2c4b18961066a1c8c7b1921116c21e943d387a901a611c47fe90890efa04d40e990a9027603c407a816d02d245a24acc20116e629dc56390ab1f222dd23eecfcf07e11f064ac8b710f822b1c0fe8e13222e1f72898c6bb0e351f7650e8b7112b229dc5b98567107a20fc3f0903f1ffa40c4377882503aa075c38486ab0d4e05a4069913116ea1b1c9198727043618143ee88610c5d48ce375904f03ae0cbc38480cd01a6485e30585ad1f2f18bc7cb82929c2707f450e836b0e821d1c2b38b7516e620f441f86c70dd61f8481f8ffd20621c9c41281d503ae1c2435286ab02ce03340698605060a18bc1718859065e3eb414947c196e21f0486390d116e91f0653b8b710f822dcc849833d1f22456c5ba47c196e21d04849834516e906460338191041208043e08a4d0e96485c53d8547227a48cc89e8a7109fe151c3a589ed066a1c8c7b18a7301d20ea4069838708e21c5c709848514e93d8e89e8547092219147b1903aa46729c44f686a5066a1c8c38d864514e603a41d4923181a6486e1c38e14a42f42ac53e920d8d5a47de363915f8dd60d148fb50ab8e96457a7bcc66d1ae91f060338191040208243e08dd3866a42aa3e0c0670f82374c8168aca9ba7140c828818900ce1d2c281816f1ba61ab41a291ad0f4a1e9c7fe908903a606c406980772419374e3568a208f83486c3a592171ba6457c5bd419180ce06443e0833524523de2910d17b10793de68638a7d149a434453c47c183223de403387c1244148be1918075035d1f0619a87c1245b0d241b747c18f821b1c8868ac8a45715343228438a4530d2488f47c1866a0dbc19e86c71e9a20f481f87c0a44f20ec2d1522582de21f2910c19100ce431c910522386920cd41b75221a2d62de20c8c19114f2223453d521f8d5a1b827bcc0670e8e019c7bc819114f229ec7a686eb107e40c490ec6ad0e0d06460b784d703222dda81ec6c722193de681e874116f63de45bc503d8e8229f27bccf4d1ef22052809c1890a0605bc80984b9103a209c7c987a1207a1fd290dc4d7159548664158796a42f135c510520d96ca3d6c5ad4dd383123cec40a91e90242374a8ffc0d3019a0e4c005c7fd001547760628026a38f16e438d51c58236117a8c5c32316a545d67b586e2a2d705bc7ff86e2a2c712143388692a2bf0d2c8adc6d11e8d455e2948574a22f0d24878c335223d42ae1a3911ea1530c8c8b550a188f6116a84ec47308ea2d527e7c0431fa13eee1c185409f1317243604f478cde1cd26e5c4b5070a10ea6e4c66d08ad2f86128802696a7092c0e04b518d8e1b825a6c24b050d17f611c82868bef17dc2fe85a2849b09341424b4b80ea0c8c7a3483190621fec1c94b4981f204d25a3c0f90fe92afe1a3836e942b09ac77a495992b229dc2848b7092b3140c27e8a78882f1ff43db406d8b860eb2033c06700da05fc20b47df89223e52192c3d71f121b720dac3c709f101b6036832500ce14640da857d093a01b419280670a3215e42a29162836b01b43a281b4882f01b419290f100cd06d63ef8b49064a019c4ac8abf032a2d440da8067032a2d340368519082e07245f081cf00d6028c50a81ed168e034c238811309fe0e1c3cc8b4a96a3019c854806c92b32d343ef8b5112b206d40b3806d00ce05ec7dd8b4b1b922d1c27f8b49070e403440e903f16a201b46e585210e7e2d4c36383450e51372628c847f01460eec1f98dc907f13eee5a483ff0a02372e2ab84a100da3eec5a38387201a2074415873f1b953eee19280671e97028c8ac4f1981f236d238bcf670e2e12d24acc7df064a25626f7c4b51bc3438c36e495996922d3403381b5039602740518099142a03a45a383ab01a60e1c6f7495590562032409c6ef10551f7e192806700da) (q (ReplayFast.packedGroup 6 0x1d442e6883399720ae468c47fb8b62308a3a8cd27187e16c496b8fe30451197e61f812b1a4117361ae8d02886b030425f85f1005a089c3d78fc70ab6157c16e8127187e047415d80531fd90fae2ad85590be2127a1cac14d19ba306c25f8ab505621d443d787b51f8e3eb441987fb07d60e542e6855b0abe10d416e811f024e04cc62080bf023a014c0328b23197917463088292886b17c421a45cd80d613b427183f30d0a0fda1cacd1d007616dc31384bf072a17441c985d10ab6156416e811f086a173423584750c922eea21ac55b0ab210d424f45cd8ab6157c2e645d18ab615642af841505ba047c24f854f0b9b333c5fc86110f860a4c62080b125a5153e2ad855908e6119c2388baa885304f496943959a3a0f241ca83930942105466486110f860a4c05e854f09da138c16e842908c217341f84429885220348a1882b0de2197c32d85d108a5173623985ff16690fae3a88049086e170c1d683c90b9a0faa3a8c2270ea208a21f5c5c3009210dc1d683eb0c221ebc7d682930162039c2f8c11f05b90fae6688bff07d517362d585cd0be208a25ffc3e5199e04cc16e4bed823e039a1f5cbed07d633425f3c20f18f91d462da85ab0b6e1694014802d006e347421b83ad17ce1d446ab92a117fd2f9e5f383eb18bd12fe10a87cf0f963e7c7d6822b044e08a4001802d006e16942c085ab0b6a16c461182a5052633346288cd5086e12fc91d4c239a8a35525f1c227045216d461785ab185216dc611802d006e2f8c95d8c04a5c34b8467782c7059632d41238c38a5c318443e182931872001c16292df964632d296bc05b16454b5602d8242a5a33ebc12185d300b633bc1618c389a8b2ff46308d5f1a8a4aee25f92ac9fdb2c8c65c4ca980b60922615c7af164b3f1c121414d956a302c96a814d164a4b446564b25964a32a432a855b0abe0b4c16780bf00ca30ac08e4ca99932326c7f682c5186e02e42ac855f19524aea7f6cc9b0ab2157c64b85d31f5e3f1c3e582dd1953047c96b4b238ba609220a6cb23156a302c0a68c6496472ad42ac855f16464b5c592c33319412c8e55a8c0b25aa069464c8c9b25be047c30582dd0f9e1f2c3b48fad0526000c00380b900fa3fb461b414d8ab2157c0a6820d02920a3a0a6cca90ab613b42ac855f09c6319410680e1029a052465383f917d60f545948b2508ca2c8a96fcab5181632ac1568ca0a5af084463252d5956a302c1508ca0a5a319fc6594fed827a2faa615c13f18c92ad655a829b053a306a613c5d30b092ad655a8c2718352cd62ad8559166a119c5974c279fda2ad49688231047a08ec10e85330a5e1564278855f0a4a138c19982a905da0bec17c820f042230ac0b29077013e021c0a1814f075e0324613843f1846009c20e89409fdb4b442ac84f10abe138c7f6833305f233e27f6cab5183533e60e3820e956b0a9c66e92d104623fb467c92d5156a4b742ad855d1672284c0a680e1027e4b5c5994ab58ab6157c55a89fb029a038409f8ab325af119462052d59fda08c42ae855916861b1c2af8559157215744328b4299f33fb496a82a704624b5c67c92dd8d8e219267cc55b0aba156427884e316862ce423692dd107a21247c9914503c21fd409a8327031201ac67c8a6d05e6071a96ec55d0ab215a45a152db89fa159296bc55f0462156455c855b156a11b496e4feda5aa4b441188fed02924b5c09592db25bb157c2ac8ab922c215a296dc55b0aba156407c8b3921a22cd296cc5590abe084296bc2a7055615642af92d904213fb696892d525ae0d6c05c82a705564b640938bfd0c160a4c7d68feca5b30d6c05c8e130c16349a96bc5590abe084415382ab046208f42ac855f029a038410784ed09e2138c0e3817f24760fcc6938bf51a4234741e8841d16454b561538cc8a5a7017408e4cbf9aba0b1c65f4e139c260b62968cc09054e31f2967c6110ab61564278855f09c64b0c05a811f024604b41498211186a2fa43e2805d1f3e047400792cd18ca0be411881c501494b360198226a59715642af811f04223242675cceb1a1a33641368c9ea59314642bc4ceba59233ac1388c9aa59309a413b8ca89b5309b41398da8a57f16c495f92c79f4218ba962c5cd25814b0e05a92baa58316ac2f892bf80663d1295ecfb5075a010c14752bb8c220b74709ce1305251ff602d87fc9f9b0b747e680d48ffb173c2c2c2dd1f8609222bfc57f0b0a18ba3b6c7fd0ed94ae605a8292a56f14641029090a56b0ed42348452a56726bc4d68026a563146410381c4a55f080c1b64f75807a04f494346698cd20f0422b411382263dd2956c3eb0b7a010c1d74b4988ce2d22955c4b91ede448a954c50508d21592061c1610186009a953c5050ac93f562d38fd4a54b06841a481fd03e54a8e8218566a543010c2de83eb07594a7e14e804701d54a760a4814f08754a6e2f781c0a533170c2e3871aa52f00440735295801a00640c150b5837a02927c7c1f903dd3dfe10390b48c3f187c7bf46b98a961ae47c7906c85c33ff41704ffb9ff61b92949c04502b54a4604c808d004d4a3e009801521a94a362a185110af11c662a5863f0d721c62945c16707f54176273905c8f8317fc3e0528980924a1e05f80e6a50b030407352838096013c26152818cde1a4a93fd07302a914763d4881b0f4e155c07c83b50ec2) (ReplayFast.packedGroup 6 0xcf41238297044213bc2ae84f1068a254433ec31506320ba412986430b45197e110823b047a17c619e84ef09e2157c32f89050be1197e19e84ef0aba13c41a289510be30c5417382e904a9173e2ae855f13f60d145094247867a0a54003822504620db412385cd8ab6157c15d828502864b4a123c02d000e08c406582b704960a1c33c82d4844b001c1238435044a001c01680cb055e173416082bf1a52328461f8833259a3f8c96b45cd800e346221ac5cd19b9091e21a8225000e00b406585590abe0abc14a824725b2083c2d5c09d0b0b092c14242478ab6157c6328c71259a1ec43e682d9023e04b41ca92d3048d16062828b808a9f1564278855f09c6083c1088087038d10d62ac8b1d0aba2c842af90d115610896118807d000e346401680cb000e08ec118807d043a14cc297855909e2157c27182251c9a153c21a8c7d041e08440d281c7023e021c0a180c9004e02048688948886b001c01682bf086a20cc66e8c3f00b6174c1ca85848a9f14cc7268231043a001c01680cb0a5e1564278855f09c6241463e820f0422071c25fc14321c20a5406442258abe00b40658007047608c410e85330a5e13bc2ac84f105e60c5c0a682b904a6094406482b5044a241425f422589de14c417982ff0d46059c118823b043a001c2ae85590abe08944a884bf804e05d45f342258ab243444a4863b1f562d0203ec55d0abe01f45588345164101f62ae855f0449001e27784f100fa001c176814d0629089619f83411579053627784f1058a0c5a058c7bd1f5d01f60038339066600b406585330a5e087411d823105360bb417c80c909e214cc0b2807d09de15642788949016101f6278853302ca13bc2af807d120a02c60138251062d01f6278853302ca13bc03e833d062901f603e909310ea0d841ca90d10103157427884e3142629b44a890e1038d01f62ae85590abe2c7c5588b21163a01b6377913e800f001c19c83330aba15643a68cb2800f01b4003802d259a1ec43e682250666032c159807d0102053203ec06b259a1ebc7d68fc70ab213c42af84e3198a16ac2a78cf918e101b6003802d259a1ed43b587af1f8e00cc199806d016233bc25f8cb500fa0aec61c407d8ab2157c02a812100fa06941078c70897f015c59140b1857a4b4465a406d800e00b4966812d0f65001e01692cd0f621f34199855b0abe001c25f806d01620b7408f92d3072912fe3d982478ab2157c08f821117d101b601680cb044a01b431383330566001c14a8246872b15642af839487d715642af80d5072b047c09182111869091e96687b50eea00cc2ad85590abe091c06a811f024608449698c34848f088496687b10f9a149427184150842108c1238d3f06fe4a840218d4d072a0f241d583ad0b8e41dc89582dd00ba048c6204395a58a4b046a785cf057a32f2123c423082a0fac1e483ed07ce350c96292c11a8e173c15e8cba800f00b41998033259a1ed43ba806d048e1ebc7e3855b09da13bc2ac84f109c62fbc6628007072a1054210842319ce307c1f3849f029e31c21cac5590abe0e5406a4007800e02cc61c82c305764b7c6774247a59a1ebc7d6860b257101b61238ced005a091c15280b5259a1ed43ba8033066613b4277855909e2157c2718bef097e035420a8c71041e0844049809f029e339c20f806d183d153e177832719ad12fe2ac855f072b047c1088c70854b33b41518cc4848f00b496687b10f9a0ccc2ac855f010205343d9811f0422323a0a6c2a30a9d020601692cd0f621f341128333019615642af829105664b3c16e811f02624b2c108867d191100b60a682a5066600b41ca82ad054216043d78fc71f5a02042d584bf17fa334c69a8429188a091c3e18cbe8b5733149708cde897f0ab42c087b10f9a1edc43087af1f5a0a842a7860b052602e405885b105ba18bc08f841501ce003401e84bf17c9153e2ac855f0b5502062c087b10f9a15642af854f010216ae16e811f042231aa040c5810f621f343d78fad010210a47e28bf0810302047e28c3a8b0308541158227045200dc2d585b50ff5020604085810c1608a43d887cd1f8a343a2a7cbef19da331421485b10c1630e41148fef01010e565f187b10f9a0e5460944bf8ab6157c0588003023a089c08f87b2810302e4149402d897e304c25f814d005a089c3d78fad1f8e0a9415682a119da33149708cdf0c1616c401682270f6e21843da876b0f5e3eb42ad85590526001c3178415064e335c1778c5319b206b4040807d0792047c2a7849f19cd12fe0a6802d044e1ec43e682a506660e5401682270f621f343d78fc705ba156c2ac855f023e049c1088c35017e04740298065048631a21cac2dd0ab2157c08f821118110a9655a814d19ba0e54152802d044e1ec43e684bf05ba049c61f82c31a5112fe1588d2905ba04cc33e8d20854b0e5466e814d156a0a9415882af097e34a2214c55b0abe10a225fc4bf0cf2348a25fcbf50ab6157c33e84bf085302fc21444bf8b5608a43d887cd0cbe0b72152c395029a12fc1528c2d0cf230a42d582290f5e3f1c2f882bd181917c62e7824900b60b0c60144bf872a33740a685f10f621f3425f45f1845216c469344bf85b6173421acd29058234621caccdd029a156c2af8c1b097e0e5406084350be21d4408e805d17e91d460a68cdd183612fc1ca82a505b6))))) (q (q (q (ReplayFast.packedGroup 6 0x1d4412884ef09e20c5417482e70cbe0bcc17a836f044a3374129836d043a001c3aa837f04ae13b427186870d0619ec2e783f105a6050c0544225843a0a5c14a829d053e09541bf85250a5e110462b8c1b1a56349c55a8d1c806b001463e85cd000e00d418f8224848f050c96c4225800a340a01ac4ed09e2157c2718247121a244401a81c725b205d41128251021201a201ac55f1222243429981bd1c9a00d2123c007000a091c20f8583000e13bc27884bf04460b9c1548d05063209a413a825119462fdc32f82f505e60894956898d1a7231642598d30897f13bc2ae855909e2138c18b821f04a219340e38175097d193627884ef062e094410f85330aba15640de8e4d097f08944ce90d113210aa600384f109c6088c18682e70552197c17a82f30cfa071c3d992ad097e341c1308cba8b07001466e44bf8966263401a441f99ba340c13b8d22806b00d496c42a7842205240e3429b8ed631c2123c005086a0cf412382a70535107614a8be087d7168c31d8395852e0ac2156c6470e410a9e002853109de13c42928319062a087c12982e90c761c8417a86bb1b460ac214dc0050aba15643a68d2e844b14cc297855909e2157c271820f042200d40e3817b004e0a5408180d7019100d6299852f029212fa002c00709de1574278852509c60ccc19c8005067a00d4112831505e20bbc83b81c5054e0d145cf829b15150a9e2af8ad5149e0a6e0b78c4a848f15742af899d068a2442112c33d0a5e13bc2ae855909e2157c29284e3041e084418a82ed05e20bbc6759077038e4ab40a78149253a08941238ad1068a2e42123c247053609a4673841f18250a6e60b841f1a15091e605841f194d089627684ef09e2138c6528c1f04d2341a01ac33d09de1564278855f0a4a138c01a820f062a0bb417882ef19d641dc0e38033a55a0d0427184f10ab2157c10781c70a4a41dc297855d0066053c0a4929d048e0d7460b8d1318aa341c1128d0a848f149427190770aba33c46298ce319ce304c112c4b3083e2f0a01ac55d0ab21d3464a40338aba15642af821118e20b5c19f8a06800b0ccc3fd8339000e00d401982251936304c15682a119da33142d8829b048e0b14163830d187233bc0028cd6853700cc60982a1198a0ab467680351936001c14d8cf1058a0b1c17e8c3919de314c1ca87c2844b1fec0198007044a09a4153829b058a0ae41638cc71a26305c61d8d1105fa0ab43e18c551a1e0e563e28f9f108d0a9e0038269006a0ccc19c82470b6a0b1415c82c7061a331c67b8c3b1a22001634b87c30f8a3e7c3ec822f000a086a112c7fb006600d41998339000e302c15682a11956326430582250b5a091c16282c7186e32b46758c9f0f8609d43e48beb10c218bc20a8cb325421a24652841d194d0a961868306844b1fec01a803318160ab465582a11932182c003829b195e0b14163830d05fa30dc6568c9d189a1f0c0af87c50f921f6443087e90436160c2c386990c9a406c32d4033806a157c19980070ab20a9c1ca829b058a0ae4163830d19d60a940198c9f195e30dc64c8cad04ea0bf405c87c317d631343e380310eea0fac20a92a118ca3294108841f044900ce003803304d233dc6898c3b1a22331c17e87c3166a3152152cc9b19ae33c41528c3919de00cc17e87c318a62cd63e2815f1f3e1f64117858304350e5601a8333000e032c6758b23058a0ae4163830d05662cd41ca8bab186e32b464e8c9901721a5c3e187c50f8e1f643bb8fa701fe11243428ca6975700cc2da8269045e331c61d8d110f5e3eb43e14b359936331461c8cef006616d43e18fef045d2c8e1548cd91936096c65a42a98552325c1348cb68553098412c8c9e854f032c01a83330672001c31382b30572091a14dc4ef09e20c5c178867d19e1091e2ae85590e9a091a01ac3330a6614bc27784f10a4a138c10e823b05360aa417682fb05f20a9c18b814d02ca41dc16382510192009c1bf8441006a33b46298cf118262ad467140358a4a138c83b8035185e33546af8d490b5e3f2201ac5250a5e110429980c909e2059401a8c5119a6303c6668ab58966108c9594035964600d460a8c05185a2ad46014b2399fa35746308c45156b1a5c0af87c31fae086a01ac0b50c160a4c3e287c70fb21dd455a803508460faa55accfb18b61a5c0af821a8ff7001c27684ef09e2149427187fb19460a6c15482fb05f20a9c66f8ccb1a6a341469c9077183a09dc13a85ad1a662fdc7e492ad1a611fee00387fb1a0920ce30582928ff709a466f47b585da0c523d9cc5504c2313a3d8c1751c991dae634826118ed1d4627784f1063119f668982611981180e646827718ed173e30185cf17f5180e13c82751a1917c6302862e8b9f09dc13c8bf08b9b15642af820e848f330c67a8259196508960a78ca6805b03142e640078ea2001c01680cb044a091c1578231047a08ec10e82b506b6337468c8cc9016a0dbc2e781310d0e34822e7c5330a5e384c2e786030cfa17c23a8c007044a1d441b48c7c8ea3001c697467d82060322123c247000e08941ad802d1a320afc15c82c10cfa0da46388c3518d23244091805b184d19f667a8d611892330c96b8fc31fd5197e29284e305e60bd483b4247852a0a5c003802d0196091c33e865f056d19f619e8247052e088427784f10abe1d44482867c8ea3) (q (ReplayFast.packedGroup 6 0x11425a9cf930aae1bbc81784d310552cd60cc8f5896470c2c180869d0d812ad61ff92b48ffb3c941ae8f0e8ff73c4c70284231e191ece27383168eeb165c2c784f10c011dae1bf8383201d1d46288854320d91c561bf83830a8a124c21c471386fe19f628a817f0985196e37f85408c9b1b1c937460381de01ac0a845cd8a7e1c7a278c49b09e10fde1bf83810a360fda2e4c3450e5216d626e81de81d7005401180e501d6169624a85248b07146c1bf83810bfe3d3a2a7c55d09560e04299c6d122a914c61a286d68a5f14bc232846f134114be4d58469133d14961bf8383245513c61bf8381013e146c1f944ed891213b2277c37f0706153487a44ed87060e046e444e38c8e0ce438d44bfa2c24b6a21ac1a1063110a6118828e876326041c3898c859726ec4d4838713a50a9e19081b2854b04142088458853712047df424d8a86130a123c0d3158508962819050829b175430d85a2827f17945a640b18ad241340f04081800a001c033407d8112093202dc66b0cca168a01ac24b062d00ce58d86ad163d00b611082990b36009a003c35b005a31f496c802d18fa34bc01980350496001c09f814905a200de33f828c806700cc27884ef006a092c18b82e7044600b4003800509da030415f829918fa166c299814900d20a140238026806b00140e0802d18fa0d6c0168007000a34bc01a807d097e052496c403599d6011c12085c50b9214c2019c02d000a00d468c402d800e0d6c016803305f200dc25f843518ee31941348c70806f0d6c27884ef000e00b401982ef062e092c00281c0805b00b4003835b0a4a138c04080b105da0bc417790770b9a32041868c4b18ca31a401b814d1e8a1ebc7e3824300ae016c5f48429186905362d285b70b6a16c46a48d5f00920ec2058c081000a13bc2788b53062d02061ad85590abe083c18f8c7680fb16fc0238240805b001c1ad84ef0ab213c42af833d06320c5412582ef00fa00cc016831d041e31da019c55909e2157c27182a7038900b619f855d0abe0d0452e4007806602040038c351812320401682c5053500b615f82cb058a31ac6488c690c22174c95c80b10f89001e123808100660d6c0038c39189200b43018c3b000a15642af820f054a196c2c18c36805b30e461d800518861dac13b81c0800f0d6c2ac855f000e337c10881430059001e1ad85590abe001c0a18210800f0d6c002855909e2157c2718007041e071c17c8224805b00140a6830d05da2c8c14281c0800f0d6c27684ef0ab213c42af84e3183a33e45fb812d000a001c0e082f9005a0a1466582c9258634da123c08100660d6c61f82470c9a346429782f3029914be1238005044b12fc0e082c50509020600280358aba157c1a091a0806700d40028081044a07046978225006613bc278824b062e0bbc297453386b64b62297c2ed05e20c346198c631ac632cc66180310b6a3d1402d8c2a844b34bc019835b044a095c2ac855f0422083c1528b23097e176c1868435013e0c1c154c5bb0c010a9600284f109c60be434c81c6844b0aa467a408181de00d401982250ea20d6c2ac855f041e0694108811f0ed60014299852f09de13c4271833b0e2a1c4c33e8ceb054a0c5c11182ef05ce153c0e3814f01261a3c16080c901010a96299852f0ab2087c15282510572059c0bd81750192009c87489488cfb13bc27884e305da0be418b81c7058e19f232dc5590abe196a3b5c5590abe0844107809d1fd11d4601a80ef06b615642af86030ea2196e32d82108ea30d6c01a8033044a03bc3018435000a1a641ad800506761c4c1528b2303811a662df8750810315642af8027010225248688904886b15642af84348c074b643448154844b00d401980ef06b6180c11285c525b200142ac855f0d32010432d82408d334b6434381548c9b1564278855f09c633e2112c0351a0603bc1ad92d9000a15642af8ca119ba09a40e0820f013a0892301c35b0c06193434c47518506197a34cc4ef09e214c417a83168cfb053c347464da5b200142ac84f10abe138c33e82c70d1e053c32685308cfb1a242df827f02aa197e02082408c070d6c96c8005044a180c96c80050ab2157c1868b230cb60702301c35b25b2001411285590abe0c0421ac1bd041d08960aa84bf0d120a3c0e04033806634ec67a835d1a2d00ce1ad84ef0ab213c42af8603086a197c112820f155e1d4418a824b05da0bbc03e84bf006633aa112c35b0449197e21a84ef09e24082301c35b0aba156468c86030e99196e04e820e8c074b6400286030ab2157c107809d026d193617f8cf88a6314c429287210449180e2ac84f10abe138c67c84ef09e2173e1778314806b3254077803502ae31c408f80050d12323430181c10ffa092c634458384d20702112c55d0ab21d3201acc0918e2048c002855d0ab2157c4fe8a2321a2287a003ccdf1a0a09d45fb4005806a001400382570a5e13bc2788525044a33ac591821f097e01841a3831506de0db4173868305620adc14a803d0292009c054837f07da10e407344bf897e160c64d826f17dd160e13a826917d512fe66c8c9f04d62fc220fc3ed01510aa668b82771ab5089611e823b000a00d400384ef09e20d1c3a8831506de094417482e70cbe0bcc17a8cdd044a0aa415a8d0304ee09d46918bf50cfe10a416942a9800a00d411d823d068e) (ReplayFast.packedGroup 6 0x21fc4448cf122960ff46e5523b8732144c435808b07e548de956843c98fb1bbc63e8706982f151423c8c171ae948ae28c8576a40b0e8c3a851f1a3e221028f5c507246d478e3378f7ea3431fbc41c86de9ec706247b151818e7e3f3a7aac6d11ea918c626686309f933f247fc51619116413a7ebc21b1fae0a4a8adc82b22ab106c384513f89ba493a890d11503ad442e73d8d9304d63992537c0f907fe29bc0eb4fc98fde13347e44f198e7e4a3223bc0d308ee3c6287ac3551d2143b624e873f0af942d606990d921d542a619f835e86c70c7c16b8362a11720ac1ff8b7ea0ff0aec159507b870e4142834c3ff1b51414e2f79180a0a3140425a504d985a2cea823c0a30f81411636990eca06b3e040e343a98b860ea2819c199038d409e35d86b50b4540962858387096a1b6c1eb4def8a0237ba144c24b0511408619f906903c1403e3688fef86aa3d52311c33f209e44841af44138c46104a7f6c4671ecd384e19f904f10fe3e4c5a983fd1c2607827f5c34318b93f8e07c83ff0aae0cfc37781e118d61e947e5c4d310153f2641c86309f8b17b454b8c1b154d36a62338452885736a42154f1988e20ffc78c4fc38a223fc27e0c517077611fc1f94fbf847a0ac2435c38110d53ebe3a2925e9f1f14440228d208fbb11fc1dd85170fba31c27c5c48517313dfe36883550e6d3d8e03b80f9240a17827acc6d106aa3d1a314c6290b6530ae1dd8c2a9eab1cfc7a34f4f8ce21a3a766c1671d993d0639f866d090a42ac7c585749e4b092c6264f0d8bca3292635c55718d539a6333873f0e5d397e368872e98d70ffc07c846718d61fd4267880b0f49385e39f90d29c2703bc7ae4da9870a358e35287509ac317fc3474d5f8da20d5439a4d5d893a3e526adc3ff0109355e390883b0c7535561258c489a9f0c2c2e08b229a9b19bc39b4b258d8e0d0c3758729112e1eac8d647678dea1ce492f40578002015c59287669a930a441574d47a36a2e8a6a2c0a107f1350e1ff91431056133c8df4d3f867e0d145d14cd58cda335269dc33f173534e619f8a869a6f0c8489b4b4f969e413a32dc59f0b360e0c32d49398a0224e269aca6700f227ca699c04f1f8134c603b8d929a5f02b46c94d2ba5320ea2198c2e305220cc2694c2310615349e2c5858d0dfd348e36986cd0c7534862888ff11c9609321f3c3e71f020eb268ec21d04420aba3ebc6bd0fad346627384e9062d345e12582cf0622344e14882e3065d344611882b69a1f0f948f54d0d8a0243fa1bbc74b06ed342e27384e90629341e07c84529a0b01740524d038e860d2c2214cfd8b1616643604cfb83122d1a67cc6d10e6933de2ae8f9b0182150437e829899eb092c1664cf18aae204a677c5010a162eba676cc3521c10efe1df83f899d71a9425c4ce780d60562671c4650ac9337e410882e99bb043c0ab4cd98e820dd266bc62705693356244845a99a717043604cd18d4a0b8c1824ccf827e1b72666c4890ce241ea665c55b07761d8a664c67108b930ae615845d198f0464013485390a60a3a662cf69209d330e41c8b50984712046114cc1849603bc6264bab97563d1a65fc34b17c132f63a390c2997708ec15b4cb9885208c4429c853014d32de3a08cb597561d041a78f4699670cf41b64caf868a44b2656c34706d932ae1a5910a883b0b5420e82d2994f17fc652c2311699328e1a5874122b530ce2408c3299430d3c1b74c9f8da60ef48534c9d870e3cfa64dc0610151326623783871cbe159264bc29704a6168a3ebd0770a261f5a64ac5ef07bd324610e8300847308e45a64c8f8d4a478a646c34524dd322631386a50e4132067c081c286270c4c36f4c7da2420d8263bc6e90e6d31c628b847f206531ae1ff80f90fea31a670b845298a7314c7404c638686318c62fcf9318bd31961a18ff898c70c8481a4c618da60f047c14c5f868646b262dceff0ae63be262cc33f031246b47aa85e098af3e4c0f04c558a1e0c843724c539e1e15cc78b4c51959a2dbc07c8a22989f17d42fd907c989b19bc1aa82d49897092c6d68295059931261188284988b0e0425584f881af035c06e8026988749ac620cfcb051d1dd608482510ee930fe2c585930c0130ee0c981649053139c4144069832e01a261cc48920a530de1c385ef1e8130d6111821f062d1ece0cc87b303911dd61df806887ef027c3ba83f68dcf017401e80a8810b128440540838a160e1c356902507ad0006041800101091b7e36f84cb0dcd30ce3388e06985f066404e81c8985b0d54368819923c130ae08a8f64985324ac4968026984f0d0460f4c238ce20fa260fc6c70d5a406a60ec1a106a607ca60dc6ad070e413c40f84b4982f13942bb4837893620da60ac4870aee139427484590a7a07b2609c0c52485303e3a28f62981b143c8544c0b8a0a422a604c4ff204d301601f90b498070ccc1b74bff84e236a25fec4fd1cd1101e1be840697f706547c741138822044a5fcc0c1253d17b6287925c845706842f64215842a08aa126c51104992fde28c8f7e97eb080483f4bf18a2641125f7c6f1068242e25f5c2e3065e0a4415a82ed05652fa60cc92b097cf1bac1a190468fcb0cac3f287e30f5622442e44be5a0b607825f1c45d08b60f0c93a4be18e820dba5ddc20725192eae36786cb20fa199c399476389521d8a228c469076a))) (q (ReplayFast.packedGroup 6 0x20947f18d390db6324c3448c8a989743046aa80951895054e24d907302a5497692e88250d4a41dc962c52b23c54b0628385671082422441f8ffd107a3e4c96052c38d4a131a7f1c83f1ffa155c3778fe303ad4b0683992c0a42b0ffc90a52c1831206dc30187f4a43f2a0490f925ca2eb45d40eb52bb8696336295cc89310721b7295ac15b02a212240778ab5172533b60cc81cb105233b2958c49502b54a7e2378b80a02f317480b8d0ca53b19548ec4f5783123d5c3fa529989d2430293ac48f073210ea620c0a10bfe3104920526f8d6e20ea935c3fd087d49760c491b51721487e5c6878f21822c5a871d0e30dc947360ab815b020601740134e838a02487a3dfc29105a11dee1b0877b03ad11de3df8e83239a11da7d4c0d31d670e1c43644778f7e1c941ad874d08ee0d0c1258e6b1d06066412b8e9b236a1bc40c6818f0fca090c17187bb062e3ea4414821b05fa1a5c759524f9ffa2c22919d0b7013a0be4142505ba4ba075a7fbc3431fdf3fdc5f74e83a0b61efc5f788990fe6225c3d58893100622447bb8ffd1d0511de3df84771fde416c18f832114d6473628c915ba00a059c0ea90f58f2e40fc5f7505ba0e21efa826c26d0dc93fbe3df84771fde0c7c8688b409fdf1efc392835b1fc31d3474743b7876e10ea3dfc33f0f7e11dc7f7831f06423f845a28aad1e9614648d78bb7200a38246178bdb0a16059c0358a4903aa402c3cb879b1ffa1b6c7c988030fda40bc0f0836109b604ac1ee4fef867e1efc23b8fe11fde14648028167202307543bd835e9fdf44dc5564fe18da23fbc3df4fc5813205ec0e549e589263e523dfc4770f7e2f744f2831f06422d046168aa893cb11dc3df8bdd067e44dc1af8aa90fd61f847f047bf88ee0d6c7e291af20221d344f289e117b63a3c7a6831f107a20fc5a28f931ffa0cfc81781e1031a063c1258e6b04861efc0ea81d702e202cc3ae5011909e20f43f0833f1fc30d548f18ff50dd23f26171832a9f8b213c42487f31082200c41f8f771ffa20f47c98e131d0711dc19088f911ea0c7c535833f205e07540f0836103ae136c0c6818f01de032c0188123016627dc41a815702a21e0423080a102e62a5481284951535384e2838933867e4a8a304c53f23c511de1ad84770c121c943a68c931fd622643f988970f5622448188ffd0dd60d0c2ab901103ae075449981df235a078440586ad0e1200c4059818d083634ee0b98fe101a9271e24a843c938b3f241af462390721a9431846098c12188c23b835b235e06644e2874d17b23a3c28086ad063e3acc5a1900b1d36059c178882900692716311860908ee3f144e2831f209a1ab41aa8ff5067e384a4e2d1af034a0d6c71f8e811a760cf47fc835f031a063c3f587ed0fde3e4c7fe883903c2075c31880b300621ab40b989c7138a473269dd1af1fea3a0c178905b1a7541368d7904c8f0f057c3c3505b8d5a3a32311cd370c45372e69c87a50f1a339e3fa81b701de339a69ccffd2062075c384841b084232144054c018d7e0e8c264462388ee1824311847718022aaa304c5070ace20fc81886091079188e28086ad201605c41ad8d391b96413c31181d710fe2224445831f1f262d4c8a587f3126602dc25a8361083310647e64c4f892a055a600c47706b634e43778dcb03ae07540188c0102e61e043ea905b063e313c19d90f4989f29a447988f1189d416e3778dcb03aa300485486230fd61a9c3f0821b065530060ae815f1801313e8f18c4f19493fc61908e8e9fc720f441f903122b5239e4738d0c9faf0c7c741447788ee14648028fc582ce07546e5c7a111161e5c304c7e11f260cfc377904f16a640bc19681e106561c243538609031a02e47eb4a678a021ab45334b25863e0b5c7384a67a016239e0b390048fb73e1c3ce47878f0e1f6a3efc03514cd11de23b8b2508ee3fac44c87f3112e1eac4488ffd068617b447387df0922372c4f9893383ae24cc0f04dcb83ae497c0f048e788ee17b47f588970f562244375834320623ff42ab81d703aa077c0f08709016600c4269818d031e202c0b9837d08361e0447388348bdb1ab4808447788ee122c2a284911f9e3e5439f8d370bda2a9c3568c7da09e31f46e548799ffa40c40eb870d019621e27b1cc7d209d384e74882f11d3d31f6065912093e30cfc63e447793e211dc54e83210312384c7ca8d5d090a125c7b14e13a1962f0a23bc9f108ee34dc55386ad1f8a413c709887f15420ffc5a9447793e23e549468d5d090a1a2424b84770a1e0c847ca85430a22076c83381671fe209346908f8f0d7e0f9c7da800d001e04747f184c120522d345094fe3946a48cc5d6447793f22a8423b8a969e3301140734a6587423e04022928300a127c669b89f11e322a643568623063e29927a0d05b03bd27c678c924f06421cfc924926b13e22a7e7a0866d090a14a4295845709e61cba4f8c5ed153e3f8c4f98c1b13e149ae39f9249093a43b4755857b09ce14ac397866d153e0ffc2318b53152221fc8774a9f8bda2a7c60d8a8ea4bf03bc92ec0cb02ad183e231860ea49f1cfc7474fdd82e63f7410d4a6594ca1b441aa824b06320c440c282e3067e1bbc600cc01205d45be3338f7ea183092c36883550631109e1ff90c1084d419e833916ea487141c62f883d0acd3d8e51c8ba91ec62ef26e5c4a1209e) (q (ReplayFast.packedGroup 6 0x183630685b300de213c41e883f10923e4c81f8ffd0fe6447419f90a9063e2fbc0f08a6d01de028483745f785d217da3b7c6f50ede3dfa3bacf93205d022e04581a30ee9183630685b29087059c43e478b8d7a44923b7c6730cea1af45f892268c1b126c1908507109e20f44208f93211218322d9c5b300de210c43b8a9306420624582816f0f16418c62f833d0ede2ed243bc06f10ee434488e8a9690ef3d34420908903120c845824843908634dc549484380de210c5489243176242cc849484380de1af42d989330642434454b873909c629c2306c18919cd16ce283850f1525136618f832114c5054e087860c80df054c23b85b300de2a2426c8519185e2c7c5ce92b7171e26544cc849d0aee14a46208b850bde3824802806b0126021c0b38175004e30240828463172d136623b815300de2a242d98b9d17423d344208803107e3ddc0cc90e7170a210c5c788391ffa20f47c985011332125443b84b902ce42dc80281cb163e139403585ef0dba136480083dd05ce11a467682a5172d21de24a819921ce2e1428081d502ce21dc85b85ef163d21de0b384b3200a072c272806b07be0f6c23484db172e35ac3fa48438a02147c237838702ce42dc0e58b1f00d632522e0cf87108516ce0a9847700de46bc544415390f216cc95b847702a621dc4c884950a021ab425884a1209e21fc4448cf122960ff487f84b502ce0e1485b81cb0126170421e86490c820cec1208b228b83072c04990b701c2036419d8ced1c9a0b9c2968305060210e42e0824090ef125435688771e9921e60a986ad0b6601bc23b8879230234e243cc4950a021ab4543856710ef2ff441f838510f1054e43b91af08ee16cc95b8b9b0a0e159c0a98b81256e2e6c2838567107e40c47fe883d0fc207540b390b7104a2c6c35285ef092a41cc37781d50e12059c31381cb087a024c1d792ad0b963a5c1838beb0675054e41f8ffd0a3643ec0a948818c920ada43bc5b300de11dc54289e50b6611dc0378a8710ee29fc2858567107e3ff444088250d4a43ec83c488188ee01bc543882509ca16cc24a847700de2a1c43b8a7f0a16159c41f8ffd20e62104401883d1f261a9460d88810db63a3c743874d08d23de45414881892a01bc23b8a7f0a16056c1c2849514fe01ac1ed84db1102055a60dc54921f6132243bc5b30a9201bc23b83fb1f0a059c8748a868b6701bc23b85b3183621dc5408b8b190a2df428c90ed17221b1c28086ad185e401458b81670bde378487f4c858a32310604f8e0890ef16cc6208519093a15dc29490ed183611dc6428c2f1c1240140358093010e027c0b381751b96142c43b90ff070e208c7c38f051d66041484585ef127a24ec013508b8a1637bc7f1c4d907b53c161da846307b13ace5cc8eb3163121de285898d13122e7c58d80270d8e17bc08286dd172621dc2318f8722f93ace2f786c71bdd372e2ab8b8112fa25ec5c384a10a0243fc01386eb103a04148454c858b66310428c8c2f093a15dc29490ed183611dc2ab86ad131a26245cf8b1b1c124014375806b0126021c04f81751702009c28585ef020a2e4c1ff846322fa1ffc642882a820b04147a94c418b66306c0378477150a1ab423b806f188241441c38a7f24a61cfc69cd1f7151531063568d38983735742d9cc4108ee16cc5cd8b8d08ee01bc5438c1b1706351604f91589837140460d4d399042221482745b3988211dc2d9888d171533de0b390b6989f032c95a45b38a0e159c62785b29983170c2e0906c988301bc6208477235e2a045438c4f8a0e159c41f85572595054e41f8ffd107a3e4c04f8153038603bc7824c41a35e01bc23b8a81150e141c2b385b398e63f8a037c47700de313c5d085b318821cfc9264c4180de11dc81e8ba48b6701bc23b8c4f17422e3c2878189093a3e545ce816f0b662c140d8832300d62c7c620815b170a032c75945b38f161e347c98ffd0fea497c0e9438b871616ca3b0c3fd105506b627984e70bfe3512037c47700de12540d691811f2a135c7c88b9e835b01bc62784771f22135c5d18b9b0a9206b41918b1d0ec21e947fe903103aa413c0b386a5253241da0d6c06f189e11dc26b8b9b0a923e445d186ef092a155c0d68b1d18e63a043b0833b0f4a0384324926b101506b6287898f13220d5467b80ef020604247ab912b00f60fec5c1406f88ee06b424e84d71f2a155c5c58f910dde2e7c69c86d10e7e1e942bd91ad0a5601ba0d6cc4f08ee2e3423b8c4f03591b5688a8708835b143c2ab8f910dde2e8c36a8323163a1d843d287a71ffa40c469c880303ae0754827870908c2126c21181ad0db60f7c5c14761831233043fa46d58dde143c0c485571b96126c2448b83172a0ffc1da8e8f18e61a24678882f1d1221fc3b086d5209d372e37781890aae372a627c477189e487c5c781890dc620f47c987f501de424c19e90d119ee2e9290fd25d189f1b8c41f8ffd243e41cc0c4883d1f261fd40778c4ea43f15840d2921ea4bb1b8c4209089107220f47c9883f031211dc2ab91ad21a20cf43fa8ba50da203bc6a686e90a7633547928b97163e11941ff874f10162e1424d8c8499ef1b446a6852b0a6e14fc337849505a6055c0708cf6a43f141c2b3883f1eee20547fe847725822e2c0ea816724ba13a4289921f16f94b062838567107e155c96092cb8dde) (ReplayFast.packedGroup 6 0x2eda604c6a505ea333a587c3fb20ea059c5874115822a331a5fcc0f9151f2d1c26d845492af08f415b48f1891a1a4243dc46d0aca20f4413cf932286209a43bc6d12489209e1ff80f912ad1f5e204847b1b911ace2448dc8837f0eec0a941098a9a4332082c46923e24aa2037c06f0276041435983c9256e015c08488271322263c0cc8aaf0a9a125432288770fae036427381bf21c20b9c7268317062a14f421c82c7255a1a3a413c13b021201bc359850b0792209c082487781260edc1c1853d081a21da413c093155e153424a86450a4a209c1db843d0a7a10341d7859110ef1f5c87081bf1c99209e2b3883f1ffa41ca084c13b039605ec0ba8199104e30d470484e500de041424a852525620364013810900d120de478889090473ab40e9406984a201a238ccde109711ace09d8d450e32015c4bd813b020a01bc24a85250a9a1acc27387d79c124014049808702ea009c20680d9076d1ace02b806f020a04ec95b8b830d6625ec24a85251e391c6609d8aaf00dd147e1e084f8820b01bc2d980570e3221dc28f8b8d0fae015c09d809d163a17bc035806f155e2e6c4c789911046059c0ba8c0921c211842318b9508220412411c13b0332015c0378aaf17360e1c04e8b1d0bde01ac28581c51052139441b83df0ffe40fc41148378332263c4c8846108c62e5415290e105ce393418a83170a7a0b1422c4823974634fc89647d780ae21dc28f8ba30d8e1c645c6813b00de2abc5cd83870a160f240cc81cb104e059c0bd900d0756208c7bb8f8710e21f5c41b8ce7163920de28585ef0dca0f5c1ef83b504ea2e542448f008faf118c3eb451f90ee1c6402b8837027601bc55783c90a3e024c1d5809d00d6142c02b846f0aca21044018a8f070e21ea547c50b07be3c1475185ef09122c6243dc50b173e1b1c646451f80ae147c41bd0d11721147e285846f0aca20fc7fe883d228604ec0378aaf00ae20dc28f8167039520de0e58167189e074a413c4e71c8d1f5e61c8b948e3304ec6a2887700ae2e0c359d0d1170d04ee03785b300ae1c6409d86b28edf1bd439c903a8277015c38c806f11c2238c09d86d11e391c6603785b30e311d960b784b88e3321dc0c480571a8e0624371883d1f261fd4077883f1ffa325409dc06f0b6604ec43b80570d672a1c02b90d1151504ee02b818902761acc6a381890dc620fc7fe805703aa05bc54746b38312015c6a3806f0dc620fc7fe854b00ae07540b387d70c070ce4033413b8a1e062402b813b0d661c645c68b9b02de0e1c806886d103a209c0658f930eca1fd430181b08e33015c03786f50dc620fc7fe81d502de2e2c2378f7f0caa19dc6208b928d6701bc02b86b28ce74a845a645f7a0ee139c39c8730827704ec03786f500ae1dbc38c8b83173605bc43d80a1131e264419e8f7f2182092c3398c430bee0c4238cc1890dc6424c41e8f930fea03bc41b87188edf015c037876f00ae06243719093107a0cf47c987f501de1c64050824b19ea05445fc8284989743ec5864719867a25f44bd8c4b00cd04ee02b8719027606246a3878f18bf4344590413b80de015c38c813a920305bc675413b8a1e062409d890118be059c0b78b0d151d317e0c4887d1a7e418a38cc06f0dea015c39c86b308860cf438c476f9322263c3b78b828e3306248d690930f4e2c745cd908906462c12359c7390dea1c6436887310e5e0cf48498991131e1acc41d866698af41dc26485131f692a4e07791e4951f46d45cf4901a36a2e1a47ec3a5099123c63f1832c8eb7195472f42398b863f4209dc189064646d45904057951e04ec03785b310ee2a3c5498321067e015c55586c711e223cc5f786f1236a219444887e5030a03bc3f182e3065a0a4412582d1062e1b3402d85fb0471015e02b887715260cfc3ad47858b6208a23adc84f107a3e4c0ef818d031e136c1908c5701de2104401883f1eee3ff486881d511fa24040eb905b006202cc24a875b153a1e146428172952721dc02b8c5f1a7e44d45494ce784960a348de82849837130c7259076951f01bc2d98c1b151e015c6738ced155e2cec88e8b430d8e2fbc8da88651122224c26d80ef1ffa3ddc401905b08c212548128b2e99db41c488e8b4299cf306c547805700de213c41e883f10823e4c7fe8f771006317c43b833f21a240bc0f084db01de2abc82d8b3f092a32145994c95892a416a642c46f2049317e285893298830ed4953883d2286218a60dc31f00ae17bc02b850b067e2ff61af8ff9227e1fba594c6c7231d2a3e03785b31a6e21dc5478a6921a229b2547cd3710ee0c7c5478a93a0e22aaa547c31f00ae17bc285884f107a210441c86e509ba1dd231cc83b0c721c82546c07b18b1015e02b85b300dd298e87d90768f67088c10f831a89b3475c3f6405789b2351426c806f223a298c18f87b3165202740d2811f049648cc02b47b3a1a22cac67b90e88277027485b824b02761eca531c06f223a384c8388bb48b67151c3a2914889b316cc0378d370a8e3e1419f8791152e1b1c83886f117de46d443284d90fca224444a818509b603bc12582e30fc6206c18b832d09ce0a44848857705a22a3423084870caa46fc54748798d7a3f0a306c6a51f8516ce30685b300de34dc88e8aab0d8e41c4432831f01de20dc5344877a23a01ba02bcd8900ae399a1aec35d1ce5)))) (q (q (ReplayFast.packedGroup 6 0x280604c817b046e3c724f9c74b249122ee6ab8a430de222ec5158a41147e28741008207140227cc1a291ad0f5a226485c4a1d943a22ec51592f1866632b26a4c0cb1a914bbe1998ca0a5db0cf485c52eb8e963f3a974c4e7018529065208a431aaf22ec6518a2a94831bc46ab89f30dc620f441f87e11ffa40c49758a4103aa075c7f9870902ce1a9445d8a2b25da4ba418252ed8c4e032c5f58a1ca5d722ec6e98a2a9aaf355c45d8a2b223e4ba61998a1ca23f0d1c0fc836ca00f0d1c0fc83749eab1bc41a287e49aaf43445004ced866e447a506c6ef065522ee45d8a0d223a290a51dc507200d22ee45d8a43141b0c748b28a3e917f20f47c9833f205e06147a048bb91762804520831d147e213c41f90311ffa20f43f086ef03ae1c2406586271aae287245ec609045522ee18e835b03b6084423b431d917a280418e8a411a6e27cc28c8a3b22010c7645d8a43063a283445f8c2d13e528de827816705c61a9418348bf917a34dc500431d917a280445f89f3063a44da45fc8bb14861bbc45e8a01067e155c28c831f06be3fe43f687f309a61cfc4028ffd2062075c3848523083628da45dc6ef117a280419f88bb117e1b1c7f58f5111221f94432818d031e3ff481881d503ae413c01880b322e21a5a3b3c3390ecd1a2e0fd81950e7e1a2c96448c188f233b245ecf550342230445e835325c54b9e15a82f905654b8e0fd851925c642827aac9f3064241c452183571ea94b960778c1ca5c7030c0f752e184624b7e14882b29aaf1b440d08359169f2fac18a49358dde2d3a275c6c7064224d2257c4eb095e14d40fa8439087e012407d4c0f892219143a285470e3e1c6c607853b1aad4b66190907094770d6c3a2854703b6082c28c88050aea121496c8a3a8fcf0cfc1ff85571056148c40587970f5a1f9c40b81d703aa4244817832d0c1e00c4067815d01fa1f0c3aec75d0f8d4b6651b83ff0aae4b6419c8a1ca5b31d142a38a1d1f5e1d9c3748a4317de34b40a246418c82168a082c505076a041260dcf81183542562a18f811a413a4611e864f0566036c07180269a6b06845484b2788ca159463d883c952307bc84a81f490630dec418435d9d220d747404a3395222c9c03d807514652a4669a8a90875f16f41d752d78a3215f2969ce91064e39ba968c7d50d2d3e86324843c845f3e841174699853e1a62967ce5d1ce6096473352cd824a37a2716ce7b1c5a048c6fd400f802e003c05252cb82be05ca34bc69704350906007829504814b069448f7507e54ad60d090ff256314fc0fa529983fe494a945c5bd0c0149ae24c925f8a2e15d292ec2052591431628690c4a48f146c4358027011e0fca697c11f00ee34ba922c74b2155400e1a692469ff7059c5f44f85893a1d2c2be4ee58236084c60e4c15840e4b22213cfc30ea2059c1c2842703b1121e2438c149daf072c1f38f949d87371c1e98f2c9ce3066410190e69cb7141c7fd476d8a0e39122d4c1ff1f090e4e8018fc284fb39c472d41c9839209f41418ee483933b5c1408ec2800316a41e980010eda0e4a061c1c9038a017401f80c2a4670d341ba522788761a1c220482990520c52640c51502fa320290fc19524b547de06f815a85c3034c17081d6a3e30154015812100fd475e15f82b4a37f11b42b451bda2563f0a8d8c4cd09b60f728c7c50d09b606ac1ee510f8a2a443a532c51314c941062b4904117dd3d0641e87e106560b8c18a472d8dd60d0c7a0836109ba1cb28bdc50f06421b828b7cffd206245228acc79710fe45260ea904f0c1b059c306437386920dca662ccc51e99451e030827d01553a267628ecf04ca3ada72dce591cb609dc7304e719ce209b41348e889ce339dc1388e70a27f177c0da51358dea151c39d871ca24b016c346511588e615a263dc55318f5133e1ad806e8897133c225880aa1ff1b4439b4c15821a30540ff85290a5a116427a81ec88fb19c423e50cd8e964932859c46d17f242a641e8568a14306540fd81f2a0c705bc8314dc99b920c127bdc1f903323dec04d8882a1230cfc0f0508ba0fa45ba837c345067e2e625fcd1431f262fe2547c0f91f26450c36b833d0e6a19545474c1583fe3052221c34f0885416e27e84b4835b126c0d64cef8a0e33ba806c4ff20191b9e09e86e68fef142c3fb451d88d614726dcc50b1b7140ee27f91b08f33118c3cc4fd1998a159a2e4d03f1f261bc42e44fbb8c9211027c4c46d0ad21b5c41e472da2f61faa2dacf93207e16d43964b27941a01dc5934f8787060dfc2204f798dd61c2271acddf025a38d2791c67708f9110e3a084429e3f49cc0aa4d578b8e10e236bcf930dad19d637a8f7f228e19d46ab4c899e3e0f4c7914425a0a232242124ead8bf23ab27b4c4e906353c76753828e9d672d9c1188b329d5b17cc2d146398c721ad42d186bb0c713a1e2558fba9cbf1b4483c83a309d21ecc83e4e478cda313a704c649087d378636183189b973e8c2e58845075d37267c483009ad7066401a4d47811a40ca3ebc645091a10e21d9cb1f0bde01e488d83dd172e0ecc3eb4c918446324269cca2f155e28aa67bc08f1ef911f6087847d19db102422d4ceb8dde159c673cf690e11333e204847b087d331e16b81c0992b12343474c8d8bfe0fc2627c409214130261258c090621310e1d284c2988310246194c39a516) (q (ReplayFast.packedGroup 6 0x1d420d9c10d153a0c84303410d800204345e391af111a2f0a086c0010a3246bc8028bc302ce43da000c10d153a07243f6883f0002213c5998bc7063e08141b282d714710436380835b0f6a2f1c0d9884f166620fc7fe912900fb2f0c086807c8f6b34dc577832103fe28e43da87ed00020d9416b8b328f6b3ddc40a916f17850e3619082d700ea0d943f78839211230340d7860d0c610726380835b03922ccc0d9831f071a2f1a0e4c25720621f8c7fe81c915de07ec5e388250dde07540eb86a50e12059c065862716ce3acc152cbeb060d07268188ffd039214640ea8167108a40cc84a90ef178500063d287ed107e213c5e382a5153a07ec5778001205d0a96190819106bd06ce5e48b910ac206cc0e48aee850b3e8c26341b3836628e40d38147153906ce5c881ad85ae469a0d3c1f72635051e0d38bc903421e3c5d4884f107e3ddc40a814700fa2f0a0d3c78f1752213c41f8ffd03aa44a40b38b0d1785051e5c8831f109e21243f9836504f221048bf8bc30a2606945c8884f10921fcc42088390ac20c7c1af8365067a09e491a86df02ce1a94548852d20ed04360358b91109e19cc51c832110921fcc2b081ad1752069c296854b0e9a34dc1428aef06be068419e81f5028e04347908469177906b6427883f1ffa312c5c8884f0ce628e419088490fe615843a68d3715de0d7c78b81a1067a17fc0d687b5051d069e0358b91109e0c844209089107215845d481a70366059c15286a50d7a1afc36f874d0bca4af464442a589923ed42c241a7909e20fc7fe81a680fb2e44427867314720c844209089100620e428389bb136e06dc0d784db09ba18c40b38c550d4a179441a90770992139428983851f6a2ea4082874f07b22ef45998461054a0c1c95e807d05ce432241acb91109e210484483210a0e06dc0c48aef034a21243f985610a5a0d7c19e8d348ce72104844880310722e442b0850f0642069408f821323222f0c3398ba900ee11d486281890c622bbc89d87bb86a641223bacffd225119ce08f8841211220e45c885610642069410986730d4a0a9c0b38b0d1fc119ce33987539a6e2bba339c513107e3ff41a9904914c50a1623b931b15dd06463a98bc9067a092c188819100d619cc8d186bd178506461888191050a21e41768bc302de393a339c06b23462f0c43c875105e619ca3a9c33d0c0e135c3528bc304963f0c0c8816700d64262303c9bb136e413c43f8889110a222c7c9906b1af220e43f9884f0c621b7c5e385e506be40bc19e8aef04964ae454e850f036e01ac146438d83f62bbc000833f1ff107260008775178d000638084cd000207244998bc6848705fc7e141c98e02000426e833f06be1fb43f7916f10723a0c5e14001831e063469b8a9d179211dc4da89b9063e2ccc00082050a3228e41258607019a03440e4883516ce3acc3a9856d10b21ebc6248ca50f76329c11381bd25421a0c33f82431752306c75d8ebf1d822f0c1c685f08c0f0c7c599833f03ae1dec3cb879b0f423e4c401888b16ce42448278ca7024e04ac36d91b117510726599824b136a26e406680d1106a1d4c5b38eb30f5e1eec5a68227048631242f281c880030c7c59984dd099a2f2469b8a9d033211dc0ed835b178e1d34108884f21d2047c04e883f1082059c7be82e51ffa3ddc818883917522f0c0eb86ad096a05c486d870d0dba0e140008607257e375c76182fb1b3d1dd6427877510794c8e5e1816710f116d61a185b4a643134c2688f5088ff145c23f91571c0d3d8644887a50de23d84817531f840e0dd220bc7a503c1085620b8214a63b0d041a98ea0a34b08ac29f91a4a637042c60e53198da20c6222ac3b508d6115298bc6f710754c56107813aa62720ac8ac531183120d0c7a8442b8f3a1e84408888b0e121c34290842aa61f0c846f442a7864218c4153479582ce0e143ca52ff83024bfa5a4c16f0a064aaa3bcc0d3104e1de45a4530d83022992985c33306d94c260538244a60f00f4053801701cd4c160b381d8a60705bc0e95301a52a474a97fc17901f51e563ca81aea31f034c7f6513ba276059c0d781b10db6463a97ec7971ffa40fc41f87290996159a97dc34303ae1e5c7c9903f03be13743c452f987920e1c2388df112a63a8a97bc20725eb14640bf9095039545a628586ad22d14bce04c81c6a34f469c42752ed8dde1284356882d1112413a537c0d308ce29ba971c8270f2d48ee04e81c682c34b8c29e852d091e0fec93a816101b248ec89552e38a7a14b4247839d01be10ea038c54d0ca201c295cc19525c544c6111821f0621410e2a4839908711cde1ac811b0e6e14ec29f845f09ea07d2734c57100dd369e15780668e7b369c2b34371949a39a456486e3066a40ec41e903f06e21cf45668a4d0dc620f481f86f1196642e21b8c33521861ba437a8acd25da0dc281dd0c7159a0d6c0788a4d0a1e39a45648567107a40fc3a383350d7a152c38e86e921723c7619e836e9cd30cd435e854b0e9221e40d487510e3606042e1843121a60eb26f4d0430dc5355e6f481211b0914ce2ae8532985f087c11082d094870cec78b4a4180ee316251fc519040a30ba515c6c7257232ba50ecf390db63cda391c471070e40ea31fc63f2261198e3318e068db3142c2358803211245f436c90c48c671bd42a391350e3e1c8c35a86331cd1) (ReplayFast.packedGroup 6 0x2d6c7af8b6c80cb051c5bb822914420194033904116f630b4582406599f22b2c0ca814716ee1ed41148a2112e225bc0fc8f7b0692412c0f9904916b614f4061885709ce210418c880300ca223c0bd8fc503960704373804310ce2d94913837499f3051c5bb8cf921a22dea67cc7b5028e2ddc1148a211e9a20f46f58b6d0dae42cc32a833f00ce0cf43a08cf89be7189c8f34deb8f6a051c5bb8f4d033243445bd86d10cee0d547bf86e91bd6019c19f8f409bd7051c5bb8d0fa1a2343a3dac14716ee08a451087b516aa2d926f3cffd21d51ed63da8b7296ab3afc88a47b58f6a2d6c1fd81671ffe051c4278b768f6b08a4510814716ee215c6f381c116aa2b2c0ca814716ee08a451084750a2a37ac04c808d0f6a07140fc8067208241923dacacb032a051c5bb897112de05dc0de80271106374403390410f6937ae0ca82e49bcf051c5bb822914422104401883908ea141428a80790bde0f7c1c287f70d4a35160bf84c696ab051c11481db16aa084441e85c91a1f328c5bd4b55a1fa4422582c1c1198e469a114c14716ee343c5ad850504522c145b9910902ce3aba582c4b1216e019c0a38b7716aa2b2c8688b7b06962c12687c2291a892d5685b921f00cd08a610190b700cd051e1148205028d08a6114833b16aa2d940a381fb15962884114806714de2db424280d301d214647028e0d063e11c40e0904716b52d563b88acb1442151428c84910aea1cfc5bd86c710ca03bc07c83cd16d91dc628c81fb0ac508a610381479a1e019c85b85190ac62d945388a2108e22d547a586890d0e1a0406980e91bea37cc6fb87710b4e17bc42e8f9f1bd608a436d8de7028e37b27a5c5191e95343e28c856316ca29c41e4874b25ee15f45b98ee1093a03a41c38a2101a63852026c04d1a1d3e1628c8f84a16f43b45bd90b720e22ddc18f8a3f038143b685b8b772193146410290eca16f43240fb90b7159543261ad806f26362b2a85bc33f216e21d40e0831f06bd42fe2b384cd205d42de8b29065985a2dea7a5ca210af2151485f8b6496ab28842bb854516ca03a484b4a7196aa27cc538477988ce1de2538cb5514e241947a58067227a11da7a5c48b216e03a428c913d092e3e542bb85290a5a4324033913f22820d847a58cc6a2831fb47fe87eb207e31748758b64a27f22ec60f8a20a1930cf4619919b13fa2b0c56280d308ce37c2832cb5514e2419485bc49909164532832ca710a3244045aa924920ca1cfc51150658916419407480d3067637b2832cb6706761cfc74d5063944629bc5b74ff1832a3f8608581ec96af0d047f74b5594e214642b18b5516ae2d7439f90ed216d2d5e7f0806714e214648808b5b06821b1c60f901b16ae1a941214fe194e214643a592d7093a418a538d06521921cfc5388fe11fe2019a864d06516ba41945388fe125b2019a85bd0bf142d427619081c8a0cb3f840339249227a125c39f8f9520ca29ec53e8c2714ed419619092d916f607245ba4fe19fc20d6c3a58bbca04314b48254fe194e23f843a48335218e0dcc5ae903d15813f865ad90211fc1418e50b85630e9642fc5aa50218e964a327f0c4d716ad147628e8b469f474b8c8914f6b84163d5e1ad80f09e43034c8b44ee19896041c0e54ed981a63762761c21f043a0a1a5d4c32117513b0684e8a1908de285a75fcf6b21d53aee3ae82929d670d1c1ba4e878ce2313c5b34cd9817e3d0a582c35b19b235440784661a0ca2c12312c6610c49393e04e8210996b0d2c65a4dd786960c626bccee104da3b626a8c20319b132261c38798989701341d54bbda492434c2a180f09753140c8314b5f804600940e88e86966712047034b0d8b761b044dcc5950c0126de03c872286e30d6c078820106e126d603a8f56837345040dc4845840a4b5a41ad28d230606a23dacb7b06ae2b2a339c4970351105e20b8469232d105e5ac846516a90e362428b5e828f0bec6fc410d8792029a000c147178600045e3884f107a20fc4248f931ffa1fcc87481d702d605c403e8aef136a26e419f9091205e0d84059818f02461dca000c673063e0d6c03e8aef021a2a7426c8a390a3200045e485470e8a15d42428bbd01f20cfc20b8ffd07191d4e06582b68ce700045e487451e2e0ce45b34607824a408226cc20500dd0646128913e828f043454e8001155e2f22086c75300fb06445e3884f107e3ff40ea835b021a2a740c88bc7028e2ccc0b7807c832306cc0c88a38836707fc98d41918c0e043454e832103660d9416b8191166506ce0008bc9021a2a740d984d88c0f00045e48607147219cc8c68bc68ce704349878a9c8c0f043454e835b0c0e2f1c339884e8c0f043454e832100022f240d9835f0fde42240d78077227a2ea20d9c16f264504360868bc700022f24427883f10923ff43f981b314721ed430383608f6b0cf40d98a39021a2f1c427883f1ffa06540008bc9137626dc30391a71666092c188831903aa0b9c27381672066351c04c879581f621ca303c2d7071b3acc5b3833920e648fa0d9c10d178e213c42487f3107e3ff40ca81f703662ccc18f918906bd06ce0fb90fb216d0436000917917910006380835b0002043454e832103922f0c0d98fe0839305bc6a841b3821a2a74287832100023e54230849d092e121451c8ba9177a0e3403b83b5166606cc3528fc30f2a))) (q (ReplayFast.packedGroup 6 0x541c18023191a25f407987451d7203de2a284910872395421d40f3876a047c44d855306fe0de400a80231d42260407383ff08ce034c1d8824d02ce448c3cb91431a8620ac22986590cae12942538c2101e603dc1c4838a876326041ff8553131a0ec4250895592aa463a646c37f0702145c24b8c8c9d7326040698467023e005401180e713320dfc00e897d22d226344a1824d0ea2238c05382fd00ee35b2750c37f002a0e0c0118545100a3d6c2488511076e10e472ac64901c937de2ae86f50a8e3ec45af4df5911a1a9467c898c9b33047c011801d2182068408e8f249a1f0d5c3bf81a12561326616481f498d71bd42ae854d16bd301e8d4883f20623ff441e87e10de2075c0ea8709019605bc3138beb12c92dce27e8c9893870dfc0ea904f02ce05bc35289c1898e26324dfcb7b125126f607c8ed893570d345fd49a187fe154c04289850f4a4844469453187fe154c47788a3120602143d28530930b062463549198dde075c0ea8709006202d406a8fb7106523ae08f8553082a0ffc87580d301ce1e5c603882a91731bc437789e690fb1e74408918e8e93119463d90a88d630d047b0932110150a9e4d589191342270c43e82a70d622702153c8b911d621f45b98749130a0c841bf81d503921e6c4de883921121d4435282a6935722e4475850f0e922614190887d16e6419a4d0c87d13561e5c43788b911d61d244c2837f06421b1c28786e10d4a1d444d0487d90fa270c45c88eb137e1b8c41e89aba07e1d245f7898490fb22e43a48609137e22e43a48985123221f4107847690fb22e44758189117223ac3a4898506420dfc912887d137a059c2a58e54934344a44de495f8922149245ccd99137a257c4e08d0f137e37dc10288b90a320dfc00a80230e8a44f440289a11356039c9184d9992be2abc4e0495f9a1e26fc6fb8205117237d448c8d9913861d244c2837f07064bec069895f135638fe24885450c9210e26fbcd9913861d244c28df512320d0c68789bf0a3246bc80289bd02ce405c88089c09beb343c4df85191b32270c3a4898503f6456a6f5c1fb235d366668789bf1a8b14642a74d0f8e9226142558381109e141c41e883f10823e4c81f8f7710062fbc4e1855d0a66145428d89bd134222344e086f51f6224645af902f1266153426d8c851355250e2a187128e931d246e989c08e931d244df8d0f11d60dfc377884f104a223441f86a5137a3ff481881d503ae1c240b380cb0c4e131c28989a10f1e250c4af8d1186663442687c749137e343c4e08335218e270c868911f1231343e3a489bf06fe223441289bd0d4a33e628a8d448e931d241038bf717d246bc4e0816721ee26f23a4c8eb19f226f468789c1066a431c3a489c3207a246410083729a1f2dcc87b4cf98e960dfc3a886bd049a0bf42a185590b36167c946820116be328437f4b7b83fa4c6a5bbc55f034231125b9c37f02ce05bc12689bc96db14148d545cd8a5a17325b2c54b20d92d6e2a285748eab190c3aa4acb8a8e15d254fc701067529ee199830494eb05fc1fd49758f2e43aa455c1231acd11361da838707fe3c14226845290db14341c380d302de21b23c4c17f220d132e2b384cb0f11174e8bb915c842f085c2e9861684c736641318eb889d71bc4275431d92e20c743c888ab14ea0d4c0d9897912ea4ae453e8321144644f43a28b5d00ee468c5ba8511100a000407480d31c1529d63c888ab06b6151c5668a7514fa146426c8745159a15d4248848520c6000253acd371155286e3a4820122050c7618e897091b73e04052431d863a236c19088aa91b741c4455c0670e920cd455f437182360f3218ec31d06e222ac4f681b3149a236c53b88dd8e8a20d246dc6c700ce0d0c46d88dd0aaa286625080bb8de23d848da88651ffa1f8c405818d031e075419680bb02e2184c75d48ab8e8a0c741b88067023e04dc12588ab04160d4c378834117de224418887e31f9122ae363806706823a841a98a4d10ca2d5c9278f6086e30c742a3874921ca27b44558371149922ae0ed8749063a151c08f88ab092212145398a6f14e922ae2bd81a91ed50e363a2880484b7096c779431d91560c7436385190a8e1d1440285750b9221943cb80f921d60e3250bc6b5262d22be37887e491570c745fb80670a3245e43a28805158622a687a90ea863b0c7445488af115627f4456c353257122a65fb8a3f026d0c765fb80670a32151c89e8745100a49742ba8a19115222b450b848514362abc18e84a10de21f9a1b8c371220525c63da8b7712e2019c0328a7b12de2dec363910d159608041a49049153e1d2c2bc4a9f953e25c4033806514f625bc5bd87b516ee1b1c8868acb069208040d084e70a220c5418c8b7305de05bc8c58e3e953f25c403387b516ee019453d896f16f61b1c8868acb04021d2c1b94a2182de24e24b8c06514f60c844b7907116f525be3da900f16ed1ed63da8acb1a1e019453d87b515960624371883d1f2640bc03347b580ca29ec37181a11082422441c883d207e1f8428485510f6a2dec36391650de21ca40338727067a496c32a8a211a2e0704191878f00ea30343708b5b0e7a134c3528f5f02de20ac5b68b7307fe41d45b247b580ca1584373cca30c130d5c0d08609152108a61c2918e828f1cfc54f406580ca051c5bb8229144233e4565847508da) (q (ReplayFast.packedGroup 6 0x235a1eecce3107a40fc37883410e5213445934057854e002c23480f300ae0f7445b88571082200c88d894101e641040008023003a0d548f18c2d1e4a14fc69a811c87bb0a9c079800b08d214142b2883f1ffa40c40eb80cb09de41041ee87b513ce19248f1852b1f0d0f76377888d0e12189c7c3852b0a92478c4e9436386fe232c412888d0d4a49e445d405788d214141bf859b0046047c02b85a5092a00e414c833b1e6a3ba42b2874d107e3ff4818891912dd015e282837f06c626cc37792a7107a20fc81f903117de1c1c00086a50d5a26bc02b8cf91266182448b4363a08244740004057a2ca1ab400089af0eb60c84474400b81e6015c4d8800b092a16944eb836310fe40fc5f789df06fe0e0c89080cb258a10ea1b1c6ef06fe0e0c82787090d5a189c6e689c8807312540708fa0801726c415380f31186002c01c82a711860f7422a8929067e07841b187ad129222645f78c2d13bd115622a89df1f62275c04189c90d5a413c4448c2d100e446c4a4445587ba1bc45f78891112622543f188031036446c22a89490caa0d4c68b43dd88d6142c07780f91252065401c835303ea14fc8f189df06822fbc7f783631126049c4a4896d10063c348be40398fd61fbc81f880317de446c4ef8c2d1291002e44f837911e601dc62c892900721fac3f7800b207e200c0778bef2236277c7928948807323cc190835f06821292005c077064211ac28583b50fd61fbc8a188391006422422983d9218a06bc202818b030e18c47f280390015020e2a4871280af0a9c1da80f306fe105423180571186127c04183dd07a614940938f008a4b230c15383ff1b52205c407918e87bb0a9c20a849f08c6020c2f288c3002a00749848463076a0f7428588191036200c44a83d917de0e1c4ef875b13910f7623183ff0c1e1954069868f21d6189c86c40839186118c1ff850b076a020c1ee87ff228640fc30784531a0e2fbc32a80ef1252226c4ef408388c60ed446183ff082a005401180e701a643ac3cb914324f6380202bc5970b1e015c30089490bde118c28583b509560e040418819103620e44019089112a0f5c3a78bef070e23cc4ef85251391020e23183ff076a183c229865501de0c7c83889df010627243ad88f3151a226c494475b89560e04292c5150a65020e2f7837f186e020c39c89d680af14944948057041e02746aa896c8a4b4c6c0fb88f325b2129630489de87133ec44eb413b814a0fca079c13b11660e2449e82a7002a0e0c01180f3132211b4283875b133a1bc436388630aca20f441f88411072200c88d897d0a36019c292898d136a260407384a5164e034c8f586dd04ee30424dac48d0c92410a292c4a1111a31ec4cc8981091a1492431c6f10a0e22cc236893d002a007447180a500ea15a442088032112446c606897d09a609142468b2713011d6e07989910a0e0a9c09d88b308da1d6c2af8389127a0e042b288411072200c88d897d10c6238c1918b4b030a13743688fb10ec62664741898c90c704ec4598389127a0a9c07989910a0e11b42b288411006446c4be84ab0702129e28d8532894b1a944078ffd06fe448c8c7816709662702079c4ab070203cc25280f311c6129c6fb899881e704ec45982a7133a218c47186f1094e26643a2913d01e625f2431c13b11661d6c15380150b3e008c2c781fb0a32158c880898101ce26644a1846701a626343608eb90d5a125c70c475b827622cc1c4893d054e244407c83f711c61d6c4c88d4525ba26723adc0f907ee238c255838108da141c7c48565068a21044ce88030a66446c28d897c87ef143c19189b482770e2409d899107ee06cc488893d09b2238c19181890eb625f424c913d0e7e06a44cc90cb13191d6e26c88e3031224f4191850f002a165c2c7801d079217bc03d8601015606dc6ea878d1cd21cec7fe9031138626621fbc13b132226740d986c71222136488688e282770e2449e82a7027626743ad83f721a224423adc46908ca25f44c085a51332209444686a520ea26321fbc99d0d8e1bc428385610b36008c9108565067a20f4420903f1072042c98d872703ee195447183230f1e1b944be82d30bca126c14c86930d1e191c3a6413b87120a9c1bf85970b1e366409d897d0c020fdc3ad89991bea20923adc3b50a0e169439c86f51302338c41e91430eb6218a1fbc93d12fa17bc00a801d11c602ac610807b1b1904ee6cc891107ee04ea6ccc93d1b3225f41fb849b11c60c8c7d8897d0a0e0dfc1c08999111a263428983f300d620947b6873c9b3324f423485ef1f622664953883f108240c44018b6d00f6238c0fb91af209e1ab44c64389871222cc6cc88e3147e264472a81a7122139568688c2d133904ee610813a9b330e2445982a71caa366275dc49d03fe3e5272ac37f248225f40d9899108d24a9c41e903f02160d4c1258f2505aa267432a86f123a936660d28389116624440c4806f184246d44c8900f133930862b0820e91370d5c95a44a78dde0dfc26b898d049a1d440b386a520560752252c5190a650ec6383903123650e2e0d090c087130a9c6cc899d0d8e1bc42a98389132211b42838565244220f441f884100ce0cf48a1903f1ffa200c393824b0caa112c16a80ef08a60ffc4c0864907161a4434685e51aaa12340358b6d12f90e2e3a6907309dd0e26378811f06fe) (ReplayFast.packedGroup 6 0x16cc946857d0d82060c274813b03a217b44d741d183a2496c49041d187fe154c25081d1134e16a63778cdf102907461bf8463070e05bc729413b86fe23a447288fb11de118c35683871e7903de298800b0e960a9c2a9813b01ee074446b88e911ca228c5fa820107fe240c94686f111de12841c3895483a304ec00a801d014e03dc01180e70a62002c3a585a90c1e0804452891310da0744490460f802a00740538025251a060c30788bb2052268a307c37f02de390c6f1838701a622d22d4c917133e22dc1008d308a63002c3a58559054e076c2d48209027603dc0e8853116be151c32d860f0ca6135c53788ca8cb723a453788a28a631ba465185308c1f26cc26b89ae8a6314c430789a10ca722ec4d180770ef1183e81e89ba83a3008c01281d10ab20dfc255824d0ea2150c03e82fd1942196a2d4c00b0e963aca298c53111d1160e4e986ad13cd0b2e3a592c881e70d34005c00b01e60b2c15345338a021bbc26fc6ad07610e262a18e1685970b2c1c484df09ce144c8b28533120623bc44691110ca514ce427883f1ffa45942b08321226e44a4490860913a5137e1bf884f107a20fc42091651f263ff441c81d502ce14cc19084df226e160c5bb86c30da245ec96189d28b070dfc4988921258a130a299c9030aba1b446228b77030a40bc46b438986fe0e04299855d0da2160c920849b0712145c70b873f188a2ddc1f9852b0a861cc40c2806b067a16a446c88d7063e3fe22d4c321126e316449043898a661b441c445838a661b4409d838991e6160c28989c91b0e135c1c489288b070c845bb9137125104ee1bf80150702007428b8c8d092e04ea299c37f002a0e0400e85830a2e323424b85330275160e4ef92d911e514ce24d837f0702145c89e83f30c1e01ac19092d9234631644e989310a8616a2165c4ab0702146c299858309e21d241658bef11223ff4838831f1292229c87580f712810b2e2c184f10e92154c4ef913d01ee250c4f380010596274a3a4d16511a606b44a84715830a40ba26fc37f07020c84894816f23461e6c91a806b09bd1ac61bf851307f6131c352904f119643ac4d9465389560e044f384a711f5165e0ea84a58f4245821eec1f7240101f61bf80578d7a1d42005c0f3054e002c03e805685970ffc976407d802a0094011801d00fa165c252874505960f7430792b7128626cc4dd8c2725650f762cf859b0e8a1bfc24e855906fe06941ee854500721c545af833b0d0607fc7498e97079e3a52165c07d0b2e1274329850d05964b6469b8f9503fe24c2329c597094a1d1424e83ff1172154c30782050a3213644a185770a5a194c4e992ed13cd194e1ff855317de22440428ff11241183e1bf890311f60d043638c1f2036358c47744a58b2e12742ac8553108a06a4252850b231a151c4af8b5f0dd20f741ff82cb12061ac446b42cba5b20b2c4e943dd87ba26ea2cbc5590e7e12948c685470dea2d7a252c49d0352211425285970c1e26bc2a28321162644dc490460f9b0e17b626b89b3125a07fc92645978b3e163c360837f11d223ec47780390d5a0cec79c44a58352142c422855307fe118c25288fb25da23ba252c1a9059634dc75581ff12410b2e1c384b680fb403c00a802301ee039c03e82cb13761bc41a08bef20e2224418f87e312822574970832c85970ffc07b85530596234c378834117de4b6435888911146229440581fb06a631fa165c37f21d61e5c3ce903f10222fbc8c782cb049a059c0b98943120505ce1908077213101f603e86870d0a03dc25283ff0c4e005401180f701ce154c0b987010c8e0c720b9c8b90b2e234c4f380d321d605cc3cb459797de22447fe903121d61c2446544a5916e26ec1a08fef05ae2574652894080fb03dc2cd858f00fa194c22ac70106390f7696c88e880fb189c00a802301ee039c2ac859b0b3e009400e86470dfe22e403e8b5f0a860f7422a8917000226cc2f692b287bb234c4658c27117501f645c80150046039c03e845511a60f74465445587fe154c23590eb01a61e5c612882a80fb01f44d983dd97de40647bc40f786fe00541c1802301ed015e00580f3054e0dfc1c18057116a0f744d48bef11223ff44ad90eb1c7e267a1eec057116a154c00a80230e7e3a844cf80e707fe43ac0698a6f0f2e244c0b98fb1134d05ce3778c311055015e24e805713521cfc42281a911ca268c26b8d87134e463448940578682015c10292d911c9015e24e85b31f2a269c60f89a2801703cc00589a50a0e213c8b2883d13523e4c02b8913067e24cc0f0831f01de3c9449f4057934a45944d4837f1f62269c412888d0d4a268c67c8608801703cc15383b500161414234805719c620f441f884122863ff47bb88391006422455a860f01de195487583dd02e611544698931094a4a8c812832113a6240c292c1f7235d12960d0833d03e607dc16a890304961d3c4a844558a0a338c41e9143156a03bc3078655113611540b9c50519c620fc7fe81d703aa00c487588490fe621044018f77107a3e4c23483b5067e24cc830902f06c2409418f818d05ba1d7c0b944558a0a338c234883d22862ad4077860f0caa20fc7fe81d71082200c8188f77076a0dfc00a80250046165c2c7801d0da21154951833d109643fc7928c290dd2180448287490e1217bc2118d4088ab409419089210eb6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39c0e8813b13ae431c07589df13921bc42509219260504ee23380d307fe154c37781d7027642d43cb879b13be189c6a1882b21121d0432a84d30d1a30342ff894883a3230c4798015003a029c24f89a500ee35ba09dc6f103ae1e5c415896d06663062079c0f7010a0194479800b01e6275c5bd89291f22328c4ef40f3801603dc04289bf010a03dc005806511e6431c81e89de810b019400582a70276074486387470b4a021428380f31376338c41e8f93066a0d8c49881fd06e50d8e78e91ac81e716941b18b7b01e50d8e378874721a2141c5938c9303fa114481d40858a0e23a486389030de2338c41f83ff0aa62c9c0428c9317be23bc0fe854b11ae2d7c86886f5120507461b188fb0a0e0dfc4468825109e23bc352883f1ffa07440ea88e902ce49e21b1c6e3107e13c41bc846506c513c67fe837f070612540eb80cb138e10ec313854920623ff40ea816f2496272a1bcc83f1ffa40c41bf89b30dde209444681d703aa1a9438489af0196059c26386270a26267c3c789411a2225721b1c83f1ffa075c41e836318f61ba422188b886c720fc1bf850703a21ed41998d1b1a3e34b421186871a4907468188ffd0dde075c59387090846346c6a5836b190504ee28380f700160a9c1bf813b03a2232c377888d109e22ec41f8ffd2062075c0ea870902ce0d8c35888b7093e14bc2118d3d164d07463a390c711a6434491188a48277019400582a702760de40e8890311de223427841d18a0e11b42b2883f1eee3ff41bf838303a214c42c4881505c2075c4b289af01963eea298c747218e25e44e9890109c507462838565107e3ff40e8854d218e26ec4e980d32605074629585070aca20fc7bb81d10886160a1bcc50708da159441f8ffd107a3e4c1bf837919f614c42c4882505c207543528167098e1324273852b0a9226ec48b874124b116264f387b50a9f0ccc65f45318e8e431c4bc86bd09c50de6481837909e3431c47d43798a0e159441f90311ffa0dfc1c186ef05c2075c474870901961524852413b8a0e0a9c2368565107e3ff4032800b0de21b1c910833d0276237c1bc88ef05c2075c47480cb0c9215247c344518e8e0cdc55f4379911a33b447d413b854e1b1c283846d0aca20f481f86f10e4e196432b8841100620fc7bb8ffd00ca002c00a801d027613c40538531104a20540ea83790d4a059c2284531934e1ed488d8d5512950de62838565107e40c47fe837f06f2209417081d50d561a9c352870902ce18bc26488590a9222742c444f188da141c2b2883f20623ff41e484f103aa059c35844f18d8e141c2368565107a40fc37887270cb2195c41f8f771ffa00542cf80250b1e060c36081d108a2128444686a90d5e4c0c7848b27114203444184451939625946038a7a83a3141c3b28825139504ee153846d0d8e141c3789221067a43c400540eb8a26152c1bf885e80cb03ac032800b054e047409d820309e20d1c1ba8747117207448688913125a4aa441f90310e0e1ab48d7892083a3279c44691af13a504ee005921f00c9047610192ba81d703dc0058065243e24a41a382031aa20dd44ef8747068a275c60f91af1391019607b8065001603ac0fc834d261625b2075c0f700ca230c00582a7125203e465192dd13bd019609d800b054e008c00e81d100ca047423685070aca20f40758741218e11443688a8e81d711b42838565107a14c419e859b004603cc07590d117f21954169829919da279c041888d13a503ae22884ef19da03aa298c46d0a0e159441e86d7122e1144635864d1261114648b892d0106223449040f39376434448b4065801607e40798bfb0bda14b43a3871326160194446896483a3002c09d88b708a222940fc8349200e41243a3871303a111460ed90d111a631ac04181d19196223445d413b81ee0a9c0e8851b0276114428390d110f6153c469445194de230a09dc0f700160a9c09d88a5118607e429885072096232c29686ef0e262c9c25088ba8277114400a8023082a039c07b800b0b3e163c09d892901a6412c29685310e261b044eb89c90d5a37e2298c00b0e8e17b209dc13b054d114615380f7001607e4494813b8a0e04ea0e8c41501ee002c1538023003a127c0e881f9023a14c400a8023082a039c228846701f2034c6ef445187fe230c45a850721a2338c469883d0e82450c228865510ed074620a80f7093e0a9c1bf8023003a074430781db023a194c46188b508ca428a307c1d10962105407b849f00160a9c307865b0e92244c06992f88e930a9c00580f703a2183c2f6465b86fe230c45a84651939183e28084a10e8e1d0445c860f164e230a307c8b909420ffc2a985230f4243aa0e8c41501ee127c153860f03a20a9c011801d03b6047432988c321a21d6c469465388ce3a2a0e8c2a701ee0744005460f802a008c20a80e7139222ec23290968bdb401c00541d183a21c4c8108531914a244c49484670a160b820e8ccef139222ec09dc46505c103de00582a7002a008c3a580f7040e2fdc96b8bbb25d627cc24e80e70276074445d89cb0dde23aa0e8c00b182a14b410392d717ee2fa415384610016008c00e8167135604740e889bd21ee232a0e8c8a512263c84496413b80162eec5fb899f135e26cc28586ad23722fa400540f780161d2c15380150b3e00942c7853101ee0824929924d093a) (q (ReplayFast.packedGroup 6 0x2e2c1ba8a990a3b1d2c1a3931e86eb147445d89851716082450d8375130a2e2c0c4834b1429286e0c4898517161d0c50ad1b517851b661998abe8a3b14745dc84eb1782051c7c88bc28a3b26145c5874b0312069427580f903ba2e9c24b908d0f4e42245de83330a1e303459685ff04621a542148ecd1a9d077607c81890a1a01dc0ee86d90a3913ae2758ae914822a6450a903d178513ae50a8bc3143613aa520ca1517862fdc275c4eb1715285686386f50e762e2c50a877f15d128564c28bbf135a26be8688bc2935b26145df89ab8da2213c8f183550dd222fa4c2c985201e2f0a4c2cc63130913ae27588bb135626b454c49ab840a26aa4d6c4eb1176318c0d98ae889d726b4574913d09d62e9c5208a98935b1a2c96c8a98930b2a64275c4eb178226ac10288bb0d162ba428c8984935714644d59101178126ae345841315d11a2e4d789ad13562e2c8bc8bc10d1627ce2758bc2935707ec86f4787941a413c0ea878703ad057e0af8fdc930b1d1456584850d8e484c5dc44eb86b60d04275898513562a6445d8ae913e613645df49f393562f9c57449ab86a60d042758985153204ec45d4985930a28ec5df498589d62a6437889af135a22b45748ff71ec21f9416b8ffd05c62cb46b586c3161221921bbd24516ea15145e1837717b515ae96b849d117629bc4d58afc86ef0ccc1bb85290dde0824100856b0ada22ec57e8f35130a11c45e78c331761271e2318bce9387150c87249b99f6a0a9a10ad283240d070e28c81fb032a070a01dc215007516362c689b892fb0e0c4be49c1934a0b3a137c26f1da23b2c13a8d9e84df09bc6de82691b6109be1378a14937f0e041c18457001526f61c083830016122490449b38baa409a4d8c221134926a64d2868c8bab1a442ea869492fb0e044be800a934b19c4005805a8cc3062433093029347154c6ad49a182aa0b0c348499f868a29624bec48908b1067e07d819e92f3342c83c496f8236002a4b2c345158d257e0cc81c709ce0c52404c291101125762eb8600875f17243cb404980920eba4adc133024e38d23b2c34b0ec925560b38cd092972aec55c888d156d1b5636a81d49283007c94b493f8406024c0e5493d832e33da49bc93704de09d476449379de609ac76748518b5a2142142c515060a0c1c1998284922f144c04b849b252521a694881ca8ddb1bb443487088fe31ce427140e581ca4b6a265c3610fd61fc481f906b0995244e0d08353071d241689583fa92031d4485d8fc291e71434401908923f60f62475c8eb025604cc6b848eb9b0a04a471048e98a9a10fa472c6bf20ed237e6df8da5064e36ca46cd121209d232e9698e7c9187087c11082ce9173032c96f48b78c92038421f43138626413a45ac89924c5229e3a09254914b330434685bd8b7a16ec83648a3802202a2450c1fb2591227e1ad86088f0f057c01887870d2d22761078e9a91331ba42958ffd2062075484f8706912b49ac1054235846a0abc158864f01cd22063f68360845714fc115487b8342042c0fa45b188f2102470d90bc845f16c4117862e908f16c4963884690c72a7c18e485f844a22ea360c30b0e1e353a256c4ad09521b0242ec28704b60702425c1431a0908e60218238902f0f2405647d780aa049c03f4183807e060a3dac00117211eb629484568f0720e4844874e8f032e141c38b9c8ee71b347ed418382c6060a26ac6ad20f5112e26a844a85c311cc170476b83b63082312c6fd0c491d960cc93188ebf140c78445b78a22425201dc5b70075198e2818764881f103c33147498082451a39bc7392385104e3808476818f031c20944ed89da002a38cc76b00151c4e1bf8e5e8c73153431c441d985e107212ad13104a919d619c867486f70dec8ff470d8a021c62381c5531a85013e0278dca8d630384440465b8a9249d2329c5471f5d19362a18f8e872f0cd465e403b80760e5a31dcead091a1a3c21c839b00b5186673d8e8f04c239aa290d0b50a421b54875460f82ce0e4a2f6c63b1a460a861298318850b0bec1424267854203a212fc5491885096e12f825b1d1209841338ec884bf097c6bc826904e23b7212fceb71d6a09dc75e425b84b2097c12d45a589ce3da2116c6190459166e57c86ad15fd162656c85838d5a2b52298c6770e6d14be2288708879719dc0ca835902361cdc0fa84f3079513c60708649092a00e434792ad02a913be05980fd0ee51146381883f1ffa20f43f081d503ae43ac01880cd08a2182c19792cb02be4b443c044518c5e216442e8fad0f060a4c965832e81a303440b881d2885b08c475343dd82d21d5a1bcc5470af62b2c1b1c51904150a9e83682ff09850746283816f085904ee0ca83dc81ef0c2c0de8d5481e71ab438640eb813e3df2072c849228a04d2042c4a109fa2c9a032c34906d9008e0b386a50b2d00761bf83831ffa40c40eb8df30e11002e03280f7010a23cc00582a706fe00541c180250046007407988c301d626c409d80e50c9207444eb87470a9a1f5c19b871b014e269403b86bd030627240b78d7c83a3192409d80cb118623cc287837f002a0e0c00e84d703ae27243cd8549136a200c21c80a7134a446c23083b500ee473c4a4413b91e613bc4eb84d7139215247c3864912d903ae04280f701e6230c03288f300160a9c2a98015004610541ff80d308ce) (ReplayFast.packedGroup 6 0x22ec0ca81a501ee2ad41b8835301be2f6c5e791bf107e40c4384904f0b5a114206fc34125fa037c0eb856908da04c42658bcc81ef0e741ba802d06e6042445d83530a0e45944278841067220e41ae80f7035a2cfa1cec375005a0dcc00e864909e23ec41ce44f19312042445d8649032a06942b08b9f0de213c45ce852f1ffa1f8c81881d503ae1e1c7f9816701960cf43528beb062a426c188830712be1b34128823b047a1d3405489a511e114be41f856908da0dc45c944f1973e1bc44c689890c920ce454c884f067a20f441f87e11ffa075c0ea80cb02ce2fac31e8305062a1b4c813447da4ce03ec0f9443b81c608ec91f41098c92065424a803901c207dc0844373803a00b41ba847d06e6447419d8067158e02c421d8495117510ee27881d503ae059c065804f23c614ac29d843a809f013c18585c716450dce23e81a50c92246c1b988bb073a02c457d884f0dde209441f86ab206214ba058c33f10ea0d8427881d70262048c05844f18f2e3ff47c9883f217d0e76427883f1ffa075c065891c86e700e407084ed092a1b440cc8c3506e6027c075839d02ea3c7a1b9c03901c2192436881991f660acc337835514be13c2084d0e706e6042248ec1a5173a1bbc427883d107e1f847fe903117d61e1c19e8ff49237447423ec47d110623ce8b28b748c7702746aa447d8ac211f4108888322ca2bf42098bdb110622ec324884f107e21247fe87f3067218ec1ae488395aa43445cf463b867a2a641b081d70246032c8eb8e2288fb0664324849501c200e423e874d020a268415a82b305f2286a23ec0e1092a0664324854d11d214ec19c8a410e410dce0ad8157255a3e6219bcbdb21a22bea00ecca3003903de0cc824b1bc203da00ec375005a11f40fc83370de20d248259049226214f41b9884f107e3ff4818863b003a07540eb870902ce032c31381cb0882010c441463ba61625c21b9c1f90e8e440a19bc47d109e20f441f87e116ea0cdc4aa8bda866f07e43a3833706e511f623e884f107a20fc3f08ffd16ea374c55a891b17b511f637890d1109e20f441f87e11ffa374c57d891b158d04267d982b2820b12543248039255a1a52016c9610dc620fc8188ffd107a3e4c23e856106ea00b47ac911d23c6182429586e90a761bf437d81d7041e032c082906115f6247449087090c4e18ec563843f15c21a243c78ca51295041656a806f211a22ec0778cfb1c8e2e4a016c47d06ea258437188490fe620fc8188ffd108215844b189f306a60dc40d08d350a5a14f40168ab503ae032c08280df17b61c24190862706ca10fc2208461092a12341c288bb176204b447941058dc620fc55a9031107a40fc4c3898b173e2e4c5ce8b4b104900b62b0896313e60d4c69a853d0a5a06841b886e3107e3ff441e903f0c8a00b40eb80cb021210fc22088bb091a0e1406f8bcf176201dc08240df907a40fc37883410e521b0c7a0402d8c8a0d4c69a81cf039a14f41b8800b13122e7c37886c70e4e19540168213183a019c07d833914f500b61a9810b021213c416a82d301be094401649f395fa4b6456a49638dc620f47c990d120c22e7a4b0c47d150a158454786d123c60d542ec86090dd2159c45f8a5692ab0ccc8188ffd0dde255239ec509064601d439e8b5102ce1a945b0495583aa1c1c4aa89f3065d11f665183751ba62ad459686e3107a20fc3f08ffd08fa2f6c5ba891b904a07540eb86a502ce032c546447d86ea374c596847d0dc620fc7fe891b06e20684818883d207e1f841a38ab503aa075c0b380cb16ee25c44b0896316be2da25bbc64906662fac18a86cd1b912d86898830b060a08ec173891f81f6107248dc3470ac208349858b7512ca424c563447d965a1b8c41f8ffd107a1f842b085d9156a0d6c1ba8b7b092a11f448d8afd17b620940c48e4503ae075435280ef0196059c0ab8a8d01e1246e371883f206220f481f90d115f62bc448f891b16bf1c1c5a5c70923b2195c32c86a710a12cb655a8375154a213c86d883d107e1a943f08ffd03aa075c0b380cb151a29da584c83d107e1f847fe8ae9a0621e1a55ac6f10dde2f6a54fc78715492a6688c8b9e951f2a148b28aa6951b192434549f3852227ca320d0fb060907c64d082b28133426c6aa82e7013202343ca40f7981208c407b409383ee12540f8809323ed18d631a864094f7038c65d4a418d6200e417f8a1b81d63eca50ac45f001527ce7fe903103ae1c240658cd6935f12346b049ad9f661ac243bc5a30c9e3efa31ec63d052e0ad21eec16d07b91cc606c8cb089d710cc15b43758e622e2c2758bc306ea45945df473189d62f0c3788375177e1cc4574887703f22a64371883d107e1f847fe90311ba62f040ea81d7209e1c240b38b6101961a94313868b86661a2a43bc73115d20d249858b608e630dd45df89af09d713ac57489ad19462e2a345cbeb060913ae1ba8bbf09d62e2c1ab868b15320654860813b165a06b445d468b89d606941ba860889d71d040d086d11bae0d4439888770a7e32621bac3750e7e13ac5c5874b06e913ae27589f317810dd61ba8ae90d1622ec4c2c1ff16261274296857d09d23f82345c37515d21a2c10081fb17162a6496c8f5917851a2e9248ba7023e1a2c54c8d2f00ee095c6c99307020e3a9401d8e6500824214716468b86ea1a2c5744375930a))) (q (ReplayFast.packedGroup 6 0x224c7fe88392112075c37280cb0bca329421f8b1b07fa3f2c60640cf8de21b1c32a86570cb21a3c2f286e5062621c43538851210d025e0168b9f005a2a1481e8ad480ab025c45c802d11e22a3c04b8883117223c400e802d109e20fc7fe8321082a4b640eb90eb16ea032c45d810b00aa191c19c923f1a661fea02ac84f107e3ff40eb80cf019607540b4816d25b22dd44e889cd10824224818883d0fc215443a68bdb156a209435387090c4e106c5f5882b09a633fc62385e1043601548b848f191e22a8a04bc8b9110600b45cf802d1736213c41f883d207e450c363801d03420d4c378872700ce195404b81f3263603bc08d88bb1726112c8344097805a0d4c0d08a91039a2e6c4c68a85042607948f2841d163603743c78b810936025c0aa48b9910600b43044883805a083c45c8883124227cc52b492180de22ec0588d371545220e4418b9a917324fc45c802d041e4474490802d0a3a34dc552493f917222ec0168a851736007475f8f48917322e4016820f00de248652b8af9003a2be4371883f20623ff441e85510642075c88e91e315f61ba4384841b18e620aa48ec33f0ef5225644a8fbc918323041ba491b823642c47ae48f3a26e27ca478d2d917b122e6016931515a9226e1a08bef103322442b5cffd0fc62ba22b4c0e3056514760ed820b082510a63418428866f1b3418a411d8d820ac206fd2850561024e0bd893e805b00b408e80df06ea0cdc06f8375005a047490f8092866f06540fc834903e603bc898904b243e48cc08d88bb0e96002c5e5846701863dec1ff84e7175e0c646da824b1032226c59d411d9ba600b428e811d01be0dd419b88bb01a6075c3cb8ffd0b9220fc88a8af8866f04743928569066e2f5a2b4c02d04061bc406f83750ad243447388ae119de1b1c2378ac724420cf498545698de22be41a286c7195e457c44886a51ffa1f8c8188a0d065a1c24171829116e2189c19985c6823b00b406f8375023a1464103874b0af24b5c295852d090a110c2b58bce823b047445d80df06ea15a45aa8bd88ad31d042b480df16aa0dd208ec02d04063e1408e8bdb17b22dd4427883d107e1f844aa411d823a00b21d7c3af03ad226e401911a90eb190c2fc86948f3f03bc7c9908c8e8f1ea43be8134805b374c01646d98b9225d21bbc471048900b61bb802d04021d2c9194641866619021bbc37714ae2a9453b854f09e22a9a1bbc0df06ea0ddc016874b0e7a22ec06981d70f2e172436c8ac68e7b1d2c1048eb286ef0ddc016872b8e962afa1bbc0df06ea00b41bb80df06ea22ec069802d0e960ccc0748f571bf50dde3a590e504121274929852b1d56340c1bb89c717611b560878f9b05a5024e5aa88ba805b024c01686d51ba6272c5528bdb156a0cdc37186c7069220f4420903f10721c9c5bd865512e222ec19984cb0e7a2cf236ac02d0e82431c1a58c0312e119060fe8064873b33d484d8d55052a0b9c9384093805a374c5eb402d812600b406f83750bb20b8445d8741073a2a9c8688b7b14ad0e761ad86e3107a20fc3f0895516ea03c451d931b12c9024e01685d901be0dd40498567161229dc19e8c0281271bbc2a8835b0dc620f441f8ffd2062075c384841b105634b41ce8c92805b19043a08bd901260d24016930b16e100b6551874117b20d2437789c90e02037c1ba81fd06d622ec5b890eb0f2e1e6c3d0903f2112222c8ec904f0caa1a940168ca716c22cec0b3922e8c83037c3208af90692300c5b846418dde0dd4320879710fe2dc40eb87090666032c2118627056e34cc7964641a07e32bc5ec8569a5de2dc2297c79b211248ba265cd55213632940c1842c81bf037c2658519040e158a265c0df25d6037c10082091176132c3a58f5b092215141ad8451181e03c432480490d22102432a852f15c22bc42358f348a5f1bc41a285c90e561e5c43f8891112e1f8c3d59211153d132e06f82091176328c248874b16b63d6c2728bb108a23cd4235920b179d037e6518415003a2f6406f84cb0d8e14bc2b4806515f1171e1829153056915a62b486c70e8e2f5c1a2915f195e1a944488ffd0fc6283417186408a5f07e41018af9117614bc4324569a15e07e41018af911764b74297c0ef01f20f345e544f1868a042665785c911221e5c43f87e30f0d037e06f84cb082a00746518bd900ca024a06fc4cb082a00746518bd90de213c43a380df16e2192445d8415003a2a8c016848d194e2cec19180751dda3c3c6db812b1b36212c71c402d97ae04246aa8231260200b2278c4cb082a00746518bd9245a024a265c415003a0ccc5b840498d2a10e4024843e88a30d6c1cec33301e10dce17187e4845f059c36a410991762a8c5d78077167602b41918db681ef0a4466b409381262a8a06fc20903fa2a8c5ec8093a07a2be2016c30b06020b8c35282f5209e21fc44487e10f3e0cbc6a481d68053189c45c401d805a0dcc0ca801d06ea03dc03381090676037c1ab86d10f66024c45d91e306e230b4337853f0df6002c663889b0f62304c48983190052094c31a907d1dfa3bec773823f0c2208bc763409389da024a06fc10900ce065455a837106a604ec45d80df16e904260338fb111e503de0168373032a0dd432480f706ae1b443d991e306e219bc29f800b11361ec4489831901c608ec83f40f7873a0dd401683730212) (q (ReplayFast.packedGroup 6 0xb5c5b486a51f86059c0d7817300d62d746aa8b2a96d30c8446c8631025a17825afd16f0fd929b62238b5f16160d6c41a8a5d167a1bbc8ac898b1f261f8418f909103be0cb45068a6d01de061414882e3006a092c84d85fd8d9a0b4433f85fc96bf2c2c5af4b61934a0b525afc44703fe27e48b7880106a62a7c55089cb000212440118b5f152d272e06989ca96bf23fc481835b223611ac53680cf06761ff462d4b5b81962a4a5a5d07115592cf619f8a5c8e6b0b0c09a444f89e61b3422744478712144439a8543088e05fc60d9032888f1cfc1ad88350e7e051c00584470cde0d644614b2da2b20cfc44088d91f262c8e09181e094bf297c79b4b0b954a2fba44ac89515cd262e8b7833f13151b7e41c92350c1a1b7a578c8850f364522307c60f03a92ba6352907515c91b2e3659054888f0d64337927725fe111a570c2ef05e23f0a55ac6bf24092a9e35289c6954b40fc8ac4aa3840a357212fc18104bd272e46c8467139514c636885308d73150c28886bd10f2453c0c081790b221ae429f8912953f046c338848522652a6617186c30069220619f916f11012a4e7fe9031260a0e4a547c3531e4d2a3647285a294c7123453190428ab712547d2451f8ab61b4c28f4a77808a4a0c1594a63881a0fec1cc848d02ee491a50dc3ff1435195e1a9810b23ca472c67a459f8b1e167c32b49cd8c862732014c6ef03ae0cb40148708942b0e041c18a1489ef139c27b89c71521297e2b98f2e94af0ad417d82b2946f28dc45d4a418d4a3e7251bcb55003922de24a88b69437118c6da45fd9d86269416385fc93e705f412f49d186aa3dfc89882cc939b08f415949cb8d4a109a4e4c6a520f10e861d084c6938f14b453149ad86561f8c4c549a1a2aa075a4c5c7ed06bd261e22c800a92eb0e7c263402387f6008c83a4957870a255a3f3c4a10fcd211624e8844889b13fc231844c92c314644b049658072122c4d640c38a3206540fd835323de3074898811b0016030a4b1c54500a9258624e8b0b0aed16c60059272878f31ec43f408d8c92151424881990a3215646528d55194e17ec2fa92ad011a16c41e384390a6a102c3b984f888f319c423c495787fa10e2063c3530342285c2f6896112ae07d43d8838f023608ec21d80c70561255e1a981a1142e17b44b087b112ad25861a98a170a5a079439082d505a61aec64b49578a820e3c38888ec855b14b429f82ac9107220c181463d8672285c21d923f0c7a08f42d186d311e125567279032929741ec7b781d6927f0c54177835c87b712cc1ed492181de116a32bc9a50706471400546178cae196430b48f3870e3cb2478c19511df0d4c18a831905ce09443ca48ed82f622e21b9cd3f026e1bc41b98d6a91730ce411d830a913706c4097930290ab10f421f839b10a916c62a285b09107373c180447988f235d240cc9a3112120260d98b028fcb0d4c69a47df97ba45ac556477fa01240323bed23909711cd639f88048e671bd450b81990da230d46168f7f026e0b342c786748ccf0ce450b86f50da230d41aa8f7f059a17b44ab461f8cda17722f4cf93212115be27f8fa8812f3ff43f180968a3b139c27b923a897f11cc06984be899705ec97944358da20d5c21a44478e6a1ccc27b92b0859b19dc0058666812f40c404b41ef9ffa1f8c81881ee83db14b40f6422b84561dfa10dc919065d07be1188097941a28dc0ea405589223822024c055201e025c0248055005a086c10581ef14ae147455282cd2201086e04b804900aa12740f78a57154e086c552874515960b3627384e9154e295c1a186f120e21f9418f82e30fbd086e1a188191fd507be0248321012e00b447940cf8496329484d85f50bf60ba42d182971381025e02a80cf03de23bc4768745012e29da0f7c055019e1d14380821b13a6273c0f7421ba5b201220f7c097063904d634785730d19033e02480cf154e226c55240cf8092033c96c8bda819f01241908055036622ec1a992d9156a2dd4067837521d61e5c7fe87a10fc21fb444583650e120b5c3138b3f04963124653930717d60c42067c05500924b640d988bb156a0c845ba8353082a12441b88649179e154c067813503de2cfc03a82d706ca1fbc41c908918aa13742f041ef8c92092c2ff8c491b364ab42659085087a0b5430f82cc826b154c6528b3f00ea0b5c1b28e771b5e33a478187eb1b3620ac42584471c6d033e5ba89d1139a17940678ca5167d033e190807505ae17a41b287eb0fda1fbc81890890e12413c2f086a710a2134c37640978c8e0d4c0d08559142e0ce432985cd0c7e14dc0f780cf233901260168055201e2e7c0248096819f44942ea856f0bad01260d988bb005a2a14067913d170201dc3a285470de20d4c36380670c8e01241ba90eb01a611c43cb879b0f3a40fc41c90890efa1c9c3a781350caa2a4c58d4049970212441b880490d222e4c1fe8655076a11ac86740cf8de206cc45d8353173a033c1918b1b0496426c171821b0f2e21fc87581d70e12019c1ba80cb0c4e32946aa8491246d086e37887e1207e0cbc40491d8819f2e7437881b311761b1c2878067019e43ac3cb879b0f4240fc41c90891116476437287090caa17943138ca50d1e2c6c24b874f1701033e0d988bb00ce2e7437886c70aaa143c4c5898706ea151424883710c922e4c06787271122) (ReplayFast.packedGroup 6 0x106425a41f18d5a0cfc877893510fe0b8c7c9871506290416324810501c207c21efd00f0c0e061c36285e907bd1b16303909d030e27e40d9887a8d5f31ec52945e9840a146453386068b5f22248a588e687bf146450381fb14cd061e80785af0bd20c7416b81870c0e140402a89e313ce2d141188d37155a1614653808d169a01ac5db80010bca0e1c23890eb0fb60f7a2f4d00f0b5e061c19f891d17ca034c07780f900020f345ea40f3863e03cc1b28de70fd916be30385e9030d03ce356831f11ba1404356900b02e212841b286af0fd61fb436486c51eee40c425a80f30dda16bc41848dd863e17bc8d083648bd31ab487789f111b221fc09185e8831705bc190818a830f403c0c347ef8c6a10e20c5d01509ba24e20c3c18703162c0c4f389e311590dee0b3806b0385062e0c386070d5a14041bd904f11b2222406580d32296062c56646af9fbe1b821bdc51903f6158c00081af81a623620c3c60710f6181c0d789e1155a061c1a98a6c835f1404356909d21de236444480cb01a6452c53e818b800212d424886492159061e190816f0a0244e41b284dd030e062c3f687ef12723ff47bb908922fe1abc0ec875f035e0f4c1bd487b94ba4274581460780aa0d6c02486071176432424e84d9139e21ec57e4607a01e237402a8bdb16ea181c1ba8a6f21d62f3c3cb84850ce23e4c5a9909107fa2482303c0550092274c4e78491011a2cfc18f82d71de2181c48e48dda01e015402489cf13a622b457e41eda1de281202dc1ed1141015602a8aaf00b51b7e64086b9832a0d4c23e44d1a42a093203ec5110719016e02a807d0a22150c1ad874521a6201435c88dc80ab01548d784d100aa4a347ca805b093a1cfc4fb92d91491134602a91af00aa3e5424e84d100aa104c946805b0dbe4b6439f8a0689a33aec02d900f09a1250e2338fa2925f26fc5f1487b8b3e2c422adc0d90ab507de0fb89608be3169c2f8482788ce209a2cfc3810b3d0b2e10382ca895b0d4c43d42a38b7612b2116c2a304591cb610490cc89a714544f9440f8902103a0aec6eb0686317444890310e124bec2ab86c71ea2134c405841b0e5a225c3d581e102463ff40ea803101664c440ae8c1f1a75149e285913a895f149c25745918b223a42455c3c91a5d18ce39c8632910326fc61544b78a0612da435c74119691efe1a28f6089a32c2c26889f88dbf27dc20989e88bfb4c34435444792b2355c09388aa80b701547ca85110ac6125c97a844700aa016c946873f0dbe0c842fe8aac8dbf111c02a805b251a1cfc5a58623a5b2133689b8b02888f015408f805b0a22158c9468f950d0e150c24b89b9063a05cc242800b0d0206842a1851106a63074461847d1ba2045c53b91bd057647420b9c5430a220adc15880c11e31016e02d8055235d016e02a805b08264a347ca84970e7e111c96c8b5f02e5111e5858a5c80b701549468f950a22158c242873f1616047c268800113962a8202ac5430dbe250c55181fb00aa1b1c223910f0d4a1afc35b84cd118e28141a189c50de221947b0831f01de1f8c508805b065a092c3df44cd8dbe150c88786a5088e015436388810c460c7c4978971194a179488284cd145524be36385c9242621943cb8b3701de43ac1e68b308c4722043118054915f1b4c22748818dbe150c88786a5088e015436381fb20e22fbc18f8893157625c441c8b35194a2b942f2850b0db9111e58580558dbe07ec5518943088e150c288805513c62924581910f02fe1a9435f86b7049a0e1419f805b206601ac7c089c5063e2d1459a8bb71c96142c44081e10f4e20e44018971194a17947f186dc910303bc07c8c4f17a9015636f81fb1546250c22385430a22443c0bf86a50d7e1adc457831f00aa281c509819922b2165c46c8881166a132c5a980b70062348420a8fcc80ab111c36f8943154607ec2a1910f0d4a1afc35b88af063e2cb42a1910f0d7e1a940bf8511125e2af4377915911b2066459a84cb0fc2032c6908acd0c9201545f58ca508161dcc6b548af915e262c497831311b217940698acd00b60004498c649026922be4c58a068dbf0d6c49886df16c220d496c85fd8d8e296c3789071068246d47b088af10ca0c7c0c287e305c603bc535832d006a426c12582910bf92d8636f893125b22ce2306c50f107242245a8860d245d2ce647b88fb20e20c7c535897116570d4c06746df9262111c55686df1a6e2c0a36fc931088e07fc5248aad06420d6c1a98a6d06ca1fb43f78ffd0dbe43ac3da4a6d93ce278c16b8971019e2d1236fca490642422436f8a6d0bca2d14652831c95e30fec17e907494db150c28884c1187248ba311c34318ca40441af81670fde188c7e14931888e0d6c5368b2b04164b6428783210a8614441ad86ef1a6e45648b78af1125e24c43f6878d0dbe0d941af85e5067a2ce43da8acd019e2af4260827915ce06dc0df84d318f62bda59cc92f0a86144455a802315ce130455e824b051a426c0a182e916c12cae0ff92d909a3143c190835b16be0d941af833d153e002c0d086ef22b245bc438878d16561ed459c88cf147a288c63d80cf09a613448b98a1296730c841b282d7139605cc59c8ca716dd2cae8ac87e10dde0c841af833d0a86144455a802302e6233c51a84c114264784125909b0d9a344c4e04173a2de1e34438832106ca)))) (q (q (ReplayFast.packedGroup 6 0x1b443d98ff511de10d417382e9001a094c09c91e301e61ba429f822b20fa287c0fa88bb057616ca09cc359032a1b443d983cb001623bc0bd8c2d0e6604dc82f8711117103ce616843504a60d640ca86d10f660f2c00588ef02f600347fa82e905ce00d48f186e90a7e08ac83e81f5057604e42d9896716d625c466381c10aa603ca2d9c4a1001600d42c889cd0196075c3cb87a1111643bc5e88c7b178904e6077800b16e22cec5e58591139a0b5c09c8f751efa2eba114c22919f112e63248c94896f02dc01a8b7913b6277c1a981a7148e02645a1831f05ae12e43f684b717ba0ce4776409986a6065404c44b9806a277c4ed836505ae033c5a144b78dde00d47fe903121d643bc383800117b21a941dc442580021a9487c43b98a92443a1bcc231050d08ae37e852b0eb614540bf8a8c83df41e47da40b786b600d4115820f03de02dc0378a4c845708ac05b837914f907be0f7822ba2ca00d405b8a7883df08ac05b8a7d223a07bc526422b806a0d6c10980b714f2213c41f8ffd045622f44fc422b806a0d6c10980b714fa46941158fb10d020cec74a81d7026239ca12ac23106720ac205bc0b722ca09521c6c2530c59095605b80350de22fbc1a0907111220c7c7fe87e3206229a41968231052200a45548339247902de05b81ef223a00d41ad81db041e2aac058806f13f107be01a835b03b6083c2098aa913562ab205bc0b7006a0d6c0f78255041e297439c83391d350956427883f1ffa00d41ad86471f62240c0eb80cb0672285c3f28353039e073415b82b5047608f414b825483df02dc01a8aab1f62296205bc03506b602dc36881ef109e20f441f87e11ffa40c41bc820f14b6235c46a86ef104a22340ea81d70e121a940248b0902ce032c313833d23c6033c295853b1132292c5f584c909ca13a428991a705ae0c6c52889e904a617bc359928b0e26295464586ae86f300d444f41ef806a0d6c3048a58816f00d41ad874d14ba240c47f8aad155606843778825111a213c3528049161220f441f833d0fc23ff481881d503ae13dc38487e5019e059c06586270a5a14fc0e689c717d6132441d8513063609441298795251602361d3912480ab06042a488fc806b0234380831d00aa0d6c01a808d016e136402481ef0a021b1c3a2849d0c8e1a4434a86550bca16d443786dd0d4a138a0f7c37903de0d6c01a808d016e136419c85470e8a12743b386530c8e138c48188ff0df226ca1bcc05506b600d405b84d91b0e012205bc08d0e020c7402a8379117600d405b834303b602341ad8a170672140436387450386194c31f864709c6002c37486a5217222444498f77107212e436e81670bca32448924379806a076c046835b0e8a0de423080b706861c0418e83390ca63a6c3748c5b2172224444b8ffd0f562c8c0eb41c38e8a12141bc4187830e2d5a05bc08d0f22015405b88bb0a0200d40ed808d0a8e1c041ad88cd11a21d1489e8d8706f228d44fc8461090a124428c8a3d14720ffc3f3877f070e1ba40b3903300d63c14400880f1eee0c7419c8424816f02343c880b6820f29bc1ba40b7806a076c046805506b61d1489e837908c21214248800121d629bc3cb879b179e2eb48378f93100614046c383870ade077c550816709b614641dc9032806b00d428c80b7020e023402a8745227a0e344228acb090a12dc2d98add03862b7a2d9c0b7006a1464046838d0e8a2114565848500aa12dc838831f03de023489e8745016e041c02a83390ca634ac19c863f001623cc48a8ab3233a17d465244b7917622a41ba4035816e041c046854706b61d148c284e709d24b643788bef068241c4448831f0fc6292c19582e30069070e378881917dd041e04687450e020d0418e8339151d02ee0838c4b038502de05b808d093a1d1456584e72222015405b808d0b6608140248745093a2b2c27484e7231a151c1ad8a5d112a05bc19084b72346415c3bf83d1157a000401a8c0f05de394205bc08d0f2202dc05d8a07119e234c45640bb817602da267d0a112de4ae220cc0a31aa902ee02a808d017614643a2913d071a2824565800115ce1214069838715ee0f7e43e81d6816f02dc0f7c455011902ee8bc8afc816f023419c805500921d1489e84e3181e1a9400080b7044a27e205bcb4901a6252c54b408d80aa0d6c05b85550d8e02340ae834303de136402484a1175223e447a80ba83df02dc046834302ba1b1c2aa81ef09420f7c46288c901750f7e05b808d07be061e363818687bf2d5c05b4187830e1efa0f7c0b7011a0574363805511761efc90988651ffa2f3407790eb0ce223020c3d24f10c9023605b86c700aa07bc1ef851908322bec2808199011a4adc1028a3f15da40148738abb02ce2b9418f8186811b07bc20c8055125a24ac1ef80b7140a2fbc8388891063a0c7c7fe8abb21d6023457644cd9262158a20cc0c307bf07bc05b83df25b2296a1efc1ef016e0f7c1908b3887bf07bc05b872525b22d2a0f7c3df016e030c838831f184e015455b8bef068222440f78ac687bf02dc02a8c270091061e2f790e3201902de0c380b7099a106480783de899b10640ed80b7099e0c8480784cc899f02dc8078aac8833403c05b8187101229221efca49040a133a05bc1870c0e0f7c28086ad201605c42ab833f21de27c497688d9138a222405b831f2296) (q (ReplayFast.packedGroup 6 0x213c41f8ffd03ae032c0c680b7033200041aa86d10632094c7fa82e9186a0264427883f1ffa075c0659031107a1f8400691e30dd222fc5f586270e1224b43aa418d8dea199c2c789d0816314ac8874029800202dc6168099001a00d41ad8211000200a458282e5082644744b840298132003401a835b04220004283818d016224cc18f802903e10636006803506b608440008099109e20fc81880b7235e00a451b81ed111a06b455d402986aa0ce41ae40018132213c41f8ffd107a1f847c980b70002095401490d1067e075c0ea902f212200c40598167031a063c16e851d1ad60b8c19583290de6086414989770eb90b7604c8255016243445118029813245940008231016e16ac04c884f107a095401a800d000220fc7fe87e1206208c419f802901620d6c10883431491095604c916505ba02648b280010132213c4208803107e3ff400680b7006a0d6c0eb81d51aaa329420c80cb02ce01ac04e85e515ce05745038a3716da2d542508af715de0d7c2a68651199d000604c916500020264427883d1f260dcc18f833f03be063c0c681e110921fcc41f8ffd129a253c05881d703aa0d84018825486e70264709800186e60264006835b072a04dc04c9165016e191c0cc8339063e2abc04c884f107e3ff400681d703aa06b40658167140e48fc0758fb300721fec0004373813245941b983eb063e0cfc04c884f107a20fc8188ffd0fc2132c5a243eb8132384c1b9c099001a0e5418f8372872b459455e4373806a0d6c3a680991a2a45941afc00d0132213c41f90311ffa20f42a880b71606075c0ea86ef104a22340b3870910561a9457e841b0a2a41e457742e5801a27f216ec00d1599095605987d105b907c61ad8211082628420c3d2730839057628a89552211026601a82e5013209540f880b7030e02740ae872506b60dcc2e4851d0f2e43ea172c0b703e218ec0c3415d82ba35544b8418783e2026412a800d006a0d6c10882e5068600d40c38a1e8687285c19c8231194a3a6c34485f50cfe17ec91e89bf0442368a172c035030e0faa132c0d71e3d07c604c825506861b1c2aa80b7006a099455781f1063e25144a38a19167509960ae803523262d0212ac099016e09943788bef068222447fe87e306560b8c12a8d6b21f6147212ac035001a0264378834117de22443f1832d052240c47fe8265140643ac2658aeb15922bfc328825484cb00d40068ab9063e07c6838809983e2447417281f1013202dc01a8a4704ca027401a8d5516f1099601a8a47006a2d0c18f89dd13b21c041ad835f16f2191c5578bd90a020ce469f8f0b1e2627145fe86a904ca3f5476f82c71e290d7e1ad803516860c7c0cc83650fda3ff45578bd90a0207540b380eb1a7e414c5da42e583e2003401a911d16010a3619c870f072a409a0f8c0b7006a15a40f88bdd185a0d548f18b411fea1ba419f831f05c626b20f8c0350ad202dc0cc828d185a0d5436891e30f660c6437d825304560b9419f81f106be0c7c59d42e5867e16ca146c035001a02642b483eb016e06641ad856b049602741468d3f05ca17945ec86ad0a662a6449a456b8ad200d41ad8b43063e34fc2d9835e8ad302dc0cc8099001a00d44928b0114062bfc61683550da2478c55c83190df60c7c129822b15f2166c87b831302ce17bc2b442e5867e02dc25882e5030a40bc2b587a48b671fac3f687e11ffa40c4265456981d62b8a265d0ef0f0d0fae1ad82110826291204cc4cb223a132c50b803513b6277c04c82d716862de46528231067217d42fd83ea8133132c01a835b013234fc006811f042200d45f2877b01f22de4069812517a60ce4000847b1d29132e006803506b6047c1088099082602dc5ee833f185a0d547eb8b408133003401a835b023e084405b8b01185a2c9455c400d801a459404c44bf86a6031c898859e8133003404c80b6818f06541a991e109ce132c89884b7018d03ce3a68a428133069c1a98195006a12dc8989071063e12fc8f0809909ce25b426580c7818e03ca25fc353226200d4507894903821bc45f7834111223ff43f190eb06560cb459782e30522192418882510f2a08ec2b4409986a644c42cf8098896f05d409cc2e7020103ce6a38794818f0d4c0ca817b02ea23c435c80fb0f2a13cc0de8068801b02dc00680f31f6203cc0d38353109e20fc7fe81950272288c46988cf03ae032c50b84b70672031c2f68a13063e3a040f282b70f6208ec4894139909e20fc7fe84b70271031e0ca83532262285c2f683390abe30740fa85390a7e0ab42e686bb134a031a25bd0fb032a0d4c8f084e70996426c17391311a8e10962cf8794827306b41a9913101e62abc427883f1ffa0d6c09b8951167e075c25f80cb0c7a0002079c1a706a6213c41f90311ffa065407983cb185a1b448f1800b0f661ba429f86fb03ea10d412982bb045641f421281ad1176487409c8970884b213c41f8ffd038204e683989cc81e7069c427883f20623ff441e8551006a0d6c3a6813901e6292450981d503ae22343778825063e059c45d87090d4a345428a90791056106c000413986a644c4427883f1ffa167c0ca835323c2139c265909b05ce44c404c8971111a20944898aa716e903ce0d6884f107e3ff42838b4503aa2234170882502ce109400e400d816e065401a835b096e461c1e583590016) (ReplayFast.packedGroup 6 0x1444248854515e22b3c2608ab106761924070823102aa0acc15d8c488ccf40f431d465789221c6433d89be8c7b1b1c81685d08c772a2c5448a4f01e618b63118a8a831701bc1908acf15aa2b44375818a8c470d142f0460781c2258a300cea91cf204cc6c8418b831648722fec5010d5a1df22fbc12b026235922f6c12f1bb517a650589ef098228922f0ca8b1512307c54245d1a21a2b622e1c1fb0a3235ea2dac57709ea1eb22d5c5ab08b9163e2f7858f064629fa2d9d09902ce04fa2d5c45b09ca14a42bb458f97022e1c8db8b848ad714041944569945e28c4375921d22b222ea299c3c90c010f4e0c485091c890f3e1e783d28a47139c452451d88ce11cc5ca43d39e5e370c1e98f2884c714741318522870700044c7438187020e0c4c3451d8a3a3772291ce33024a3be228ecdff02563832131c131024638ea004c0091b5637fc0978ef884bb09741318eda80070b6c3e787cb1f3e3eb400144cb862e132c6d544f782924982265c4cb1df113c635a82cc84bb098c12e8ec689db14ac7ec44df8a5647e21eac52d0f250f3e1e78f2b07aa37021e7c3cf07a2371212ec25d1b55132e0948e328013132c00444d399ca07d2265c133025a383223ec31b08271b344d243178826370c0958d7680ff36b418b402b805601fa02dc1fb00b500266b681310011107e272845e88331f4c16f426384c609ac12c8da0875b0f241d644138266049c71d4281943a3c5a0a5c0610502052a001c5d100063d120a5c03d0296107a1f5c5c3241d0e5601e8d0480b7065402d4373999a043c338885b0a5213948c2436593de29fc03c8a6086c3059c2db433f867e0d841a08abd140e01d459e436180f6293a19fc33f00f60d14545435f868a0cfc5c8435d8f6a0d141a08ad086872a6c81e8aec86570bec17c8c5686531b1c37584de864301bc56c42e5a1362c5a16ecf711a190b5e250875f12ae148a150d0bb0bf6214a13ec6ad1509095646c86ad000213c456a41cf8a32073a11fc00111b22e920f8c001174a28c40d78b9083db093428885431dad073e0ca91ba835b000446c8ad8833700044ff80d315a1065e24e81a883271b4c150418d9dc2486a0c5c81f09a9036606c8bf30326065c398418789a6298a09fc6eb1f860e4c3528cc3110904de5378b1881ef1d2c40240f38b92456203dc0b7141601ec51240b780ee01d458a4099819603da046c74b21a50146240844f1995013e63d8a80806b0d4c0ca90490dbd00361a69003023649f2003c0d3162d000600081a50642013c0068de922d643a419e804902ce152c00386f50d7a17da003c00100a20624006884f108242242f0832110921fcc1b2883f1ffa075c096835b006a06940ed820f00de490c0038a22801b0234006405180a2023688e804f806a00040d2835b009e083c190800706763a02028c04f000e000496c8acc809f00040d2803506b61824027884f108220e41ad80350002001c028813706b606943f281cf06a6068432b91e12262084c361859f08fa315411b813e80a30d6c01a8001000e0c84079404f86b600d400081a50c1200360038001006a4b645bc4007800e0ce401a8001034a0d6c006820f06423a02014c00b0ce900360038001034a00d41ad86470fca14fc19c82ad0f160032003c0b7109e21243f9883f1ffa000419081a5006a0d6c00380290cde0d548f18609118614ac29f820f1a6e44a40ea81d706ca24b402481670196033c7268abb0f1e0b5c5728a050936245c8e64029800e1b4405b884f108220e441f90311ffa20f43f080010a1e0c840d2909d1bd2012419e866f23c6230c29586e90a7e014401487090c4e07540eb8167019613247268beb06fe0c6c129907d139a0e9c15d841c800f000419080070c46000496c8353000e02dc42788490fe6000419081a5006a0d6c4f389e30fbe033c1b28049168a29b43c78a49176e022c0c34007806a0d6c3a680b7109e20fc8188ffd107a1f840008321034a427402486ef03aa075c827870902ce032c352862717d6001c1078e8e800f001c2548001064237a419e884f107e3ff40d2803506b606843f2809909ee013c8f0852d039e1ecc351831b0992167c12882530c5a0234013418783421f9404c852d261a1e5205bc001034a00d41ad80b70cde0d548f18609118614ac69b8aff1252135c06780491572062c2748185033a2264260878d15c6303498681871405062e01a80011a6e069426b804906b6083c1aa835d15720d5436885370a56001c18a893f06320bc417684c904a618b413e40b7806a00040d2835b0e9a4b6469b8bdd13b6277c58084d703421f941a98099009214b40678b43016e139c2608bb5261a11f43ca808b042502de00092d9006a276c4ef8d3716020d4c0678b4306b606943f281cf0a5a135c02480990342001c19080b70d4a0c4c2f78bb50bfa1d8a05bc3531e2e068418a88ef05de0bb4264804304dd02660cd81cd1521014635286b70d7e1b8486d82cd0d8631da027c001034a00d41ad852b0a7e2a44014c001064213a40c2884320ed0036352818b0091000600080b70132213c014883f1ffa075c06581d502ce003488e819906aa1b4418c82531fea0ba417382e3186a20f43f0835b0676478c37486fd04560cbc02782910cde13b4169835d0b46050c939823f00a1003600080b706aa3fd417481990132))) (q (ReplayFast.packedGroup 6 0x192457880ad014e4214118806100c6338400d8a8b14620a245cc850f08d60c44429833d0bca025c400917c8037000c2a185111f022bc4053805f00c63e0c361806100362ad457086cd0da60c442d1833d08161ca421f8b5b1121013e377870100921284280921d10fe222481f914b102a2a2c47188e10bc20ca48ec833d0bca19540d980cf153e02b454184b9009d06b63a58deb03371bbc09f8989131a22b209fc1fb0a3216bc90e406f8e7e01bc3a581ad034a1c0456d863d0092150c0cd8511000612747ca81431f022444486850f0676456481f8c5d23b20cf432a80cf083a2ac40bc8323027d01be0d6850f034a1d2c0cd800300d6062403784d723ea15c42b681430092059c4be822d0c0e306c0508b2106461bbc0db92030725181e001874b13363e0457084150512130459080670c0e036c29e8dad02ca49c2116c1ad000601ac0d284d70092143c0c491f502ce3f0c352819b0e9601bc3808143093a1b1c3758f511fe60ec419e887f0bca40fc8ec86550d1e188c11682d28c47192419d41ad83361c043a58003035a293c56d809f256e0814551818a835b066c3a584d9151603cc54587010c45066e3a587010006066c0d2820b035a2b6c31e80490a22150c7c08f950ac6125c344832b07cf214c05641ad8a1e0694035818909ae47d402481670a22150c7ca824d11ca158c1f3419b8e961c0400185590eba24344888a4f15b614640cc87630952150c5708f81235e443c2b986a50d6e437419e8311067606b42ef80cb03361d5442a909b19351d8e3a5875d15b61bac52785190e02160c39287070a020ca443f85e5207e476432a874b067606b4266819a8ebb1d2c380833b0dde1d8c545899b03321d745cf854315c246bc887817f22b215cc35286b70d7e09341c98f9303e20e6444290010c922e1c41c850b0dba26948ed475d8e021ab40f884910a8a1d723b1c74b01e61b1c3b1915f0d5a22ec1ba876781a609523b1c6c70a8a19248af86c70d5a22ec12a92130196333c5c9475f8a0605bc0d8475d8a0231f2399c00112fd1c960008ad48e3300044ff471580022b3a388c001144907b60f6802d1ff617f2387c4d714f9073e0b381ce83db14642a1817f11ca07b237cd03d14091bce8d7802c8dbf01bc558428985121ed2364c50302de47d2333cd851cee09cc72c463b8de220da315ca310b670d144ff4521868a293a227c34514b510ae0d98ad8833f499c0cf428995e22e1a133c2ef213509961a991e082730e7c028400380021cfc3a5874504ca04e400185c31516099c0248ebb172228c40698a8b0a860cac2888ba50dde07c44e58a930d4a2e643c68fc30ea2059c0c0922f16421f0415042678e8a1cfc3a584d71749000e13285c30d921d143a5873f000204e431d866704ca3aec19d842b08c2125c2b986810d12150c1958511089e0a242f4807b01a614846c28d7f1b1a359c6c7862b04da099c0018d82889f2df46aa84c1162d10ae2a185111d7612a43758559034216cc8ac903f23b2317432a833d137e1b7c06989cb21d62a4c46c842b0f1a1a943138fc30d1e059c17785bd0bae48bc893831522622404777844f16311b7e4df850f0a8614444588d55141617a4191930d027e05e448f45b38a1e289c6aa8b17064601d42d946c98e8a1d2c39f8001027218ec333826515021b1675d89ef01a61bac549889118ba0cf475d89ef13961abe54f8a828ccf1bac024858f0bfa487424b816f11122a0453f914b09a918ee09c826500021d2c3a28b8f0b862a2431d80491d7628bc069860d8676075c3cd8d55163e0c8c306463b82721d143a58001171e0994127ca8902de1bc4250877f03aa2e143cb8c7b1ebe2e5a09cc26500021cfc3a587450ee2195c1278ba51516135c0248511151615145788b8709822c8412f899b0676036c09c424f84ca1d1439f874b0ee21244000863b0b1e2bc455a8491067619240d08666827331241278027225604e206dc40d01b6258a333c511095215648ac903f23b219543478d5512b9163e37580490a021ab42fe921d065222242f2914b096a0e141fa858f02de29fc8b38a608c771dc42a28a890c5a01242888af1170a130458f8d55067518b654482d78a8a12440b785550676192437881d50f361e8441082d684cb000439f874b0e8a18ec132862d174a2b6c5c884d9146229bc8758b990f361e84410888b0cce2e7c0bf86ef0725199e356905120f60e147e08b868c5b099431685190d6518b631685190d5d18b628c899515b22e3c26c8a2f14de43ac5cb879b090a19c4819882102ce05fc0bd8175173a22048068b8484cb09945d28adb1516135c28780490a22150c03391591f2642340778d5516420c8c2609067170e059c24b8fc31f2a1a94105916d047d0996351862d0cce14442a18a4f0a1e2444486833b1aaa2ac419184c1159e125c9868f95027e082c0bc808b04c918b6024863d0c5a293a351c6c70ba22a2231dc0010e7e1d2c3a2863b0a321a8c5d286a90d662e7a354c5010d5a1aa480546a38e8a1d2c39f80010c76146435186b382fe40ca351c63b0a321a8c357c6b30d5e2b52359c5190d523eaa357c5fd0d53059c81946a38d8e4adc56c8a2f0807484c4328403172d18ee248863b0d462e9456d84d700923e541058ba5067603848ac879f02a91a8e31d84910c7a01247ca820b0cce) (q (ReplayFast.packedGroup 6 0x28b426b8b9b031226444c791e306aa14ec33780cf163a30341fb878d01de03e444c841f17290f9e2468b8487733c9458f43a38d4a0ee42c443a182fe062a1aec1db26290d3e86d83398d4a1ab419c434382ce05fc87b802c86730ee40164329911a1bca02ac6a50d5a015401642fd80ee0bf218ec51307410bf623a852685df223401642d799ce213a13ec2fb05f20bb44bc42558cde0d3c46181ec84131afc2a4818b07460bbc685906c83db1d043378443069e3d1c5d5852b0a45065e42c8e650faa0bb434b8e7e831b144c4ba418b8a92300209fc797103a21fc25a870b0846075a082c19902f6026c0e34097870e118c7514003a01e000a02dc19b2065013e0d4802c809b13fc6444003812e000c026804f00b60ccc4e1802d063a2114387405b809e01340008003174a016c5cf84d7108a2a2a02dc003032d013e0268003009e08244e1802d020a09f4027c04d009e000c02d813f108a000c0cb8048827f1bac00084b10bfa1ab490e816f21ba22248a5818d040a04fc929818a831b000454084d514fe4a64290405b809a0004001805b032e2e7202dc04d000600044228a89130a18f2026c04d00b60ccc511805b06660134001818d11764a345dd820103da03cc4fe41ed8df227da0c6c04d00b60ccc0c685fd02ce05bc5f489ec831b09f402dc001009a013c0018a31144e28bc02d88bb000606a423085430a221bac363804f144e121424b8a290e220ffc1da850b219e19540c685e91416443c2f786a50761063600181a9092e150c288804f114a453c35282fd076209342f292bc80b7000451786eb09424874356887f111240fc8a591d920f61954512847f18f628a2026c05b0006063494682011776047c027833301d20b5c0f680d3009e000c02641ed823e03a40f6804d9c16013446c41ed848e29cc81e8b66809b06a435286db0ea23f0c0268e1c831b013c08f800304aa016c19980e9005a0b5c10381ed01a629c41e4818c83db2d9c10381ec84ab012402d833304aa1c3c13e42d780b609f6199831c84ab016c016825500b60d6c199831d0dd61ab43838889229613540788a7084ab016c19a804f06ea09545e484d715390956027837504aa076c363804f06861ab48af4255809e0dd402d804f04aa294c26b8aec84ab0ccc0018201063a0416356908121b9016e0828003023e013c000805b172209545048adb14de070c5cc42558006013c5c88255173e06a494681fb15b629bc7c54255974a1ab40278b9101a608fa0cdc1bd1835016e1948105000609f402d40bb8a3240ca02dc04f020a000412a81a50672016c0cd876680b7034c3c0835d0006013c02d80bb0b863dd470a4255809e041400180010672034c0d282d704aa000c027805b03f6170c7ba8dfa85af0b5c1aec6d915b10ce65c783750de2307c09f835c84fb013c0d48519092e05fc2db9032820b00040828a8b009e2a0406986f1023e000c8758797207e17248968a4f067a09f4544833901d230c463d86ae84fb013c54090eb0f2e172452780d311b21b1413e4105820a0ca619c824f8002019a082c11f00060414105928d00920a8412742e58bce18a2082c001000604141728ba5054206a44e58f8a85cb0414000800305ca0ca415081a908c2150c377848507ce01dc06988d9152620043c6852687cf272c5bf4329823e013c0018b8501a621b403b847121d601243cd85110a861834401908918364c1c29382fd1c3d0b9616b867305410b5e37890eb0f2e40fc85c833d0342246c144846718f6125c6a941058002047c0278003171e135c02485110a864564570903f00c60cf4172831121360c8c03a825111b636f2027c003009e1464402404f8006013c24981a9249a08247ad81050672218a150c4d700910a260008b9684cb000456c4105867600e47d98104849f000431e8ba4845b1a9411241f1834209920d6c1890d91013e02792eb01ee1444228404f809e025e19c8454809f013c0019181100a4174105404f8002000c24881a90092013c5d284d71515013e0008003092206a40248fcf041618b400181a90676013c2c7406fa3da4722031d12d1721006e0318ce0800700043a5801b0e8a1cfc0d6822d03e23aec5d2806f012e2e3c5178ae10a8614440018f8109521b1c2ac833b0de243ac3cb81a1207e44b41448726845b07c43a5801b0e8a06b439f8ba5009208b41278b8e845b06b4024801b0e8a1d2c0d68a890e7e0b5c5d241f180361d143a581ad0e7e1a8c5d241ad8e96006c3a281ad132a266445641ad8e96006c39f8745174a1b1c56c84d9145e06b43a5801b0e8a2b6426c8a2f0e7e2e9436c8b8e835b1cfc3a5874508062e92037cae10a8614440018f8115e2029c0308de4803701bc0d6873f0e021d2c001833b009e14442a18ebb1f02006c195822d133626745c88a3103e2272c0d086a517323f0c3a88c6102720a84056422d80061d2c037873f035a1c0419d804f1d76006c04b8ae10a8614447c084a90dde156436381a1045a0ca43938c5d0513195419e828886531c043a58891207e40c454980d30ad10a264df8311062a44c403085df0d9a029405387551ac108b636385430a223e0475d87331302456481f872718ba195419e80cf1a0a192c20e40978a860cac28880031f02125c34483e680371cfc57085430a22000c7c0874b0dde01ac20a84910cae) (ReplayFast.packedGroup 6 0x69c002c001017a03b402a8a8b000a000c10786ef0dc620fc81880b30e1103b68b2805500060014868820f017a293c371883f20623de4059c74d02d1001600080ed016602f4002800300aa084c5458a310a120b845c886490e9a05a47584005800202cc07680550dde02f4545850922d645d47578fd105ae2e7c0b386a5017a000c371883d0fc212a431380cb0e9a26744cd8005034203d4590878f170e126c2898af1208a21d402886910f6a2e6432a84210e0503b602a80bd00061d340768213263a000c02a80ed042602f43a680fd0a12159c41f90311ef205a62848fd10b5a159c41f9031107a324c2a891751d5e204c3768169083618bc423819681fb1bbc47088e308aa141c4468a3b21b63abc1708a85067a1a940b38a81209213241d2819e81db459402a80b3017a000c3a680ed0a123f442b3883f20623de43138ffd107a1f8435286ef22d645d402480cb17d612b41a98d0b138d03b600286ef000623844718507111a28ec42782d721b63abc542833d107a20fc31386a502ce12a40d087e5207e3ff40858b2b0a5a271c8ec84c909ce1954346838d05a902ce19d8055817a0ccc02a80b3040603b45118b55077103b60fc820306661bbc86889fd16aa0d3c56140b380aa0d9c1b5833306b61bbc05e80030372083408f80ed12ee25cc53e8acd0a1245d40c48eaf1c8a00c40b480b308a22dbc27780fd164e0f743dc8cf281db1bbc8688a4d120e2424283884f05ae436c8ba883d107e210431386a7207e200c22891d9158a1954302844b0cb21a44346885108c2126c2f2842307ae03b20dcc05506b60ccc07880bd03fa06e453e8a230dc620945aa884116ce200c8448af10a920bf45ae41b980aa07f41b5835b066603c41b386ef22621b1c42782d7107a189c81f91d90caa1a4434684610bca396c4278841107220fc7fe86ef21b6141c36383330b3e0f6413381c1064627b45aa8a7280ab0ca402a40ed80da2b0202ac3330dde02f402a80ed14fa2b348ba850921261b8c0c4837d1d5e0cf441f8e4502d205b481880ef0e1216b435381b9144631445aa8e86837302cc07780cb12e625dc08f845102ae05445b7849b00d613bc07e8b5d05ca11a2076c6ef21a2293448389090a1245ac371917506fa00b441e883f019640fc8188f790c4e28ec35391d9067a181407689fd16aa091c4288549199e196456240ed8c0a16b4484890706b6047c2288ac50cb221444268b270f9e0b7c636405580060ccc5bd86ef03420d246e881f32262412408b811b0b3e223c86d86a50d5a0154016832b22560c7418384c91d8247b424f80ed0b0a06e40e042f988da2e22176c19902ea0b9c414426f84de0be4176895e88d311a45b685c1235111568b289ee84cf1a940d0913100aa2bc410488ef09ce099c81c44518ce21b546664109868a000420f84b10211110e0008ad6886b29e47c88ac8883f307c5cd4403a2624ba418c426784ce41e21fbc00117490f660d0834923c2426c1338c0909ce0b9c17689c7098e16141e5c04312250ee65b383a7867220921becfd112e10d6627e8580856708848ee8872854b4a7c00e4229844608741834171832a1e2207ac231054903ae1be84a3102502f66518003045203ac05e80c980022e8205ec001045203ac651826505660d548f186d103323fd429586e90a7614fc2e782e305ce0bc48878b9d0942264c4ca89971332141c2ab8567107a20fc3f0882b1ffa0cbc05e861303aa075c148829302e205ac06587c50eae063c3b680ef01ea03f40648a2f172e438433b8fe708bd0ace132800315120624283856706ba1db44208a2f01de422460683b8845300041144191895214540bf831d032108a665182b300062e841148b9b0d5a129465182b30006019c5d0835907ee04ec5168991131e43ac1d38b8c8453328c159800306b22e841fb813b145a0f2c5ca81950dde071c5c690eb01a61e7446c88110d4a08a20e3c17f0a2a000c2a483fb20f2130c5c186a5070a142c23583b50e0e071c444806b100e0f62159cca300ce0d6428382b31332265420183cb02760a24517846d0aca20fc7fe90eb171e0e9e0ca835923c610d425b853f0df61bf4129825103ea168c15d85908567141c2b3883f206220f43f084031946019c377921d05ae189c818904f0d4a1bbc7fe8359027607540eb8a3702ce032c28a8cf91132271c6a683a7043a088415943a78796002c0ca835917d630ec1c7823b074e0acc14b928e8807328c001860887ef328c001860901d7000420180eb1946019c1fb86d10332478c1aa87b306320c5429586e904a20bc4173910f109e0b5c86d883d0c4e1ab43f0898d01ae2faa201c0eb1946000c4278841211220e41fb835d104a160c52791e3116a13a428990c1083d03ae1fb8ca300062b5c1ae8ca300ce000c3778991131e1b440cc91e306aa173c0758319062a14ac29f8e4d1706094412982f1221e035c83e8b9b243a21fc44487e122962fac26a864f17190fde651800304220fdc201884f107e40c48f191af0dd2487451b440388060fda20fcacf0e9e2ac2201cca300ce213c41f903123c61ba490e804905ae189c41e87e10dd20d543688ffd03ae226406584e9169d0fde0018ca304222b5c1fb8ca3000630b41aa91af163a3fd45cd82f105da1ab47318e8d04d239e21fbcca300062a1c651800300ce))))) (q (q (q (ReplayFast.packedGroup 6 0x14b401440fd81320e8c1a880550ac2000432383530fca09bc29f82ad060e1a942ec8049094207444708a8b0de20bec1098ee5033e2a0c09d80fc85f714f41d240fd964e2a0204cc0fd0dc6210441c883d207e14241d183510ac2000430483530fca1d3429f826f013226545d280cf0de21b1c58f87270f1e0c8c32a8b8516a21b9435285e510761a3464f8754813314b4371883f20623ff441e87e10a1201542b0916b1d5e413c04c8e9b0092059c35282e304260bec07a8c5681fb0e8c1a880550ac2000454485070dde18243f2874d151614f469680fd074b03d46668a81164e2a0a07ec5610002084c07e43a380020d44033438d8a5a423a1a8c351069a0e341b5c26f22622caa1a8c05524520e341d2838d0c8209bc1b5805514d627dc1d18aad06a21d043378255047a190c687802d056e229c34880ef019617e42308a9500f203921d2c6e3107e3ff4137834d226206840c983370eaa019402a8395047a0adc06581d32606059c01686bf05c90e5613787550b46269414b839487470e341a6826f06d6015447b86f10d8e213c41e883f0342019481f8ffd03261c9c32a83370eaa0e5414b85a3047a41cc15b439580aa0ac415a82d30476032c0f280fb03a6059c726433785d20cda1a8caad11ee23ec1a88cb6871b0dac88b897087070d445f0437f8d561a9c30b436b816a0daa1a7d13106fa05e40c0834e86fb44c417282f104760b9c1a7c0fb03a902d602a86ef0dc620fc81887091ffa20f43f085091d5e059c26286a522ea1544000834f05e20b8c19780b5123220cc20d8fad10261f2c16f8cda86d71bbc5bd8507109e209416b8eaf107a20fc35286ab02ce1f847fe903105e2075c1a082e3065e182c05a89ed16aa3e5a1b3c6a506750d3e28486ef05c23f443718eaf22ea1a9441e883f02ce033417887e120620b8c3849217065d032637790b911223ff43f1903101910d062838055104a3abc04c86a502ce0cee17182f08133075c377870901320cba19cc6f10e4d066e28a819a866b0d042d943338006297a196c0550c650cae0018c52865301542e9431d80aa34a20b4c00302d1019602a8064861700b43924309827a0e52183c0550f150c1602a863e8607000c60743018006194a17ec05521850bee02a830885e3015418242e580aa0c2a142c055060509f602a830084e310dc1f5426f8b42167a133c0032269091e02a8c90845301548974217986a23ba104c055085907f625584ae83e7015431c41d5942a10720e3c0551105071602a86c0800b00146e441b9800a28020cbc0551a9d05c60028ea682d327944b2413b80aa10ea084c17f050904168ca905881f7046c00580fa81931bac02a8a0d1fe63de419682e30d4a189c14885c680ab000402a40bd8a36041202ac005066a180a002c003000a015408480c880ab000405e813b000a01545d2413b80020014084813b21a22b6209dc13b000a02f4001810913320cec3788169145e1d34363884f16aa20f44208b8f018e40fc401864906e22c7c39382890caa446c1f3869082d3069c09dc001000a042454486c7109e20fc4208ffd107242242e88005151214244ca899900061f94296833b03aa44a45958167173a2c7c191874f0dc2323c5c24109800a01561998970801b113c88c40058002003400280bd00062e8c1998b78801b0154001800d000a000456b810900060014006800100aa2b5c81e8a86821306940844055801a0cec0018005070603b405e874d000204ec5168169032a00043758003096e0d4c5958b1d04de05c45cd8197171a034c46c86a5221e33e42968054832f065400181c706e22e520b8d1b70d5a15ac13882771d960bec7834169801a00040028003027628b419d838301da02f43a68213150e0a840d091ef183a0d4c5958dd10a5a045c0cf88ab225629945c1413b800a00340018001067602f43a681690a4a04ec19e841e82d31b1c0018001070603b43758a8709ae2e6c2878003095a2cac296853d163a33341918b9501ea2e341958d151dea31ec768886f209903d632480e1092a0f52006c333000a000c07a800d143e2b2421a83af068a034c86e833916c5003607a8333000a000c00681f9032a05c4016896912da0d0c2b58c1f038a0cf428d92671ba22d64434929a801b0ccc1ad86eb0aaa000c53c8a1f12d6135c016834d001a0dac0b480e916c6034c87588d91c16380c61887970d4e1aac19182db105640fc0e087d30802476412582171bf905a60d0800312da25a453c854915e2082413e816916b223bc27386cd098226940e091e5210a1612006c003066625b44b48a1f209200340cf930d16d605a424f841701d2425c5b1400d8ce200320b4c18104be0e9468582f1099103d61998005000603d41018b7b15920d1460f86f281eb0ccc002800316f610d2076c001132102ce0008ada80ab010c1c74005800202f400180550e9a02cc00286ef0a0e03d444682d721b63abc5cf86270d4a059c28a91af19f241e407640f580aa02f405980050dde03d428a817f0a4a28c45aa90db13922e4207ac88d173d02ce8b28055000a1bbc05e800300da02cc3a68507111a0b5c86d8eaf0e4a189c35283a302ce145467c91af01db40cc108814f25421a52059c005016603b4283817f0a2a40cc25b85671fa220fc3528ffd19f208a44e3837f079503b64468a368167) (q (ReplayFast.packedGroup 6 0x2d54524408397d60bc2031c6a51ec5003606c811d0052018c0bf85490a2a130c1c2824707f6443c352800d21a2213c4208839100606c44b884750fee36e42f2817f048e020c6528b4481b30474014806302fe152428a84c3070a0fec88786b70d4a0e8400e800d00aa2b944278475108236e44b885e50bde192455d823101b104761d3806281b30adc158843313621a3a045c20d21a201546558aad1966424a031c00d0ac2007408f820d00c50036014800d0a2a141c04590d10ace040c41f8ffd01b2080c87d910881b32924463808383320d2c04183a1031d022e014800d003a022c50284951256080c04180d8811700a400685150a0e040a018c3fb011605e44828731081a196a006c029003a0034371883d10823e4c844803102d64344849908d067a03bc2a48561023a1e3c0e5820d01f9072e898805512fa328c1b78b45019e479467a867b0cca156c14c411d8312141c89881b120ea123408e86bf070221ac52441b1934e07b4049416b8062003400e86e3108220e441e903f0fc2141c0148ca316061b1c37891190e4e0cf432a8d1715760c8c3c18ae916a100c62838eaf02ce20943528415067605aa006c029003a00c400688fb04aa2ab2018c507082a00a42588567104a3abc41f86a71ffa00c40eb411d8a260fec1cc9075091e059c08e418f866e057e0c9908a806300c4377883f20623ff441e87e11232057c197416b909e20fc7fe9031107a1f84377821a823b06c417b806b23bd040e7e88a411d5d03660cc80d917e6040c0ab40299ba600a2075c2b7056a08f46d140198032228a066c67109023df404d8880817b015443b4093a1a22eda014c0cd03e6072c8688971005a13f40148567107e3ddc04980551082200c41c819919460d1c55f8193066e279c3aa80eb13ce033c5a2819903260cdc3aa800505ce03440b882e5023a096c35282bd05761a3c0ea8461017a1fdc5db40cd805a00a406681f281d7059c0ba88230ea603463aa8055047a08ec4d285a303aa0a5c4e082b504a2435a066c4fd0ace20fc7fe80d1206220f43f08f93094215446628eaf0dde03ac1708cf103ae1a940b3816b0dda033417882e3065e086414987c50f8e1d5c203818f168d07ce0e582ef003a00a401684fd0ace20fc7fe8971125a3ddc04980551082200c41c883d207e06646518b030d8e1bc488c8727067a195419b81930eaa0a340b3817503a607cc3a9428d925a033c55d819903260cdc3aa8055000a0b9c0f9817105620b94347825b05761a9423081d50fee02f457241f3925a1d5402a823d0476168c0ea829713820ad412880bf1851077e0b787a50f4e3ff4844889a839701540148561003a047c0d3c20d1959047602a811c81fb01541b640c782f6072c01fc041007e0b92049c223043a071a014cdd31946031c014802d012643440d386ad1491024e02a802d0126080c1b6833d1e9a434441e883f10823e4c7bb880303be07840c284db09ba03bc873888d176e07cc24a8bc9075603f20f9cf4d1082200c41c84fd02ae0564065806b013a208c5a285ef07b61b72063cdd3005200b465180c6820b015474d40299ba600b400e802901be04120d3d0d1198a2922082c88d140900a600e888d005103f61c38c851d09039608a81d481bf080c03140c7a1a245ac4468aac80c701546564029a2d6296a00ec0c7003a03f404c8029000205fc1fd806311622d544bf40c78a0e02640008063044608744c4884f107e3ddc0e340638052007413780bd096e06541a988f101f61e54279808f00d1007607e80990052000400e8223043a22c44bd850510ae20fc7bb8247038e05fc4c4401d803a00a40bf8515018e1a9467c907900c5031e04c80fd00522abc4278841100620e4000826f0962209469c8b85018e11d43fb8b1e80c73ed4172401d80c6069c04c800106b203f47d880df05c2000400e888d171d037e00087111176289c6058a2e80c7000404c826f06b200a40828567107a210481f88391006019c031801d054a2e045cf9037018e0d4c37886c702ce2c6c39387f70caa1a941be4063834e04140f98a17000202641ac8567107e3ff40338029032a0394031903702ce0d4c0c98395047a1aec17240638002026408283590ace20fc7fe8067034e07cc3238a17107a40fc014805501fa0654031833d03260e5411e86bb11da037a072c001013204141ac856700ce069c0f9883d207e00a414680d308e640dc0b381cb00d64b94072428d8c8e09bc02a819500c60cf40cf919b032608ec476828d0b9907ce04c800106b2159c420880301fa28dc000809904de00a44468b8f170a219c0638b1e820b00a4000809904de069c1ac805501fa065438888bb1462289c5b984a10de21a943568b2706a6064c5178a29066e365408241a7813200041ac8415003a069c02a876f0ace210440180fd013200044468b85145e11d41c583b2834f02640008359034e105400e8001013209bc4468029096e159c41f8ffd107a40fc0ca835303260cdc31a806703a20e5410b80fb071e162c36181d50a7e19540f983391749074602a8a7a834f0264014800106e201540ca800b06a61ae460e91ef02f6100c0e582bb007a01046d340af8abe311407d879503ea14e405740df81be0ada07ec1a70051026601481f900c900a604c81a107460d442b080fd06ae1b443d987e50a62) (ReplayFast.packedGroup 6 0x287c2af84a9002a144c0d0904503462d8c07480988347008c83a86bd12e1026602a801d0002019c0fc8a7912d225b404c897117e246741cb409981a6236470286db0646383c2ff81c0802b00540008dd300cd005600a801d01320dc45b54099803a152420a8b5900aa000403381f914f2287c23583490342068c19181c123c2092c84d84e704be00a404c85bd10b9068e53c8a1f16b201dc78b8db71e1e02b434086890d0e3bb412b8f151e223c4c7dc85f0802b25c400e800100ce07e453c8a1f16b201dc02a896912da2d8c07480d308e2064424f88d91c2235b435283690d0200fc842801483230154706418f8002019c0bec0030e5500b6016824e821300045c640d9803a263a06bc001127503266e98970804b1454012409983420cdc898826f0496426c4d289c105aa0b9c08b82b280530bd4014403189e60c62012c17d2069001600680051ba6063c01280550c82153c57f8bdd068e4abc81e8aa8804b0d1c8988099019204240028dd3031e00342a7864100aa0d1c957809901b2047c1ad850f004a0c8c583802d207a3bb4680892712460b7c3e9803115d6035c57981bf0912054c0878f5315c6139429484c081af1bac2aa83ff18f620b4437889716a20dfc8ec4031800a19040c78929068e44c401c80310a92035c25d84c115c503664cf80d88133001402a8347255e44c455f818f001a153c32089df16022aac0c880990aae143c377802d16860c8c680906702ce035c5e381a3176a1e0c3cd8885134220ba0d1cd010dde126c0df8f0f17a631ec3cb887f03ae108438440d7868e44c400280f50c9207440c58e4d01ae06340ea4191831e2c040c481c91e7647a419180cb00d62d0c2148d10801b374c006418f8e7a00120b1c16720cd0096534903d15710046008802502c601fa0c6c10f0b61061e37d926e80fb01f4181411d85ce0c42002cdd3000901169418045056d03de191863118190336356870c800b015455f874b019a00344eb89d501320012066c005023a000c06685110a8608c40c68bbb035203dc0c381730d0a08520c6c74b02390336002811d0462000c1a3909b195a2d342c282070199061e0d485430a2208c400180f721a605cc3428cb883073ecc21c82ab076d024604883be823b001402a8ca3016a003408480c913be0262084c231067a300c5a680cf0d1219fc4df40cd8306082204cc347019d024e17281630509005600a84f5078621ca00acf6508be14f42694005a5e2001400a8093040e080455d8a6b0006047481e8b448127001400a800d168100561a38093068e44c42a7800525e2042400a8099034209bc5a1805503260cdc3aa84d701d600b406580cc821300142a7800d1572063c5a1409380063f4a03ac9eb142640f44fd401583f20264534400580aa1cac002400f86ce413a002c00501324bc40fc834d016a09bc00a8a45155201d419181a103260cdc3aa80eb0196024c007802c812705bc2979302802b001400a834d04de02d404c92f103f206840c983370eaa03ac065810906460724016818700ea003e6db80ad001e0c24930809303e9061e52380cd8d8e23640eb86a5019a1e5a084c34d01322aac46c81d70d8e1a943568797005a033681f85eb069d018e056884b180a299200ac383000b153c0068005148a2f7457f86c70b9246d490988650ffe2f4407786710bba0f345d98bc500f217bc23891b0800b4bc41068199068e003419b913103260014494875500c603ac2cd8f62800b4bc4106854f001a0d0c0cc8347066e44c40c980050a2a40cc0c38063004a005400580cd1935018e0cc8347066e44c40c987550212018c075418783320d1c19b913103260c4417182e71eaa277c3aa80d10212063412d81870551001601680050d5a0b8c46c8f550196277c3aa80ea831f0d14064416b83121e9c844875e823b1d0c65040d99556032455440b58042004c10e82211a3a039c32482b0812714f44da40838cce020c6bf82791cc1022e21884ea8107199c136826b1b1900a617981ef098d003600e8083011624b40068029016a015400e8561034e020c045801d14b600345768ca316061b8c37891190d8e20f419e87e1207e1c9c32a8d1715760c8c3c78ae5093606fc57a84651a1231ea045c08b005246bc101816b0106003486880d88117020c00e8561011643440418ca3155a062486889e713c6141c2b390930eda20fc420833d01de3ff48448971073a2d14191878f036e024c035849b24fd036606c8bc8816b06344b84083909e20fc7fe81d7019620f43f085071d5e059c37782d70c4e2094352800d00520b9405a851519f240cc7da839f166a020c32f40b58dde0b5c427883f1ffa075c41e87e1104a1a942838eaf02ce032c313811d003a1a2c05a8a4c823b04740068029235e080c0b5806d031e2d5451188d30319063e036802902d626ec5b3818d83320d1c19b8193235e080c0bf824700aa04243aa86bf134a168c14b82b114ae0b4c11d9286821306640c9817f048e033c19b810905ca0b9c068416ba35e080c1a5876503320cdc0bf82470a2a157425485df045643fc81986d11ee61d6c0af8c2d0cee1afc0c6819101510476651806d016a29f4427883d107e1f847fe90310681035e338800b0cca19ac02a836f0cf644c44d286b7066e0ba40d1819d05e20a1484d83290452035c12092e681b3))) (q (ReplayFast.packedGroup 6 0x13cc7b9402598c2150c28c817f11ca0144012406580ba0192092c307024a37640988e20824b04ac966412191d639d471381271b1500661f48019125d03a62ba83630af500960bf80251a410336119826e8063467c80b4011800219c4242803108b614f48a884850ce200c41a1874b0e8a03341328c4f08b616ac208801109ee11741e18c23000608841318719040a293c26b8ad503da16da066c1470ce200c424283430e96308c0668b870a1619c40188c4f090a0d0c3a585ab08b6104400884f700d6308c0a3800304c628c41028a8b03121b248fa8361173d033614880e8818b1b1c375855718ba3d447e588908023051c3388031090a16ac1a1874b002207fc10280010522031454580e9149d03160a386710062313c242845d09ca116c29485ab06861d143a5801103fe08140aa8c23018a00042228323019a0c0c059826509822c1c02440c5840a07fc00082a501890336065850f0cc201240b1864c818b2984590804ba07a2ac2008c4850ce200c41a1874b0e8a16ac22d84110a7a14a422e83c3189e308c0a3822100220484062800114162c5458b80750a16091403b8a611fce012c0b3803325562c6a062c31f0442454410581251fce012c0b38f43018a28c451788bb0d8e17bc066412180221214338803106861d2c3a2845b0a7a313c611814700024544092812114162c8458b86d915610496388871516fa1b645c3412182421ed45688b8f0dd617bc285835f165104860908a31145e1bac2f7850b0c562ca2090c07906ed012e27a8fe7004a0c02008c4850ce200c422d841108ba0f0c27984e5044204841259033002216140258026818b03141228125067235ca090c4850ce200c41a1874b0b56116c29e915104150316090827880eb2c542388b1680df1adc1214031844200c415f80ce8063001417d811b05760afc08781190ce20884018806f04161214136825500ea08a417485a50b6a0c6a03ac485078219a42f185290d0642aa037c48504da09540b84031890a000c2ac82210d221a3c137874500ea14640cc803100de03120b8c199063101be2dd82a300de09548114031833233640188d74818b3f0c0b84075800a082c001826f2106121434887450d1e001406281471f2a305c7a192891f822c3403a8259067e28cc74e8e4109663a7a12ccd811b0a09646bf407580ea1804000803285f7121433880c505f60aec15f81190442095411d806503e60b9c18d42fb8b8a0bea1a1c45d08b613948ab434181d610f219cc95b0bed0cb62318f3e86530074516406f8b76257200dc01b00de029a00dc05d00350c7635086fe81570f24055412984d236ba092c12b024a35a2090c129024109e671a81330bd909ce49b827904e63b1213cc279126d0c46164847c860f39d46f881231c4d0c0e56981bf159d0c060bb802682cb0594013412192b638d40908e0081eb03d425642ff80aa1c8217dc5bf0d1d0bde000801d1741040617f82f5020100a610e81ed00520402022d01d20b50056022801481cb039400a41838306005205ac0b5002907460e88014817b02f400a42f3916e0052045c08b00290346068801485df1fc400a42e386d6005207ac0f50029036e06d801485bf0de400a42ad855a005216bc4b900290b5618e801482e705cc00a42b7899a005215ac8b900290ace476801482d305a400a42b192c60052067c0cf00290abe43a8014827704ec00a4235846a0052104c209002908a61148014807300e400a407180e20052155c6b1002907e60fc801485530c0400a42a59aaa005214fcca5002907560ea8014853b138c00a4299a47e0052119c233002908ee11d8014852f0a7400a40e381c6005214ac29f00290a4e14b8014851b0a5400a423184620052145c63700290a16324801484df0adc00a426d8c86005211ec23d002909ae157801481bb037400a400f9f5617247aa816710fe003a075c651002903860708014805b03ac00a400b801600b2072c00b01c903ae00580ea822b002c08a40bd801602f20afc00b02bd034600580d0833f002c0cf4139801604e203fc00b00fd01460058050806b002c01a4255801622ba128c00b0fdd085e0058216849f002c45640cf8016033a123c00b0c6909060058912846f002c3b9422980161d5210dc00b1b29058600581608433002c813421580163392106c00b0659081e00591bc8407002c75641f9801619d20f9c00b1b590536005814c83df002c8ce41ed801644aa0e5c00b21a90706005907c836f002c43941b18016168a013c00b004d069e0008ad08347191c00a418fa47a005207ecd1d002903c6158801481db03e43a38cfa80cf14ac9364065801608848ee400b8002001400580ed0a0e26f4078806705c22602002c0050029002e005848500c903c600088b281930ad400a4067801611ec032c671137d00fe2058615087100b60d08353071e092c11b803f051500560c780650002019c006802d01922b240d092a5002a495a064c00100ce00340168a79207a2de40008ca300cd00b60008067001a03f40fc8ac901e200040338345195e1724448879710fe1f8c0168c1f019100b60d2802d0f0e2abc4b840fd8002019c1a3800101fa019a032c0ef0002019c006805500ca2b2496e80f199462de2032c00100ce2dec88f8065002b000400a80f081d30d1431d912c8133015474a4015803a) (q (ReplayFast.packedGroup 6 0x103c25485131996147c366813904060a6a048c0df09b10236111869d036101f637a873905f9019e2a1830a80b7061c1154053875234cc4a9826e8037121408d801a809f0e1c196403f8dee086a01cc21b03de1c7a01bc2290059008e0bf85430a32016a001c5110a860024001849d0d0e125c4dc8172803719c41a140098922002401c85450036000401b803f205a22ec027851104be22c40d2823322b2008c81f8a2523b213041a986551416092c8f2811d01f500fe01c80370002006c004807d145e058c37c4039806e00e481e801a807300dc363854521ca000400d81a5092201f42ac8039009212a42888ebb04ca243455a805315620c8c2608715161e0e6483a8161030a00fc35b90450361014e2a290e51d76000400d850f0dd61b1c02981671f860e4c352888521ba20e419e8c0880a7144412f890d22b2165c81f86a523b231747e18655067a05e40c691e480731514872800100fa10ac01b902d003500de01b8009201e151403e8a4921ca0fda01bc00100360694004900f0a8a000c0028a3102d200e415581ff016606241188b210646432c0248511073213045c3401b806e000400d40378012403c2a2849100fa000c3a5872d0596013c4fc89f70d5a3c7486e401b8012403c03e801b006e4adc38c80519462003c517403780360024807854500fa293c4f78a8b15120bcc1fe85210189006e004877101ea27ba004c49100123e5403e900f011a058c3b8800100362a1454486ad15161b1c375848b14fe158c27d84e7076217bc0f88a6080370004004848b09223e5403e900f011a058c3b88049003605548168b8680373e54024848b023e000c03b8e951b1211ac00d8289205a2e62014c00116fd002604681630ee200a401b811f0006124400484cb014e014c030805104ae019c1318297050a105405780bd1c6238bc0488e3c817b04ac7988ed31dc61e143d787b71f8e21842bf8ca8815f014c0308285082a000c7638efb1db602463c287af0f6e3f1c430857f0491014608f805080cf0a140148009011a058c3b8811f0922000c078823100a302b40b883171b5500de14281d08053023414281d11eb60024014867f06a6192c0ea4029811a0a140e880db023e000c05a82150012124409a802907aa032416081f480530a1409a808d0ee200a40e880db023e000c05a82150a2e0024248855922a20d4c29c81cd00a202bc1cd84128053036c14280090a2e023408f8491000617fc04880b500ce009c1a9864a8013023408f8491000607a40f5828501b600a405a80670012145c2ff8091135e009c16482c3046a270417583108013023408f8003050a00a405a81eb03ca07a424881fd001215c434882c3046203c2004c08d0ee2047c001828500ce42144028009059200da004c08d022e0dc43b8811f00060a1403390850922156434780090bea06d2033c0e30199002614284910d1e17ec08f8003016a00240788293046d002613f82cf052e0022014c08d050a079408f85450922000c2ac80b5005215d47ad86910baa1a54270861d0586163405e4029823e023400180b50922058c3b8828502ee040407180db03d607940f485590ae2019c0b88371022e03ec0fe82450392060c55a82070052257435b80f1136204d20e4c08d02c607242358001162907260b180011631060e046807d02c61dc40c1846b000207240244183811a01f40b1877102aa0004024818314fd07261448a8303070c8c0e440678ae2047c0468003016a12443b8828502ee040407181eb03ca07a4033808d0a8a12442ac81fd042e1504279842f07e5019e14284910a76410c033807d023e02340f5900f02c61dc40bb8003016a349c29b81e90ab208042cc86210c3633f416b83e113820c3c46f8003030608ec7758ef7064e3b9a11dc13304ea3ccc3fe80328307000c0c14201850a1244033807d023e02340f5900f000602d4693853703d2156437f831d0d3e0f84188813483073bb4099832a82ef366c425410183060a14248808d02ee08ec10e82b1081613b400180c9058603ec16b81011076080a0c1c08d02ee08f41588535050a124421e81e9000615647d9851112ba1cd40644177850a000c1374171823e000403d416384024baa046c08d023e00446208003000a0a140b880f1016a058c2a284090562038c248818309520a1478d85cb0a32156423c83cd0ce213d408a82b702ee25741418fe682e3124408f854501d1058e3a586710416305a00dc4090a8a006a046c005011a05c40008163023e403c12a8259047e08cc8098a8a847f01f48078557000209e45cf84a1047e1bbc065904f05621d8443f4279a01e000453a8b8708d60ed4285851902fe0934819838500d647ca12cc001201e1a943568b9f048608ca12ac08d02e203e496e408d8002403c2a2808d0a320b2c56980b3121a1b1c12a8ad514ea0e84121817f0e2a1a9435b824d08d60ed44d2838504b2179415b42598a160c9212ad00f0a8a023416580b302c61464375921d0ad621fc2f2903f253a0ada046c00102c6047c2a28491000608cc26b8a4f14aa1d2c0468f3508d62942119c4910092013c1058f9482e3058c0b8817d000248340798b9282e3403c000817d1731058e03e816302fa0a220b1c07d02fa099407c817d201e01f496e83f682ab00045c2404f8e96013a03dc07b06c901461fa83f12106) (ReplayFast.packedGroup 6 0x1a9419e883d107e061c4098ffd07fa075c065841b16fa15240818441031610fc8f18713059a1a240aa4033800a00045c14029800a00a2003c001000a012c0198a61000e0474427883f2062015c58f888d209e478c58d86a50161015e88e804b800a001c0808ab118be0472019c005000e0404558811d034a0d74002850914160f4c07c8b1901de0f341708b16806306242369269168d001e00280310002001c58d805709ae2c7a003c0050002001c58c8485006600c40d28f9504163d7c0258005006600c40d28001000e2c642428f9504163d7c03d4007800a00040198009000e2c5c5058031034a119c06b8b15016e02b40268b1b00f6000c0e840d7800a000406b8b1b092e002458b80331416119c1ff8057163e0a8c2aa82591026456206bc0050002002458b803307fe0a8c02b8b1f000e00c42aa84a1102605bc3cb81d880eb15cc0e84057800a000403a8b19006244f458a850d0066282c05b8009162e001c026879916360e1402b4075800a0004019913d009600c40d280ad141602dc24282448097001400480748063001400080331416298428c8009162e00c458f85470e8a15d44508485026e2ac2018c005000200cc00480070546012c002800114c207ec15180d705362c6c0ca81fb0a3200c419e84ce80970ebc5584033800a00040198547009629843a2925c8097001400082a300964634019c009000a00041518b17055a0aac002800116362c7c37580330dbe121c58c80050942000463d881d20f6198c58a919914c10ab624e8f9505570014151800103fe0814558903d14c10a8e0028001201e2c82133c73b159509561c3826704a90a6e2a1928d000648aa14cc00505ed072e00281ca82ef0ae40bb418584aa07441e881848273001409c847305f10a1e002801d0211072610e82210391015602a889c81bf015406f40bd80aa02f2029c05500a50a0602a84ca8073015401c403780aa00da01fc055007d09e602a829880e30154038418f80aa063a05ac055016903f602a80fc802b015400a402d80aa00b2139c055259d022e02a808a84c70154131426f80aa0ab2064c055019109ae02a88ca84cf0154695425f80aa471a12ec05504d5096602a8d1e84ab0154796424980aa3a4a11fc0551e5108ee02a8e98846b015476a423380aa3972116c0551cf908ae02a8c7884470154680421b80aa336a10bc0551a59084e02a8ef8840f01546b6420380aa37b2100c0551ccd07f602a8e7283eb01546c441f180aa37fa0f7c0551b5507ae02a8e6e83d3015471141d180aa371a0e7c0551e2d073602a8efe839700745c141c98c8a03c20e0c0550edd06d602a8e8082fb1bec365400d82fa403c00641ab80aa09720cfc66f0d210036000800c81e30154078408d8b7602320c6c055079d061602a8f348307015474b416180aa05820c0cba1145e11d45c2417980aa09ba0b9c353033d038e1398172817f00f405f80e282ef06540fa82bb050d05362dd814c82e736ec5ff8d9682d300745434163813a4982003c0071415051e2338162823b000458e41178cc63dbc98140df843a08840784051801a28b451890d1001627fa006c00b13fe014406f800d1175037e06f8009144d037e51884a1001627fc2aa81c314520ffc06f400d801a2abc011800d82e6002e194800b1162093a005c1170652003408e800a822f403c194400b834a002c5178a310de2015445881a5028e22ec2a1851102d2082c2b9817722b20024513912d23b20cf454f80cf1452282c63d84c11a3e1c44224930d187a079408b811101f607b47264169828e05c445d414789ae28ba08ec7450017003408e854700163ef494688bb02de051c724929523a6364c0d58e8e823b003402a8a2f023a135c14088bb0a2206a43a883e502d2150c2de41698012240208ec0551e2e28bc51886a5209e221441c850f0d8e0c8c36e8a0b0bca0a7a005ca31001a082c10980551162151c0a38169030a22ec3ba8891225a0cf40c98f170646282c125811d045a1c741c6800b238e07ba0bbc8911ffa40fc5179159225222ea0b9c9ff001a40f45184147804a05a40a388ba82d3015428886bd10f22d940c08168828f00340b7802502e628c43638055028e282c19189390d4a068c0b04147801a1dd43c681470ebd05ce006873b0dea099c17e86a510bd00960068a2d004a45ac45d414780d60a9201ac6a505390096516832913fe434451880250a9622c40fc4025945a0ca44ff90d11462003428788b1145e01544278eaf212633ac1e9883f02ce0cf431380ef030e3ff40eb91e301963134137853f04a639340684023945e008c5168329042222348d78a368047051c01a89ff033228bc4588009144e05cc012802314520e241ff8a310c56031201ac8b103f600d20a3ca2f1176140435681471462307c2fe81cf0669051e45d84a10dde00240a38a27145204fe63d813e82e74a340b8c0031f2905a689e8d5902c1058e0698943104e059c40684d082c31d1438d4115822a24ba0aac4e709ca429a0a2cb7d08ce2dfa09cc51d021104660e0862503961cba03ac0751415040600e8b1c80f702b403d824481eb00044ca400d800227bc07a800d13e903d6000817d13dd038e02e802681bf1bc40a28cae81b71d2416840cd8786046422c40bd8d0a09ba01cc593007100fe38e803f0e3500e62cc8038815f)))) (q (q (ReplayFast.packedGroup 6 0x1428d900f023a478c29585370dd214ec02d902302320a240428117073612341284031800200148078299041e040c138800b201e000414c8265023a0f4c01880ef0c3e0a22002c001201e047401485050ace21044018839053203d41aa805300160014108866f019e001c3fb878f22361a94081828905da031c072415d82fe05720f7c205001505f60be822880ff0a4c0cd401f8d9a010400f82eb00fd00d603c85ef006a1c8a094c1a3046217d409482188383146c014419b851603c2094c29301e1038e147800701c609ec49b81291b39064613681a682eb05a402541518be600a2099c48d005104be0a88133042604bc0f84133826604b40c8415183de09140988206816f055c092800a80a30544223800a804b05d480282e71a3100361dd8028801700340054023854a001a005c05100020094005911d0045002e005821104fa447423b400b8002002a054c517005101f692f802880a70a8c807807d05120a6424480a9056e085c20a805301520474138824f016e14540bf8fb520660b9425e819a816f093c28a817f0cfa40cc294814319a9014e08e802908de10541418053047d01f615186d103821ce403e8737056e062c05b825500510a8e33791e306aa403c88e88c30dd2047414c80a90546066415780850326016c08c42b78da20adc0e08f2305110ade0e58737022d0abe8f1911d0a5614ec1798116842f19b459983bb0a6a129c15140b7842e0a2439c849b055e1ce40d180b70d21061e0008112803300040c340118022006200dc6ad0d8e006a158c11710da040a00dcdef0e1a0e1c0b781128033006c00c80f0830307ec9154005800a06020b4c00502d1008e0028022801700140054025800a009207ac00501e90ab600283f6834f00140d342ab800a110a084c005021102ce00280b28513001414442a3800a0d72132c00504c90a0e002878084ff0014290427d800a1c62138c005064109b6002835e84bf00142c4415d800a057212cc0050f69093e002876a848f001469f4211800a0842115c005121d0876002890a842f00144c14215800a263a107c005041d082e002820a83f3001447041d1800a2e420e5c0051711070e0028ad0837f00145c6418d800a25fa0c5c0051725061e0028b98830b00145414165800a2b4a0aac0051729054e0028b9e828b0014542413d800a2e6a09bc005131104760028ba0823300145ce4117800a2e3a089c0051501040e0028a8881d3001454340e7800a2a2a06dc0050e9902d6002899a815f001456a40a9800a2b62053c00515b5012e0028a4e808f00145d1401b8036121400c8f4e8037006424280090ce20044064801b0bba0eec28b81bf2581006e0088671043a006c168827f0095006e0048019002203243388485043a011c08a801f021e039a00cc01b00321a0c0538679090a11fc014800903520ea40c240a7803219e4242852908ae0f0c2a38683014e11fc1a181a9028602a405781bd23a502be14180af05c902a624280190d0619e41a180091eea029c0a1852908ae0f0c23f80a90082045a057c2831f1a09f200dc005090a0064341857509ca006c0a980e8814f15f42bd84e50f590066242801918e200a400480af014e045a057cfb50319029e242801918e200a4138818c803312140048019007a458c33d80a71eea250405a892e814f04f40a485aa8033458c08b8295008219ec13680db090a002400c80af0fba029c84283c308b902be00485430a2226e400280fd090a3e541058113008208540574019822e010407e867b090a002400c8f950a8606ec0de819b1f8624f459982f50a7a10440b24019822e010407e867b04da036c24280090fba08c4054805d0031036e08b81030cf6121414a81bf19ba043c10280da822f004412e4103800a121c422837280a300140008050820307cc19b4081800a020206cc00501b1035e002801d1745027e04f8028816f13c417740a3814600a2058c48b005102b60d1866f238207e492a817d0d9e14a412f81b105260462048ce07005101ee00287e480eb034c4138387101a3fb2036c005009201b426b8a8280db00143778009009201b426b8a8080db085c63d881d09a9015603a8244809730fc2c685db0b7e06c2014c001005100ce12384de80530014025806d0e2a015451280ad170e1b1c0199213038600a2036c005006625ec127806d00f6012a02ac005009600cc02a918d159d0156019809100a902b6019879100970014019804b159e02b44bd824e815b00140258acf006602b4388806d130902b6002804b159e0d4c002803300122df4069804b159e2e1454f8029028a1bbc0eb88d90f2e1a9463d842709422e02025c033201e00145c2800f170d00ce002803303961c548688b870da225ec025911123c60d540cc8b850326223402d8b8080f7001453f804b00aa00242a38acf16fa2c4c51280d3000a0a7435286bd022e2e02036c005009629fc0368b8109ae1d145c2406d800a0154567804b00da07fc2b98005144a1cfc5c385550de20d4c0048745153e2df40a28b8500520ffc12c931280db00140258a7f0e8a00145c2817109ae2e0202bc005106901560028a7f207a2e1c807804b800a00cc0e587150096434488e8b86809700145c281cb0e2a083c53f80330a1215444bd806d0dde01541158eaf19d645ac5c384c521261b8c0b386271702) (q (ReplayFast.packedGroup 6 0x410a803d8332478c1aa819300b500ee08b90d104b100ae283884f107a20fc3f08ffd005600147e88eaf0dde075c67586a502ce032c31380c905220cec197402b803a000455780af026e00ac868815280633d3441f8ffd03a6032c038400d834a003400e820f004a0034371883f1ffa075c06582310a1205e43138ceb04f20012017d119016600ae39c80ac801b00ac0038323005e003415581a50dce036c0e7402f801a0aac7d8802b000e000400682ab01ae069419186c7005e09bc03d402f80021a9435e8a21027900ae006811905550036015806b034a076c1078189003e001c00680a10a1a47d40d281db041e007c00081fd001a0b643e78f9f000e05b41138231046500360d281db041e07f4000802b00d606b409e8189005e0264006812b026201743fa82030f4a00f47ba8ffd021a15240ec81b7040e47f2017c1a503b6083c00f8007000200ac03581ad005e080c06981bf0462007c119808b00760922017c461034a076c107801f000e0004015806b019603b40aa81d70f2e3e4c84691ad01de0cf48f28677048d00ae0d281db041e06240fa81fd0056049c09687a2805706940ed820f031202040d281db041e07d40c48001003e00ac039800703fa0b643e687590f9e1ef4230802f028207a412592d5040100be101805101de043c3fa81550f520ed440d8a1b08a6101406a402b800207f416c87cf0ed207d401881bf010211840fd815507fe00bc10191f100561fd402c8c68805f1184065814103ae07a43ce87d7102200bc7b34081801649440ac4031840a08fa006c00108c20204018800d027102060d281db041e23ac2308125007a007c003818900021054040815508d603e467d81f11c4238a408e828505b604f471587cf040e169c3fc83911c49020608f8409019a0432029c00900a50196105815b01523f9c014405f8ce20452020c10f02ad00b62a3857a804b001c00fc1fd01fe07d412b801f0106052c08286830cfe0324012830905a100960a5801f0d06032406f867f01060b4401280be803f023400f808304e5007e041802d003e319c637826118e900b612b814b052e010404181e3005a1a2405b805d00ca0094055402d8106186200fc14b0102010412b85bf003e017c0cc802c80bf052c12b80ab00be00b62eb8532803f052c020829703be02dc0328699044206740a580810106175c00f802c8107052c041808d0126176c020821f052e1a6415c828d020200b2049c14b0106024c05c81ea8127176c10f82e905ce0c34068408d824607f2041c1fd0296176c04180f10b72087c0cd81b1011a0ba405c408d9cda09a472b408382960aec04180bd016d020e15d808d01060482046c21f05260af415c80c1057600f40ea81f30296176c10f80930b76023411b8314824304840ac414b830607f2091c1f501ff09d40da40b984d60b1416381fd045a06d40f48183047609d405c86110f8607d43e287c70f921f643bb87e901fe0324091820281ff08ec0a58099089204ac32e80ff0b0e3e9a0c1c1b504ee060a091c1230d0a055a03ec0f700f907fe19e80ce823f102408f40e181c20d02021c0430439042e0ff810a811f023c21242558a2a1aca11fc0e1001500360068cc88217042c60e422b81c208aa038d01f047e1a941c280708237046c8a8411f801a1162086c11f0219029608f80a48423047c40b420b823e08420adc11f0415002e0ad800a82af055c005415982b2002a102c205001507ee0fd800a81430284005409f813e002a070c0e10015094624a800a849f122400541418282002a122c49d0015053e0a7800a812b0254005410f821e002a085c10b001507fe0ff800a8113022400540dd81ba002a0a4c1490015021e043800a8287050c00540638286018a11fc4fd190d00e62ce8038829b1a6c0a6422b81d623a20b0c1a302c108761e483aa80530fe4014421787e200a2109c4810051081e1cc8028840b123c01441fb890600a20fbc3e3005107c62ff80288143028401441e7873e00a20f2c39b0051078e1f7802883bf0fb4014408f811e00a204dc09b005106de289802883670ef401441a7800206120c0c00101cd057e000821c816b000405a4147800208aa072c8c301c9047628181de805b037c016406380ba018a08cc35305c5020e88586890105045e14381a68213000405980e70646444a081c0290932002a07bc4970051027604e800a81eb1ba437582a90009031e50b819905a6064c149803704320a5c159809303a900fe2ca86b5007d02ee0f181e503ce06da029c001039500c623a8471021100160298001006204740d980010062047400282ad0d8e014c05d8103221a099205dc20503ee09c2029c0010062047400580bb00a637ac005800100620474004811700220a2406980c7070a0f7a063c005055a1b1c0008031023a002408b800b00a6040c28785430a2209343a881670d4a448c3cd883921121b7407b85e5000e0a9c5a64053801602ec0008031023a0014004811700220a2415681190942014c0148497018e040c0b791230f2e1bc463d40c783f61eec0c040bb800200c408e8009022e034c008828904ca209c4a18779028e1e5c0b3806b02324c0c05d810280a70004018811d0012045c008828901a60134158837b0add00c600282ad003a43441324005800200c4368835503320cdc07a815f0326) (ReplayFast.packedGroup 6 0x40f48ac8813028e057c932821b06fe1062017c00d0036040c00e81a90e8a0014011801907fe154c0508007064600348ac8223102500ae006801b020600740d48745154a0012012c627001a006c081801d03521b1c07a80230a1e1d14002800b004a195409a85e503e2001c19186e510e23ff4818860e804b003400d8103003a06a43a28005154a4762011c017001a002c0f780010096006c081801d035200343a2873f0062001200ec01d000a003400d810301521d14565401d801a002c0f7804900421ab4012800d001607bc02484a10032154c1ff85a9003a003400581ef002e0004025818104fe031200ec00d001607bc02484a10a02008400d8103015200640008267000a1bbc35684d7027e044a00dc023003a068c002802b0d0619e46af800d048a06a4010800b03de005c00d402b803a068c002800d0046008400581ef002e0004017800d001607bc1228021002e06a4349866f00350076015801d000a008c010800d001607bc00b8001005f15c42b6802f00361304025803181e60602017c73f0019006e2f780010092006c3568108803b003406f824502c21d1400e8691029a0aa2015c02304ae002c00682450d2a1754348802f02f20524015402f847a14ca015c0f1057a06aa011c00704620084006800b004601ac0a4814f0112025407e817904ba0a34015823900620064010800d001607bc00b8049009e00ba018c23102f21a0c14f402b8a22150c66081ed075a093200cc00d001607bc00080190022061200cc00d002200ac00b800102ca40f400c402d8012072a015c00d001607bc88e80050542003400581ef002e009e006873f00ad002e00682450015009611281868017002c15280248017002c01580050042009c065800d1f2a012416e816f006600347ca8043002200c2005c00b005a00ce0508024805f00040e18187035a0dd2016c00b00d6055c0778041004200347ca8017005a009c0068f95000200bc1ba818b08c60262017c001005e00c40b5908c806300040898097034d00be0b2844d038500ae015800c805b010c10e80dd00150086004800c803b151c0d1803f060a26a2009c02100262fb407e401786a606840068017000a1d140164017801a0024085801d005e037c01980490a22150c08c8015000e05cc00b803108c203dc03c805480630a04097811117d9005e00680090422029442580f7002e13dc131402f803a00bc018804900671ab4250800d0012004400084d70dde413c0d383c7022500c6313800d1f861bbc117402f86a600340d080310a8600340d0801d02160d4c01886a5005e1a1c7ca88d9019604bc131811900c500c6380833719a500be0068011003a000403e806d001a06a494684610d0a0ccc2f78119000d00b62a3829d060a068c01c80df03260862015c745048a00b200ec0c3001b00c4006802f003a027c051820b00490076006802f0382007400286a9005500c6006801d005e000406c8005005643dc0b38195038240cc25b83530136023a017c02f003e001c00e800500561ab4258823121ee23640828167019607140bc402f803a0014015888d00560074002800d0962000410a802f000e00cc2f28030806708c40dc82df01c601840de809d032e082c07880bb02ed00c62b58c2d008d00be000802b09fe007400282150d5a00342f788d9209e15ac0658889008e452c26a84b50332478c1aa8337037e0e140c98032804f0274012401da23a00f4018803b000200740158f4d107a40fc00681a301be0114352826f05661ec4013802f014e0cf437886c7010a1c9c0b2865501c9009e006802b007a0074018803b008a1a9413787b1142e06640d180df1e9a20fc7fe8027067a064c01b80d101964c141724027801a00ac01e801d006200ec02286a504de1ec47a6883f1ffa20f47c981e101de43ec1598a170346037c16a82e505e2001c11e801f134a082c063830d05a20a34149802703620f140438068808b3d3441f8f77203e41ec0b381c1200a40cc105809e806300f400e802b0062059c02280eb00a20b54003805b003d01160e486a5008a0e1402c820b003e001c094829e80b3094407040518a5214ec17f403d8002011c378802b0a020854006805910de017419e912d112200f4028800680bb00340008215008e01643cb886f142e06640c980cf006e001c065805103a622440b38caf055612dc068807f04320b9202cca1703321bc4363903f0b9244b439382ab067a195425b8193018e034407d807f02f6086415a403d9eee1f8c0ff803c80a300ac2508001008e1bc42aa880b07fa3ddc10a800d003e01640df89a302aa19c402e805101210176806907b02ce1a94178826f05660b9c08d805f0416093a02cc02b09420004023855510160ff43638501042a003409d80590bde1b74352826f0f62090402dc20b04a208aa02cc13b0a9a068c50b8001042a00340158051045610e410581e506a612dc4d280fb03a901460998213037e268c0aa403d8462071c198818e801b0034000803c80570034000802b007b03a40ba816903f2083c86880e7003e001c1aa80ce80570004015813d007a12fc0ae403d800200ac09e80510556000410a803d155e001c0ca8001042a036c1a984b7066e064c0e681cf04d2034411a4051800200ac09e800d00a2011c12385c9195e1e5c43f88910fc61e1c557800480a3))) (q (ReplayFast.packedGroup 5 0x5fc12186bf134a019409a81bb03ee08a436984f8803b00540a885e5001a006400280f70016004c00e80210046140435680251456096439f817d033d0096005800d002a00640d78004804700340088001020e062a010c0150006003405485430041007600a8003001a02a400b801d0616019c010c67d02fe4a84819401d8016005c00081c301a600540068019000a1ab446c401b83e2028c7f44003802a000c0058017001a00040ad81130022061423380f7013100662a3874500f9005600680190a8614440058017002a05fc0ad81710af1005600c800d1f861adc12685110a86239400d8231001600241d68013002a3e0411485f5051d006e005800d0032150c2888017000e007c0ad867d02fe239401083ad1f02095200cc0030016005c00680010032012c05784ff002200240b281c308d6034c1c38717009a15bc352807902ce058400e80068033008c00385ef001601e400c8005002e003400480250d5a26dc00d911b0ffe403c0c886d6804b0034004801100020dd43bc818a8047006400280030016003400080110012008c00e8167004a0dd44a1818a804b142c8794023801a00240088001028a061c03a81a6803b08c41048197051e05e407880c102c50066006800900160034000801d000e01e400c877900221d1401a818a8033001c2f7800d02c200040068019041a074428586a514550076005800d0026151c3a281a302c200fc1828129135100660e4818c8007002c00b81a502b6006400e886d08e2026403b8023001a000400880030315008e0058017001a00043bc80af0007000c946401d801a006407b800d0016005c0d2815b0152034c0d2800d1f2a15dc02485471e76001200cc00b002e06940ad800d0002006405881c303120034058801101ee014c7ca8099168e04741ba401b801a000400d401980160034000801903ba006e008802c8033005c00680010012070a005c00100420064006800b03de061c00b81c3003a40f401382588033006c0118019064600940034019801a006c081801d03521cfc00c8543015200a483b8167002e02cc011850f20cd00a600e801b001a040c0d4873f003202d401581e70e8a0014011800b0d4a1adc4d2802f0462001c19180290bca0c4a014c0b5001a040c054813504520a540d980290286094c168402f803a1adc00d800d020606a439f8019016a00ac0f380a900fe06c40d9815100520284003825304b500ae2a180a90ea20a9c35b86bf00fe06c40d98151042d009605080248033006c011802f00320c8c003802583e23fa200cc025001a006c081801d03521b1c011850f0e8a001400c83ff0aa6005c000802b23b2) (q (ReplayFast.packedGroup 2 0xc00b8001000e059400d85430cfa01bc12181a90d7e0a6c1c289a50d4a1cfc8c78135014e204431380f5110e1c1200dc017001a00540058019000a0004003825f035d001e00a800d00320014005800700461ab40124007802a000c00d80070016007c00680f7003a004c05480170ab212a42a1867d00de) (ReplayFast.packedGroup 1 0x68009002a003407b801d0006000412c873f2501000600b80010006070c00a800d0032003c0024003802a003407b8019000a007400580130022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42511 : (runProg 6 (evenMask 217) (s42511,get4 s42511 0) p42511).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1752 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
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
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3942 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5950 := (m.poolC false [63] [40, 46] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [40] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [40] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 29] [40] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 33] [40] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 39] [40] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 29] [40] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [40] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 39] [40] 0 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6259 := (m.poolC false [15, 29] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6265 := (m.poolC false [15, 33] [40] 0 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6271 := (m.poolC false [15, 39] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6273 := (m.poolC false [15, 51] [40] 0 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6345 := (m.poolC false [17, 63] [40] 0 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 51] [40] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [40] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6529 := (m.poolC false [24, 63] [40] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6573 := (m.poolC false [29, 33] [40] 0 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6629 := (m.poolC false [33, 39] [40] 0 0 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6633 := (m.poolC false [33, 51] [40] 0 0 (by decide))
  have Z6636 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [33, 54] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6665 := (m.poolC false [39, 57] [40] 0 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  intro h14 h16 h22 h29 h30 h46 h60 h64 h78 h87 h88 h90 h91 h92 h120 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u27 := (R u91 Z1360 91)
  have u93 := (R u29 Z1466 29)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s42511 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3653,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z813,Z4778,Z813,Z813⟩,⟨(R u45 Z1898 45),(R Z6025 u64 64),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R Z2678 u124 124),(R Z6976 u88 88),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z165,Z3874,Z165,Z165⟩,⟨Z1025,Z5013,Z1025,Z1025⟩,⟨(R u120 Z2081 120),(R Z6264 u16 16),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u120 Z2874 120),(R (R (R Z7353 u16 16) u30 30) u92 92),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z328,Z4119,Z328,Z328⟩,⟨(R (R u90 Z1354 90) u92 92),Z5306,(R (R u90 Z1354 90) u92 92),(R (R u90 Z1354 90) u92 92)⟩,⟨(R u60 (R u43 Z2245 43) 60),(R (R Z6533 u30 30) u92 92),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨Z3158,(R Z7667 u88 88),Z3158,Z3158⟩⟩,⟨⟨(R u90 Z505 90),Z4560,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5755,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2491 49),(R Z6765 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3710,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4811 u22 22),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1959,Z6073,Z1959,Z1959⟩,⟨(R u113 Z2725 113),(R (R Z7056 u16 16) u88 88),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z186,Z3966,Z186,Z186⟩,⟨Z1129,Z5041,Z1129,Z1129⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6316 u30 30),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u113 Z2937 113),(R (R Z7376 u16 16) u64 64),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z354,Z4232,Z354,Z354⟩,⟨(R u60 Z1432 60),Z5381,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2309 45),(R Z6580 u30 30),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3209,(R (R Z7758 u64 64) u92 92),Z3209,Z3209⟩⟩,⟨⟨(R u107 (R u91 Z557 91) 107),Z4596,(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨Z1772,Z5781,Z1772,Z1772⟩,⟨(R u113 Z2520 113),(R Z6797 u30 30),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3760,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z932,Z4892,Z932,Z932⟩,⟨Z1994,Z6148,Z1994,Z1994⟩,⟨(R u120 Z2772 120),(R Z7180 u16 16),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u65 Z226 65),Z4028,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1189 87),(R Z5213 u22 22),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2202,Z6396,Z2202,Z2202⟩,⟨(R Z2993 u124 124),Z7408,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z383,Z4284,Z383,Z383⟩,⟨(R u29 Z1576 29),Z5410,(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R u109 Z2328 109),Z6633,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u120 Z3299 120),(R Z7826 u64 64),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨(R Z612 u92 92),Z4668,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u107 Z1827 107),Z5826,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2553 113),(R Z6849 u30 30),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3817,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z994,Z4942,Z994,Z994⟩,⟨Z2049,Z6220,Z2049,Z2049⟩,⟨(R u120 Z2815 120),(R Z7302 u16 16),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z289,Z4082,Z289,Z289⟩,⟨(R (R Z1227 u22 22) u56 56),Z5279,(R (R Z1227 u22 22) u56 56),(R (R Z1227 u22 22) u56 56)⟩,⟨(R u107 Z2226 107),(R Z6466 u88 88),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7526 u92 92),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4345 u22 22),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z5482 u22 22),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨Z2435,(R Z6708 u64 64),Z2435,Z2435⟩,Z3327⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4729,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1866,Z5953,Z1866,Z1866⟩,⟨(R u113 Z2617 113),(R Z6900 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3660,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z823,(R Z4784 u22 22),Z823,Z823⟩,⟨(R u109 Z1918 109),(R Z6040 u16 16),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2687 49),(R Z6998 u92 92),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z173,Z3878,Z173,Z173⟩,⟨(R Z1038 u88 88),Z5019,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u120 Z2085 120),(R Z6272 u16 16),(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨(R u120 Z2883 120),(R (R Z7357 u16 16) u92 92),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R u87 Z332 87),(R Z4195 u22 22),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u90 Z1358 90),(R Z5319 u22 22),(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨(R u43 Z2249 43),(R Z6545 u92 92),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R Z7691 u92 92),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u43 Z519 43),Z4566,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1743,Z5761,Z1743,Z1743⟩,⟨(R u49 Z2505 49),(R (R Z6770 u16 16) u30 30),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3428⟩⟩,⟨⟨⟨Z35,Z3716,Z35,Z35⟩,⟨(R (R Z905 u22 22) u26 26),Z4861,(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨(R Z1967 u46 46),Z6084,(R Z1967 u46 46),(R Z1967 u46 46)⟩,⟨Z2742,(R Z7063 u16 16),Z2742,Z2742⟩⟩,⟨⟨Z190,(R Z3989 u22 22),Z190,Z190⟩,⟨Z1139,Z5049,Z1139,Z1139⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6332,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u60 Z2949 60),(R Z7386 u16 16),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z360,Z4236,Z360,Z360⟩,⟨(R (R u29 (R Z1487 u13 13) 29) u30 30),Z5385,(R (R u29 (R Z1487 u13 13) 29) u30 30),(R (R u29 (R Z1487 u13 13) 29) u30 30)⟩,⟨(R u109 Z2315 109),(R Z6592 u30 30),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3234 u64 64),(R Z7776 u30 30),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z568,Z4620,Z568,Z568⟩,⟨Z1778,Z5795,Z1778,Z1778⟩,⟨(R u49 Z2525 49),(R (R Z6819 u88 88) u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3764,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z960 u27 27),Z4903,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z2006,(R Z6168 u64 64),Z2006,Z2006⟩,⟨(R u120 Z2776 120),(R (R Z7187 u16 16) u64 64),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z244,Z4043,Z244,Z244⟩,⟨(R u87 Z1193 87),(R Z5217 u22 22),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2206,(R Z6416 u30 30),Z2206,Z2206⟩,⟨(R u60 (R u43 Z3007 43) 60),(R Z7429 u88 88),(R u60 (R u43 Z3007 43) 60),(R u60 (R u43 Z3007 43) 60)⟩⟩,⟨⟨Z390,Z4296,Z390,Z390⟩,⟨(R u91 Z1604 91),(R Z5465 u22 22),(R u91 Z1604 91),(R u91 Z1604 91)⟩,⟨(R u109 Z2360 109),Z6648,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3306⟩,⟨⟨(R Z616 u92 92),Z4676,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1837,Z5837,Z1837,Z1837⟩,⟨(R u113 Z2557 113),Z6857,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3525⟩⟩,⟨⟨⟨Z139,Z3830,Z139,Z139⟩,⟨Z1000,Z4947,Z1000,Z1000⟩,⟨Z2054,(R Z6240 u16 16),Z2054,Z2054⟩,⟨(R u120 Z2819 120),(R Z7314 u16 16),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R Z297 u78 78),Z4092,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u91 (R u90 Z1284 90) 91),Z5286,(R u91 (R u90 Z1284 90) 91),(R u91 (R u90 Z1284 90) 91)⟩,⟨(R u107 Z2230 107),(R Z6473 u88 88),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3105,(R Z7599 u30 30),Z3105,Z3105⟩⟩,⟨⟨(R u14 Z460 14),(R Z4350 u22 22),(R u14 Z460 14),(R u14 Z460 14)⟩,⟨Z1661,(R Z5488 u22 22),Z1661,Z1661⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R Z6719 u88 88),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,Z3353⟩,⟨⟨Z755,Z4734,Z755,Z755⟩,⟨Z1877,(R Z5968 u16 16),Z1877,Z1877⟩,⟨(R u60 Z2637 60),(R (R Z6920 u16 16) u88 88),(R u60 Z2637 60),(R u60 Z2637 60)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3675,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z827 u78 78),Z4797,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u109 Z1931 109),(R Z6053 u88 88),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2694 49),(R (R Z7008 u30 30) u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z177,Z3882,Z177,Z177⟩,⟨Z1042,Z5023,Z1042,Z1042⟩,⟨(R u120 Z2089 120),(R Z6284 u16 16),(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨(R u120 (R Z2890 u88 88) 120),(R (R Z7362 u16 16) u30 30),(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨(R u87 Z340 87),Z4216,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R (R u91 Z1407 91) u92 92),(R Z5325 u22 22),(R (R u91 Z1407 91) u92 92),(R (R u91 Z1407 91) u92 92)⟩,⟨(R u107 Z2269 107),(R Z6560 u92 92),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3196,(R (R Z7736 u30 30) u92 92),Z3196,Z3196⟩⟩,⟨⟨(R Z533 u27 27),Z4572,(R Z533 u27 27),(R Z533 u27 27)⟩,⟨Z1752,Z5767,Z1752,Z1752⟩,⟨(R u113 Z2510 113),(R Z6777 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3436⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3733,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u90 Z920 90),Z4867,(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1981,(R Z6097 u64 64),Z1981,Z1981⟩,⟨(R (R Z2760 u22 22) u56 56),(R Z7086 u30 30),(R (R Z2760 u22 22) u56 56),(R (R Z2760 u22 22) u56 56)⟩⟩,⟨⟨Z194,Z4010,Z194,Z194⟩,⟨(R Z1143 u88 88),Z5198,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2155,(R Z6345 u64 64),Z2155,Z2155⟩,⟨(R Z2971 u26 26),(R (R Z7394 u16 16) u64 64),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z369,Z4252,Z369,Z369⟩,⟨(R u29 (R Z1492 u13 13) 29),Z5395,(R u29 (R Z1492 u13 13) 29),(R u29 (R Z1492 u13 13) 29)⟩,⟨(R u109 Z2320 109),Z6604,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3260,(R Z7783 u30 30),Z3260,Z3260⟩⟩,⟨⟨(R Z587 u16 16),Z4632,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1782,Z5806,Z1782,Z1782⟩,⟨(R u49 Z2529 49),(R (R Z6828 u64 64) u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3489⟩⟩,⟨⟨⟨Z87,Z3774,Z87,Z87⟩,⟨(R u91 (R u87 Z979 87) 91),Z4928,(R u91 (R u87 Z979 87) 91),(R u91 (R u87 Z979 87) 91)⟩,⟨Z2017,Z6184,Z2017,Z2017⟩,⟨Z2780,(R Z7251 u92 92),Z2780,Z2780⟩⟩,⟨⟨(R u14 Z258 14),Z4047,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R (R u87 Z1197 87) u88 88),Z5269,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨(R u43 Z2217 43),Z6432,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u107 (R u91 Z3044 91) 107),(R (R Z7452 u64 64) u92 92),(R u107 (R u91 Z3044 91) 107),(R u107 (R u91 Z3044 91) 107)⟩⟩,⟨⟨(R Z400 u88 88),Z4312,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1608,(R Z5471 u22 22),Z1608,Z1608⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6665,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3318⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z4691,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1850,Z5845,Z1850,Z1850⟩,⟨(R u49 Z2587 49),Z6871,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3550⟩⟩,⟨⟨⟨Z154,Z3859,Z154,Z154⟩,⟨Z1004,(R Z4957 u22 22),Z1004,Z1004⟩,⟨Z2062,(R (R Z6248 u16 16) u88 88),Z2062,Z2062⟩,⟨(R u120 (R u87 Z2823 87) 120),(R (R (R Z7333 u16 16) u88 88) u92 92),(R u120 (R u87 Z2823 87) 120),(R u120 (R u87 Z2823 87) 120)⟩⟩,⟨⟨Z302,Z4102,Z302,Z302⟩,⟨(R u90 Z1340 90),Z5292,(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R u107 Z2237 107),(R Z6488 u88 88),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7646 u88 88) u92 92),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u14 Z477 14),(R Z4364 u22 22),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R Z1674 u92 92),(R Z5494 u22 22),(R Z1674 u92 92),(R Z1674 u92 92)⟩,⟨Z2480,(R Z6732 u16 16),Z2480,Z2480⟩,Z3373⟩,⟨⟨Z774,Z4742,Z774,Z774⟩,⟨Z1884,(R Z5992 u92 92),Z1884,Z1884⟩,⟨(R Z2651 u56 56),(R Z6926 u16 16),(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3683,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4805 u22 22),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1950,(R Z6065 u30 30),Z1950,Z1950⟩,⟨(R u113 Z2714 113),Z7025,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z181,Z3886,Z181,Z181⟩,⟨(R Z1093 u93 93),Z5030,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z2093,Z6300,Z2093,Z2093⟩,⟨(R u49 Z2908 49),(R (R Z7367 u16 16) u30 30),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u87 Z345 87),Z4228,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R (R u91 Z1411 91) u92 92),Z5375,(R (R u91 Z1411 91) u92 92),(R (R u91 Z1411 91) u92 92)⟩,⟨(R u107 Z2275 107),(R Z6572 u30 30),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3205,(R Z7748 u92 92),Z3205,Z3205⟩⟩,⟨⟨(R u107 (R u91 Z548 91) 107),Z4584,(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,⟨Z1768,Z5773,Z1768,Z1768⟩,⟨(R u113 Z2515 113),(R Z6784 u30 30),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3741,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u90 Z924 90),Z4882,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1990,(R Z6124 u88 88),Z1990,Z1990⟩,⟨Z2768,(R (R Z7128 u30 30) u92 92),Z2768,Z2768⟩⟩,⟨⟨(R u1 Z206 1),Z4024,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1185 87),Z5203,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R Z2178 u46 46),(R Z6368 u30 30),(R Z2178 u46 46),(R Z2178 u46 46)⟩,⟨Z2989,(R Z7402 u30 30),Z2989,Z2989⟩⟩,⟨⟨(R Z378 u16 16),(R Z4256 u22 22),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u90 Z1563 90),Z5402,(R u90 Z1563 90),(R u90 Z1563 90)⟩,⟨(R u109 Z2324 109),Z6624,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u120 Z3292 120),(R (R Z7796 u30 30) u64 64),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨(R Z591 u16 16),Z4647,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u43 Z1793 43),Z5817,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2549 113),(R Z6842 u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3810,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z990,Z4932,Z990,Z990⟩,⟨Z2044,Z6204,Z2044,Z2044⟩,⟨Z2804,(R (R Z7295 u16 16) u88 88),Z2804,Z2804⟩⟩,⟨⟨Z277,Z4060,Z277,Z277⟩,⟨(R (R Z1222 u22 22) u23 23),Z5275,(R (R Z1222 u22 22) u23 23),(R (R Z1222 u22 22) u23 23)⟩,⟨(R u43 Z2222 43),(R (R Z6456 u88 88) u92 92),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u60 Z3061 60),(R (R Z7502 u88 88) u92 92),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R Z404 u88 88),(R Z4332 u22 22),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u87 Z1618 87),(R Z5476 u22 22),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6685 u64 64),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3322⟩,⟨⟨(R (R (R (R u14 Z697 14) u16 16) u30 30) u46 46),Z4705,(R (R (R (R u14 Z697 14) u16 16) u30 30) u46 46),(R (R (R (R u14 Z697 14) u16 16) u30 30) u46 46)⟩,⟨Z1859,Z5856,Z1859,Z1859⟩,⟨(R u113 Z2604 113),(R Z6885 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3557⟩⟩,⟨⟨⟨Z160,Z3863,Z160,Z160⟩,⟨Z1008,(R Z4961 u22 22),Z1008,Z1008⟩,⟨Z2077,(R (R Z6257 u16 16) u30 30),Z2077,Z2077⟩,⟨(R u120 Z2867 120),(R (R Z7341 u16 16) u88 88),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z309,Z4115,Z309,Z309⟩,⟨(R u90 Z1350 90),Z5298,(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨(R u107 Z2241 107),(R Z6500 u30 30),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u109 Z3139 109),(R (R Z7654 u30 30) u88 88),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u90 Z495 90),(R Z4368 u22 22),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1678,(R Z5502 u22 22),Z1678,Z1678⟩,⟨Z2484,Z6742,Z2484,Z2484⟩,Z3392⟩,⟨⟨Z809,Z4750,Z809,Z809⟩,⟨Z1888,Z6008,Z1888,Z1888⟩,⟨(R u120 Z2666 120),(R Z6930 u16 16),(R u120 Z2666 120),(R u120 Z2666 120)⟩,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3654,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z820,Z4779,Z820,Z820⟩,⟨(R u45 Z1899 45),Z6032,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2681,(R (R Z6981 u64 64) u88 88),Z2681,Z2681⟩⟩,⟨⟨Z166,Z3875,Z166,Z166⟩,⟨Z1031,Z5014,Z1031,Z1031⟩,⟨Z2082,(R Z6265 u16 16),Z2082,Z2082⟩,⟨(R u120 Z2877 120),(R (R Z7354 u16 16) u92 92),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R u87 Z329 87),Z4120,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R (R u90 Z1355 90) u92 92),Z5312,(R (R u90 Z1355 90) u92 92),(R (R u90 Z1355 90) u92 92)⟩,⟨(R u43 Z2246 43),(R (R Z6536 u30 30) u92 92),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3163,(R Z7673 u88 88),Z3163,Z3163⟩⟩,⟨⟨(R Z507 u78 78),Z4562,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5756,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2492 49),(R Z6766 u16 16),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3712,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4812 u22 22),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1962,Z6076,Z1962,Z1962⟩,⟨(R u113 Z2726 113),(R (R Z7059 u16 16) u30 30),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z187,Z3976,Z187,Z187⟩,⟨Z1130,Z5042,Z1130,Z1130⟩,⟨(R u45 (R u43 Z2113 43) 45),Z6320,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨Z2942,(R Z7377 u16 16),Z2942,Z2942⟩⟩,⟨⟨Z356,Z4233,Z356,Z356⟩,⟨(R u60 Z1433 60),Z5382,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u46 46),(R Z6584 u30 30),(R (R u45 (R Z2312 u13 13) 45) u46 46),(R (R u45 (R Z2312 u13 13) 45) u46 46)⟩,⟨Z3210,(R (R Z7762 u64 64) u92 92),Z3210,Z3210⟩⟩,⟨⟨(R u107 (R u91 Z558 91) 107),Z4600,(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨Z1774,Z5782,Z1774,Z1774⟩,⟨(R u113 Z2521 113),Z6800,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3761,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z957 u23 23) u27 27),Z4893,(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨Z1995,Z6152,Z1995,Z1995⟩,⟨(R u120 Z2773 120),(R Z7181 u16 16),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u65 Z231 65),Z4032,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u87 Z1190 87),(R Z5214 u22 22),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2203,(R Z6400 u64 64),Z2203,Z2203⟩,⟨Z2999,(R Z7410 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z384,Z4288,Z384,Z384⟩,⟨Z1582,Z5411,Z1582,Z1582⟩,⟨(R u109 Z2356 109),Z6636,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3300⟩,⟨⟨Z613,Z4672,Z613,Z613⟩,⟨(R u107 Z1828 107),Z5827,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2554 113),(R Z6850 u30 30),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3818,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z995,Z4943,Z995,Z995⟩,⟨Z2050,(R Z6232 u64 64),Z2050,Z2050⟩,⟨(R u120 Z2816 120),(R Z7305 u16 16),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨Z292,Z4084,Z292,Z292⟩,⟨Z1254,Z5280,Z1254,Z1254⟩,⟨(R u107 Z2227 107),(R Z6468 u88 88),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u60 Z3076 60),(R Z7533 u30 30),(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4347 u22 22),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5483 u22 22),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R (R Z2456 u46 46) u64 64),(R Z6712 u64 64),(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,Z3328⟩,⟨⟨Z751,Z4730,Z751,Z751⟩,⟨Z1867,Z5956,Z1867,Z1867⟩,⟨Z2626,(R Z6901 u16 16),Z2626,Z2626⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3668,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z824 u78 78),Z4789,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u109 Z1924 109),Z6044,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2688 49),(R (R Z7000 u64 64) u92 92),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z174,Z3879,Z174,Z174⟩,⟨(R Z1039 u92 92),Z5020,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2086,(R Z6273 u16 16),Z2086,Z2086⟩,⟨(R u120 Z2887 120),(R (R Z7358 u16 16) u92 92),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R u87 Z334 87),Z4213,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R (R u90 Z1359 90) u92 92),(R Z5320 u22 22),(R (R u90 Z1359 90) u92 92),(R (R u90 Z1359 90) u92 92)⟩,⟨(R u60 (R u43 Z2250 43) 60),(R Z6548 u92 92),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨(R (R Z3183 u30 30) u46 46),(R (R Z7733 u30 30) u92 92),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨(R u43 Z521 43),Z4567,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1744,Z5762,Z1744,Z1744⟩,⟨(R u113 Z2507 113),(R Z6773 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3432⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3719,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z906 u22 22),Z4862,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R Z1968 u46 46),Z6088,(R Z1968 u46 46),(R Z1968 u46 46)⟩,⟨Z2751,(R Z7064 u16 16),Z2751,Z2751⟩⟩,⟨⟨Z191,(R Z3990 u22 22),Z191,Z191⟩,⟨Z1140,Z5050,Z1140,Z1140⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6336,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u60 Z2957 60),(R (R Z7387 u16 16) u64 64),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨Z363,Z4246,Z363,Z363⟩,⟨(R (R u29 (R Z1489 u13 13) 29) u30 30),Z5389,(R (R u29 (R Z1489 u13 13) 29) u30 30),(R (R u29 (R Z1489 u13 13) 29) u30 30)⟩,⟨(R u109 Z2316 109),(R Z6596 u30 30),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3235 u64 64),(R Z7777 u30 30),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z573,Z4624,Z573,Z573⟩,⟨Z1779,Z5797,Z1779,Z1779⟩,⟨(R u49 Z2526 49),(R (R Z6820 u30 30) u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3765,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u91 (R u87 Z967 87) 91),Z4921,(R u91 (R u87 Z967 87) 91),(R u91 (R u87 Z967 87) 91)⟩,⟨Z2008,(R Z6172 u16 16),Z2008,Z2008⟩,⟨Z2777,Z7196,Z2777,Z2777⟩⟩,⟨⟨Z247,Z4044,Z247,Z247⟩,⟨(R u87 Z1194 87),(R Z5220 u22 22),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u43 Z2213 43),Z6420,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u107 Z3037 107),(R (R Z7433 u64 64) u88 88),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z392,Z4308,Z392,Z392⟩,⟨(R u91 Z1605 91),(R Z5466 u22 22),(R u91 Z1605 91),(R u91 Z1605 91)⟩,⟨(R u109 Z2361 109),(R Z6649 u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u120 Z3310 120)⟩,⟨⟨(R Z617 u92 92),Z4688,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1841,Z5838,Z1841,Z1841⟩,⟨(R u113 Z2558 113),Z6863,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3545⟩⟩,⟨⟨⟨Z141,Z3849,Z141,Z141⟩,⟨Z1001,Z4950,Z1001,Z1001⟩,⟨Z2056,(R Z6244 u16 16),Z2056,Z2056⟩,⟨(R u120 (R u87 Z2820 87) 120),(R (R Z7319 u16 16) u64 64),(R u120 (R u87 Z2820 87) 120),(R u120 (R u87 Z2820 87) 120)⟩⟩,⟨⟨(R Z298 u78 78),Z4096,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u91 Z1296 91),Z5287,(R u91 Z1296 91),(R u91 Z1296 91)⟩,⟨(R u107 Z2234 107),(R Z6476 u88 88),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u45 Z3108 45),(R (R Z7634 u30 30) u88 88),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u14 Z466 14),(R Z4351 u22 22),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1667,(R Z5489 u22 22),Z1667,Z1667⟩,⟨Z2476,(R Z6721 u92 92),Z2476,Z2476⟩,Z3357⟩,⟨⟨Z758,Z4735,Z758,Z758⟩,⟨Z1879,Z5972,Z1879,Z1879⟩,⟨(R u60 Z2642 60),(R (R Z6922 u16 16) u92 92),(R u60 Z2642 60),(R u60 Z2642 60)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3679,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z829 u78 78),Z4798,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1939,(R Z6056 u88 88),Z1939,Z1939⟩,⟨(R u49 Z2700 49),Z7016,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z178,Z3883,Z178,Z178⟩,⟨(R (R Z1065 u22 22) u23 23),Z5024,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z2090,(R (R Z6289 u16 16) u64 64),Z2090,Z2090⟩,⟨(R u120 (R Z2891 u88 88) 120),(R (R Z7363 u16 16) u30 30),(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨Z341,Z4220,Z341,Z341⟩,⟨(R (R u91 Z1408 91) u92 92),(R Z5326 u22 22),(R (R u91 Z1408 91) u92 92),(R (R u91 Z1408 91) u92 92)⟩,⟨(R u107 Z2270 107),(R Z6564 u92 92),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3197,(R (R Z7737 u30 30) u92 92),Z3197,Z3197⟩⟩,⟨⟨(R u107 Z542 107),Z4581,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1754,Z5768,Z1754,Z1754⟩,⟨(R u113 Z2511 113),(R (R Z6778 u16 16) u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3735,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z921,Z4870,Z921,Z921⟩,⟨Z1982,(R Z6100 u64 64),Z1982,Z1982⟩,⟨(R u120 Z2762 120),(R (R Z7109 u30 30) u88 88),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u1 Z195 1),Z4012,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1144 u88 88),Z5200,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2175,(R Z6348 u64 64),Z2175,Z2175⟩,⟨Z2978,(R (R Z7397 u16 16) u64 64),Z2978,Z2978⟩⟩,⟨⟨Z372,(R Z4253 u22 22),Z372,Z372⟩,⟨(R u90 Z1556 90),Z5396,(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨(R u109 Z2321 109),Z6612,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3261,(R Z7785 u30 30),Z3261,Z3261⟩⟩,⟨⟨(R Z588 u16 16),Z4644,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1784,Z5809,Z1784,Z1784⟩,⟨(R u49 Z2530 49),(R Z6830 u30 30),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3491⟩⟩,⟨⟨⟨Z88,Z3793,Z88,Z88⟩,⟨(R u91 (R u87 Z980 87) 91),Z4929,(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,⟨Z2018,(R Z6188 u88 88),Z2018,Z2018⟩,⟨Z2785,Z7272,Z2785,Z2785⟩⟩,⟨⟨(R u14 Z262 14),Z4048,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R (R u87 Z1198 87) u88 88),Z5270,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨(R u43 Z2218 43),Z6436,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u107 (R u91 Z3045 91) 107),(R Z7455 u30 30),(R u107 (R u91 Z3045 91) 107),(R u107 (R u91 Z3045 91) 107)⟩⟩,⟨⟨Z401,(R Z4329 u22 22),Z401,Z401⟩,⟨(R u91 (R u87 Z1615 87) 91),(R Z5472 u22 22),(R u91 (R u87 Z1615 87) 91),(R u91 (R u87 Z1615 87) 91)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6669 u64 64),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3319⟩,⟨⟨(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),Z4692,(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46)⟩,⟨Z1853,Z5846,Z1853,Z1853⟩,⟨(R u49 Z2588 49),Z6872,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3551⟩⟩,⟨⟨⟨Z156,Z3860,Z156,Z156⟩,⟨Z1005,(R Z4958 u22 22),Z1005,Z1005⟩,⟨Z2064,(R (R Z6253 u16 16) u92 92),Z2064,Z2064⟩,⟨(R u87 Z2828 87),(R (R (R Z7334 u16 16) u30 30) u88 88),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z304,Z4104,Z304,Z304⟩,⟨(R u90 Z1341 90),Z5293,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u107 Z2238 107),(R (R Z6489 u64 64) u88 88),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z7647 u88 88) u92 92),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R Z483 u26 26),(R Z4365 u22 22),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R Z1675 u88 88),(R Z5497 u22 22),(R Z1675 u88 88),(R Z1675 u88 88)⟩,⟨Z2481,(R Z6736 u88 88),Z2481,Z2481⟩,Z3375⟩,⟨⟨Z775,Z4745,Z775,Z775⟩,⟨Z1885,(R Z5995 u30 30),Z1885,Z1885⟩,⟨(R u120 Z2660 120),(R Z6927 u16 16),(R u120 Z2660 120),(R u120 Z2660 120)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3684,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4806 u22 22),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1953,(R Z6068 u30 30),Z1953,Z1953⟩,⟨(R u113 Z2718 113),(R Z7026 u64 64),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z182,Z3934,Z182,Z182⟩,⟨Z1126,Z5034,Z1126,Z1126⟩,⟨(R u120 Z2094 120),(R Z6304 u88 88),(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨(R u113 Z2924 113),(R (R (R Z7369 u16 16) u30 30) u64 64),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u87 Z346 87),Z4229,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u91 Z1412 91),Z5376,(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨(R u107 Z2277 107),(R Z6573 u30 30),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3206,(R Z7750 u92 92),Z3206,Z3206⟩⟩,⟨⟨(R u107 Z551 107),Z4586,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1769,Z5774,Z1769,Z1769⟩,⟨(R u113 Z2516 113),Z6787,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3756,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u90 Z926 90),Z4883,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1991,(R Z6132 u92 92),Z1991,Z1991⟩,⟨Z2769,(R Z7139 u30 30),Z2769,Z2769⟩⟩,⟨⟨(R u1 Z207 1),Z4025,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u87 Z1186 87),Z5206,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2196,Z6376,Z2196,Z2196⟩,⟨(R u90 Z2990 90),Z7404,(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R Z379 u16 16),Z4274,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R (R Z1569 u78 78) u93 93),Z5403,(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨(R u109 Z2325 109),(R Z6628 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3293,Z7818,Z3293,Z3293⟩⟩,⟨⟨Z596,Z4648,Z596,Z596⟩,⟨(R u107 Z1815 107),Z5818,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2550 113),(R Z6843 u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3811,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z991,Z4935,Z991,Z991⟩,⟨Z2046,Z6208,Z2046,Z2046⟩,⟨(R (R Z2809 u23 23) u56 56),(R (R Z7297 u16 16) u92 92),(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨Z283,(R Z4061 u22 22),Z283,Z283⟩,⟨(R (R (R Z1223 u22 22) u23 23) u56 56),Z5276,(R (R (R Z1223 u22 22) u23 23) u56 56),(R (R (R Z1223 u22 22) u23 23) u56 56)⟩,⟨(R u43 Z2223 43),(R (R Z6457 u30 30) u88 88),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u60 Z3067 60),(R (R Z7503 u30 30) u88 88),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z405 u88 88),(R Z4336 u22 22),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1625,(R Z5479 u22 22),Z1625,Z1625⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6688 u64 64),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3323⟩,⟨⟨Z724,Z4706,Z724,Z724⟩,⟨Z1861,Z5862,Z1861,Z1861⟩,⟨(R u113 Z2605 113),(R Z6889 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3560⟩⟩,⟨⟨⟨Z161,Z3866,Z161,Z161⟩,⟨Z1009,(R Z4964 u22 22),Z1009,Z1009⟩,⟨(R u120 Z2078 120),(R (R Z6259 u16 16) u30 30),(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R u120 Z2868 120),(R (R (R Z7342 u16 16) u64 64) u88 88),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z315,Z4116,Z315,Z315⟩,⟨(R u90 Z1351 90),Z5301,(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨Z2242,Z6508,Z2242,Z2242⟩,⟨(R u109 Z3143 109),(R (R Z7656 u30 30) u88 88),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u90 Z499 90),Z4554,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5508 u22 22),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2485,Z6758,Z2485,Z2485⟩,Z3394⟩,⟨⟨Z810,Z4768,Z810,Z810⟩,⟨Z1889,Z6012,Z1889,Z1889⟩,⟨(R u120 Z2667 120),(R (R Z6931 u16 16) u64 64),(R u120 Z2667 120),(R u120 Z2667 120)⟩,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3656,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z821,Z4782,Z821,Z821⟩,⟨(R u45 Z1905 45),Z6036,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u49 Z2682 49),(R (R Z6992 u30 30) u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z167,Z3876,Z167,Z167⟩,⟨(R (R Z1036 u88 88) u92 92),Z5015,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R u120 Z2083 120),(R Z6269 u16 16),(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R u120 Z2878 120),(R (R Z7355 u16 16) u92 92),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z330,Z4192,Z330,Z330⟩,⟨(R (R u90 Z1356 90) u92 92),(R Z5317 u22 22),(R (R u90 Z1356 90) u92 92),(R (R u90 Z1356 90) u92 92)⟩,⟨(R u43 Z2247 43),(R Z6540 u92 92),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z7681 u64 64) u88 88),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z512,Z4564,Z512,Z512⟩,⟨Z1731,Z5759,Z1731,Z1731⟩,⟨(R u49 Z2495 49),(R (R Z6767 u16 16) u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3713,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z883,Z4859,Z883,Z883⟩,⟨(R Z1964 u46 46),Z6077,(R Z1964 u46 46),(R Z1964 u46 46)⟩,⟨Z2731,(R Z7061 u16 16),Z2731,Z2731⟩⟩,⟨⟨Z188,Z3984,Z188,Z188⟩,⟨Z1131,Z5045,Z1131,Z1131⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6324,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2946,(R (R Z7382 u16 16) u64 64),Z2946,Z2946⟩⟩,⟨⟨Z357,Z4234,Z357,Z357⟩,⟨(R (R Z1434 u26 26) u27 27),Z5383,(R (R Z1434 u26 26) u27 27),(R (R Z1434 u26 26) u27 27)⟩,⟨(R u109 Z2313 109),(R Z6585 u30 30),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3211,(R Z7770 u30 30),Z3211,Z3211⟩⟩,⟨⟨Z565,Z4604,Z565,Z565⟩,⟨Z1775,Z5788,Z1775,Z1775⟩,⟨Z2522,(R Z6809 u30 30),Z2522,Z2522⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3762,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z958 u23 23) u27 27),Z4896,(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨Z1996,Z6156,Z1996,Z1996⟩,⟨(R u120 Z2774 120),(R Z7182 u16 16),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R u65 Z232 65),Z4041,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1191 87),(R Z5215 u22 22),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2204,(R Z6404 u88 88),Z2204,Z2204⟩,⟨(R u60 (R u43 Z3002 43) 60),(R (R Z7424 u88 88) u92 92),(R u60 (R u43 Z3002 43) 60),(R u60 (R u43 Z3002 43) 60)⟩⟩,⟨⟨Z386,Z4293,Z386,Z386⟩,⟨(R u29 Z1588 29),Z5417,(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R u109 Z2357 109),Z6640,(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u120 Z3304 120)⟩,⟨⟨(R Z614 u92 92),Z4673,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u107 Z1830 107),Z5830,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2555 113),(R Z6851 u30 30),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3823,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z996,Z4944,Z996,Z996⟩,⟨Z2051,(R Z6236 u16 16),Z2051,Z2051⟩,⟨(R u120 (R u87 Z2817 87) 120),(R (R Z7306 u16 16) u64 64),(R u120 (R u87 Z2817 87) 120),(R u120 (R u87 Z2817 87) 120)⟩⟩,⟨⟨(R Z294 u78 78),Z4088,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R Z1278 u26 26) u27 27),Z5283,(R (R Z1278 u26 26) u27 27),(R (R Z1278 u26 26) u27 27)⟩,⟨(R u107 Z2228 107),(R Z6469 u88 88),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7560 u64 64),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z455,(R Z4348 u22 22),Z455,Z455⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R Z5486 u22 22),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R (R Z2457 u16 16) u46 46),Z6713,(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,Z3339⟩,⟨⟨Z752,Z4731,Z752,Z752⟩,⟨Z1875,Z5960,Z1875,Z1875⟩,⟨Z2628,Z6911,Z2628,Z2628⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3671,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z825 u78 78),Z4793,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u109 Z1925 109),Z6048,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2692 49),(R Z7003 u30 30),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨Z175,Z3880,Z175,Z175⟩,⟨(R (R Z1040 u88 88) u92 92),Z5021,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R u120 Z2087 120),(R Z6276 u16 16),(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨(R u120 (R Z2888 u88 88) 120),(R (R Z7360 u16 16) u92 92),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨Z335,Z4214,Z335,Z335⟩,⟨(R u91 Z1397 91),(R Z5321 u22 22),(R u91 Z1397 91),(R u91 Z1397 91)⟩,⟨(R u43 Z2251 43),(R Z6552 u92 92),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R Z7734 u30 30) u92 92),(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u43 Z525 43),Z4568,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1745,Z5763,Z1745,Z1745⟩,⟨(R u113 Z2508 113),(R Z6774 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3433⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3721,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z907 u26 26),Z4863,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R Z1969 u46 46),Z6092,(R Z1969 u46 46),(R Z1969 u46 46)⟩,⟨(R (R Z2756 u22 22) u56 56),(R (R Z7067 u16 16) u64 64),(R (R Z2756 u22 22) u56 56),(R (R Z2756 u22 22) u56 56)⟩⟩,⟨⟨Z192,(R Z3991 u22 22),Z192,Z192⟩,⟨Z1141,Z5056,Z1141,Z1141⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6340,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u60 Z2958 60),(R Z7388 u16 16),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z365,Z4248,Z365,Z365⟩,⟨(R (R u29 (R Z1490 u13 13) 29) u30 30),Z5391,(R (R u29 (R Z1490 u13 13) 29) u30 30),(R (R u29 (R Z1490 u13 13) 29) u30 30)⟩,⟨(R u109 Z2317 109),(R (R Z6597 u30 30) u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3236 u64 64),(R (R Z7781 u30 30) u64 64),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z579,Z4626,Z579,Z579⟩,⟨Z1780,Z5801,Z1780,Z1780⟩,⟨(R u49 Z2527 49),(R Z6823 u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3769,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u87 Z968 87),(R Z4922 u22 22),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z2012,Z6176,Z2012,Z2012⟩,⟨Z2778,(R Z7232 u88 88),Z2778,Z2778⟩⟩,⟨⟨(R u14 Z249 14),Z4045,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R (R u87 Z1195 87) u88 88),(R Z5221 u22 22),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨(R u43 Z2214 43),Z6424,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u107 (R u91 Z3041 91) 107),(R Z7447 u92 92),(R u107 (R u91 Z3041 91) 107),(R u107 (R u91 Z3041 91) 107)⟩⟩,⟨⟨Z394,Z4309,Z394,Z394⟩,⟨(R u87 Z1606 87),(R Z5467 u22 22),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 Z2363 109),Z6656,(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R Z3313 u124 124)⟩,⟨⟨(R u109 Z657 109),Z4689,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1847,Z5841,Z1847,Z1847⟩,⟨(R u49 Z2576 49),Z6869,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3546⟩⟩,⟨⟨⟨Z148,Z3854,Z148,Z148⟩,⟨Z1002,Z4951,Z1002,Z1002⟩,⟨Z2058,(R (R Z6245 u16 16) u88 88),Z2058,Z2058⟩,⟨(R u120 Z2821 120),(R (R Z7322 u16 16) u92 92),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨(R Z299 u78 78),Z4098,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u90 Z1338 90),Z5290,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u107 Z2235 107),(R Z6480 u88 88),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u45 Z3113 45),(R (R (R Z7643 u30 30) u88 88) u92 92),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R u14 Z470 14),(R Z4352 u22 22),(R u14 Z470 14),(R u14 Z470 14)⟩,⟨(R (R Z1672 u88 88) u92 92),(R Z5492 u22 22),(R (R Z1672 u88 88) u92 92),(R (R Z1672 u88 88) u92 92)⟩,⟨Z2477,(R Z6722 u30 30),Z2477,Z2477⟩,Z3359⟩,⟨⟨Z772,(R Z4736 u22 22),Z772,Z772⟩,⟨Z1882,Z5980,Z1882,Z1882⟩,⟨(R u60 Z2643 60),(R (R Z6923 u16 16) u30 30),(R u60 Z2643 60),(R u60 Z2643 60)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3680,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4803 u22 22),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1943,Z6060,Z1943,Z1943⟩,⟨(R u113 Z2712 113),(R Z7021 u64 64),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z179,Z3884,Z179,Z179⟩,⟨(R u87 Z1071 87),Z5027,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u120 Z2091 120),(R (R Z6292 u16 16) u64 64),(R u120 Z2091 120),(R u120 Z2091 120)⟩,⟨(R u120 (R Z2892 u88 88) 120),(R (R Z7364 u16 16) u30 30),(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨(R u87 Z342 87),Z4222,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R (R u91 Z1409 91) u92 92),Z5373,(R (R u91 Z1409 91) u92 92),(R (R u91 Z1409 91) u92 92)⟩,⟨(R u107 Z2272 107),(R (R Z6565 u64 64) u92 92),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3199,(R (R Z7738 u30 30) u92 92),Z3199,Z3199⟩⟩,⟨⟨(R u107 Z545 107),Z4582,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1755,Z5769,Z1755,Z1755⟩,⟨(R u113 Z2512 113),(R Z6781 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3439⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3737,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z922,Z4875,Z922,Z922⟩,⟨Z1985,(R Z6108 u16 16),Z1985,Z1985⟩,⟨(R u120 Z2763 120),(R Z7112 u88 88),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u1 Z200 1),Z4016,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1145 u88 88),Z5201,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z2176 u46 46),(R Z6356 u88 88),(R Z2176 u46 46),(R Z2176 u46 46)⟩,⟨(R u90 Z2979 90),(R Z7399 u88 88),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4254 u22 22),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u90 Z1558 90),Z5398,(R u90 Z1558 90),(R u90 Z1558 90)⟩,⟨(R u109 Z2322 109),Z6616,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3262,(R (R Z7786 u30 30) u64 64),Z3262,Z3262⟩⟩,⟨⟨Z589,Z4645,Z589,Z589⟩,⟨(R u43 Z1789 43),Z5810,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2531 49),Z6833,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3794,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u91 Z982 91),Z4930,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z2021,(R Z6196 u92 92),Z2021,Z2021⟩,⟨Z2787,Z7281,Z2787,Z2787⟩⟩,⟨⟨(R Z270 u22 22),Z4054,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R (R u87 Z1199 87) u88 88),Z5271,(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨(R u43 Z2219 43),Z6444,(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨(R u60 Z3054 60),(R (R Z7460 u30 30) u64 64),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R Z402 u88 88),(R Z4330 u22 22),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u91 (R u87 Z1616 87) 91),(R Z5473 u22 22),(R u91 (R u87 Z1616 87) 91),(R u91 (R u87 Z1616 87) 91)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6676,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3320⟩,⟨⟨(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46),Z4702,(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46),(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46)⟩,⟨Z1856,Z5852,Z1856,Z1856⟩,⟨(R u113 Z2602 113),(R Z6877 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3553⟩⟩,⟨⟨⟨Z158,Z3861,Z158,Z158⟩,⟨Z1006,(R Z4959 u22 22),Z1006,Z1006⟩,⟨Z2067,(R (R Z6254 u16 16) u92 92),Z2067,Z2067⟩,⟨(R u87 Z2831 87),(R (R Z7337 u16 16) u88 88),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z305,Z4113,Z305,Z305⟩,⟨(R u90 Z1342 90),Z5296,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u107 Z2239 107),(R (R Z6492 u64 64) u88 88),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u109 Z3134 109),(R (R (R Z7651 u64 64) u88 88) u92 92),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u90 Z488 90),(R Z4366 u22 22),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R (R Z1676 u88 88) u92 92),(R Z5498 u22 22),(R (R Z1676 u88 88) u92 92),(R (R Z1676 u88 88) u92 92)⟩,⟨Z2482,(R Z6738 u92 92),Z2482,Z2482⟩,Z3378⟩,⟨⟨Z776,Z4746,Z776,Z776⟩,⟨Z1886,(R Z5996 u30 30),Z1886,Z1886⟩,⟨(R u120 Z2661 120),(R Z6928 u16 16),(R u120 Z2661 120),(R u120 Z2661 120)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3707,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4807 u22 22),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1955,Z6070,Z1955,Z1955⟩,⟨(R u113 Z2719 113),(R Z7030 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z184,Z3942,Z184,Z184⟩,⟨Z1127,Z5035,Z1127,Z1127⟩,⟨(R u120 Z2095 120),Z6308,(R u120 Z2095 120),(R u120 Z2095 120)⟩,⟨(R u113 Z2928 113),(R Z7370 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z348,Z4230,Z348,Z348⟩,⟨Z1430,Z5377,Z1430,Z1430⟩,⟨(R u45 Z2306 45),(R Z6576 u30 30),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3207,(R Z7751 u92 92),Z3207,Z3207⟩⟩,⟨⟨(R u107 (R u91 Z554 91) 107),Z4588,(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨Z1770,Z5777,Z1770,Z1770⟩,⟨(R u113 Z2517 113),Z6788,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3758,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u90 Z927 90),Z4888,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1992,(R Z6133 u30 30),Z1992,Z1992⟩,⟨Z2770,(R Z7141 u30 30),Z2770,Z2770⟩⟩,⟨⟨(R u1 Z213 1),Z4026,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u87 Z1187 87),Z5207,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2198,Z6380,Z2198,Z2198⟩,⟨(R u90 Z2991 90),Z7406,(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨Z380,Z4276,Z380,Z380⟩,⟨Z1572,Z5406,Z1572,Z1572⟩,⟨(R u109 Z2326 109),Z6629,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3294,Z7821,Z3294,Z3294⟩⟩,⟨⟨Z602,Z4652,Z602,Z602⟩,⟨(R u107 Z1818 107),Z5822,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2551 113),(R (R Z6847 u64 64) u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3813,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z992,Z4936,Z992,Z992⟩,⟨Z2047,Z6209,Z2047,Z2047⟩,⟨(R (R Z2810 u23 23) u56 56),(R (R Z7298 u16 16) u30 30),(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨Z285,(R Z4063 u22 22),Z285,Z285⟩,⟨(R (R (R Z1224 u22 22) u23 23) u56 56),Z5277,(R (R (R Z1224 u22 22) u23 23) u56 56),(R (R (R Z1224 u22 22) u23 23) u56 56)⟩,⟨(R u43 Z2224 43),(R (R Z6460 u30 30) u88 88),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7507 u88 88),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4340 u22 22),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1630,(R Z5480 u22 22),Z1630,Z1630⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6692,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3325⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4707,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨Z1862,Z5868,Z1862,Z1862⟩,⟨(R u113 Z2614 113),(R Z6892 u30 30),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3561⟩⟩,⟨⟨⟨Z162,Z3868,Z162,Z162⟩,⟨Z1018,(R Z4965 u22 22),Z1018,Z1018⟩,⟨Z2079,(R (R Z6260 u16 16) u30 30),Z2079,Z2079⟩,⟨(R u120 Z2869 120),(R (R Z7344 u16 16) u30 30),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z318,Z4117,Z318,Z318⟩,⟨(R u90 Z1352 90),Z5302,(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨(R u43 Z2243 43),Z6520,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u109 Z3145 109),(R (R Z7657 u30 30) u88 88),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z500,Z4556,Z500,Z500⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5753,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨Z2486,(R Z6763 u64 64),Z2486,Z2486⟩,Z3395⟩,⟨⟨Z811,(R Z4769 u22 22),Z811,Z811⟩,⟨Z1890,Z6016,Z1890,Z1890⟩,⟨Z2670,(R Z6958 u64 64),Z2670,Z2670⟩,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3658,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z822,Z4783,Z822,Z822⟩,⟨Z1913,(R Z6037 u16 16),Z1913,Z1913⟩,⟨(R u49 Z2686 49),(R Z6995 u92 92),(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z172,Z3877,Z172,Z172⟩,⟨(R (R Z1037 u88 88) u92 92),Z5016,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z2084,(R Z6271 u16 16),Z2084,Z2084⟩,⟨(R u120 Z2880 120),(R (R Z7356 u16 16) u92 92),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z331,(R Z4193 u22 22),Z331,Z331⟩,⟨(R (R u90 Z1357 90) u92 92),(R Z5318 u22 22),(R (R u90 Z1357 90) u92 92),(R (R u90 Z1357 90) u92 92)⟩,⟨(R u60 (R u43 Z2248 43) 60),(R Z6544 u92 92),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R Z7687 u64 64) u88 88),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u43 Z516 43),Z4565,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1742,Z5760,Z1742,Z1742⟩,⟨(R u49 Z2496 49),(R (R Z6769 u16 16) u92 92),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3715,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z904 u22 22) u26 26),Z4860,(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨(R Z1965 u46 46),Z6080,(R Z1965 u46 46),(R Z1965 u46 46)⟩,⟨Z2734,(R Z7062 u16 16),Z2734,Z2734⟩⟩,⟨⟨Z189,Z3988,Z189,Z189⟩,⟨Z1138,Z5046,Z1138,Z1138⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6328,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u60 Z2947 60),(R Z7383 u16 16),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z359,Z4235,Z359,Z359⟩,⟨(R u29 Z1477 29),Z5384,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2314 109),(R Z6588 u30 30),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3232 u64 64),(R (R Z7775 u30 30) u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z567,Z4616,Z567,Z567⟩,⟨Z1777,Z5790,Z1777,Z1777⟩,⟨(R u49 Z2523 49),Z6812,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3763,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z959 u23 23),Z4897,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z2000,(R Z6165 u64 64),Z2000,Z2000⟩,⟨(R u120 Z2775 120),(R Z7186 u16 16),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u65 Z239 65),Z4042,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1192 87),(R Z5216 u22 22),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2205,(R Z6412 u92 92),Z2205,Z2205⟩,⟨(R u60 (R u43 Z3005 43) 60),(R (R Z7425 u30 30) u88 88),(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩,⟨⟨Z388,Z4295,Z388,Z388⟩,⟨(R u91 (R u87 Z1603 87) 91),(R Z5464 u22 22),(R u91 (R u87 Z1603 87) 91),(R u91 (R u87 Z1603 87) 91)⟩,⟨(R u109 Z2358 109),Z6644,(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u120 Z3305 120)⟩,⟨⟨(R Z615 u92 92),Z4675,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1833,Z5831,Z1833,Z1833⟩,⟨(R u113 Z2556 113),(R (R Z6855 u30 30) u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3825,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z998,Z4946,Z998,Z998⟩,⟨Z2053,(R Z6238 u16 16),Z2053,Z2053⟩,⟨(R u120 Z2818 120),(R (R Z7311 u16 16) u30 30),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R Z295 u78 78),Z4089,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u91 (R u90 Z1283 90) 91),Z5284,(R u91 (R u90 Z1283 90) 91),(R u91 (R u90 Z1283 90) 91)⟩,⟨(R u107 Z2229 107),(R Z6472 u88 88),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z7569 u30 30) u88 88),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z459,(R Z4349 u22 22),Z459,Z459⟩,⟨Z1654,(R Z5487 u22 22),Z1654,Z1654⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),(R Z6715 u16 16),(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,Z3351⟩,⟨⟨Z753,Z4732,Z753,Z753⟩,⟨Z1876,Z5964,Z1876,Z1876⟩,⟨(R u60 Z2636 60),(R Z6917 u16 16),(R u60 Z2636 60),(R u60 Z2636 60)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3672,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z826 u78 78),Z4794,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u109 Z1930 109),Z6052,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2693 49),(R Z7004 u30 30),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z176,Z3881,Z176,Z176⟩,⟨(R (R Z1041 u88 88) u92 92),Z5022,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z2088,(R Z6280 u16 16),Z2088,Z2088⟩,⟨(R u120 (R Z2889 u88 88) 120),(R (R (R Z7361 u16 16) u64 64) u92 92),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R u87 Z336 87),Z4215,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u91 Z1401 91),(R Z5322 u22 22),(R u91 Z1401 91),(R u91 Z1401 91)⟩,⟨(R u60 (R u43 Z2252 43) 60),(R Z6556 u92 92),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨Z3195,(R (R Z7735 u30 30) u92 92),Z3195,Z3195⟩⟩,⟨⟨(R u43 Z530 43),Z4570,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1746,Z5766,Z1746,Z1746⟩,⟨(R u113 Z2509 113),(R Z6776 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3724,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z908 u22 22) u26 26),Z4866,(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z1976,Z6096,Z1976,Z1976⟩,⟨(R (R Z2757 u22 22) u56 56),(R Z7073 u30 30),(R (R Z2757 u22 22) u56 56),(R (R Z2757 u22 22) u56 56)⟩⟩,⟨⟨Z193,(R Z3992 u22 22),Z193,Z193⟩,⟨(R Z1142 u88 88),(R Z5193 u22 22),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6344,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u60 Z2960 60),(R (R Z7391 u16 16) u64 64),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨Z366,Z4250,Z366,Z366⟩,⟨(R (R u29 (R Z1491 u13 13) 29) u30 30),Z5392,(R (R u29 (R Z1491 u13 13) 29) u30 30),(R (R u29 (R Z1491 u13 13) 29) u30 30)⟩,⟨(R u109 Z2319 109),(R (R Z6600 u30 30) u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3258,(R Z7782 u30 30),Z3258,Z3258⟩⟩,⟨⟨(R Z586 u16 16),Z4628,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1781,Z5802,Z1781,Z1781⟩,⟨(R u49 Z2528 49),(R Z6824 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3773,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u91 Z970 91),Z4927,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z2015,Z6180,Z2015,Z2015⟩,⟨Z2779,(R (R Z7248 u30 30) u92 92),Z2779,Z2779⟩⟩,⟨⟨(R u14 Z256 14),Z4046,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R (R u87 Z1196 87) u88 88),Z5268,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨(R u43 Z2216 43),Z6428,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u107 Z3042 107),(R Z7448 u92 92),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z397,Z4311,Z397,Z397⟩,⟨(R u87 Z1607 87),(R Z5468 u22 22),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨Z2382,Z6664,Z2382,Z2382⟩,Z3317⟩,⟨⟨(R u109 Z659 109),Z4690,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1849,Z5842,Z1849,Z1849⟩,⟨(R u49 Z2579 49),Z6870,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3547⟩⟩,⟨⟨⟨Z150,Z3858,Z150,Z150⟩,⟨Z1003,(R Z4956 u22 22),Z1003,Z1003⟩,⟨Z2060,(R (R Z6246 u16 16) u88 88),Z2060,Z2060⟩,⟨(R u120 (R u87 Z2822 87) 120),(R (R Z7323 u16 16) u30 30),(R u120 (R u87 Z2822 87) 120),(R u120 (R u87 Z2822 87) 120)⟩⟩,⟨⟨Z300,Z4100,Z300,Z300⟩,⟨(R u90 Z1339 90),Z5291,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u107 Z2236 107),(R Z6484 u88 88),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7645 u88 88) u92 92),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u14 Z472 14),(R Z4362 u22 22),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R (R Z1673 u88 88) u92 92),(R Z5493 u22 22),(R (R Z1673 u88 88) u92 92),(R (R Z1673 u88 88) u92 92)⟩,⟨Z2479,Z6725,Z2479,Z2479⟩,Z3372⟩,⟨⟨Z773,Z4741,Z773,Z773⟩,⟨Z1883,(R Z5984 u88 88),Z1883,Z1883⟩,⟨(R u60 Z2648 60),(R Z6925 u16 16),(R u60 Z2648 60),(R u60 Z2648 60)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3682,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4804 u22 22),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1949,(R Z6064 u92 92),Z1949,Z1949⟩,⟨(R u113 Z2713 113),Z7022,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z180,Z3885,Z180,Z180⟩,⟨(R u87 Z1072 87),Z5028,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u120 Z2092 120),Z6296,(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R u49 Z2902 49),(R (R Z7365 u16 16) u30 30),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u87 Z343 87),Z4224,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R (R u91 Z1410 91) u92 92),Z5374,(R (R u91 Z1410 91) u92 92),(R (R u91 Z1410 91) u92 92)⟩,⟨(R u107 Z2273 107),(R (R Z6568 u64 64) u92 92),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3202,(R (R (R Z7740 u30 30) u64 64) u92 92),Z3202,Z3202⟩⟩,⟨⟨(R u107 Z547 107),Z4583,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1756,Z5772,Z1756,Z1756⟩,⟨(R u113 Z2513 113),(R Z6783 u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3739,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u90 Z923 90),Z4877,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1988,Z6112,Z1988,Z1988⟩,⟨(R u120 Z2764 120),(R Z7113 u88 88),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u1 Z201 1),Z4020,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1147 u88 88),Z5202,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z2177 u46 46),(R Z6364 u92 92),(R Z2177 u46 46),(R Z2177 u46 46)⟩,⟨(R u90 Z2982 90),(R Z7401 u92 92),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4255 u22 22),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1560,Z5401,Z1560,Z1560⟩,⟨(R u109 Z2323 109),Z6620,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3263,(R (R Z7790 u30 30) u64 64),Z3263,Z3263⟩⟩,⟨⟨(R Z590 u16 16),Z4646,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u43 Z1792 43),Z5816,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2532 49),(R (R Z6839 u30 30) u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3800,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z989,Z4931,Z989,Z989⟩,⟨Z2043,(R Z6200 u30 30),Z2043,Z2043⟩,⟨Z2801,(R Z7294 u16 16),Z2801,Z2801⟩⟩,⟨⟨Z276,Z4056,Z276,Z276⟩,⟨Z1218,Z5272,Z1218,Z1218⟩,⟨(R u43 Z2221 43),(R Z6452 u88 88),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u60 Z3056 60),(R Z7482 u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R Z403 u88 88),(R Z4331 u22 22),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u91 Z1617 91),(R Z5475 u22 22),(R u91 Z1617 91),(R u91 Z1617 91)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6684,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3321⟩,⟨⟨(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46),Z4704,(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46),(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46)⟩,⟨Z1858,Z5855,Z1858,Z1858⟩,⟨(R u113 Z2603 113),(R Z6883 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3555⟩⟩,⟨⟨⟨Z159,Z3862,Z159,Z159⟩,⟨Z1007,(R Z4960 u22 22),Z1007,Z1007⟩,⟨Z2076,(R (R Z6256 u16 16) u92 92),Z2076,Z2076⟩,⟨(R u87 Z2833 87),(R (R Z7338 u16 16) u88 88),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z307,Z4114,Z307,Z307⟩,⟨(R u90 Z1343 90),Z5297,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u107 Z2240 107),(R Z6496 u92 92),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u109 Z3137 109),(R (R Z7652 u30 30) u88 88),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z489,(R Z4367 u22 22),Z489,Z489⟩,⟨(R (R Z1677 u88 88) u92 92),(R Z5501 u22 22),(R (R Z1677 u88 88) u92 92),(R (R Z1677 u88 88) u92 92)⟩,⟨Z2483,(R Z6739 u30 30),Z2483,Z2483⟩,Z3388⟩,⟨⟨Z808,Z4749,Z808,Z808⟩,⟨Z1887,Z6000,Z1887,Z1887⟩,⟨Z2664,(R Z6929 u16 16),Z2664,Z2664⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3708,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4808 u22 22),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1956,Z6072,Z1956,Z1956⟩,⟨(R u113 Z2720 113),(R Z7036 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z185,Z3954,Z185,Z185⟩,⟨Z1128,Z5036,Z1128,Z1128⟩,⟨Z2097,(R Z6312 u92 92),Z2097,Z2097⟩,⟨(R u113 Z2930 113),(R Z7375 u16 16),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z353,Z4231,Z353,Z353⟩,⟨(R u60 Z1431 60),Z5380,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 Z2307 45),(R Z6577 u30 30),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3208,(R (R Z7753 u64 64) u92 92),Z3208,Z3208⟩⟩,⟨⟨(R u107 Z556 107),Z4592,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1771,Z5778,Z1771,Z1771⟩,⟨(R u113 Z2518 113),(R Z6792 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3759,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u90 Z929 90),Z4889,(R u90 Z929 90),(R u90 Z929 90)⟩,⟨Z1993,(R Z6136 u30 30),Z1993,Z1993⟩,⟨(R u120 Z2771 120),(R (R Z7178 u16 16) u92 92),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u65 Z221 65),Z4027,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1188 87),(R Z5212 u22 22),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2201,Z6388,Z2201,Z2201⟩,⟨(R u90 Z2992 90),Z7407,(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨Z381,Z4280,Z381,Z381⟩,⟨(R u29 Z1575 29),Z5407,(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R u109 Z2327 109),Z6632,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u120 Z3298 120),(R Z7822 u64 64),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨Z606,Z4656,Z606,Z606⟩,⟨(R u107 Z1819 107),Z5823,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2552 113),(R Z6848 u30 30),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3816,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z993,(R Z4937 u22 22),Z993,Z993⟩,⟨Z2048,Z6216,Z2048,Z2048⟩,⟨(R (R Z2811 u23 23) u56 56),(R Z7301 u16 16),(R (R Z2811 u23 23) u56 56),(R (R Z2811 u23 23) u56 56)⟩⟩,⟨⟨Z286,(R Z4064 u22 22),Z286,Z286⟩,⟨(R (R (R Z1225 u22 22) u23 23) u56 56),Z5278,(R (R (R Z1225 u22 22) u23 23) u56 56),(R (R (R Z1225 u22 22) u23 23) u56 56)⟩,⟨(R u43 Z2225 43),(R Z6464 u88 88),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R Z7522 u30 30) u92 92),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4344 u22 22),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z5481 u22 22),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6696,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3326⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4708,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1863,(R Z5950 u64 64),Z1863,Z1863⟩,⟨(R u113 Z2616 113),Z6895,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3586⟩⟩,⟨⟨⟨Z164,Z3873,Z164,Z164⟩,⟨Z1019,Z5012,Z1019,Z1019⟩,⟨Z2080,(R Z6261 u16 16),Z2080,Z2080⟩,⟨(R u120 Z2871 120),(R (R Z7352 u16 16) u64 64),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R Z323 u23 23),Z4118,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u90 Z1353 90),Z5305,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u43 Z2244 43),(R Z6529 u64 64),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z3153 u93 93),(R (R (R Z7659 u30 30) u64 64) u88 88),(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩,⟨⟨(R u90 Z501 90),Z4558,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5754,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2490 49),(R Z6764 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3399⟩,⟨⟨Z812,Z4774,Z812,Z812⟩,⟨(R u45 Z1892 45),Z6024,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u120 Z2673 120),(R (R Z6973 u30 30) u88 88),(R u120 Z2673 120),(R u120 Z2673 120)⟩,Z3652⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42511 ok42511)
