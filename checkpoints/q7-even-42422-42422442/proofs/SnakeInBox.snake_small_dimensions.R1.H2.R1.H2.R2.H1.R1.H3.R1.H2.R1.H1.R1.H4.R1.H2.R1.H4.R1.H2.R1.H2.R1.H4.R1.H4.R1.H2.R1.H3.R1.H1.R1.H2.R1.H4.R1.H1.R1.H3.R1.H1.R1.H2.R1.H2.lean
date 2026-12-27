import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s23830 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178861) (lf 57349) (lf 57349)) (node (lf 925761) (lf 927841590339813430) (lf 925761) (lf 925761)) (node (lf 62127843418185) (lf 1004417078864248894) (lf 62127843418185) (lf 62127843418185)) (node (lf 1957999) (lf 1153051262549065832) (lf 1957999) (lf 1957999))) (node (node (lf 900803497552822404) (lf 16644333688) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 66524816023607) (lf 8855446074954330406990) (lf 66524816023607) (lf 66524816023607)) (node (lf 9076798002143725928598) (lf 882780298319200264) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 16980549845)) (node (node (lf 12282159251) (lf 9150539907251877609496) (lf 12282159251) (lf 12282159251)) (node (lf 4362592317) (lf 1004393986301149204) (lf 4362592317) (lf 4362592317)) (node (lf 193520556769360) (lf 1062940782262845478) (lf 193520556769360) (lf 193520556769360)) (lf 1153060609204256988)) (node (node (lf 88859811120682653817520134) (lf 136352327729216) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 128107668971721) (lf 1098994318696153126) (lf 128107668971721) (lf 128107668971721)) (node (lf 16577781927) (lf 8560226089090658467876) (lf 16577781927) (lf 16577781927)) (lf 3211569))) (node (node (node (lf 1335435) (lf 3309941) (lf 1335435) (lf 1335435)) (node (lf 12416606373) (lf 1135017065582231598) (lf 12416606373) (lf 12416606373)) (node (lf 132506252353741) (lf 1099005866588143720) (lf 132506252353741) (lf 132506252353741)) (lf 62129856946257)) (node (node (lf 13758734475) (lf 918841539252813888) (lf 13758734475) (lf 13758734475)) (node (lf 12953526425) (lf 1004396184519131144) (lf 12953526425) (lf 12953526425)) (node (lf 15101272265) (lf 1153035862943596552) (lf 15101272265) (lf 15101272265)) (lf 2039929)) (node (node (lf 101715631349909) (lf 16912449576) (lf 101715631349909) (lf 101715631349909)) (node (lf 1630403) (lf 116009618112550) (lf 1630403) (lf 1630403)) (node (lf 1990885) (lf 1062947379332612146) (lf 1990885) (lf 1990885)) (lf 1157563659344281824)) (node (node (lf 3825541157) (lf 136353267253326) (lf 3825541157) (lf 3825541157)) (node (lf 13893197963) (lf 1062965521945559082) (lf 13893197963) (lf 13893197963)) (node (lf 136905372803301) (lf 140748897353770) (lf 136905372803301) (lf 136905372803301)) (lf 3326269))) (node (node (node (lf 1351813) (lf 3408255) (lf 1351813) (lf 1351813)) (node (lf 34638441930803) (lf 9150485882748046737466) (lf 34638441930803) (lf 34638441930803)) (node (lf 64327672045589) (lf 765699906710355976) (lf 64327672045589) (lf 64327672045589)) (lf 132507057856721)) (node (node (lf 663561) (lf 100065759117336) (lf 663561) (lf 663561)) (node (lf 105015911276699) (lf 1071979315988381704) (lf 105015911276699) (lf 105015911276699)) (node (lf 1826971) (lf 7010528438015769264142) (lf 1826971) (lf 1826971)) (lf 136904835801273)) (node (node (lf 1319067) (lf 13422362670) (lf 1319067) (lf 1319067)) (node (lf 5302198343) (lf 134154579869812) (lf 5302198343) (lf 5302198343)) (node (lf 7047258149) (lf 1044939577892864062) (lf 7047258149) (lf 7047258149)) (lf 3293449)) (node (node (lf 837764100167843978) (lf 105557411610664) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 15906513101) (lf 1062965522482430002) (lf 15906513101) (lf 15906513101)) (node (lf 16040960235) (lf 936856480001851452) (lf 16040960235) (lf 16040960235)) (lf 3391821))) (node (node (node (lf 11208351879) (lf 12215148598) (lf 11208351879) (lf 11208351879)) (node (lf 135802102669479) (lf 9298113881832055013440) (lf 135802102669479) (lf 135802102669479)) (node (lf 974871) (lf 1153011673687425032) (lf 974871) (lf 974871)) (lf 16846315699)) (node (node (lf 1220755) (lf 900814493675225112) (lf 1220755) (lf 1220755)) (node (lf 35738356244535) (lf 116008006680590) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101305037) (lf 828752502127525924) (lf 15101305037) (lf 15101305037)) (lf 16846250171)) (node (node (lf 1368227) (lf 138550679928886) (lf 1368227) (lf 1368227)) (node (lf 99135754527527676485877828) (lf 1004396186532397094) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15369543845) (lf 1071986464424575084) (lf 15369543845) (lf 15369543845)) (lf 3227941)) (node (node (lf 7449600047) (lf 1008911876090232872) (lf 7449600047) (lf 7449600047)) (node (lf 8781650092566125297862) (lf 122608297689148) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104396091627) (lf 140753863868476) (lf 139104396091627) (lf 139104396091627)) (lf 3375457)))) (node (node (node (node (lf 155655) (lf 3309933) (lf 155655) (lf 155655)) (node (lf 11289920815357227327522) (lf 1008922876307046484) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 7583965261) (lf 1099000917376532542) (lf 7583965261) (lf 7583965261)) (lf 7449731119)) (node (node (lf 2885804043) (lf 10939121704) (lf 2885804043) (lf 2885804043)) (node (lf 35737953443865) (lf 9298240000213807661152) (lf 35737953443865) (lf 35737953443865)) (node (lf 8120901717) (lf 140746615652360) (lf 8120901717) (lf 8120901717)) (lf 991351)) (node (node (lf 31337759301653) (lf 1409064) (lf 31337759301653) (lf 31337759301653)) (node (lf 106115691389089) (lf 950360686377500692) (lf 106115691389089) (lf 106115691389089)) (node (lf 8302034753247350751392) (lf 801734202898137130) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 210014640652350)) (node (node (lf 126456052375714) (lf 116561655005256) (lf 126456052375714) (lf 126456052375714)) (node (lf 8560262142083443769540) (lf 950360687853895722) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 66527500738633) (lf 1044926379994873894) (lf 66527500738633) (lf 66527500738633)) (lf 3227955))) (node (node (node (lf 1089541) (lf 3424633) (lf 1089541) (lf 1089541)) (node (lf 16443138213) (lf 1117009263874179118) (lf 16443138213) (lf 16443138213)) (node (lf 1080978823360118984) (lf 1099008065611399276) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 7584211025)) (node (node (lf 1171471) (lf 1116999922857476160) (lf 1171471) (lf 1171471)) (node (lf 1116998273120780440) (lf 1004403881100640264) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 14564270233) (lf 738678309348737038) (lf 14564270233) (lf 14564270233)) (lf 13872496543863466033208)) (node (node (lf 119309428007049) (lf 12886310976) (lf 119309428007049) (lf 119309428007049)) (node (lf 55531042086981) (lf 122607493185586) (lf 55531042086981) (lf 55531042086981)) (node (lf 1990887) (lf 1062950677867495480) (lf 1990887) (lf 1990887)) (lf 1157561459784024256)) (node (node (lf 57727112224777) (lf 136353669906516) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928820162629) (lf 1098994318964588586) (lf 59928820162629) (lf 59928820162629)) (node (lf 1117024664621465828) (lf 140749434224690) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3547567))) (node (node (node (lf 13221798021) (lf 3539327) (lf 13221798021) (lf 13221798021)) (node (lf 34638307581975) (lf 7822320312737077985344) (lf 34638307581975) (lf 34638307581975)) (node (lf 102762974726248130400632852) (lf 882793497022201864) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1153054011731837160)) (node (node (lf 1812111379) (lf 112160387203096) (lf 1812111379) (lf 1812111379)) (node (lf 138001260109995) (lf 140751649439752) (lf 138001260109995) (lf 138001260109995)) (node (lf 2056395) (lf 1071934784022216718) (lf 2056395) (lf 2056395)) (lf 9187586568371679461560)) (node (node (lf 1810581) (lf 15033172014) (lf 1810581) (lf 1810581)) (node (lf 13490512007) (lf 1004393987374891044) (lf 13490512007) (lf 13490512007)) (node (lf 7852564549) (lf 140750240350270) (lf 7852564549) (lf 7852564549)) (lf 3178773)) (node (node (lf 130303739125925) (lf 116553870065704) (lf 130303739125925) (lf 130303739125925)) (node (lf 1695823) (lf 122607895019576) (lf 1695823) (lf 1695823)) (node (lf 16846282987) (lf 1044949469739221052) (lf 16846282987) (lf 16846282987)) (lf 3440975))) (node (node (node (lf 7305658333200028598407) (lf 12482797626) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 100617327796375) (lf 8265069196502723313736) (lf 100617327796375) (lf 100617327796375)) (node (lf 1777863) (lf 1153012773199069192) (lf 1777863) (lf 1777863)) (lf 66528306045013)) (node (node (lf 14295441557) (lf 900803493190025240) (lf 14295441557) (lf 14295441557)) (node (lf 4362592303) (lf 1004410478573158414) (lf 4362592303) (lf 4362592303)) (node (lf 16980353237) (lf 936838893184614436) (lf 16980353237) (lf 16980353237)) (lf 68727329366077)) (node (node (lf 1315073083908046852) (lf 113262180548666) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 114912455614661) (lf 1004403883113906214) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047274567) (lf 7010510435711887654948) (lf 7047274567) (lf 7047274567)) (lf 3162407)) (node (node (lf 61026049810471) (lf 927853678659469352) (lf 61026049810471) (lf 61026049810471)) (node (lf 8781650092016033906830) (lf 122609505796156) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104396091621) (lf 8781587032269226901566) (lf 139104396091621) (lf 139104396091621)) (lf 3490145)))) (node (node (node (node (lf 1106053) (lf 3342703) (lf 1106053) (lf 1106053)) (node (lf 12282388627) (lf 1008906378532012078) (lf 12282388627) (lf 12282388627)) (node (lf 7584096337) (lf 1098994320709419076) (lf 7584096337) (lf 7584096337)) (lf 1080995317913796814)) (node (node (lf 1269899) (lf 138549404860456) (lf 1269899) (lf 1269899)) (node (lf 11511056563710617518104) (lf 950340894362599432) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 6510288921) (lf 1153025967338799112) (lf 6510288921) (lf 6510288921)) (lf 974951)) (node (node (lf 10330573011789929414664) (lf 12885426216) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 106115624272032) (lf 950373880517230612) (lf 106115624272032) (lf 106115624272032)) (node (lf 843877) (lf 936842191719497770) (lf 843877) (lf 843877)) (lf 141304224751809)) (node (node (lf 31338833174565) (lf 138551887888456) (lf 31338833174565) (lf 31338833174565)) (node (lf 8560262142083443769480) (lf 950363986388828202) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 66527500509225) (lf 8560145025396877279270) (lf 66527500509225) (lf 66527500509225)) (lf 3506487))) (node (node (node (lf 2483200005) (lf 3187075) (lf 2483200005) (lf 2483200005)) (node (lf 16443187349) (lf 9150449851752004452406) (lf 16443187349) (lf 16443187349)) (node (lf 696403) (lf 140753864745076) (lf 696403) (lf 696403)) (lf 7584161873)) (node (node (lf 113259295359110) (lf 1080973874818842696) (lf 113259295359110) (lf 113259295359110)) (node (lf 34638710399003) (lf 950367282642059272) (lf 34638710399003) (lf 34638710399003)) (node (lf 12765696388744587329562) (lf 828750301896310798) (lf 12765696388744587329562) (lf 12765696388744587329562)) (lf 141303956300021)) (node (node (lf 7969822186296669536392) (lf 14228488276) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 117111747322053) (lf 14966587452) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925315) (lf 107762877497404) (lf 1925315) (lf 1925315)) (lf 3285391)) (node (node (lf 1400875) (lf 138553498501216) (lf 1400875) (lf 1400875)) (node (lf 12249124497688531386436) (lf 1004403883919212594) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1117024664621449416) (lf 936849882932019256) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3293509))) (node (node (node (lf 2617368583) (lf 900827138058944536) (lf 2617368583) (lf 2617368583)) (node (lf 105015777091763) (lf 8265060184905422045248) (lf 105015777091763) (lf 105015777091763)) (node (lf 9003002018649834406036) (lf 1071944681372106760) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1153054011597586640)) (node (node (lf 12013723795) (lf 131951596797976) (lf 12013723795) (lf 12013723795)) (node (lf 1126004372998013082) (lf 1004392886386851854) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1810525) (lf 87970862825492) (lf 1810525) (lf 1810525)) (lf 1024123)) (node (node (lf 15101075617) (lf 102266795671606) (lf 15101075617) (lf 15101075617)) (node (lf 1646665) (lf 116009483075620) (lf 1646665) (lf 1646665)) (node (lf 16443580645) (lf 1062963872007028816) (lf 16443580645) (lf 16443580645)) (lf 3326229)) (node (node (lf 3154468903) (lf 864791188308672552) (lf 3154468903) (lf 3154468903)) (node (lf 12322920481182758551566) (lf 1044951124375568440) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 9224444023324234301610) (lf 140751447654460) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3490133))) (node (node (node (lf 4899282953) (lf 13423370312) (lf 4899282953) (lf 4899282953)) (node (lf 9076653869361651925158) (lf 8265069198701746569292) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2023635) (lf 7231925392399170682888) (lf 2023635) (lf 2023635)) (lf 139104664576213)) (node (node (lf 14295408773) (lf 7379562404179991855128) (lf 14295408773) (lf 14295408773)) (node (lf 106115691405495) (lf 1062965520066510862) (lf 106115691405495) (lf 106115691405495)) (node (lf 2072797) (lf 140748495519780) (lf 2072797) (lf 2072797)) (lf 141304224768245)) (node (node (lf 11611185285) (lf 136351925076026) (lf 11611185285) (lf 11611185285)) (node (lf 114912455614601) (lf 950367284655325222) (lf 114912455614601) (lf 114912455614601)) (node (lf 7986798631) (lf 765702100633337892) (lf 7986798631) (lf 7986798631)) (lf 3326247)) (node (node (lf 61026049777679) (lf 1080977167783411752) (lf 61026049777679) (lf 61026049777679)) (node (lf 62127843434573) (lf 129757338239036) (lf 62127843434573) (lf 62127843434573)) (node (lf 139104396091565) (lf 1153035866970128452) (lf 139104396091565) (lf 139104396091565)) (lf 3195235)))) (node (node (node (node (lf 1204359) (lf 3506547) (lf 1204359) (lf 1204359)) (node (lf 16308920467) (lf 1008911876090232878) (lf 16308920467) (lf 16308920467)) (node (lf 123709085573321) (lf 140751650029648) (lf 123709085573321) (lf 123709085573321)) (lf 131957436235982)) (node (node (lf 11476787339) (lf 136352529481848) (lf 11476787339) (lf 11476787339)) (node (lf 16711622839) (lf 1004392885984198664) (lf 16711622839) (lf 16711622839)) (node (lf 15101272277) (lf 8560226073697495678984) (lf 15101272277) (lf 15101272277)) (lf 16712130743)) (node (node (lf 10330573028832560971784) (lf 14227767336) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 140750441873568) (lf 1062965520469164052) (lf 140750441873568) (lf 140750441873568)) (node (lf 942187) (lf 97867272781874) (lf 942187) (lf 942187)) (lf 141303956250849)) (node (node (lf 2751782921) (lf 136353133035596) (lf 2751782921) (lf 2751782921)) (node (lf 7181279307) (lf 950373881993625642) (lf 7181279307) (lf 7181279307)) (node (lf 108807751488355205353373736) (lf 936842186350624810) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3277113))) (node (node (node (lf 10000343173) (lf 3416479) (lf 10000343173) (lf 10000343173)) (node (lf 134152768077972) (lf 9150593966940080570422) (lf 134152768077972) (lf 134152768077972)) (node (lf 1728707) (lf 8559928836122088685576) (lf 1728707) (lf 1728707)) (lf 141303419363561)) (node (node (lf 113259295359110) (lf 1135043458626453624) (lf 113259295359110) (lf 113259295359110)) (node (lf 34638576115755) (lf 1044951121154342920) (lf 34638576115755) (lf 34638576115755)) (node (lf 2056413) (lf 1098966279539032078) (lf 2056413) (lf 2056413)) (lf 141303956283625)) (node (node (lf 1269899) (lf 16912842876) (lf 1269899) (lf 1269899)) (node (lf 7822338331541218279556) (lf 127557510103144) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8929278100447367282850) (lf 130852622024764) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3482023)) (node (node (lf 10994736881380117200906) (lf 11543101480) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 15906480331) (lf 1004410480989077554) (lf 15906480331) (lf 15906480331)) (node (lf 7315742795) (lf 8707800052675719594040) (lf 7315742795) (lf 7315742795)) (lf 3408201))) (node (node (node (lf 10134560903) (lf 1409091) (lf 10134560903) (lf 10134560903)) (node (lf 105015777091751) (lf 8265069192104676802624) (lf 105015777091751) (lf 105015777091751)) (node (lf 729111) (lf 6789140484234552836104) (lf 729111) (lf 729111)) (lf 16577896691)) (node (node (lf 10182981044251920580612) (lf 819738698689347608) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1423205656265465914) (lf 950357387439915022) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 6241820749) (lf 1062930883168141332) (lf 6241820749) (lf 6241820749)) (lf 16980599027)) (node (node (lf 319523) (lf 116560447045686) (lf 319523) (lf 319523)) (node (lf 44535120437257) (lf 1044957720103157796) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676933) (lf 1062977066146562152) (lf 15906676933) (lf 15906676933)) (lf 3490073)) (node (node (lf 4228243495) (lf 1135009369000722472) (lf 4228243495) (lf 4228243495)) (node (lf 131405666967695) (lf 1071979319209607224) (lf 131405666967695) (lf 131405666967695)) (node (lf 13429788193594314408036) (lf 1071986461069115452) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3539287))) (node (node (node (lf 110511187370117) (lf 15033720928) (lf 110511187370117) (lf 110511187370117)) (node (lf 9076653868811560468630) (lf 9150593979034708475980) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826967) (lf 7010591485112017682440) (lf 1826967) (lf 1826967)) (lf 16980582645)) (node (node (lf 3691192343) (lf 9150485864056349065240) (lf 3691192343) (lf 3691192343)) (node (lf 12886466742) (lf 140751649488910) (lf 12886466742) (lf 12886466742)) (node (lf 1585320401323098192) (lf 91270203015206) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 1153060609606975724)) (node (node (lf 56628540203047) (lf 113262583201856) (lf 56628540203047) (lf 56628540203047)) (node (lf 114912455598217) (lf 1044957720237375526) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257863) (lf 1044925280483246116) (lf 15638257863) (lf 15638257863)) (lf 3260715)) (node (node (lf 532527) (lf 1135043453861691432) (lf 532527) (lf 532527)) (node (lf 62128917192783) (lf 17180549180) (lf 62128917192783) (lf 62128917192783)) (node (lf 9298240007368016167116) (lf 8781713142954398154832) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3211625))))) (node (node (node (node (node (lf 90117) (lf 3195245) (lf 90117) (lf 90117)) (node (lf 1369155863667130408) (lf 1116992774689718326) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 5436448841) (lf 1044957721847988286) (lf 5436448841) (lf 5436448841)) (node (lf 7584211023) (lf 1153052362060709992) (lf 7584211023) (lf 7584211023))) (node (node (lf 109961364447366) (lf 16644595832) (lf 109961364447366) (lf 109961364447366)) (node (lf 31339772715033) (lf 9150593980134220103758) (lf 31339772715033) (lf 31339772715033)) (node (lf 1777753) (lf 936823494652952584) (lf 1777753) (lf 1777753)) (lf 16443547861)) (node (node (lf 12282159239) (lf 8855446045267516456984) (lf 12282159239) (lf 12282159239)) (node (lf 4362592313) (lf 950352989795991572) (lf 4362592313) (lf 4362592313)) (node (lf 141302345441441) (lf 1071947981517602854) (lf 141302345441441) (lf 141302345441441)) (lf 210014909153390)) (node (node (lf 88859811120685952352403462) (lf 138551351017536) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 119311039013001) (lf 1099000915765919782) (lf 119311039013001) (lf 119311039013001)) (node (lf 15503777959) (lf 765703200144965670) (lf 15503777959) (lf 15503777959)) (lf 3244337))) (node (node (node (lf 1597579) (lf 3252619) (lf 1597579) (lf 1597579)) (node (lf 12416606357) (lf 1117004865827602478) (lf 12416606357) (lf 12416606357)) (node (lf 132506252353737) (lf 1099005867393450088) (lf 132506252353737) (lf 132506252353737)) (lf 7584211053)) (node (node (lf 1417349) (lf 954870336271843392) (lf 1417349) (lf 1417349)) (node (lf 16711688377) (lf 950357387037261832) (lf 16711688377) (lf 16711688377)) (node (lf 16711950553) (lf 1153049057083326472) (lf 16711950553) (lf 16711950553)) (lf 66528306077753)) (node (node (lf 101715094446217) (lf 1409070) (lf 101715094446217) (lf 101715094446217)) (node (lf 1663171) (lf 122606687879206) (lf 1663171) (lf 1663171)) (node (lf 1876163) (lf 140749435043890) (lf 1876163) (lf 1876163)) (lf 1157563659344281792)) (node (node (lf 2751766537) (lf 138552290541646) (lf 2751766537) (lf 2751766537)) (node (lf 8634004080183119200394) (lf 1062972119015325738) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132506789388489) (lf 7674701312056231444522) (lf 132506789388489) (lf 132506789388489)) (lf 3350935))) (node (node (node (lf 1613957) (lf 3441023) (lf 1613957) (lf 1613957)) (node (lf 31339772796967) (lf 9150503897146556252218) (lf 31339772796967) (lf 31339772796967)) (node (lf 64327135043605) (lf 801728703729385480) (lf 64327135043605) (lf 64327135043605)) (lf 141303419347153)) (node (node (lf 149538950201352) (lf 102264782405656) (lf 149538950201352) (lf 149538950201352)) (node (lf 138001528610995) (lf 1098994316682887176) (lf 138001528610995) (lf 138001528610995)) (node (lf 1728715) (lf 1153022669206519822) (lf 1728715) (lf 1728715)) (lf 9445854497302812360920)) (node (node (lf 1269909) (lf 13690830894) (lf 1269909) (lf 1269909)) (node (lf 98531217785703672605851654) (lf 134155385176180) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852630117) (lf 1062953976402378814) (lf 7852630117) (lf 7852630117)) (lf 3293455)) (node (node (lf 1053936882281627786) (lf 109955994992680) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 15906480325) (lf 1071979318806954034) (lf 15906480325) (lf 15906480325)) (node (lf 16846266603) (lf 1044942872669356092) (lf 16846266603) (lf 16846266603)) (lf 3457357))) (node (node (node (lf 13355835527) (lf 12214362166) (lf 13355835527) (lf 13355835527)) (node (lf 105015642841255) (lf 9150666030031676768320) (lf 105015642841255) (lf 105015642841255)) (node (lf 12618104419557378146326) (lf 747672308961034248) (lf 12618104419557378146326) (lf 12618104419557378146326)) (lf 9224480056519836713138)) (node (node (lf 14295408787) (lf 954857689203769368) (lf 14295408787) (lf 14295408787)) (node (lf 35738356244527) (lf 122605076447246) (lf 35738356244527) (lf 35738356244527)) (node (lf 16980386013) (lf 90170691387428) (lf 16980386013) (lf 16980386013)) (lf 1135045111048913082)) (node (node (lf 1400995) (lf 105565599039546) (lf 1400995) (lf 1400995)) (node (lf 99135164195684672269221896) (lf 950357389050527782) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1892455) (lf 140753327358060) (lf 1892455) (lf 1892455)) (lf 3260709)) (node (node (lf 7449468943) (lf 1080969471201902632) (lf 7449468943) (lf 7449468943)) (node (lf 8191291231262545068174) (lf 116011630624828) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507057873101) (lf 7674728344649111994430) (lf 132507057873101) (lf 132507057873101)) (lf 3408225)))) (node (node (node (node (lf 155659) (lf 3342701) (lf 155659) (lf 155659)) (node (lf 11289920813158002606098) (lf 1135023665873649748) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 62128917192777) (lf 140752455188542) (lf 62128917192777) (lf 62128917192777)) (lf 110620845065368920025317422)) (node (node (lf 2885902347) (lf 102265520603176) (lf 2885902347) (lf 2885902347)) (node (lf 66524816023593) (lf 9298276029010826690656) (lf 66524816023593) (lf 66524816023593)) (node (lf 5973385241) (lf 7231979435594699227144) (lf 5973385241) (lf 5973385241)) (lf 8121147447)) (node (node (lf 31337759301641) (lf 376872) (lf 31337759301641) (lf 31337759301641)) (node (lf 141300197744825) (lf 116008409333780) (lf 141300197744825) (lf 141300197744825)) (node (lf 9445746397716005191840) (lf 828755800662409258) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 1720442135784570942)) (node (node (lf 126455045701766) (lf 123158724870216) (lf 126455045701766) (lf 126455045701766)) (node (lf 7969930299079227113608) (lf 1004403883382341674) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 66528037642313) (lf 1062940778772791334) (lf 66528037642313) (lf 66528037642313)) (lf 3277107))) (node (node (node (lf 1409359877) (lf 3449251) (lf 1409359877) (lf 1409359877)) (node (lf 16443138197) (lf 1117015860944044078) (lf 16443138197) (lf 16443138197)) (node (lf 1080987069898670284) (lf 1099008066416705644) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 62129722695761)) (node (node (lf 5301985295) (lf 1135014321366990912) (lf 5301985295) (lf 5301985295)) (node (lf 1531963) (lf 116007604027400) (lf 1531963) (lf 1531963)) (node (lf 16711884953) (lf 747685508603494414) (lf 16711884953) (lf 16711884953)) (lf 113643491687329514818043960)) (node (node (lf 6789122479188201341064) (lf 13423181896) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 97926681079912863791333380) (lf 116010826072120) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892547) (lf 1071957877122252856) (lf 1892547) (lf 1892547)) (lf 9482761497348356702400)) (node (node (lf 3825541129) (lf 138552693194836) (lf 3825541129) (lf 3825541129)) (node (lf 59929625468997) (lf 1099000916034355242) (lf 59929625468997) (lf 59929625468997)) (node (lf 1080992019110461640) (lf 7674701316454277955634) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3178821))) (node (node (node (lf 1105927) (lf 13087473688) (lf 1105927) (lf 1105927)) (node (lf 93696104730989123407855638) (lf 9150485886046581620800) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704470204565) (lf 936836692550746120) (lf 134704470204565) (lf 134704470204565)) (lf 1085498367919587536)) (node (node (lf 3422724115) (lf 113259898847256) (lf 3422724115) (lf 3422724115)) (node (lf 855786745484361882) (lf 140752454746120) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1663131) (lf 140747018305550) (lf 1663131) (lf 1663131)) (lf 9445854497302006923448)) (node (node (lf 120957017735316) (lf 16107044910) (lf 120957017735316) (lf 120957017735316)) (node (lf 15503843527) (lf 950352990869733412) (lf 15503843527) (lf 15503843527)) (node (lf 7852564517) (lf 936856485370658884) (lf 7852564517) (lf 7852564517)) (lf 3227925)) (node (node (lf 15906218155) (lf 123151745138728) (lf 15906218155) (lf 15906218155)) (node (lf 61028331806735) (lf 1004407182856798264) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040943819) (lf 1062963868517138492) (lf 16040943819) (lf 16040943819)) (lf 3457359))) (node (node (node (lf 1122313) (lf 13087752250) (lf 1122313) (lf 1122313)) (node (lf 135801968418983) (lf 8855446071655795523656) (lf 135801968418983) (lf 135801968418983)) (node (lf 2023641) (lf 7010528434717234380808) (lf 2023641) (lf 2023641)) (lf 13724936101522781798484)) (node (node (lf 10268876933) (lf 1008889885857529880) (lf 10268876933) (lf 10268876933)) (node (lf 4228341815) (lf 1004417075643023374) (lf 4228341815) (lf 4228341815)) (node (lf 1810645) (lf 1044925284241702948) (lf 1810645) (lf 1810645)) (lf 14020088513050675347548)) (node (node (lf 1315106069458231330) (lf 116560715481146) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 128106595147973) (lf 116009617293350) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047274535) (lf 7674593222366639472676) (lf 7047274535) (lf 7047274535)) (lf 3211559)) (node (node (lf 34637770743823) (lf 1008918473160097832) (lf 34637770743823) (lf 34637770743823)) (node (lf 1712209) (lf 127557509644348) (lf 1712209) (lf 1712209)) (node (lf 132507057823949) (lf 1153035866567475262) (lf 132507057823949) (lf 132507057823949)) (lf 3514795)))) (node (node (node (node (lf 1138821) (lf 3482023) (lf 1138821) (lf 1138821)) (node (lf 16308953267) (lf 864793387331960878) (lf 16308953267) (lf 16308953267)) (node (lf 114912858317001) (lf 1099000917779185732) (lf 114912858317001) (lf 114912858317001)) (lf 131957436268774)) (node (node (lf 1400971) (lf 109964250415176) (lf 1400971) (lf 1400971)) (node (lf 11511308769138242404392) (lf 1004384089891045384) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 8120901705) (lf 7674728314962298044424) (lf 8120901705) (lf 8120901705)) (lf 974903)) (node (node (lf 10330573028832560988180) (lf 13422362664) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 140750441922744) (lf 1004417076045676564) (lf 140750441922744) (lf 140750441922744)) (node (lf 876645) (lf 1044928582776586282) (lf 876645) (lf 876645)) (lf 141304224686305)) (node (node (lf 22542605918217) (lf 116561923440716) (lf 22542605918217) (lf 22542605918217)) (node (lf 8560262142083443753096) (lf 1004407181917274154) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 108807751488355205487820840) (lf 8560226090190170095654) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3522871))) (node (node (node (lf 4630683653) (lf 3219847) (lf 4630683653) (lf 4630683653)) (node (lf 16443023509) (lf 7600977392753112088630) (lf 16443023509) (lf 16443023509)) (node (lf 942163) (lf 720654014831771656) (lf 942163) (lf 942163)) (lf 132507192107241)) (node (node (lf 113259295359110) (lf 1117002671837872200) (lf 113259295359110) (lf 113259295359110)) (node (lf 33539064487979) (lf 936823494854443016) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827037) (lf 87970460172302) (lf 1827037) (lf 1827037)) (lf 141303956300009)) (node (node (lf 7969822190145161576584) (lf 15033794656) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 125908377215173) (lf 122608298491966) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925283) (lf 114359947362364) (lf 1925283) (lf 1925283)) (lf 3293443)) (node (node (lf 10994520702000933650442) (lf 136355548954736) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 12249124504285802504266) (lf 116010422599730) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 1925227) (lf 1044936275599523896) (lf 1925227) (lf 1925227)) (lf 3342661))) (node (node (node (lf 2617434119) (lf 1597480) (lf 2617434119) (lf 2617434119)) (node (lf 101717107957927) (lf 8855355995265201438784) (lf 101717107957927) (lf 101717107957927)) (node (lf 9003002017000365523092) (lf 1098966279136378888) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1990771)) (node (node (lf 7748434236364146507923) (lf 136349643374616) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1126002723126591642) (lf 1004393985898496014) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6510321749) (lf 1044923084413141012) (lf 6510321749) (lf 6510321749)) (lf 8389615675)) (node (node (lf 123708011454617) (lf 105565330604086) (lf 123708011454617) (lf 123708011454617)) (node (lf 57729259987013) (lf 122606552842276) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241477) (lf 1071971071261786192) (lf 15638241477) (lf 15638241477)) (lf 3375385)) (node (node (lf 4228243499) (lf 1116992771199516712) (lf 4228243499) (lf 4228243499)) (node (lf 12322920481182758518798) (lf 1044957721445335096) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 1941613) (lf 1062977062656868412) (lf 1941613) (lf 1941613)) (lf 3359063))) (node (node (node (lf 40134926082057) (lf 13691805772) (lf 40134926082057) (lf 40134926082057)) (node (lf 9076653869361651925142) (lf 8855365009061525962828) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1728663) (lf 7674647250169005228040) (lf 1728663) (lf 1728663)) (lf 16980549875)) (node (node (lf 1745045) (lf 8855301930079440338968) (lf 1745045) (lf 1745045)) (node (lf 105565935583414) (lf 1062972117136277518) (lf 105565935583414) (lf 105565935583414)) (node (lf 1843423) (lf 765703206855852070) (lf 1843423) (lf 1843423)) (lf 141304224768237)) (node (node (lf 15369347237) (lf 138550948364346) (lf 15369347237) (lf 15369347237)) (node (lf 128106595147913) (lf 1004410480183771174) (lf 128106595147913) (lf 128106595147913)) (node (lf 6912794663) (lf 828752495416639524) (lf 6912794663) (lf 6912794663)) (lf 3162411)) (node (node (lf 4362461225) (lf 1080980466318344232) (lf 4362461225) (lf 4362461225)) (node (lf 5436465229) (lf 130856044576828) (lf 5436465229) (lf 5436465229)) (node (lf 132507057627309) (lf 8707908152260916215888) (lf 132507057627309) (lf 132507057627309)) (lf 3228003)))) (node (node (node (node (lf 1335431) (lf 3178869) (lf 1335431) (lf 1335431)) (node (lf 133603213631667) (lf 1116998268757737518) (lf 133603213631667) (lf 133603213631667)) (node (lf 132505178595529) (lf 1062977069569114216) (lf 132505178595529) (lf 132505178595529)) (lf 131407344877774)) (node (node (lf 13624270987) (lf 107215269134382) (lf 13624270987) (lf 13624270987)) (node (lf 106115288719513) (lf 950350789967396872) (lf 106115288719513) (lf 106115288719513)) (node (lf 14564368585) (lf 8707800026287440527368) (lf 14564368585) (lf 14564368585)) (lf 16577880247)) (node (node (lf 88520954929289) (lf 15033172008) (lf 88520954929289) (lf 88520954929289)) (node (lf 565315) (lf 1062972117538930708) (lf 565315) (lf 565315)) (node (lf 106994141370981130044981282) (lf 855781796473192498) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 141303956250817)) (node (node (lf 7046766631) (lf 138552156323916) (lf 7046766631) (lf 7046766631)) (node (lf 5167996939) (lf 1004417077522071594) (lf 5167996939) (lf 5167996939)) (node (lf 136905372803303) (lf 1044928579018129450) (lf 136905372803303) (lf 136905372803303)) (lf 3178813))) (node (node (node (lf 11074084997) (lf 3506557) (lf 11074084997) (lf 11074084997)) (node (lf 134152365310100) (lf 7822284280641524072506) (lf 134152365310100) (lf 134152365310100)) (node (lf 1990867) (lf 7674512142180183867400) (lf 1990867) (lf 1990867)) (lf 132507192074449)) (node (node (lf 122889) (lf 10200875032) (lf 122889) (lf 122889)) (node (lf 34638576050203) (lf 1044957718224109576) (lf 34638576050203) (lf 34638576050203)) (node (lf 1810587) (lf 140748226936846) (lf 1810587) (lf 1810587)) (lf 141303956283577)) (node (node (lf 1532059) (lf 12214255662) (lf 1532059) (lf 1532059)) (node (lf 8412634141899923931268) (lf 127558315409512) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876069) (lf 134151156957244) (lf 1876069) (lf 1876069)) (lf 3514795)) (node (node (lf 90068884532267569981440010) (lf 105564659515432) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 130306155323589) (lf 950373882530496562) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315742763) (lf 8781587028970692018232) (lf 7315742763) (lf 7315742763)) (lf 3424585))) (node (node (node (lf 11208302727) (lf 1597612) (lf 11208302727) (lf 11208302727)) (node (lf 105015777091735) (lf 9150512907644345892928) (lf 105015777091735) (lf 105015777091735)) (node (lf 680007) (lf 738665109706276872) (lf 680007) (lf 680007)) (lf 16846332147)) (node (node (lf 1243039678052057092) (lf 864774695634141208) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 173731159187514) (lf 1004400582968360974) (lf 173731159187514) (lf 173731159187514)) (node (lf 8389369941) (lf 140747420958740) (lf 8389369941) (lf 8389369941)) (lf 16980599019)) (node (node (lf 352291) (lf 123157516910646) (lf 352291) (lf 352291)) (node (lf 57730333745221) (lf 1071979317867429924) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906676901) (lf 1071984265401319528) (lf 15906676901) (lf 15906676901)) (lf 3522841)) (node (node (lf 3154436111) (lf 900825483422728232) (lf 3154436111) (lf 3154436111)) (node (lf 113813078204559) (lf 1098994319904112696) (lf 113813078204559) (lf 113813078204559)) (node (lf 13429734148749317144652) (lf 1099008059235991612) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3359067))) (node (node (node (lf 83572078723204) (lf 15033983072) (lf 83572078723204) (lf 83572078723204)) (node (lf 1515577) (lf 9298276018015710412876) (lf 1515577) (lf 1515577)) (node (lf 2023623) (lf 7674674271766769500168) (lf 2023623) (lf 2023623)) (lf 16712114405)) (node (node (lf 10268893331) (lf 9150503878454858579992) (lf 10268893331) (lf 10268893331)) (node (lf 12819316918) (lf 140752454795278) (lf 12819316918) (lf 12819316918)) (node (lf 1585320401323098192) (lf 882796797167697958) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 1153060609606975708)) (node (node (lf 88858040197222780681601030) (lf 116561118134336) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 128107668906181) (lf 1062965521677123622) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638257831) (lf 1062939679261163556) (lf 15638257831) (lf 15638257831)) (lf 3309867)) (node (node (lf 925743) (lf 100067101294638) (lf 925743) (lf 925743)) (node (lf 6510223439) (lf 17181597756) (lf 6510223439) (lf 6510223439)) (node (lf 8855504637150434525356) (lf 1153051260938453072) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3228009))))) (node (node (node (node (node (lf 155653) (lf 3244397) (lf 155653) (lf 155653)) (node (lf 1466419) (lf 954865387127341114) (lf 1466419) (lf 1466419)) (node (lf 62128917192781) (lf 1062972120357503038) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584210991) (lf 1153052362329145452) (lf 7584210991) (lf 7584210991))) (node (node (lf 109961364447364) (lf 16912769148) (lf 109961364447364) (lf 109961364447364)) (node (lf 66524279136297) (lf 9150593983432754987092) (lf 66524279136297) (lf 66524279136297)) (node (lf 6510288981) (lf 1044909887320457224) (lf 6510288981) (lf 6510288981)) (lf 9298276040563618513108)) (node (node (lf 819738705199775878) (lf 9150593950447406153752) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 4362575929) (lf 1004396185324437524) (lf 4362575929) (lf 4362575929)) (node (lf 141302345375905) (lf 1098969579281874982) (lf 141302345375905) (lf 141302345375905)) (lf 210014909153342)) (node (node (lf 127005875298439) (lf 112163608428616) (lf 127005875298439) (lf 127005875298439)) (node (lf 128107132035209) (lf 140752454991910) (lf 128107132035209) (lf 128107132035209)) (node (lf 9076870068535266164902) (lf 882796790993616934) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3326257))) (node (node (node (lf 1597587) (lf 3375481) (lf 1597587) (lf 1597587)) (node (lf 16443187379) (lf 954876376337989678) (lf 16443187379) (lf 16443187379)) (node (lf 8855446076609906966728) (lf 140753059438696) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 62129856913489)) (node (node (lf 1679533) (lf 1008913531800387648) (lf 1679533) (lf 1679533)) (node (lf 16711622809) (lf 1004400582565707784) (lf 16711622809) (lf 16711622809)) (node (lf 15101272217) (lf 1153051256106614792) (lf 15101272217) (lf 15101272217)) (lf 13872496543863466164312)) (node (node (lf 101715631349897) (lf 12215222326) (lf 101715631349897) (lf 101715631349897)) (node (lf 1613893) (lf 116009886548010) (lf 1613893) (lf 1613893)) (node (lf 1876131) (lf 936849888300892216) (lf 1876131) (lf 1876131)) (lf 1157563659344150720)) (node (node (lf 7046766629) (lf 123159530176596) (lf 7046766629) (lf 7046766629)) (node (lf 1679437) (lf 1071972721200316458) (lf 1679437) (lf 1679437)) (node (lf 136905372803273) (lf 1153025969620500522) (lf 136905372803273) (lf 136905372803273)) (lf 3375425))) (node (node (node (lf 11074183301) (lf 3473791) (lf 11074183301) (lf 11074183301)) (node (lf 34638441930791) (lf 9150539925943575281722) (lf 34638441930791) (lf 34638441930791)) (node (lf 102762974726248130400632900) (lf 828750301493657608) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 141303419314385)) (node (node (lf 1204243) (lf 105563317338136) (lf 1204243) (lf 1204243)) (node (lf 105015911211163) (lf 1099000913752653832) (lf 105015911211163) (lf 105015911211163)) (node (lf 2056403) (lf 936826793187835918) (lf 2056403) (lf 2056403)) (lf 9445854497302812360888)) (node (node (lf 1319061) (lf 13825065006) (lf 1319061) (lf 1319061)) (node (lf 13893181639) (lf 17181179987) (lf 13893181639) (lf 13893181639)) (node (lf 7315693637) (lf 1071961175657136190) (lf 7315693637) (lf 7315693637)) (lf 3375377)) (node (node (lf 1053944578863022218) (lf 112155286683688) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 15906611405) (lf 1098994319501459506) (lf 15906611405) (lf 15906611405)) (node (lf 15906726091) (lf 1062957271447273532) (lf 15906726091) (lf 15906726091)) (lf 3490125))) (node (node (node (lf 11208417415) (lf 13087719478) (lf 11208417415) (lf 11208417415)) (node (lf 105015642841239) (lf 8265060189303468556360) (lf 105015642841239) (lf 105015642841239)) (node (lf 1777875) (lf 7674593206973476683784) (lf 1777875) (lf 1777875)) (lf 2007157)) (node (node (lf 10268876933) (lf 1008900884732313624) (lf 10268876933) (lf 10268876933)) (node (lf 4362592315) (lf 1004407180038225934) (lf 4362592315) (lf 4362592315)) (node (lf 1843421) (lf 855774099891798052) (lf 1843421) (lf 1843421)) (lf 2072701)) (node (node (lf 1466531) (lf 109963645616186) (lf 1466531) (lf 1466531)) (node (lf 99135754527527676485877768) (lf 1004400584578973734) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7449944167) (lf 140753864228980) (lf 7449944167) (lf 7449944167)) (lf 3309861)) (node (node (lf 34637770743847) (lf 1116998268757737512) (lf 34637770743847) (lf 34637770743847)) (node (lf 8781650092566125297806) (lf 122608700391484) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507057873069) (lf 8560172060188781084734) (lf 132507057873069) (lf 132507057873069)) (lf 3440993)))) (node (node (node (node (lf 548875) (lf 3162479) (lf 548875) (lf 548875)) (node (lf 11289920815357025861650) (lf 1080987067414872160) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 6510223433) (lf 1062965523690389572) (lf 6510223433) (lf 6510223433)) (lf 132507192090831)) (node (node (lf 5033517067) (lf 105564055535656) (lf 5033517067) (lf 5033517067)) (node (lf 66524816023577) (lf 9298276037806919712880) (lf 66524816023577) (lf 66524816023577)) (node (lf 6510288969) (lf 7674701293364533772296) (lf 6510288969) (lf 6510288969)) (lf 974963)) (node (node (lf 31337759285257) (lf 12214255656) (lf 31337759285257) (lf 31337759285257)) (node (lf 141300197744801) (lf 1004407180440879124) (lf 141300197744801) (lf 141300197744801)) (node (lf 9445746397716005126304) (lf 93469226270762) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 141304224751857)) (node (node (lf 1035927981061849222) (lf 131954818023496) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8560226109437932765320) (lf 116009885728810) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 66528037642281) (lf 1098969576328626214) (lf 66528037642281) (lf 66528037642281)) (lf 3359031))) (node (node (node (lf 2483101701) (lf 3473785) (lf 2483101701) (lf 2483101701)) (node (lf 12416491669) (lf 1135030259721961518) (lf 12416491669) (lf 12416491669)) (node (lf 1080987069898670280) (lf 140753327775852) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 7584194665)) (node (node (lf 9961593105863866925062) (lf 918844288233209928) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 34638710399027) (lf 122604673794056) (lf 34638710399027) (lf 34638710399027)) (node (lf 761931) (lf 765699907113009166) (lf 761931) (lf 761931)) (lf 13872496543862660726840)) (node (node (lf 7969714099905612644488) (lf 13691617356) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 97926681115941660810297348) (lf 122607895838776) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892515) (lf 140749837697080) (lf 1892515) (lf 1892515)) (lf 3187075)) (node (node (lf 7046897705) (lf 131956428636256) (lf 7046897705) (lf 7046897705)) (node (lf 100344827939109294114947140) (lf 140751649718314) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1117020816129425608) (lf 1153025970157371442) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3227973))) (node (node (node (lf 1006706695) (lf 107212584583192) (lf 1006706695) (lf 1006706695)) (node (lf 93696104703966975552176150) (lf 9298059838636526469184) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9003002018649834406084) (lf 1044923083607834632) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1153054011731837136)) (node (node (lf 10134659219) (lf 116558433779736) (lf 10134659219) (lf 10134659219)) (node (lf 1126004372998078634) (lf 950340894765252622) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 2056347) (lf 1153025967741452302) (lf 2056347) (lf 2056347)) (lf 9445854496202495295672)) (node (node (lf 12953329817) (lf 16643981358) (lf 12953329817) (lf 12953329817)) (node (lf 13893165191) (lf 1004396186398179364) (lf 13893165191) (lf 13893165191)) (node (lf 6778560549) (lf 140750643003460) (lf 6778560549) (lf 6778560549)) (lf 3277077)) (node (node (lf 15906218149) (lf 136347495284776) (lf 15906218149) (lf 15906218149)) (node (lf 12322920481182758551622) (lf 950373882933149752) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16040943787) (lf 1071971067906097212) (lf 16040943787) (lf 16040943787)) (lf 3391829))) (node (node (node (lf 2751668233) (lf 12886237248) (lf 2751668233) (lf 2751668233)) (node (lf 135802505322663) (lf 9150593976835685220424) (lf 135802505322663) (lf 135802505322663)) (node (lf 1777815) (lf 7674611221371986198536) (lf 1777815) (lf 1777815)) (lf 13724936103172250566740)) (node (node (lf 14295441557) (lf 7084369463003828371480) (lf 14295441557) (lf 14295441557)) (node (lf 4228341807) (lf 1044951121556996110) (lf 4228341807) (lf 4228341807)) (node (lf 16980353229) (lf 1062939682751217700) (lf 16980353229) (lf 16980353229)) (lf 14020088513050675216444)) (node (node (lf 10773348921001831055364) (lf 123157785346106) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 110514274869385) (lf 122606687060006) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449927751) (lf 8560036937906308562980) (lf 7449927751) (lf 7449927751)) (lf 3227943)) (node (node (lf 61027123585067) (lf 1080976068271767592) (lf 61027123585067) (lf 61027123585067)) (node (lf 44535523156041) (lf 127558314950716) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507057823917) (lf 1153052359242137662) (lf 132507057823917) (lf 132507057823917)) (lf 3539297)))) (node (node (node (node (lf 1597573) (lf 3359091) (lf 1597573) (lf 1597573)) (node (lf 12550824083) (lf 918839882200645678) (lf 12550824083) (lf 12550824083)) (node (lf 123709085573325) (lf 1071979320820219984) (lf 123709085573325) (lf 123709085573325)) (lf 1080995317913796814)) (node (node (lf 1663115) (lf 123156846370912) (lf 1663115) (lf 1663115)) (node (lf 12953526455) (lf 122606285029384) (lf 12953526455) (lf 12953526455)) (node (lf 5973286937) (lf 8560172030501967134728) (lf 5973286937) (lf 5973286937)) (lf 16712130803)) (node (node (lf 84628054252196339615170568) (lf 13690830888) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1153027620231119008) (lf 1044951121959649300) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 942181) (lf 1062942981286101034) (lf 942181) (lf 942181)) (lf 141304224686273)) (node (node (lf 57727112241189) (lf 123158993305676) (lf 57727112241189) (lf 57727112241189)) (node (lf 1663051) (lf 950367284923760682) (lf 1663051) (lf 1663051)) (node (lf 108807456308923179341512744) (lf 1153019372550635562) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3211577))) (node (node (node (lf 4630814725) (lf 3375485) (lf 4630814725) (lf 4630814725)) (node (lf 101167016476820) (lf 8265060179407863906358) (lf 101167016476820) (lf 101167016476820)) (node (lf 679955) (lf 639585917903945736) (lf 679955) (lf 679955)) (lf 141303419363565)) (node (node (lf 13825597578) (lf 1117004870861127756) (lf 13825597578) (lf 13825597578)) (node (lf 33539064422427) (lf 950373879711924232) (lf 33539064422427) (lf 33539064422427)) (node (lf 1810643) (lf 936836692953399310) (lf 1810643) (lf 1810643)) (lf 141303956299961)) (node (node (lf 7969822190145161560200) (lf 16107536496) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 117111478853765) (lf 116011631378500) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990851) (lf 127554087092284) (lf 1990851) (lf 1990851)) (lf 3318163)) (node (node (lf 10994736881380318601250) (lf 138554572243056) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 12249124504285802504260) (lf 1004407182454145074) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 7449976939) (lf 1062950674377441336) (lf 7449976939) (lf 7449976939)) (lf 3162439))) (node (node (node (lf 4765048839) (lf 1409059) (lf 4765048839) (lf 4765048839)) (node (lf 101717107957911) (lf 9150503900445091135552) (lf 101717107957911) (lf 101717107957911)) (node (lf 729159) (lf 140748226887688) (lf 729159) (lf 729159)) (lf 7852679219)) (node (node (lf 1220629) (lf 138548666662936) (lf 1220629) (lf 1220629)) (node (lf 68723839311931) (lf 950352989393338382) (lf 68723839311931) (lf 68723839311931)) (node (lf 6510321741) (lf 747678906030800916) (lf 6510321741) (lf 6510321741)) (lf 1007731)) (node (node (lf 123158188531864) (lf 109963377180726) (lf 123158188531864) (lf 123158188531864)) (node (lf 57729259986953) (lf 1004407181514620964) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241445) (lf 1098992669026058320) (lf 15638241445) (lf 15638241445)) (lf 3408153)) (node (node (lf 3154468879) (lf 864793387331960872) (lf 3154468879) (lf 3154468879)) (node (lf 131405666967755) (lf 1062965522885083192) (lf 131405666967755) (lf 131405666967755)) (node (lf 68726792478797) (lf 1071984262045827132) (lf 68726792478797) (lf 68726792478797)) (lf 3424599))) (node (node (node (lf 79791760605869319544422404) (lf 13826023502) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 9076626847213796245654) (lf 9298086866831360507980) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827015) (lf 8560090965708674318344) (lf 1827015) (lf 1827015)) (lf 16443662549)) (node (node (lf 14295408773) (lf 9150449835259330035736) (lf 14295408773) (lf 14295408773)) (node (lf 105565935583414) (lf 1071979316391034894) (lf 105565935583414) (lf 105565935583414)) (node (lf 1827023) (lf 801732003874881574) (lf 1827023) (lf 1827023)) (lf 141304224719085)) (node (node (lf 1026915284114751620) (lf 109964048269376) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119311039013061) (lf 1004417077253636134) (lf 119311039013061) (lf 119311039013061)) (node (lf 16040927463) (lf 8560118002699601379364) (lf 16040927463) (lf 16040927463)) (lf 3195179)) (node (node (lf 385065) (lf 1135023662652096552) (lf 385065) (lf 385065)) (node (lf 53331750412361) (lf 130856849883196) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104127590573) (lf 8781695128555888640080) (lf 139104127590573) (lf 139104127590573)) (lf 3342691)))) (node (node (node (node (lf 1597575) (lf 3228021) (lf 1597575) (lf 1597575)) (node (lf 133603213598867) (lf 1135012667535654958) (lf 133603213598867) (lf 133603213598867)) (node (lf 132506252353743) (lf 1062977070374420584) (lf 132506252353743) (lf 132506252353743)) (lf 1974385)) (node (node (lf 13624500363) (lf 136352529055790) (lf 13624500363) (lf 13624500363)) (node (lf 136902151184567) (lf 1004393985495842824) (lf 136902151184567) (lf 136902151184567)) (node (lf 16711885013) (lf 8781587002582412951560) (lf 16711885013) (lf 16711885013)) (lf 16577781943)) (node (node (lf 101715094462601) (lf 16107044904) (lf 101715094462601) (lf 101715094462601)) (node (lf 581699) (lf 1098994317488193556) (lf 581699) (lf 581699)) (node (lf 1892581) (lf 936846589766008882) (lf 1892581) (lf 1892581)) (lf 141303956119745)) (node (node (lf 57728185999399) (lf 123159127523406) (lf 57728185999399) (lf 57728185999399)) (node (lf 13893214411) (lf 1044951123436044330) (lf 13893214411) (lf 13893214411)) (node (lf 132506789404873) (lf 1062942977796046890) (lf 132506789404873) (lf 132506789404873)) (lf 3244349))) (node (node (node (lf 13221568645) (lf 3359103) (lf 13221568645) (lf 13221568645)) (node (lf 134152767963284) (lf 9150449853951027707962) (lf 134152767963284) (lf 134152767963284)) (node (lf 1728659) (lf 738678308946083848) (lf 1728659) (lf 1728659)) (lf 141303419363537)) (node (node (lf 5435940873) (lf 11543969816) (lf 5435940873) (lf 5435940873)) (node (lf 67624193450027) (lf 1062965519663857672) (lf 67624193450027) (lf 67624193450027)) (node (lf 1827019) (lf 747675607495917582) (lf 1827019) (lf 1827019)) (lf 141303956185305)) (node (node (lf 12550627475) (lf 12482723886) (lf 12550627475) (lf 12550627475)) (node (lf 8412670170696942895236) (lf 129757338665068) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315726437) (lf 17181179964) (lf 7315726437) (lf 7315726437)) (lf 3547567)) (node (node (lf 102815948431499) (lf 131952938975272) (lf 102815948431499) (lf 102815948431499)) (node (lf 14027432133) (lf 1044951123972915250) (lf 14027432133) (lf 14027432133)) (node (lf 7449960491) (lf 8781713129760258621496) (lf 7449960491) (lf 7449960491)) (lf 3457353))) (node (node (node (lf 13355786375) (lf 1597486) (lf 13355786375) (lf 13355786375)) (node (lf 135802505339063) (lf 9298086860234290741312) (lf 135802505339063) (lf 135802505339063)) (node (lf 974919) (lf 7674584199774221926408) (lf 974919) (lf 974919)) (lf 16443662515)) (node (node (lf 10268876947) (lf 954846689523728408) (lf 10268876947) (lf 10268876947)) (node (lf 173731159212093) (lf 950360685974847502) (lf 173731159212093) (lf 173731159212093)) (node (lf 8389369933) (lf 747687708834709540) (lf 8389369933) (lf 8389369933)) (lf 16980598971)) (node (node (lf 417827) (lf 131953610063926) (lf 417827) (lf 417827)) (node (lf 57729259970569) (lf 140752454975524) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547845) (lf 1099005863165591656) (lf 16443547845) (lf 16443547845)) (lf 3178789)) (node (node (lf 7449468967) (lf 918839882200645672) (lf 7449468967) (lf 7449468967)) (node (lf 131405532717199) (lf 140751649833016) (lf 131405532717199) (lf 131405532717199)) (node (lf 13429788191944845590604) (lf 140753326932028) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3391835))) (node (node (node (lf 900803497552822404) (lf 16107462768) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 35737953558569) (lf 8265096221399022469198) (lf 35737953558569) (lf 35737953558569)) (node (lf 1630359) (lf 8560117987306438590472) (lf 1630359) (lf 1630359)) (lf 16712114389)) (node (node (lf 10268893319) (lf 9150512885654113337368) (lf 10268893319) (lf 10268893319)) (node (lf 1581121) (lf 116009215361044) (lf 1581121) (lf 1581121)) (node (lf 193520556802136) (lf 936839992696242214) (lf 193520556802136) (lf 193520556802136)) (lf 1153060609606910172)) (node (node (lf 88859811120685952419553314) (lf 123158187999296) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 119310502109321) (lf 1062972118746890278) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577847527) (lf 140748494700580) (lf 16577847527) (lf 16577847527)) (lf 3326251)) (node (node (lf 532521) (lf 837769597792239670) (lf 532521) (lf 532521)) (node (lf 7583965263) (lf 17181696060) (lf 7583965263) (lf 7583965263)) (node (lf 9298240007368015970476) (lf 1153052360450097232) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3309929))))) (node (node (node (node (node (lf 90119) (lf 3260781) (lf 90119) (lf 90119)) (node (lf 11289668611578869858322) (lf 918844286689706056) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 6510223437) (lf 1071979319612260414) (lf 6510223437) (lf 6510223437)) (lf 7449960495)) (node (node (lf 1138699) (lf 16913031292) (lf 1138699) (lf 1138699)) (node (lf 66524279136281) (lf 9298276022413756923988) (lf 66524279136281) (lf 66524279136281)) (node (lf 5973385289) (lf 1062924286098374664) (lf 5973385289) (lf 5973385289)) (lf 2023543)) (node (node (lf 1253401) (lf 9298275989428408090648) (lf 1253401) (lf 1253401)) (node (lf 1441187619047702584) (lf 950357387842568212) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 9445746397716005191888) (lf 140748629737510) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 210014909087806)) (node (node (lf 100066766635142) (lf 113263120072776) (lf 100066766635142) (lf 100066766635142)) (node (lf 128107668906121) (lf 950357389318963242) (lf 128107668906121) (lf 128107668906121)) (node (lf 1908841) (lf 936839987327369254) (lf 1908841) (lf 1908841)) (lf 3162419))) (node (node (node (lf 7158066364012550996100) (lf 3408249) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12013838485) (lf 1080980466318344238) (lf 12013838485) (lf 12013838485)) (node (lf 1008921229322191048) (lf 1071986467847127148) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 7584211049)) (node (node (lf 112161729888388) (lf 1080971125838446656) (lf 112161729888388) (lf 112161729888388)) (node (lf 136902151184537) (lf 950360685572194312) (lf 136902151184537) (lf 136902151184537)) (node (lf 16711885001) (lf 1153055654153191432) (lf 16711885001) (lf 16711885001)) (lf 13872496543863466164280)) (node (node (lf 119307817394313) (lf 12483657786) (lf 119307817394313) (lf 119307817394313)) (node (lf 46734412161093) (lf 122606956314666) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925351) (lf 1044936279357980728) (lf 1925351) (lf 1925351)) (lf 1157563658807279808)) (node (node (lf 57728185999397) (lf 131955623329876) (lf 57728185999397) (lf 57728185999397)) (node (lf 59928551710789) (lf 1071979318270083114) (lf 59928551710789) (lf 59928551710789)) (node (lf 9150666052579048063176) (lf 7010591508201761865778) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3506497))) (node (node (node (lf 13221666949) (lf 3506559) (lf 13221666949) (lf 13221666949)) (node (lf 30239992635415) (lf 9150593969139103825978) (lf 30239992635415) (lf 30239992635415)) (node (lf 102762089264516544363790356) (lf 87970057519112) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 9445818464107210014928)) (node (node (lf 1543675923) (lf 109961363914776) (lf 1543675923) (lf 1543675923)) (node (lf 138001528610987) (lf 140746615840776) (lf 138001528610987) (lf 138001528610987)) (node (lf 1728667) (lf 1062927584633257998) (lf 1728667) (lf 1728667)) (lf 9445854497302812229816)) (node (node (lf 1810593) (lf 14227767342) (lf 1810593) (lf 1810593)) (node (lf 15503794375) (lf 17181696160) (lf 15503794375) (lf 15503794375)) (node (lf 7315693605) (lf 1098982773421408318) (lf 7315693605) (lf 7315693605)) (lf 3522833)) (node (node (lf 11611234469) (lf 113254932529192) (lf 11611234469) (lf 11611234469)) (node (lf 8707854109071898132676) (lf 116010825252920) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906726059) (lf 140750642249788) (lf 15906726059) (lf 15906726059)) (lf 3359055))) (node (node (node (lf 13356032135) (lf 12482723875) (lf 13356032135) (lf 13356032135)) (node (lf 135802505322675) (lf 8855355999663247949896) (lf 135802505322675) (lf 135802505322675)) (node (lf 1827033) (lf 8560036922513145774088) (lf 1827033) (lf 1827033)) (lf 68727597867093)) (node (node (lf 1253525) (lf 1116987275789402136) (lf 1253525) (lf 1253525)) (node (lf 4362592311) (lf 950367283044712462) (lf 4362592311) (lf 4362592311)) (node (lf 14832804045) (lf 882795697656070180) (lf 14832804045) (lf 14832804045)) (lf 68727732084797)) (node (node (lf 1351717) (lf 112162668904506) (lf 1351717) (lf 1351717)) (node (lf 99135754527527676485861384) (lf 950360687585460262) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7986815079) (lf 747687702123823140) (lf 7986815079) (lf 7986815079)) (lf 3326245)) (node (node (lf 25841409253391) (lf 1135012667535654952) (lf 25841409253391) (lf 25841409253391)) (node (lf 8781650092566125265038) (lf 116012436029500) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104127639725) (lf 8560226103384309628990) (lf 139104127639725) (lf 139104127639725)) (lf 3473761)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3285391) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12550856883) (lf 864791188308672558) (lf 12550856883) (lf 12550856883)) (node (lf 7583965257) (lf 1062972120760156228) (lf 7583965257) (lf 7583965257)) (lf 132507192058063)) (node (node (lf 1171595) (lf 123158389325864) (lf 1171595) (lf 1171595)) (node (lf 66524279021593) (lf 1004380791356112904) (lf 66524279021593) (lf 66524279021593)) (node (lf 8120967257) (lf 8560145008904202862600) (lf 8120967257) (lf 8120967257)) (lf 7986896951)) (node (node (lf 10330428896601853558792) (lf 12482723880) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 141300197695649) (lf 1004410478975811604) (lf 141300197695649) (lf 141300197695649)) (node (lf 9445746397715736690848) (lf 855777398426681386) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 141304224751841)) (node (node (lf 2751782949) (lf 136352864600136) (lf 2751782949) (lf 2751782949)) (node (lf 8560262138234951729288) (lf 122606955495466) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 62129453998121) (lf 140748628918310) (lf 62129453998121) (lf 62129453998121)) (lf 3424567))) (node (node (node (lf 4630585349) (lf 3506553) (lf 4630585349) (lf 4630585349)) (node (lf 16443187365) (lf 7084387493895012302902) (lf 16443187365) (lf 16443187365)) (node (lf 1080987069898653896) (lf 140753327874156) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 7584194641)) (node (node (lf 9597698182) (lf 1008916280780783688) (lf 9597698182) (lf 9597698182)) (node (lf 34638710399019) (lf 1004407179635572744) (lf 34638710399019) (lf 34638710399019)) (node (lf 1007691) (lf 801728704132038670) (lf 1007691) (lf 1007691)) (lf 13872496542763149099064)) (node (node (lf 7969822190145161576596) (lf 13825835086) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 97926681115943859833552900) (lf 14161281084) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990891) (lf 104464342564924) (lf 1990891) (lf 1990891)) (lf 3252619)) (node (node (lf 7046766601) (lf 136354475212896) (lf 7046766601) (lf 7046766601)) (node (lf 12249052440094493458500) (lf 950360688390766642) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 1117024664621465800) (lf 882806686598266936) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3260741))) (node (node (node (lf 2617319431) (lf 878307490654584856) (lf 2617319431) (lf 2617319431)) (node (lf 93696104730989123407757334) (lf 7600977398250670227520) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8117540287063797563540) (lf 1062937482117349384) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1153054011731804368)) (node (node (lf 12013707411) (lf 123155503644696) (lf 12013707411) (lf 12013707411)) (node (lf 1126004372998078618) (lf 122606285078542) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9224371956932425629850) (lf 747685509006147604) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 2056315)) (node (node (lf 15100813465) (lf 16912449582) (lf 15100813465) (lf 15100813465)) (node (lf 15503777927) (lf 1004403882979688484) (lf 15503777927) (lf 15503777927)) (node (lf 15906709733) (lf 1044949473497514064) (lf 15906709733) (lf 15906709733)) (lf 3293461)) (node (node (lf 129753983303844) (lf 138546786975784) (lf 129753983303844) (lf 129753983303844)) (node (lf 12322785372643846045710) (lf 1004417078461595704) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 15772246187) (lf 1098992666072973372) (lf 15772246187) (lf 15772246187)) (lf 3473749))) (node (node (node (lf 4899151881) (lf 13087801408) (lf 4899151881) (lf 4899151881)) (node (lf 7010591510958326464662) (lf 9298276015816687157320) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1728711) (lf 7010564463514253410312) (lf 1728711) (lf 1728711)) (lf 16712114419)) (node (node (lf 1220741) (lf 9150404799263056248856) (lf 1220741) (lf 1220741)) (node (lf 4228309039) (lf 1044957718626762766) (lf 4228309039) (lf 4228309039)) (node (lf 1810637) (lf 1071946882005975076) (lf 1810637) (lf 1810637)) (lf 14020088513050138345532)) (node (node (lf 1315106069256880132) (lf 131953878499386) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 128107132035271) (lf 1004407181648838694) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449927719) (lf 1153012775078117412) (lf 7449927719) (lf 7449927719)) (lf 3309863)) (node (node (lf 61026049810447) (lf 1008919572671741992) (lf 61026049810447) (lf 61026049810447)) (node (lf 53331750412365) (lf 129756532932668) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104396091597) (lf 8781587035567761784900) (lf 139104396091597) (lf 139104396091597)) (lf 3162467)))) (node (node (node (node (lf 1138823) (lf 3391859) (lf 1138823) (lf 1138823)) (node (lf 16308986035) (lf 954868679756480558) (lf 16308986035) (lf 16308986035)) (node (lf 132505178595533) (lf 1098994321514725456) (lf 132505178595533) (lf 132505178595533)) (lf 131957436268750)) (node (node (lf 10403045515) (lf 123158389948512) (lf 10403045515) (lf 10403045515)) (node (lf 12416639129) (lf 950349690455752712) (lf 12416639129) (lf 12416639129)) (node (lf 8120901657) (lf 1153029265873731592) (lf 8120901657) (lf 8120901657)) (lf 16712130791)) (node (node (lf 10330573028832560988168) (lf 13825065000) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 140750441922720) (lf 1044957719029415956) (lf 140750441922720) (lf 140750441922720)) (node (lf 876647) (lf 140748898172970) (lf 876647) (lf 876647)) (lf 141304224555201)) (node (node (lf 3825541159) (lf 131955086458956) (lf 3825541159) (lf 3825541159)) (node (lf 5302231115) (lf 1004410480452206634) (lf 5302231115) (lf 5302231115)) (node (lf 108807751488355205487591464) (lf 7010591503803715354666) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3227961))) (node (node (node (lf 1122437) (lf 3391869) (lf 1122437) (lf 1122437)) (node (lf 134152768077988) (lf 8265069186607118663734) (lf 134152768077988) (lf 134152768077988)) (node (lf 1745107) (lf 7674485120582419595272) (lf 1745107) (lf 1745107)) (lf 132507192107217)) (node (node (lf 13825597574) (lf 1135043456478969976) (lf 13825597574) (lf 13825597574)) (node (lf 67624059232299) (lf 1004417075240370184) (lf 67624059232299) (lf 67624059232299)) (node (lf 1810635) (lf 1062937482520002574) (lf 1810635) (lf 1810635)) (lf 136905775456441)) (node (node (lf 1269907) (lf 16644407416) (lf 1269907) (lf 1269907)) (node (lf 8412670172896167502018) (lf 122609506451536) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990819) (lf 129753110380604) (lf 1990819) (lf 1990819)) (lf 3350935)) (node (node (lf 10994736874783047434250) (lf 138555109113976) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14027432139) (lf 950367285460631602) (lf 14027432139) (lf 14027432139)) (node (lf 8255283307) (lf 140749836877880) (lf 8255283307) (lf 8255283307)) (lf 3375433))) (node (node (node (lf 9597689991) (lf 1409187) (lf 9597689991) (lf 9597689991)) (node (lf 135802102669491) (lf 9298077853035035983936) (lf 135802102669491) (lf 135802102669491)) (node (lf 974937) (lf 6125057697579801018376) (lf 974937) (lf 974937)) (lf 111830139851395719213236274)) (node (node (lf 1243006692703223812) (lf 83565971046424) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 173727132655674) (lf 1004396184921784334) (lf 173727132655674) (lf 173727132655674)) (node (lf 8389402717) (lf 936830091722719252) (lf 8389402717) (lf 8389402717)) (lf 1007675)) (node (node (lf 303139) (lf 112162400469046) (lf 303139) (lf 303139)) (node (lf 57729796874309) (lf 1044951123033391140) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443613413) (lf 140751448309840) (lf 16443613413) (lf 16443613413)) (lf 3424537)) (node (node (lf 7449468971) (lf 1080966172666970152) (lf 7449468971) (lf 7449468971)) (node (lf 131405666967751) (lf 1071972722139840568) (lf 131405666967751) (lf 131405666967751)) (node (lf 68727060930637) (lf 140753058463804) (lf 68727060930637) (lf 68727060930637)) (lf 3473751))) (node (node (node (lf 110511187370119) (lf 14228676692) (lf 110511187370119) (lf 110511187370119)) (node (lf 9076653869361651826838) (lf 8855446073854818779212) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2023647) (lf 828737102253850632) (lf 2023647) (lf 2023647)) (lf 139104933028053)) (node (node (lf 1237015) (lf 9298023787849274884120) (lf 1237015) (lf 1237015)) (node (lf 12886466746) (lf 1098994317085540366) (lf 12886466746) (lf 12886466746)) (node (lf 1843297) (lf 828753601639153702) (lf 1843297) (lf 1843297)) (lf 9445872513900345131228)) (node (node (lf 30239724216359) (lf 112163071557696) (lf 30239724216359) (lf 30239724216359)) (node (lf 128107132035269) (lf 1044951123167608870) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577798375) (lf 936838887815741476) (lf 16577798375) (lf 16577798375)) (lf 3244331)) (node (node (lf 7583686697) (lf 1135039055815114792) (lf 7583686697) (lf 7583686697)) (node (lf 5436465225) (lf 134154579509308) (lf 5436465225) (lf 5436465225)) (node (lf 139104127393965) (lf 1153049061915164752) (lf 139104127393965) (lf 139104127393965)) (lf 3178857)))) (node (node (node (node (lf 1204363) (lf 3277173) (lf 1204363) (lf 1204363)) (node (lf 8929061901273685835922) (lf 1117002666804314158) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 123709085556937) (lf 1071984269629177960) (lf 123709085556937) (lf 123709085556937)) (lf 62129856946281)) (node (node (lf 1417355) (lf 900827140743299136) (lf 1417355) (lf 1417355)) (node (lf 136901614297241) (lf 950352988990685192) (lf 136901614297241) (lf 136901614297241)) (node (lf 14564368537) (lf 9002947931467330224136) (lf 14564368537) (lf 14564368537)) (lf 1117028513516142774)) (node (node (lf 88520954912905) (lf 16643981352) (lf 88520954912905) (lf 88520954912905)) (node (lf 1614019) (lf 122606553661476) (lf 1614019) (lf 1614019)) (node (lf 1925349) (lf 1044932980823097394) (lf 1925349) (lf 1925349)) (lf 141303419248833)) (node (node (lf 57727112241161) (lf 131955220676686) (lf 57727112241161) (lf 57727112241161)) (node (lf 15772278987) (lf 1044957720505810986) (lf 15772278987) (lf 15772278987)) (node (lf 136904835915977) (lf 1071950177185005610) (lf 136904835915977) (lf 136904835915977)) (lf 3277117))) (node (node (node (lf 1220741) (lf 3383707) (lf 1220741) (lf 1220741)) (node (lf 1499191) (lf 9298023806540972556346) (lf 1499191) (lf 1499191)) (node (lf 1744981) (lf 747685508200841224) (lf 1744981) (lf 1744981)) (lf 141303419347177)) (node (node (lf 663567) (lf 10200924184) (lf 663567) (lf 663567)) (node (lf 105015911276715) (lf 1062972116733624328) (lf 105015911276715) (lf 105015911276715)) (node (lf 2056415) (lf 765690006005432334) (lf 2056415) (lf 2056415)) (lf 141303956185273)) (node (node (lf 12550627467) (lf 12885426222) (lf 12550627467) (lf 12550627467)) (node (lf 8412670172895966150788) (lf 130856850292846) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047258181) (lf 936853186835775550) (lf 7047258181) (lf 7047258181)) (lf 3383707)) (node (node (lf 129205167038635) (lf 138550008840232) (lf 129205167038635) (lf 129205167038635)) (node (lf 14832771277) (lf 1044957721042681906) (lf 14832771277) (lf 14832771277)) (node (lf 7181262891) (lf 140750239547452) (lf 7181262891) (lf 7181262891)) (lf 3375437))) (node (node (node (lf 10134610055) (lf 12214255651) (lf 10134610055) (lf 10134610055)) (node (lf 101717107859607) (lf 8855392024062220468288) (lf 101717107859607) (lf 101717107859607)) (node (lf 581655) (lf 8560027915313891016712) (lf 581655) (lf 581655)) (lf 16577880243)) (node (node (lf 10268876947) (lf 1116976278524985368) (lf 10268876947) (lf 10268876947)) (node (lf 1564735) (lf 1004403881503293454) (lf 1564735) (lf 1564735)) (node (lf 15101305045) (lf 801730904363253796) (lf 15101305045) (lf 15101305045)) (lf 16846315707)) (node (node (lf 1351843) (lf 136351656640566) (lf 1351843) (lf 1351843)) (node (lf 57729796874249) (lf 950352991003951142) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443547813) (lf 140753058922600) (lf 16443547813) (lf 16443547813)) (lf 3195173)) (node (node (lf 4228243471) (lf 954868679756480552) (lf 4228243471) (lf 4228243471)) (node (lf 131405532684431) (lf 140752455139384) (lf 131405532684431) (lf 131405532684431)) (node (lf 13429788193594314358860) (lf 140753461166140) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3318163))) (node (node (node (lf 109960357789828) (lf 16107724912) (lf 109960357789828) (lf 109960357789828)) (node (lf 35737953558553) (lf 8855392031758801862734) (lf 35737953558553) (lf 35737953558553)) (node (lf 2023575) (lf 1153022668803866632) (lf 2023575) (lf 2023575)) (lf 16980549861)) (node (node (lf 12282175639) (lf 8265096191712208519192) (lf 12282175639) (lf 12282175639)) (node (lf 35738356260921) (lf 950350790772703252) (lf 35738356260921) (lf 35738356260921)) (node (lf 193520556802128) (lf 1044926383753330726) (lf 193520556802128) (lf 193520556802128)) (lf 1139548161054703836)) (node (node (lf 88859811084653856798556166) (lf 131954281152576) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 128106595131529) (lf 1071979318001647654) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911015) (lf 8560145024297365651492) (lf 16040911015) (lf 16040911015)) (lf 3178801)) (node (node (lf 925737) (lf 900819992575541302) (lf 925737) (lf 925737)) (node (lf 53331750395977) (lf 1004410481794383934) (lf 53331750395977) (lf 53331750395977)) (node (lf 9298240007367613317292) (lf 8781713156148537688168) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3342697))))))
set_option maxRecDepth 524288 in
private def p23830 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x59400b801f031a14a410f425182ca319412881db1c7207740ec8c37193a323404c874e84a30944418875d0e6b011462e833f044a327a0bac557008a317401480350062324c61d831f089605d219fc1570a9605aa128cc6502ca011462e815704a2088c1128c3b1906327c410833f18da38bc1578c8d0e6a328219fc04518ba055c641803102d21d8441188050a9639ac2e685c7067e3992735c0930389399664d8c9d1c1e395e2da85d89043011462e8157187600c40b4876110461e7463282ab1c5e26fc63642518ee61da40228c5d02ae08fc410825102f6158c28885170ade32340008007193a05b40db875f18da20cc2e6878119060c0473982029c5f1dcc3b481b50366145c003817e937f0aac15f8c8d06020b5a4dec76110461e7416b49bb82ae06ca410c04518ba055c11f825318ca063c0be481f89361202366c0471c5d1b16362846b0d991fee41187fa827f04fc09e8026903b30dc2bf881b80c20632405c5750b8218cc309478782b61da43b9817f000e06da3a4c30504051cb63bb876d016d0cfe3748c9a856b0bf417b420b994215d431c861283830c7c0bac3c3067d011672b8c9f056a31ec1058175008a30ec72b8c9f0092324c2218c830052004c15a8c7b02e20884639815d0196036c3a4872d0f0e083415981c118d91d6e41887868e8b045c39ec73d0eb505d66508e57193e0ad463d8175041719541054175856a31ec0ba820b844231ca0bacc830e8a30ec15a8c7b02ba032c0ba872d0f0e083410582ab055a08fc646873586160bca220c66b01b61cd441041759cae327c641817519361ba42a187451876200440d866b087e110c649831f0ac20cfc1d2844082eb1d1461d82b518f6320c72b8c9f02be156c0ba81c9044231b44058c7302b60acc32a80cb041a39ac3c488230eed1d1615a822d18f51be637c84b90e011cfe03184808e5f0c7c19f44419cae327c6418c9b0dd2150c2ee85df0b6618743168e0f193215d430942dd8aea16a215bc7af101e207a15acc83060a395c64f80411376071c0e68c6d1016326c0ad86e9056a30ec1138c73056639ac72d82d8856b320c02089bb039a395c64f8c9b0dd205cc2a181c718da16ec0ad880b15660b7421f84430882324c18f833f074a1774400872d0ee639ac0db82b5056e023404484b10fb61cfc3a280c285bb320c18280411376073472b8c9f19361ba40b98543038e31b42dd815b10160b740d68197193231944de85d910022014396872f0ee61d2c40e81b70cda000c005828f01b126f62bd8e57193e320c64d86e90a8616ec0ad815f0c3a16a4350866d10361cb43b981b701123a2461b42dd9cae327c6418c9b0dd2150c2dd89bd0c3a18b47078c990aea16a4350866d103a1cbc3ce82dc937b17641018e87100526ee64183051cae327c0af81750aaa156c64c8c9b0c5a06b437489bd137626fc38a86509caf320c72b81c71cc93a26030818a9d0f20cc3c04e85993a30dc04c82cc9d07061c0c480170a4e0712740c1891cff15ec64c4e659cae157c0af8175046608bc1148013187631ec639830502ba070416b879b0e5a39943c38c6504861e2a0e0c15f0556070272bc55f02be393c4058c6d02b6320c72b8e6b0ee608bc3968c7b0f3639f618282d69caf31b41598e56901731b471c81d51016018461b480b98da057c71c81d7031615fc64e47378e6e202a73dc8310ed139e62ba86b90b5139de31a8ca08edb1cbc3b647f58a361cdc3fa4e758b7606d2739c61d0c2539c62fc85c38b8617142674e6f8b82184a736cc6d1c72074c1318c8c9cd706d42dd81cd193539a63b58e6790661dd2732c0110026062c29381c29cc71e1c418881a9cc31e1c3968e5f8f360b5a72ec5c703851e2e06582068e631cc43c54e5b9c9a1e6a72cc15f02e9395e1148c729cab0c7c02485610675394e18f80490ac20cf23a7c2bf05991cd639a874e9ca3057c2aa8e4f808205d2726c8310ee5392e24d8e4989d611423d6c8230f59391e0af80490ac205d2722c8051c87208c3b04e4180c202ba3f9c72f0fe6146a71fc5cd038517fe26f84990a1117f62fe851f0bfd02de0ad805103ce05fa05ac0b5002e02da46cc28b05020a3446c48ed850a0a3c4764e3d809e15ac0bf4e3782e203bc11e482d8132171c0e247bd8afe170430d473b9c6e244c4c7858d13191ce6416882f0e721cec3de875906ca117c08a4e3b90261ef271ccc6503a231b271bce37123e162c48e4e378b1e16444d945b18c8a16be2d8851d0b5d38d60cd818f18bd10562798415073a0f8a710c4f51c410dee1bd836b090138ce17c8b549c63172430846e185a60e4e37086df0a710e361c98469071938be18f844b0aba0cfa2e4c5cb0b92133a716c4a90261232e45f80ab119538ae09b8139004d38a625481329c4f1f8c2ccc8390f99165e2cc85110b2d389641c87e2875f0e5c1d74e2389e61064710c34507cd387e1a284f308320f8a30cc6dd0dfd185e153891e859b17340e241358c32149c30b412b826a11b409542cb859a13341654e1d8b76176270dc5650b7a182a2f3c5e70bea14e270cc497050e1aa270bc6250c42374a70ac48509a613f2709c4d5080e13fa708c4d5080e0eba707cc9d0c46326a706c4111c1712442804e0989aa101c04ac49109f102460488095099d07b60ad81ed055e06d2703c15702d9) (q (ReplayFast.packedGroup 6 0x26f274ec43709d63a72746c4d70da23a3240dc81b0472157c11a47cd89b61f3275ec11303061aa2138c839104d09be137847f04e11f3636886890862122433387cc9c9f393c3524ebb81d203fc24f812e9d7310c433384489d6f1a042284eb5894a3ace07f82971c713ac634486d70e093abe34486a89d5b083c14b82388f9b11243e687d110721fac413884110761a94381861f0dd53aae2cc88269d53123c1e2c4d70789392e21b8e4a9d4f00dc053478d907e1e323b4c4eb0ed13a960738ea382763a52750c7a510491f4e41f87d308c5392621b8e489d3f10dc74ec0e9093e114274dc4f3084612842834e9982760bd2183c7e905aa0c1a74bc0e71d2b13c40a54e93908a1f2e40987ca9d230a840954e8f8d161b5c1758e8d8e0a3a2e3d884fc9d0f1c5c271850a9d0b124c2c586ac9cff0bc418844f9891a102c27c4e778876133a737c06f189539b604880268b43166c2d086d90df5393e22e83649c73039c0974e258d321b1a2f0c4e10842141a2d0c5a10bc214e237bc45f022117862f086db0ded387e246840d09f51e3e415878e9c1f1f9464dc82b0ead31ee272844c81c7038c01347a789e231ea183c7a7060d31ee36e86fa8c2b0f6430a4c6d8a9e16aa226c43708a10cc6198844c98cb10dc2264c3b8fd61fa261bc0e908a12ad614c86c6810b0d24240408381060044042466f8cde19ec29c4ab38da60b5437649bd841e0b3a4dcc4ab025d20b63028706875712ac1d5481d829e13940a5481b9c9e08d23c9c7a90f251e9e3f587a68f73129c2d286ca8b0316043e6471d89e6128c38e47b18fc21e9641f883c8f2b1a4c17387048eeb039c0a54773862e1aec188476981d2052a38ec1510e391d8624884fc8eb31c1441e883f0f4a0c1a072c7e309f9037607280dd004d0b0e27982c28eab0d141c8474f907220da38ec4e50e3a142a309c3670bff1f3441c87b88b071b4415a8705106e160641c88408a671f3441c87548587128c16143c58dda13f47128836875703fc097437b841e09ca161c4e30e1e142a160c6a9057b1fa43f5882e856b1b44376429389e617fa0b6c03502d909a624d84eb089d09462738331089d09161d08e1e8417024c71f41ef8b06160424041ed8b9a184a0ddc5330a4e016c0c54183905e05d63f58758803f153c2d4400d808a09440068c6502ea1d7441887730ed231ec62e8157037631b400f8c8d0306320a00fc00d18ca0b040ba875d1062094463d804518ba06840dd8c6d03de327471c89b90ebe20cc3c0876902ae0ad4101861d039e170400f817f0ac6184a00fc01f186e023c02580ae8377007c61b800d18ca0b040ba875d10621da41288c7b008a31740d0816502ae0f1404c8c8d059a32740ee856f0ec205f417e8244803f003463281750eba20c43b4825118f6011462e81a102ae076c0f3805118da05fc2b7856b193a32642e6820a801b0b040ba875d10621dcc0b2804518ba055c0068c8d04c630ec00f81bb038a30dc6368821193a15fc0c441bb80c2061a006cc83078a31b4006823f02ea1d744188773037500361e28c6d02ea1d744188773001a32740f68c82801b094463d804518ba06841e28c6d03a60c0c0ba875f10661e04101861d0f2a0a4c35087650fbe1ec43ae88310ee605940ab8ab515662adc300857f0e9e326c2a3862d0b7639d464c81b705760af4001800d011a022461b82c304d209ac34486130e06147c42085a710720d441bd87dd192612c41d5832a8e9f15fc1e28c6d03a6094463d8303008a31740d081750ebe20cc3c082030c3a39ba1e2c25118f60c0c1e280930582094463d804518ba06840b282cd038a171c3a747618582094463d804518ba06840b28099105a0b343a7ce0f0e9e05d21e2c2c102ca07840ef8e848583094463d82ab058232341818c83137a05d2161c57b103505d61288c7b008a31740d0817485830aac1288c7b008a31740d08157057e0b0c1608c6d02ea1d744188773078a32740eb85bd03690f161288c7b008a31746418c6d060a06840ba876110461e7416c875d10621dcc55a8ab70eea16cc2dd8c9b1cee07941e24775808a3174636816502ae06e40da80891c7239b440e42f388fe04c2122c23f05e507be2de8244837705940228c5d02ae1dd40c4801900c214a42bf821f186e327415580890b7a07bc0dd48218b7a07bc04481b68eeb1dd40ba875d10621dcc0b2818b030e15fc1318820993f15ec744477584a231ec0b2804518ba069c73f818a82eb011462e815702e9079e02881e702ae1dd40bf85110a2e05ac73287868eeb055c3b4876b106220cc3ae877502d6144c3c3417582d60cfc0b48547193e05d464d4e81815e39ce02f84808f3f203c3cf47878112079c0db424583d215bc3c34183848a060a735c26b09013996726875c9caf1f7c3d843c58dca17e428e8612877339ec3ae416f82ae05ba0f2c3b9078a133a0c1c1e5055e06d40d98517000e060a2eec5bb0bb938be30f8e56937f1ba42ec47358636110c1964251808a3174128818f18ca094c0b281a51d0109461288e2f04a605940c382ab008a31740308c3719061cd43ae87611062208c3b9879d137e31b44ddc1d5011226ea717c25104a605947178529031138be0b28253043e00640c34c3b82ca149c297818d0032087a410cc9d191a07b62de81ec8e9f1d7c7438202803f) (ReplayFast.packedGroup 6 0x2492472c7ad0655238e47288e309222822472c48b090a23927b2c06d10553d8e3d987669ec3156419d47c58f8a211a755ceab0d493d7e02b80b29ebb139c42147f38fe61e727adc0fd00fd3d6623d83909eaf0d141f04f358bae3cd41d64f55987613fa7a9c39709613d4602183389df311fc0974ed989a612141ff83271df1039607284489d2b13c476c8e949e9f16447664f4d9c56052a7a5c5911211393e03885911c9d3d2605d83d29de71a4c7794f478ac21cba3f3c7cb0fcd3bbe07e8eee9e8b0d142154f4383fe24227a0c5c10bf5184e192866518c9111e19384d90c26111a79fcec108913cf6021833a9e2b106c78a4f3b8846139479cc4a10a1114ce29984488def0d9c1b284430ded3cde1d98f35895e1baa799c23102953c6e24a866508a60c941b38f1b06c53cc602b807c9e571b443448f2a810b017c0424f2f8da21c0a796c4610d513cae30187029e531a6c10986629e4f12bc381481989322062792c5391e470e7c30683e09e4316d429e85950bb63c7e3f887f89e133c246f845ff8da21a2438141839e22060c765421186ce17fc22241018202084271fc0991c7d3c7678881831c313c6e22f86a3022d3c6601b80a7002e01f278bc6890e093b6e3328eda87bb17241ee83a29d970a1c7654f15868a0f8a75bc49b1d6d3c4e36886ea9e2303e414381169e1f1a247464f0d86820f3a785c5930faf1f5c3fc4f09807a0ce2783c58b1c9d205e08188169e0b128c38c85069e071cbc2ac855d0dfd3c0626986671c2a389e71384449dff111c072c59901c93bf674983cc9df70f4c74987069df3111c2cc87e309f53bde07986849deb1a24779c6d10e09084610880d29de3157419d4ee5873a0f82764c4e50a113a3e2a08e069d07134c3338e7589f6389c2244e3d88a6395411e400d801a011411b435586aa1f4a717c553067514ce299811086c31fbc1b08e2f064a19942294e358cce3862717c58b0d5d23b63f0850086c31eec3f7858b06c21174356483f872e0f3241cc60505de1c2241bc553066d20ce34c86c890630d141c4482b85063b92414c039007a113a411c05d0901206626f8506902f04040134815850620da2d0c70d0b411ce624a87389027121c76441778d2605da408c48f1d1d05b62a6816c901f058c741480d8a7a38ba3c3c1590f0d200e14588ec8f17066471a415d82ba1e2a0cfc19f1c791ffe0ad8e7482f705640bd420982ba0822106c15d0419081e0ae820682ff05640bf417d82b205f20dbc15b036d06ce0ad81b28373056c0dc41b582b606d2195c31b06550cb618d832c865f0c6c197416b82ae05aa224c43108911116218844482d3055c0b4474b90461d2a3cbc8230f2d1f5e41987d68ebf20cc3af47f19066200a3e1c8130f85139e41584e68fdf20ac41447d990721f623eac8390fa91f0641c87c08fb720fc3ed44b1907e12c23d1c7a310211f7e3d187fe8f671e8c3d947438fbe1d0a3a0c7df0e811e6640787988e9b203c3a6451b9062146a1a1c83106851f76418880c8caf206432b47db902a195a3ecc8170cad146e3f7851a8faf1fc428d44b18fb612c23eac7dd0961118e3eb84628f6b1f6423144e78faa118a1a1c7b5068506060ac81808663126c27383309c331a2c70c4eb5829e3ad21d5c29f075509a621b82689d0f13cc743482182b62082744c1611d11082e0b1820a859b058c1664337863e0cda19ec31f0679198e21d866281a710f4069418d82c20632286c4f30a19142e279850a8a1313cc284450789e6141a0c5c161031506260b08188830f05840c34453886e114a227c437089d0e8e19183a286730c7c19c433b863e0cea1f1c4f507c5143e279850e838b058c0e241c382c6070a1f2c4f507c90f8627a83e087cf13d41f343e989ea0fa2639c00d18e5087e0b2821e883f128420f4c9f82c2327a777c02701ba03ec0964ec988063b22776c4a70b4a1b2262ec04518b93bae26b84fc8b4313c433c85a10d89114624e84eb086e03cc2284ee9868e1202773c32706c537ee20285d71bf5114633e84509dcb03e43a2c491022e383c04a4701892238543a287ec8d871c3427886790d861bec38086d89dc73a843544ee1806e01ea762c5510d0a14a42d44eb789d610dc0798eb68e0317a433f87008fd713d41a284808fd30dcc240441f89e6138420f85088f8b1fac3e245e189e617823b0c5550b551d5e07f813080e71d843f487e50fd620ac417875700e51aae75586aa80e7125c14780730b223b1276fc2850d161aa276ec3f50e653b6e06a844c8db31b6c36c85389db3133437f47bb90561eea76bce0f021d30de2718c369d8b3b1408b4ed589e6138c389850a9da71ab4412883d907e20f4382478990461e22768c2bd0d592ad634c867915693b3e36b82eb0d261c12766c2851d971a2c3564ec98b2201c41938366849f127c1274ec78f8e1eda223c431088d3b1623086ac8e670d041b2400f801e1f7c399424f8d02093a71fc1631c7d1f4603681168f531fac3e847478f521d1a3e3c83f0f8d397636e86790df52386036807111c104660b18e5c821f046422c810e986f1c4c74d417785de05da198c4370661094621b82508d871a5c2cd86c2849f10dc2748c3682ef05dc1274ec38836388241bc0f9049a067c08b427184e220da75ec4971d793b0675586a881c703d40714ebf8dba))) (q (ReplayFast.packedGroup 6 0x1c12801cb3d03aa242a800c91912423ffe34984851d193ff62bf861a967b2cf44df4b43845209ca59ecb3d171e07340a68b4317160c144884b43971e2e8c26084bf09660884117829705a62eac37f82f50dd22e4c18089e6967b07345d18171014a027c59e8b9b16862a847fc80bb15ad3fe627a80b4968713cc27a842706a210ac30e807b1fce0e14025805b00ae2e5c5cf8b6115ae15142b581db02fe165459fc7df0ee12cf627a80bf01822b5c7af8aa0964f1304259814a937f071c0e68b27167a2cc47fc8b2d060a26fc59f8b31165a0c147fe49bf8b76075c31182030efe1e0472687f1036a0acc59482291686150c4df4ffd8b7613d47fe8fff04061dfc72681b7011202d45674fff89ea187409a4ffd83aa07445678b231ff715fc7444ff996622cf459384c1097e12cc110822f16520b4c5a186ff05661ba44ec4ff79cca06da7fac4f501323fce03080b89fdb3fb45e981a5169d3fc6252850a9fdf12ac3654fed834206b45ac4feb85da249a7f4c02d1c0d18562e0857f0c6e18527f3c3791ca9144628885170bb53f9630487069fc70d041fa83ce9fc312940a9812e8cef1274274867718c93f7e307834b07c13f761bf8553007a0cf27edc14f1e7520b6246850087f31b5c41643cd87f2180c22a870308ae117427d87e70799115642288470f9630ec1e6845509f53f6604981c49ac300f42a9837f0675356e6b0862d1ab53a863448ea09faf03a42274fd58ab2157437c4c57834a066c0d78c5699bf337c67a81951a3d3f4e11e80cf043d3f46319801e812f025c0574fcf829a03da7e6c3c10855047e08f807a9f97156c72c4da58566369273ac4851ce93f260a98e86857b0af43564fc7891e163476884fc9f8b137c24c850a9f8715dc34f4fc1891e13f27dfc4d509f532ee05d8cba9f7b1244206806f0a02383c7884fbb8fca382275ec4270c2719441ec864886631fbc64d861284a3126c19882510cca035475e4fb989d63e6a76dc4970225184e24b86131c310eb626e83ac8c273b6c08943ad8da2175c24c84df05260fac1cb8f2b10821f043a783ad0c261baa3e2c3970c060ecc3e287029d7b1a2c75e4fb78da23a863548ea10e053ed61d080269f67126c12845c58b8a0e8a7d8c49b07213ebe06980269dfb00fc021844e8e1718241a083971dfa1c2a7d6c6d30dd902ce04780b29f5716547d4c7df0ecd3e9e36b883c9f4b1a4c74640e589a603927d1cf6306550b0616084fc9f430f642154f9f872e0f427bbc5f10df93b0607c895e9c77199c76044e189c23dda231ce3b08c51aae24486ab08913e7625084230a1d3b0676084449f3704ec0a54f7d8d163df27cccf9912760bb44a84f9985de0bac49e48ff891e23fa7cbc5f1039d3e56023872e9f271c247c8c7b109f53e3e07c88d291ff122424b88fe9f1b0e041b784809f1715e42bb8480950b134c2244901920212445424f8982b605b22f7c5ef0be2029a41ec83d09f53e1e3448f7c986330bc3748c309f0b1b4477187049f071aa415ec2bd09f53e0604481d503653dfe20e850c8233072c08c4f7181263dc2424c1bf0a711e4e3c988489efb122479fc66709b63cfa75ec0f91d793dde210850c9ee738647b7cea11d9d35361ae8d4c866b1a2c7718ece81e30cd407882688d8f1b1c1c44e258cfe1be270fc7370bb50a7614e86991ef920f641e87e0941b0a3c036810e89db13b42f783c6940f199c35448e3894e16941c44897802601f244ac29d1c492166302870890ab0264013481187b210b207bc92902a203da2d0c4b70a0d03de7a189290b4203da3ebc6d705da1c122d0c8110b4224cc4988f6d126e249c34486d71c2a1f843d28f6e8b431f5c2d04811902224ca2d0c895141a225c15185a0902322f449884d30fae215449b89251022249a3e8c28f0fa1215649b8925126a1c5470a87a70fca19943f78e188faf1f5c49a482b8f1a1d4a3ecc05b1dc11f5e388867905461b1437c85a50c8217bc484808311c20034203840d140d1b1e01e872e856b0c8c26740f791c63d0c07b82b5117a24cc498893910aa216449b843109a6199c78086890da238547548e8d0fc21f8c3f287a50b321d3c3f7870308921bac35486a501aa15142da828f0212159436387d3124e0d4c15685950fb21f5a363c92902760bc414a820f059e08e411a86df0a67157c34242b5917a24cc07b88e31e8624c449c8937124a134c07c881109a610c470a87e10fc61f943d289370e9e1fbc3338f010d121b4438182b50fa61aa4352856d05ae0a3c29f83530b2a1fec3ce437b9c6a0af470a40f7917a24a44718f431ee620ac49989311272215c495893509a61b44206806f1c3e1c6c3f087e50f4a1eec07b892706f60b7c746870712461174300860906c60d9449783270b0e24b420b864e86f7020c49182ed192103de34c829d05e2083c1bd80f704e50dee34c829d1eee0dec06a86c70cca14ca415c933126224ac269840d10553dce4948f431ee60a7434c89351efb1c6c3dc4f7391c624cc49c89250d263dcc7464f7b89a613ea72ec4f10e2239727bcc073121120b6176882c9eef0a74107881a9eeb1b4434987051ee70bbc491437b88da11ac178837a9ee3147c0e14f6f8e0a0bb44914ebf82763afa7b6c13b05e23afa7b5c225059d3da62ab8f678b8214e2415c90900da20ac4924a099d9e) (q (ReplayFast.packedGroup 6 0x2de23c0c19b031e2d62366c4bf09663dda2f9cb4903ba2d6a29dc30906162d1a28ac6b90d09078615f82f6811b14540f0808c8a2b2bd40ef8c068a270b9c1728950867f13cc073815485772cc41828b2c83cf062c00e853883670bac4b14181809e2d32046c1e303ba2b947fa8b6e8117016c014c57f03150016002802909ea02ec04580b515ea04d431e8afa805300140d982bb011a073c0148ff909ea06043de81e715ae074456941e783aa076c5b04181974e075457a402980522e9c5fa8ac11ff22bd40f38b7f006e13d42798181183e15040b5875d0ebe39343c089bb05560acc1578bc3180e098c17a82fd040618743188fcd1829060602d807f070a02fc60a402989ea116c0148b9f030202d4577418188b613d40f387bd16f100a627a802915423fe454781e70f7a2a72014c4f50302144c05a854102d61d7c3c08029067e080a289c4f509e60f0431b842a867f18c45cd8aeb03ce2dd20c0c4f50f7902360e5808c8173026405c408d800a06cc049808d0eba1d8c3b38e7b0eb61e7c39b87df12160cfc0c08ac108ea2bd427a80ab122d060604984f51ffa060454e81db016a2a3a0c0c2cd0556173427a861b0ac604d430e8ffd201211d40c08ad316fa077c2a38b6f057e2d94289815d04122c0428c86550bb62e0c1d286cd170a2dcc31e83a916e9144e11f82f905fa0b5a0c0c2ab03b607645798ae515de151c15f859515b60d4428981810012081a289c23f04860be456f82a1010511d627a8f5e867f13d45fa8aad1ffa2db40ed8f5f15c502360ab816d02d205ac19f80310a82151c55f402980522b8c05f8be880530bf42798305011a02fc567802915bd02362798b37179e00a60928154800b06cc00281cb00520234485430386020c0c5e4408d8126058c26084b303ba078c0f0808d1ff22a3c5798ae315a62b9401b854700b605ac3b1879f15f60b5c1558fd905ee14c4186802701c2052a014c1cb09ea00a40f180b5005a05a43b3873709ea13cc57986230a8e16d42ed8afb01160e94213842b06a219145878aee811b0bf47fc8ae315a62b9418282f904b22b7a045c4f5011500a627a80290176022e06089be8053072c3c1802906a22c3c052802d02d21d9c39b84f509e610ac30e82030176022c2a385b50bb21b9458d82fd09e60c1404687250c8a2cec8078bd2811b13d472d408b983a19146174029814a13d42798426800b06cc15d81cf000a1d743b28e7b1c9a395c014808b011a2ba427a853b01760304575808f0162012c0308b4d16e910962de81b6811b01ac27a847509e6119c1c5838f07821904215408b8a2600d42a685d3011a0d44587808a811b2ba428a832b0be618a421283c1011917ce28a8ae909ea13cc29d808d07ee103454085f314e114ee27a84f30782109a046c4f50119145657484f509e60e94213808d09ea13cc20383f3080629a2212cae909ea13cc30e8629084a02365cd8ab70b7a20840db8aeb010e3d7a045c51306a20cb4195843109b20e94574853b0b7a06d40db808d011614541d987bf0dae12c229dcaa1173e0e145cd8515880e3dea289c53b0b7a2e5a014c00500860f0c2ac81c106760d440148b0f0a2500160b4800502d5144e574855900860f0c19d85130b7a07043ae87631c9a1d340db80030a2a03cc549402986a22c3c28985bd005a00a473281688a272e7c5628512961f150431385651f5605aa014c35115d200b40b487630ece1d343ef80290a822c1631385650b292ba627a81d703ba078c5b08ad700c202ca014c029173e2b161bb80c1173500a621f8029018203cc58b8377162514ee27a8b9703ae20840db8ae9010e001c5a68ff316e5145602183c303820cec21f851303ae00a2289caa106fe2e7a014c1b70016036a002c54b0a82153428a85130a7600a40018005005a00c458281d7036e1ddc3c48ac517ca2c3c609822b17720acc1064ac587860cec54986cd184635845624a9395260dfc58b478382ae1e0c3bf8e431c9a05b40b4816b000600b4018853b0a2615042a58547157e072c58281d7036d2c165cb8b0517560f0c2258f94957f2afc60e500f854a0552803c4f30e420a8c39341f180a207c45a641eb83d60be2615c90f05da242a607c2eb12192c6e05a8ae2957f2afc58d8c2b181e112c7ee4e5b816a2bea5a6c56f02fd116e27a8633026907ae22d82f683670aec80381b3169a13d48058b53016a396c568845b05ee2d5415781eb127906ce27981b3201b055458f4e5b898212fc71982f905a23e620d9cb1f16a60bf45a684f5016a2b44044900d03aa0aac16b8e5b0365403627a80b515a2075449e82af16aa0c345ae500b81ce053459350078576401c7fa8ad11ffa2d6c0f1890a9ffb13d47fe500789ea401c5a481db12153ff62e68ffca01313d42e685750c35401e05a8ad0a00b0a5413b500381320b3215dc1c70575400614c87249ef713d427989ef07e627aa59ec3fb082227c222dc4c1097e116a4dfc0b515d51c162428f7a88b7083c16942bba0062cf40e684c1097e13cc259846712360aec48782d305a2083c113822905be243437f844d20010aee279891b09ea245c1fd86d70576244405282e5122a13541cb84ff0fc21f1c3d283cf08ba1c1215dc9bf0dae13cc48d84f5122e0fec0a680a51176245470484d5072e1f843e387a5079e116c22e84b10576) (ReplayFast.packedGroup 6 0x2dbc6048b0d176a06640cd865501962abc6018fdd17fe00cc2218549088106ee0c481870af6016c56b8221037606fe29d82f88377130425f82cf1f322d6a0c2c223038e00140c2829503a602340dd81df037e29a454781d905fa088c0b881eb03c206ac5c585bd011206dc3bc879f05b20abc1598bcb04c62ec20f5c05b00f5078655085bd011206dc3bc879f05b20abc1598aaf04c62a920efc2950afe062c02d8ad7162e1efa0ecc1e303aa06fc7fe857f1716062c0d5805b154106fe5ec81bf0356077a0e9c005030a0a540e981bd837a07620dfcc1f035a2f620dec30d0f7d06ee8058185844605cc0af800508b6061414b81bb038e07aa0c2c005030a13cc2a58a69060a05545964185830a0a5c2a5418588b608fc111817302e2057c046800514d206ec17b81eb03c20aac0de81bf1ffa0b643ce878908ee06140f3865315de08243398ac5178511de0c5852b0af6009c0628207176206b45df41bb88ee11e44de82731582084c5e581ad0356300c55781bb1635152e22d8223098212fc1108259059e2da4567445b8a960a6414b845a8a9711dc23c827704ea07840f5445b844612fc23b84f308f212cc110822f04f22da40f581c90dfe1c945a34223800a13cc5898223052a0a5c22d818f2019116e0028b1304460a5c14a8ad109e605545914223800a2b445b28b13011a116c0c7854b05f22dbc18082228a970014568845b031e2d94589808d05fa2b4c111c4c1097e2dbc7cc82ab059e0b6411282230f3a2e0c5808e430a9600c40b7445b800a2b445b2845b1626023426084bf096617cc5a48ae515a62d547cc894f059e089437d830f15d12b965a18e3295a72bac5894ad195a206240c3857b00b62b4c5ac8adb835e2a62569c1a503462b6a568cb13052a09644de8ac116aa06940d18c03137e2aba567cac116652b1627a8a5d943a182452e4ac187962b3c55bc2ed127d1ef62bf81888f07037c08041df937e2b020eccb23032e2cb20e9c47708f24012046c08d03be00145718a690f062b145f081d903a61ef2534ca69156e2f223c1c1df15c6001414a81d90f062d9423ac061030d076600284c1097e2f847cc82cf05a206f41108ff508ea2a720e9c1d903a62db47fa8b8e811b077c00284c1097e02345478ff915a6065c0c78adf15a20a54110878316e62b923c1c221052a130425f830b05f61e0c1694aef897e11dc7948663042e0bea547cff9166e2bbc2bd818903160a5402d8adf03562a3a59bc1ad035e2b7c5478295157d2b5e56b8b3715752d6e55781af18052d0e18081d9127d2b5e0d781ab17a52b3e4b183cb85d20f2a562c6e5000a11dc279847905f20bdc0f581e1037a3fd423a827505321c943c18a9d953a063c0cc8a98953b2a740d18b48811b077c27a80b5011a0be40f581e103be13d405a86e509e62bec3928acf05322d6a046cae506022b1449f81d9011a3ff45694ac595ca2b5c0e9893e952716d42ed480f85ce24ea1e5c2e51279077e549880f03be130425f82d1000a11dc23c83cb1f321ef4589827304ee29a4114893d055e2eac37481cd17451ef637284f3052a0a643928b6087972a4c372800517c20f2c5b78197031e066c5e58b55180608bc60486e91816301431f900687972a4c4078b9317c2077c37280050f7a301c41087770efa1e243d18ac518121ba46058c050796401c0e68b128797187431f8643180630041e58e1a958b2b145898b55046208940d281a3161a2ed456d80cb056608fc1034ac588ee11e4117822904e62c9a3decbe1000a13d423b847908b61ef42bf8c0503121ba4604822f1685077e0ef81d51725203e56286e509e6203c5ba829520012dd65ba8004901f00144078b75838e2c4a5b9c2cf1f312cde0d681af15512c9e5e58197035606b459b480f958a2a4c37284f316e61c94187880f164d2cde56d8b6e901f2b143728a93200e001426084bf045a088c11882cf101e1e045b2863f166e3e640c78b5496e7001426084bf05460a9435f8b73045a088c3c082cf101d2dce5938b6989e60552562ca93015200143c18b1308b602345628b61852a26f45b0893c937b130425f89bc96c324fc16a8bfc95271b9400284f315260be40f58b61053209643928783170a063c5ae4b6596a6063c5b64b61952607ac17b82f9041e1b9400284f316c22d6c5b2823504721e0c39286b9035a2cea5b2c2f905ee083c23c847704ea07ac0df80051626058c37284bf08ee13cc23381730f0608cc3928f2916361b225b0ca9305f20bdc10781eb165a2d6e19f8af3838e08d2549ca9306162bcc1868b2c95e700140d681ab032e2a4c1868af316452cde5be86e917052c6e2bd81e6962f13d431c813495e72a544df8b3a952700145498af316273fb45898b4f032e06ac5a489bf15312c4e0c781a103462da44df8aa895eb016c0c54af39526001414a8aeb86122ba658f818f034a068c5918adb8312061c2bd805b15752b165ae818f03462e145658abf80b6061a549c4c1097e1e0c549829504420b4c17d4ab7832e2db2549c0050f7f2f7c0d581ad032e2b2c61289bf17091e0e00281c90f062e143df822f17be06ac0d68acb00b6062c2bd8c2494d32f240d581ad155a2fb44dfc05b0af6062a3dfcc3117f91e0e5fe8197186208bc5ef445b88b6073c8048ffd0f01116e27a845b0f7a1e063c08b49034a)))) (q (q (ReplayFast.packedGroup 6 0x24c02080a697cb1b5c203883c97b30e3c7a2838c90fb1b4441e4139827225fa417c1551d4504e609c84dd17b205344d6848f105e21f44ae829b1d76269c33383ff131a2f2e2548eb2905f123c4178c3b17952f860a680e71d2121f6247887f10fa05341d280e7054204ac01b86af134e199c76f891c97bf016c03f46af81ce2f7a1d3c74f0b3213742448667088a0e9c35743ff87fe0c9c71384fa97bf127c5c5876916fa38aa5ecc8d117b22f7c4ae42c18d120b025efc9ad02720a5424b84dd074a13f43f287ef1936247414784970fa201b4230810f0d5203543328667134e13ac5e74bd9935a234409c84dd01f20a1c24b86a109fa0dec3f289a70fde13ac3ed833109361cea5e9c7a51de92f3e5e7844c874f0e9c3754bcf893638f209cc1391369074e72a8452827304e40e94bcb880e3efa409c15f046904e64d684d5091e13f43f287bb10fe21f40a6824f01ce3a5c15089a7025604dc09c8037004e247403b88131319074e4d684d511a2125c27e87e10fca1e943f78c9b03a625bc3448bca83a7074c7b6895c83a71b7409d84f101f20a1c70c8edb0cca03543d386ff1d460c340e94bcb8fae252a5e4c0a31e9900460088013015d2f0e25084190ea92efe0fe8908977334dc6ee85051b952c4e2728499162509c613886ea96eb2a7424f8ef116e92ed62368eee976308545d34bab8a3e149c2d64ba781f6034a5d1c46508e604ba5cfc46b1df12e6e266814a972f0e441c585530e5d2e4e02b803700fd2e2e54e84eb093e2dd42ae8efd06752b7e09b8165043e14d471547d595be2b7424046af886213643ea46a78d4e115c35744018802162c2234b858e122e0e7498f9e90cb08f411a865d043d21864308865004d2dfe4428887004d2df607e807702592de609d877496eb03a4724458385ca0b542c14b7389d604ec5b7c0f30295160e34484d90cce160a5b4c4a1083214225b2c5d712692d86272849901e611320f3c16103cd2c6e0b08b1a961f06945874b5d8d123eda3e8c4970fa12d6e24b8f1c8307125c0c143dd896e0f72223c487088d06ce17381b296b3154473c411f8072047a41cc69310712d562698e74920323fc4804b4f890a3c023edc4971d95195e24b8f10886710cc3ed43438866195a18ec31d0685112e2ae844a8f2b1b443ca416d8aea3f420abc15702d9152e24c854a8983053c2604b49894a3f225a3c6d705ca3c5a5a1c29b01fe3f8259bc3e707ca0d347da481f886e207a599c4cf07bb026c1ee4b27847a08d432e8684963f0c7c58bc4eb162703cc2274b0d872e3f8a1e6c6d707992c063888aef8cf21be2575c71b06312ba6150831095cb1d3c37547c587e21f1254ec4eb15392b6e24c84df18c92b5e18f8a9c95a71b8c2674ad189ea2a9255dcdf30c4637d2557c4d310791e2e62b878b1ada068c633474580da1d12162c2c5099d2aa67ec81ce954b13c4191843902761b7426744ed863e0c8c2764a9d893e3f5a54cc5f10df12a5600a801d00f5238e18f832111c5282e2558ab4906313ac227481b895610e4190869901fe12023c0c11905a517ce20d88308a97137c227444b88960cf2260c4e51fe112ce2478e8288b71ec47674225892e3dbc76541bf800a24240df84b303be116c1878224837f12cc0df4225844a2c7a0dfc1bf16b912ce0ef8b13052a17cc187854a8383010c2ac81c088cf27944ef866713cd0c0e1508e38857713d42798fcc83bf0484002892883a70464168412183a60aec090846703a60bf41818a6903bd119e26084bf088305940b182d28233024c08c43c78ba214e20cfc159033d0cfe32a844083a72aec0e982a5067e0f1c17e84f3201a068c3ec87bf0d7e2b2a112c1a31529074e19f83c71576048417e83cb044a083c15481d3024a17ca0e9c2fd0f7e15ec0e984bf09e612cc39284770dfd0f2e26084bf154a0b3a1e3c121000a130425f8041044239647b882d2867f001419f803700822a74484433f800a2aec1e5833f15760a6409082fd098212fc35f878104422a6219fc0051212048417e84c1097e12f427984b308ce1ca4392833f0f0218fc32286ff044a1a041698093153a3f741e380a6867f0884116822f067d119e002890907972e140c7819903362d745658a8f1849048617e82f702410cfe00284bf09661bfc11d85e91cb1077e002833f103504861818aa915760bf41e58b3316d204940908aaf161a077c0d18b5483bf001425f84b308ce0104723822f1cb231945ff8c090ab6110c37f81df14152b3e0208fca958b147c72c4aa9800a2aa45f04abb800a2422181c30317c20c145e54aa985ca249a552c25905f12a862bd8188841b19541064a9985f20b3a547c55500763962534c20f05f126f617289668f7f1efc55d81a316b11efe0d28ada8ce715ec23b45f3963e063c0d28b2303762cea2a5cb5d031e06945c281bb184914ee1cb86d1079911de31f801e88b7116c0d581a11531116e5a781a31551088e1c2807e83c31e743c4820883bf30243748c0483b315ec0c641d3968e2d7409281bf83462b2a0dec5130366144c4a941bb8af6061602d818c811b16ec0db4005800a07d40c281d305f200140468223037e06ec0de41d3800a02341118185037e130425f84b3164e3e644a782cf05a208a40e486fe837f06ec26084bf0966119c110822f045a11340df82cf1f32) (q (ReplayFast.packedGroup 6 0x1d62007c00f0ef51b0e25186c28bd717ac29c4fbf85da40426f9c3ef1f7e0f4c3f0472d8e5a1e1a226cdf308a611341e1849b1e790f1e21c843b098613141e342b78a920ada835c3a906b20caa336ce4d0ffd0ade2218735056e19b2834cd0f1a5e0ab415c8d0ca09f041c8274d0f855a0acc6874e45870e1fa20b7ce4502dd416e1bf905a8027005c009807ea0cf005c009807aa0cb188c54946218c422a4a831c6590cbe08ea830c2610375417e094838701051ebe3d780daa0bb1b041c085ae9bdb06447034de98ee21df4003c17f000e06da6a2cde91a8a14146f6505b8aa616b282cc71f1efd0c0e23e84690605415e3f087a507f1143e38f850ea0ab015c0595053874a10fc1938f51189141463898f7e9eb704bc7ad812a90533a7454e855d01d213ac24f814f025620a41494fb981d205347dc47af8f5e0cba827c0cb01ad4136819904b97b210ba824cc8906ba371a823c023002a029a822c55d1e7940ce25384a3085d3816313862d1c09007e28e801e857b123c15e5031a06240ca821c12500f541063af8e06838b02640e2502787f6409a22fc07108060112085c49508be042c1b2503f829a0a9c18c478182761e0275dcebb207b1ec45a34ebb891e14021e8c7c70f4a0f4214dc14d05363aea7cac7a50f8e18247ca8702a077128c81cc4e50a0d40de1f083e5069a02ba81ac05103b605fa819cce1035a33aa818c1a50342349a7a9c4f11e4f1b7437e43d389aa3d4a1e8c3d307a21174793502f89ca0544285502d86ba0caa815c2bf0599405e80b82389d53199c75450298e2a0c4a72dc26f0a521a6c72d502789ae13fa010c01b004202ba56fc13b15bd0f7626583dc950b12145424f07890a3c1a5bec4a916f92d6631c8b58876b173c1da4331850e0cc237bc4950ded3d261fe8f4886c3124c1b04e4f8926393a128c28704a11c2e1f6870a8423121c10841ed8afe07b2812c0991c81408e3f084fe8ddf1b44377502198763baa0bbc28302ed407e036901e9eab3d54423501f8506045a80ec01d00460c8405783e29f2b0fbc7ca47098c0a1c2280dc57d0d3d3c0e0218f02a033168c80c446d80823f5a13cc46d04f140662ce8538856b10e415a4bf588222fd442350178a6608d2409c1651025405603b8e2c9f8f104428047af8e9a1eba783c4d308892fd661d850095e72bcc5fa4ee5851e3f1a080c0e10201062614a8188882701bc783439d873a104c7ab4e7789ea3f7c29c83931ced29d61fd8a74882f105c7724eab8d0203cc73c86f888933aac2244e6d88e603f47365013869612026b6c4d51ad9404636b8ed29d9b1634766500f8ab21cba678ccf1031e341a225c54702d5011e023844aa01b0b6c3cf88069de31e8c3b8444f889e3bc42264ed38d123b4a09ec0df0279402e3408c7aa01306640c0500781c6392a802c16502c60b2a800cfd50e5d3ff61a083ed06c531962ac855718c939ce42187ef0d49160677a85811b79018e0318e729e5319d47944f4f80ae009a503c489140d3cd626e8f349dbf124c7a74bb18912199c76f413d827a2ec2562c3bd1ea1070e0208093038e2b140e14ab389b6199c559409181220e8a7fac48f1dd536f626d8dbc905b10344164f838f461d9a796c4d7091e3e0a22cc4591e592dd654e8b7501d200f40954fed864e3f627f1c4e5029e2de27ecc48909b2111256ecbcd017e2b72756c0e71d593f5e0e38c229fa707e40fe89ca9fa3156419b4fcd81d203fc14b81309f97128420c85069f93073c2e983b29f6f16343534fb58b9e0e8a1d7c3f3075d3eae1928b129f3f162c3ed425584aa120263dc49918f53e5622e883e9ef712841a2841907153dc63898f769e6f1f043a78f369edf03cc732c4e509323bf473246c788320d1425086c717853d7e2ac854f071127de10089f69e9b027c40b4f478bae1baa7a2c5f10c311aa634582810d511a0e0798682964f08f42ab8b268ddb199c3764a6985a629a416846838d0639221a7c34f0b09149e3328e4a831b07bc0c6451d8a3a149a569c5350a620c8c569452d8a4a14b42d44f1d95ea04ca789c3e90c7a0f8a788c08f1e03015c05747098f4a1c2277cc0491e8d3bbe0378c549d97054438b83189d730e142d74eb3826e087a516c1fb14593a4e7e982369d23023c0574e838a3e14843714e7989d6114c7258df31e79062627580f3179d061e28e869e80cb061c0c4806503dd39d60798e65893231ec778854a9cb7062c032827290530de4414833a9cb3050c2674dbb8c4636ea1dac09d03890ec61d884ad0769391e3d28f169c8701b42c681829c5f0ddc7174dbd89123ae26dccdbd0c5236e271ec0350a9a0cb472b87651c0d149e29385f8997732ec62a4e398e3e0c62719c05700f514be28f852f0d09389e0e7890884cf1574021872e84cb099c132848083a713ac11781d29beb2f4c41a8f129be7155c2ac84529adb0e5c1f7860908aa1c22633c60901563e7a62bc2ef117d30c6618828f123130c60878c2f80da2462612c3ef1f7d308e04980a6983f392c4c541d39c96074a125c5570d090816143868b0fde1e3c70c824b0cca081411c4c1599361f42609c28f1235302e27a8345103d3026275845297ff25cc3448bfe980f0bb441e4c05851e2432601c5e50a71040609b8100980325cc5ffc7d7129d2bce1078af305952fd610782cb046a) (ReplayFast.packedGroup 6 0x3272090c12110dd0f3613b887507f613540df8121079a213c04a87e10dae3e5444d43cd84ee21d426a8397079a21fc15183a510ea09dc1fd82e1037e005400e871b0cee1b1403d85a5084e19f4426885100e2328233ec3fb194201bc4384677837e09dc332867d0ee619da1ffc48507fd1dce0df8a948cef1354425887710e212441ff447f90ea14c4295861d0c0618442158dfc875734bc6878d1a84ef0b8443d41bf84ee06fc1d580e7029a0a9c15580250a6a08fc10f82390d720c621d5c277029a0a9c15581bf047e12ac1d5847f0d920bec3b943ab84ee05348084277837e0b840908875063e22941fd86d70d260bac54e88a3090a2aba0f3cf551d9d06fe090886f002a0094011801d037e218415385310a6a14ac29180ff0d32079c13b41bf854e12ac295801d07560c3433b80ff10361a6444a818b04ea08a40df4677802a0094011801d10c10eae00a80250046007443082a70a56007407f881b0d320eac0c58275044e06fa1f8c71b054e12ac34c83ab1e3a427444a42e182421c74437412190ea048443d83f11096373443f801d0046005401284f31036218417082fd055614c4295900b07d6184417a86031a89048643a8d5f02420c7c443867710ee38543f087a5141621fc1728c36941700540128023003a1c347678a0b10c1048600a80250046007481387e10f4a3b3c09088609abf0fc44254a95863e0c8425385a5152a0e3a471c42311c50fc643a8d5f07e21b4c172887b092235b477543f19abe21d416a8107002a007476384dd07e221fc38c885300f601b46444ec790e63b1c76ec4a30e321782763c20110fd357e44382e50dae21d418f867710ee357c43d8e151adb1f843d28fe510b9357e100887f15de03d26a6cd4d1abd30de36b86030e0d0ad627984e502760ad2276c327192d108621084ec8243048440d4c0389e62a92072c48f01c92d9638f831496b70bbc7d244bf898a12fc2404b49891a3b725a2c5ed1805270e27185068f471e8c3be48e98d321ca242bc3bd1cd91f6e75887b11c191cce7a487328a1b139428647b59882310c1598c46830f19640c38684879f0d0419383971ffa3b1c1e744638682118c7fe47598eb2235c03789c28eb301b403888e88ea71b5c78b87b11f811cf616f8f0e8ddf0b7c7d246c3854242621d6cc5b0332359a161c4851079060e1778d6c81ef1b5c3ac40f581ee03d449c8925058605444948183029e22f4037827f092a03e408b87530f4a216c42b8713075a1b0c49b43ad96b619943d38ecf124d0b0e07b893902a22d9461b40f7927203dc2528ed516921bba0c1c201126903de49c80f5117a2b941a882c309c612540378937124a03e432b81830d161cf484f871320a22d143da892e81eb03d475a88bc81eb248c0fc8939020e24a438b80f5052a03dc1d68ae5058624dc03781071212020c1478c7e86ab03e434587db06aa195a22dc45b1c294286252871f205d1bbe5b2893487e30fc42eb86d10dde180c83b88349e573f6c5da4b65840224a2572d07d12560eb62508e87083e24e449684e50e3a3cec26e8b69126e24d45b2892f075a3cac36889311082199c572450f883a143a385c6d10d260bbc385509f926a24dc2c5892a986f24d461b892a9eaf0e14217409b9eae026c780509d81fe08ac13a509b99fe069c66e4f1d81fe3c72365c6970b361b2a0bbc0f902ed07a601781e8a133039c409509799ba069467f5095834633726b4c1a51ad1424e12c87bca123124480fc0f9203d423e75182faa11b106c7ab508b8aa21a14294c5290b593256193808319293d962038f648423136410847b586821ed2844d0370169421e1de8e2e8c370f8c30d45538aa63cf259fc48104c2063205bc56b0b2a2cfc05b50858fba182a39ac0330e69420e02c811d00f50836065820ca0db010c19d8e4b0e5d40b601e8f609e4f0d4403e433f888600cc065833e9bdf17c4793433181f20cc264ecc9d06ba37ba805c14f20d93e1625084190b423d5a7b1cf6302ad3dde24d80829df71c547bb44af8c123bea256c48f0d1212bc256883c9d17134c7454f1b8912199c3448f849d5713c434080f308a63aac1e186f881cb199c072411189be126420c8b69061e141a087c7170a19042e78d80d5021e0444351810a9fd70d4419384031ea2352a74fc67d1d3d16ae7c585aa9c9303cc7244ed78fde281a2e5c5570bf10e8e2e583a2976b1c8c2604133976a04ca0f4c53f2059001e2b785bd03d2001a3c3ce7b1c9a02dc28b878695b71a2415e49b99bbe36840f48d8e8df703ec06f89b88bf73b5c27e43bb9fd6248a07ac68109d21c5c805881915b61be437d80f50ab20eec36d833b1d3617ea79bc4d90bae281c3338f37104d42060fd893ea0ff07fc529507d977e24a2839c0fd104539b65c583389c2f03ec7364dd58b920f541d14dcd8e321302315c62b1c2e372430f8dca8c5737346ea862b1bb138968398ea28423100c19382108bd317a4712507b8c1a3d5a83cc1dd0c1541de3e387a5107e1174381507589223a32202c40509fd41ce38886dd1ea61e9c1158780a043408441d4f9d8e3e3e72838c71f09c12bbe2f8870d15dd3c3e2478f0e80cf019c0c5506f88761202836c4a51d91404607389b9854a26e2745c48f1d162d1a714c4a30e1e2ad23bdc0fd00ee38a2089c0f9050e044a3acc689051a))) (q (q (ReplayFast.packedGroup 6 0x204654f88e3153e204405d8ad490232a7c5678a67173a2b1431d8351155e2042562ca9f159e299c05d8ac515a92b3e54f81a301762b545578ad1173a2b3c5628ad38c763e82562cb9d153e00b40d181690eba39ec5d28acb15892b460d1802d02d202ec56a87670fbe1d7473d8541160a2e944268b5f0ad6067c0fd8594955f2abc54f4acf874a0ef43668b94955f2abc4714acb83ba4022562cc9f16bd2abe5578bac954b15d45524aaf8a0a2c92533c43714cd2a5612c8abe8f33049459241678f322d7c54a8166954b10ec21c854f1ecd0c361868bac952b299464f8ad494cb02ec05f8a9f173222d601b805b0445059e0d081671c4e2c9421b81c114ca2a7c5ce8b950f322d7c0b0889d028a2c0c54a835106ae2e641e088b517592a560d0854102d61d9472b879916be058421d8439161e1cd45d28ba90afe3da2532cb9d086e29941ae81c11729299e1a8835d06be2e545628b9894cb1e645af8b0f01762e947fd8ad494c3190c21748b5898611bc28284271e2610ba3ccc8b50f32090c5c3843b047e10f410f8b8d05561d8c3cf8e7c8f331e645c64a0b953e238e0608b988f331e64592489b8aa23bda3ccc8b50ec61e643ae8e7b03220c1414881451606226c0868a9f113a2b5402881db02f522d645a84370a9a151c5ca81c1174122d66f6803111672c0c457c145164922b67ee8a9e913b00dc21c843d011e3d3a44dc27b10252266585810d155507c62b781f10c173bc430544bf881a1044533425b84b6097425f4895881210445324893811e3902447c403192521fe526832714c121d6282842e858f05ec73487fe858b0b1c162487386ae1b32430c4d7091e3e442ff485b883a139478248538cce3fb2428c023003a02ba427cad10049213604783d91fe5203629e8565101a3c7c2ca42b780660ada3e5c4db0f951b3601a86cc8227125c089484581323c0241fc1511c710cfe2a4833e907b13547b2481b8a8a41aa1ffc4d507fd0cbe2a6832e8fcf0e7c83d47358a921cd2181c14d06051dce191877287bb130c1ee4413839a2b3a04ec09d1f69102e2498412840b03e4102436188160d82224c48908911f2e2448e3a8ee74074012473389c63dc20e9c0f303a50cbe01a832e8dc734b40cb8d0689df13bc275872e8d9b15347d181568d8b010c0e083c31f623d82340c5471c0d02360ea8089011916062c0818f033636022c0cd93034a35aa29dc5471fd114d66ad86230c4e356223fc9a51362199c4d74421930625ec3338980836b075c2de82b303690ad627186dd1ee10a06250902e8243199c5ae40958d1603e43e9402588a61084012887b091e025443588750242221c26b83fb09f61f843d2853b0bfd0486140871502410a0655286cd10b5009604a886b004a300c443402583ce108423f886f012a21ac43a88770cce122437285350d42148c34282b50d9e009429d8ea0804b00540128023003a0a0414688611d5a212a23fc4f3012a21ac21081e709ca054455288771f36221c24480d50b021a243e682df1e7e21fc13d8b648843220c23f871d08fe220c210867d91c621c476e88730e320c7c00a801d0982212c03e806f192e0c9c7b7887688ff11fc43d44e987a2408a22bc3ef09aa115c22e84fb0fce20fa23fc4e1110621d423f88870da20fec43984e90a77182442e44e989aa0e5c22a90770e061f8422b84fa88ff11fc00e80230162025443a84e90a7621aa33bc7ed0e8e030a29dc70d15f62a9223fc42110ea11fc439887f0a76221a23fc71109ee21d41fd847f10fd184629f8f0a8a77135429d412183be2a9204ac0950242220a2fbc431090a37ca13bc68904ed160e36b83cd85d620f213bc48f0dae301a090c12110ea114c13b90a110f60fec18f8a9d10ee428443d84d309120f32280c71f1fe10f3636b8689107a0bb442e427788a6048404a88751096125c1e6887b07f614043f087a504ee21721e6c84b063e14ac29183cd02a2079c838887110ee21cc03788530b5a164464a44e981562172229c87f03fe214a090c121084321fc100886e82430484437842110ea0fec75d412190de13a409083cd08a513a6090886f1fb6114e0fe888e879b0c7c00a8321003a128421183cc8843025444143f581e613a418f868108a504861fa887f012a220c437887510e22d1c3018843108a1eec3e5812087eb21bc1fa8871012a108438981e709c2220c00a8025004600745bf88730b0621da270c0a510b5108627284f30556005421c801d098201f42fb842109c2050456945f78bee130442545f790e60c7c0378c97064e2c4c43b43f590de025443a83f5116622bc2478b47108e30ec61288ad014a224a1fac87b07ea21d44378095091a30943f087c7161a17dc055889c8bef123481e8c2487eb21d443d83f510de02542fb8ebb116917de43d886f014a21d41fa80951d762262216c0f318110f3603d838a85c3126c58f42778dae1a24304870283cf126458f412187fa124c2c583410e65025604a8121079a221c439885b037f17dc5804095879a21cc09082e1037e21d413b84d70a6a0aac29886e50dc60fec00a802500460074425809503ce1f8443087a5085a0a7443f83f910b910b643a83fb09de212c04a87e50f76007400a8323087201f4438806f169210b438d8c5502822b2c267442d90e221d418f85310a56184443f842d0c06) (ReplayFast.packedGroup 6 0x2a260fd894889c713042718bac91bb2374544897f04022a24840897e981341fc4ee497f92fe0b944b74a8985ee36fa46ec8dd145b054469e48dd945a34f44d685fd17f62ff404f8147028239c4741854f099e375c31386311bbe23746e84a2d9bba28b44d685d7132928b65168a88980f055469e4bad85ee2eb251ec9731d9e258251dca3b147a199c51f4c03833235ba5f2c2ef1de5178638f85e0975b2a7c6df4ba9892e16347df4ba580de01b44ed4b3787262cda5c4c41b1712302a5c2c60907e602ac5c243f18e360fc25d0c71b06250fb605583ec972b16b43254b3790920b4242bc04310ad27962b7907891bb130c5ca461f91ba2cda280c53d0c3d09f617e827c82a7054c28048af805a22ba36fc6df13c914562a88514903700bc40d47e78086421a25ec41b0fcd0f7625e83dc86ab125c1aa410b8926042a5cec43f1fd52e661a890528817103c205447988f2385a5cac4b71ba91e0636e87808e1b1c3481f4095892e0252480c56512012c6e1008b1a97231a745c44b8d8dbe3ca25c4c47b0d363c925c3c94d015626825c1c4f50d3a404a1f6c39707da3c32289c2f50a2636fa404c1f910112dfe34c82990d912d9621b8c651ce10f3e24383ed079d203e075817104690ba6174880e9467101c1fd8a3296bf16942f94b578b4a129c2f94b4b864e244a5a4c965064e259a033c48103de019a5a3c03502dd2c9e193898e964b334469884431a752c6e0fc894a94ff3b644a042b58dca0ad407a4a278c120fcc5c185fe944b13542478be484e71a6c13947c58d12175c36884dd0f89180e3018a7f0c0a2892301c6090c06289a0c1c69303052c3e64d901e961b132426582ce8d97407c415817687e30a9c25586cb07e12c0e3448ee48bd70bb43a945e38bc617aa580d0571c19138e0a68d3c821f138c087432f9ec60cba57dc15120e117ee24885fa857b1a2c15e4adf8cb21a7a294c5210a512b56234846b0b092ae66cf81e3197d2376190832307c200922c0c58111b92abe32685750ca12a7e4b682ed12912a5e2648fdf0db1198e0ed8d8284db15542ad861284c709b4131866316352a4e7c585ac94cf04ec168419d833a426c67b419d833a349c0c88cea833b06540ce8ce094cb07bc57a4a0b881227aa502c06f122527b648e89210f9a2462432c23510ca052c00c8ade8f631ec441c480d8822101c4f643ab875641a440682af1a1127d607e901493cb085c33149d38356068c6ba44af815612ba4e8c20d033e093233bc6770e09236664d820501aa044a13ec27f11b20a2413e88ee920b13c430c40b980ae0f6405c461f8c3e2a4a480c61f1e4123fe05f80c11865237e149830f103109fe13f88db11b2237a13fc27f13a20a1c4f2427f84fe23644e948b385d22502457c5410352381a10cc2190cc5127624e84808b5315542d448ad920223fc242848b120920368348d18857336fc6d482b91b4120260fe89ce82df151c0b785da900f08f437a8b268a2b10ec21b85148ffb0494041417d83ba05f23cccb191852110c6064797870a16c221cc439034a068c55c4439952e06bc5ab44258dd2308219fc19b15f50c3621b846f08ca403c7e8803d072105f62b7817c85b31ddc3c4820c856f1ba4555429183ae109210fc03b2085059e72b88090ffa14442ca40a1915e2e340b38b4b098e131421b8b030142087c18282d51712088411782d317521ba45d081cd038228142218b94843f0284372821f02ce2d2c0208b8d02be130c21d8439086e10f4237841317421ba44948ba9175a05cc11782290d0a2e2445986b9173a06b431689e30e32027c052802700b6018450587991e26109a050c21f171a059c5a5815f098a12d41488ba1056e2e24182892902e60b6437f86fd045222cc1868b9d035a18b44f180a10f322a7c53389da81432e743168167169601040af8439086e10f4237846500b6009c03f80a106a2099c1c4880d0c7a2e92186cb590af60f1a16cc1671696057c4f381ad032e06ac5ce8b5f153e22745328ad4856f2c0c1488167169608845c384c5045e2ea425a86ff1272059c19f8b4a8523059c2098b4a843f059c5a584131606059c5a5830d04522ea417e8aaf17122c0415b821f172a110c2628437096a1bfc4d5421f82ce2d2c1148ba9171a10ec21b843d1df207041d283bd17422e642a1862f0bbe201440387970f3e0b64155821f047e0a440d681ab115a2e7215bcb8902ce2d2c0af8437021a2a7c44e8ad5056e2e547298379017e2e6215bc10d153e041c5d48167169601042628437096a110c15b86ff00f627d402d819716bd0ade0b38b4b02be043454f889d15aa02fc5cc8107039a0f045478f19173a0d4435182b696032ea40b38b4b171a1ba42098ba0861b2e3458182fd155e2e245c3830d048309041568e6102b92abe0b38b4b098a12d4110822f170e2ea420986ff171a059c5a5841317421ba449c833f886e0cfc5ca80a51df10c36592830d172122ce5c48b8708e211cc5af82751023065c12189d08f3310dc2378465071e0e441de8ef882cf22cc5928167171220440928aaf15aa00c43cc8b9d034a00dc0b4875d1cf62bec0f58b5e95f715ac81a4ad1824a3b82567c03d201d2b162a081950ad616523ccc81102ce2e245628b99070a1e640414ac5955e02fc56a4aaf902200dc0b38b890f3238ca471c3510105)) (q (ReplayFast.packedGroup 6 0x12fc1a88b050fee1fe4726875f0522000c70340758396368401b8bfb17fa35846e380751bbe18cc25f8373070e087c0d0816d1b6e1adc0e6421f897e0d446b081bb1b8d01d601b8bfb17fa01d41a88373070e06ec0d0818f1b6e363c83081cda10612020ddc4070d9901d601b81b7031e01d20dbcf890eba39344108b931995021e6be80370ba613dc1f581bb1bae069410f8c23014e3684043808f039a332c6ef81d50c6e3d0421785fd1faa0d440db421f89ee06ec6eb81a507d6174c0e58da1039a377c31b8fa1085e332c1a8837903aa02240dbcdc71f1238f4366875d09a61c1472687e3036e1f042df83b2839b06ec6eb8541034a07341a88379160a371c3fc875f1f1107360eb81bb1bae189c0d28427205a0f246e38e1b1f063e220ddc6411ead02060408041039a3224053808f0eb10206644897f191235f427b80811bae06ec1a888af0a82068c3b387df017626ea0ddcd7d0a8232240d1842f0c6e377c1368dc720922c143fc875f02ad02066be87e71b8e153427b8641085e0d441f581a30ba63fa471e86cd0eba134c3828e4d0fc602ec3e08ccb0766261c1cd8ddf052204646d0404f84c21202017c02f1bba03dc27b804f010206ec6e885171bae066c0d68d8f1b6e016c10f8d3c8a2f18bc01b8d61151e371c0e38545075236842dd85db1002201472687ad011a332c5c98e3306a2039c111c32b0066336a0ddc03717f62ff47eb8da10376375c0cd81ad1b1e36dc02d81f1a10601fc1b88383167d06ee2dd8385018e10bc2138b9300b6187431d83c91996363c6ef808d0f462792040c4f70102374401b8fd71b4206ec328880c837737446ee8d611b8e20341d4864d137a2712040c0371bba3f9c6e385451fae36840408351070a1dc46eb8ccb0c5a023405b87771b1e1fec2ca856315e9020601b8fd71b42377421784270792206c6658081011a375c32487770c1e1db43a840818c3a2a3c063863b038e016c6ef89b903e1013e0178bfb17fa35f402781a1034a063c6db8dd71b1e016c0dd906104be391401b82970101031e01b8222809f37746be802f01ee013c0638dd109673c44251c0bf1995031e1a8854717f20fac1bc83851b8e375c01a81571c7a18b43b18767090a1c143a687370fbe1f843f285950b2e1fbc28b85670ad217643e984b3140e042406380d6809f37746be804f1ba2128c32884bf880e12fa251cd611b8e0ea420686cc809f13dc21784271bba00dc6be83c90a761924307804f0f66128c6e347b39996375c6be81570eba39ec3a8c33f15ea363a29dc61d1ac218ec6e38ddf02ae16d43ae87dd13ca01d65ef8d8e805f14ec64480f7005e06bc0d58dd71b6e15541168221045e336c6d48de120da00ac0658dc70886036c03887510f661cd2017cc8909ee00bc4bf8c8900ea0d443ac87719bba375c29e862d0082023c05381c71b4216ec3a08d8f109a377c3248b050aca075c21587f7079242123a0c1d10ad616543ef8de880eb2814644404f9d7a10ba017cc891bba25fc644875909ee322446583510fce371c0178545063601040478ad3014e377c0e38da1145a075c0ad85b50c46013c565856f0ed61dbc3b88e7b0fea1fc473387410efe1a342ec87ff00ea080c172907491971d64217842715a618741e48ddf0b6a232c516cc9f1b1d232e5658ef113c914ee6448ddd01ee35f42a381a30a761d9c3ef88cb06a202ec6658a2d1bae18b45828ac51bbe363c426897e945b25fc05d8ccb011e13dc5698ddf034614ec05d8ccb0eba39ec5658e411b1d232e64480f709ee25fc4658a05885e109c3098758919703dc6be81a31bba14ec4bf875d1cf613dc217863b1bbe2b2c6c780bb119526f60ea81d119963fec6c749bb960a332c6ef89878c6e3e823c3c7870eba055a4c2ce891995232e64f8cca903700ec3b2c05700fd1d862ba8760894739b40414299881a2612136c5591e7903de0d984c109ca0a6474d8083191203dc251890881ef06cc26084e501ee0a6474d808319120aac251826d0bda072c20984e51d3613040418c89130e128e5fd8bfd034606640d581af1afa363c6db8dd7154215ec2aa825f04c216b4251806684db06cc14c84c109ca3a6c0418c890eca02ec66580b509ca3a6c20e861304da40ec55785ac8ecb377426084e51d36020c6448d7d0a761d9472b8d3d0982139474d8083191205147328f511b8e206c6e8841d016a1d6605d8cca8533130458d88cb010632243ac81af033206ac6eb8d8f1b6e16bc14c8aa08eb3130458d88cb010632243ac8d3d03f605444f148cb89ca0a0446549879b42139474d84c11afa028c79e8dc71f121d7472689bb199602d4798841d191225fe0608dd083e3363c2da81f091973f2c05a8513199515ce1a8842680ab15cc02a817e8cf719ec39748b3806e38ca271d0491bad03de07b84e3175a139426088b2918f23744638071117522ce74d8c3705ee36fc4de88b3083a232a459ce9b1166100c6e848dd80da2812465c0b51996232c4bf80ab11ba25024bfc0b51996232c4c388dd80de020c644451392f202ac49f44e3945a06ce4a481f5123503de46e84e31866301c07b81b31c52144a0d9ce29036503de2718c33186e08044bf88d112de03dc4d94b2793322c9c4d44b49969225aa61bc96305ee24fc1768dbe83670bd44a981b31b7d30ce5168c25935a) (ReplayFast.packedGroup 6 0x124436884d71d52199c13887cb05ae2d7479685b50752151470f87a084e31a24368866704e2281a3c9c17705de1e4c77947e998ae23023c7c17705de1e3c4218ef48fb306940d18c4c8f6f086c72d47b3988e314c3748c4e81d703ac3f247a9918625c44b78b03121d1e8e20d898e8f0b07d448a47718822265a3b0c94d09d226823acc9b7141a23523abc2f1052a0c423a8c8d1118220e445f473f91822d6c45f466984ee248a194c3290cd23c1a39cc6051f25084e109901689d302ac27446ed82ca057c11b46d58d661fa2366c71506311b0634b8ee889d30fec30484e884730aa411c427383c6030a109c21304e51ade28f81730bda2aa2144c7890eda2742000c19500010a0e144828284db0f0c136468f9f362192131c2631541090617f8240874b0e945ce46818156289a1d9c3b3138919c61fc89fa80f312a403c466387f6293a328c40704ed103e2bf864e85cb0b9455b440b89ae40847d641bb939e3b7c510410b936a25847cf899081d7103c03787ef0f76326c085840a80e306ec5d2807080f30a5c07f80eb00f204c231bc49500de100c77345df89b6177a30dc8f30e3223d2141c10710060a0c518458b881e162c03787391d09182e14f87568bfb0ccc5c445df89ba264a038c07111e1176e401827e8b9b136c37645b98b720f9a2dfca4b080629522dcc3e508d212dc284457580da01c447c449d893a15d212fc09f1c5605147d7404f84be013a2dbc3c1085d165e1f9840714b115ae0e5856a8aeb3724641835d1b8115c60418ee1094e01741c44017802e225a2b5c0931d4d067e0e8819e8ad3065c0cd8db28acf11cc0984563880e277229dc1250fb103de1c280f68a370d44217451780b2208a288d05f21063e2a280c6b70d82420c3f481f0896701c452644b191322f1a059c3490165128e2078894893b12746e1835f190112761ab8359190910a604280b287b310dc24e43bf824e046c24042dd8aaa0b721d6c4511df102460a3809101010d6e3d6873486770cec65f81d119790cee0ea8662865f15d42aa85ac8503400c2e683b50c35022e0458c83017e30d20dbc1b7196509260a28e64848f00ec0f54223902e09d210fc0a51ca107a605881e90e7d082e6c68d8508863352101c4c10502020a0f8c07f010612ac83941e980be02c20edc0c11a6507365fb8be308862c2a0e3ce4d000d06ee5d288da836f02ec62341819572075c0ea8cc882ff016c01b81f082fb05f462d81af1af105f60d281a3190905ee1d681a3031e318a0b3c3c906a210a20acc1dd1699035e0928d3681730d4419d40a79f522c12045c0c101763312043c56f0c160602040c1470282133a02ac1571b89014e4f8841113dd000e001841300a5000e6be80811bae069402a8dd100a6000c1d280868103014c4058053082601546e8805300060e946be80811bae0694043c3c310e6371a040cd7d00aa37442518ddf00a6021c00183a5193e363c0c783c30232371c6d086cd06a206da02ac0a700a7014c6e88ddd0102375c29e862d00aa021c00183a50172022c6c7819b0ad602fc06b8ccb1b42071c71f40b980a6021c02a80030172023c02b803b00fe0e740584053810201540438053000503de01d8bde80a737746eb83a5077a014c29e862d074a022c6c7819b0ad6035c6d081c70415014e6e38ddd1bae2fe46ef80f71b1e07740cd81590aca16d418d853d0c5a2404280835b06a6200440287371cf6146c3fd878502fa05fc34786d50b26080c17380531eba3c5a07bc03b1bba016c03f807b06a214f44808501035a20146db87ad0246088a040c08700aa0204547402f870a00ba06bc5bb03a2387c6f4405580aa374425980868173128c6e840559bba35f42a3808700060e945fc8037077a371c01a80551bae18b40d286810d9a0cbc3ae87630ece0d4473d874d0e6e1f7c28085110bbe176c6ef859309b616ec2db85b91b421bb405c88351076332c25887a9067e36f46c780c901ae016c083807c80ab35f401a8ddd0a8e161c45a8d8f031e1a04366832f0eba1d9c2438e7b0e6e41946ef8e2707d601ac5fc80930172332c0ed8051206a01540bd857106ca1edc3e98249048e36fc8158da8810f021c644897f014f0f040014087991225fc6ee80871912000c1d283bd1b8e15140538dd70c5a06bc824816703d1029e6ee80a71bbe18ec2ba83bf17f62ff405d8d3d19960f640a08e30814f0ef46e38545074a419440088051cf639343d68acb03d2363c6eb857b1ca2071c6d0808d1309021e6448003010e35f40d183a507820f0c6e88dc706b21b32043c003074a37746be8547191200b40d186810ece1cdc8328ddf010e374431785db0b763684052820a810f000c1d28ddd1afa151c644802d03461a043b3873720ca377c3ae8e4d0102021c665808d04163682043ce3f109a36846c781d112450206052800280eb0ddc72a402f8c761d82001c0f7005e104c04080871ba200dc00180a7011e128a001c081010e37446be80370396027c6d080751bae18c40d280030b8207341a881bb1b8e0c7c0e0855909de09846c7816100b615fc10f90070a7219c42fc4261834a0744000421f97f62ff402d821f094500062a0856b158a1fdc3fc8e7b0ebe05fc0008e06843f05842bf8e2b168a401c32d8b32839b06948168dc706ae06ea001cdd70a8206946e88ddf0c9e))))) (q (q (q (ReplayFast.packedGroup 6 0x3bac3f28c9b027906ee06d88ad03071cfc46a406d8e0201b4490413d86f630bc32b40db829a028c36180a501b613ac56b86ae81b7053457482fb029a000c18c872115d20b7c5f080e7173e2e8c04f80a50d860c0c00280a3027a2de47888361004e12dc268877b20e63c4c24180db1236060c51c8a8b14f228ac536870b1505060e3448183146a28445c28a3683070a140ba40db884e036c5c38cb5080e266206dc0db12c228cc27d8bd30fc1036e16780db09f61f943f781bb1336060c4d142cf8d160874203887c843b1e144a1413f872604fc01382cf043a2cda1b0c321064600944288f12819f08f4067823686a7124477587e10f4a17fc34487e50fde1f8c3a7859909ae1b442188ea90cce2a145a78a0705621bac3528109074e139c1a9890086ab2364421431783ea22fa185c4a70d810a8e0fa894c85430a3c5d4428985de2522112c6d50b55043e17d831080e71a243338e731de9000e03984f1021e3bec38a86db000617c418586f8840713542698992821f0a8c1508073044a0544743810f0e2e128482e82030e76231c65142258542000c13d822512da26bc4d688cf1236163424b8fbf1291089605282a100060894487891d11762c04485422584f60bf41e98225049b04e44cb4225882216341b088c909aa2b6a0e5c689144901ce1518073124201cc0e5800304f60a8414a822502a21c7c7e2831705be247c78d8918844b22ec486890f123612446078fa4812b25b446189710f4225aa039c2a300e626dc039800312e60a8446a8289052a2582039c22502a205341e7827b014a01cc4698999135e0a5404a407382a2053403988cf092e093414a895a80e709ec14a8072812b3b0404a42258396029414a82a1079e08944af88d313323e3c0368693107a26bc27290591f3a1c7c28582031f8a26844c78483158e2c9c2314225852a0a84369827b00e608942728f9d0e3e142c7e2831709060b7c78d8ed30b222622112c8cf12b63dcc112866508fe16440798c1e80e71b4c26b835500da17ec7fa807301aa1f943f78c9b21221f444aa846108b2281c3328e4b12b10d5624788c911821a2420383cc81e303a40788354879f0f3c0e5448b8cce08421e7c2950542000c1e78151091625b21e7c48b1186143c5238f9d0e3e2bec7e2820300da0f3c522450f892e25b44a8806d09ca41647ce871f15f63f1410180f90d162b1c4b4896512ce2d24231448b9186124477587e5193642444a841cb85460a540e543619c1a0af43f284611829072e21a81cb066b2574115c1ff1219072e19a80030396237c1f5822b16262d8405283250cca386441287a5147a3864413874f0f823dcc4b78f3512cd08ae19a82a1000609ec46888c31d9e210c3f788bb16c219947db41cb839608ac4d68e43123508ae0e5833504f60d844da822b12390d8607983610fca38321b0c49709d61fbc1b08e191d9a149c48941cb854209ec46788d111762354208858d03950cd619a8435923e0f4e0ff89b2879f29045cc8a42866b000c13d833512ba2584486895112b21b4c2c6866709b61a9c41380a50e9e3d1c4ab433585420f4c19a83cf091610d44d3448b886a12260ff8918886b199c7b9433587a609ec46a88cd0cce122419a43d38d16000c13d896f12e625ac052896708123cda1e7c9211c8626d21aacb7d1c550c762038770861f34cc3188d34861708bc55443099b4a36b215ec48f0b1a3b447e3424d849a3b3a144cecf092e09365878842845742447078ff48397135c15e41798fb230f40d78cea8007000c0bc81cb05e20c2c184908f1ea608ac3c041cb82f2000c36e813b1ed505e609d80030dba24143d3830b03960b420bbcccf0336334a090c1790346300a08ac48b0d95044624481208007000c0528115124213940a8813b0296035438e827b02ee247c48589150d123e1c3408919122e1264088850f1226162c48e41779176185c7dc90a113d904560018151049a04544d58fc50e3e07fc4da411580060544272824d054204ec0a580d511aa09ec14a848b12c2253c03680f902ee20ac08a424d80060934144829502a21c745b989a9128e1e3c4ac4289849a000c0a88fe316e62332126c2950512000c27281510276052c06a871d04f63e1c1264289852a000c27281510276052c06a80a50e3a09ec7f182890e3e3cec82c831705be3c6c2ba88fb11f22e1c1e788fc851310fc46887f10f9a23ba126c79312bd05e6630818f18d105d64d789b11e362692001c29502ea0a8c001891b136225244d7878f12b505d600182a1119d045e0a688ce81b7101c53a400980da030a001c295000600244b0409589aa0252004c009000603264a7892102ee1e440ba90908013000c15088d480070a8c3e58003121a09ec4af84911dd61f9464d87ef09ae002403987d101e625542938458812b101c3a2402b9fea1f9476b895880133fd43f287ef19361f442308a0712b1000e3e582ab04f61fd41878003123e1f2c2488eeb0fca326c848400381f2124417e868b06f63fd43f087e50f1a1fbc64d8e190d5a3b6c08b802b014a000c16b86e70f3a1e6c3c4874b0512083406d8815049a10d400480c9122a05e404a835507a60c723fac4910fea1fee3c98b5b13991e4e3c9894c8feb2dcc3fa837b12311fd6052878f107a250a3f8c8cd1efa234a3e5c2a111a6123c39f47a18d12) (q (ReplayFast.packedGroup 6 0x42e20881030d12123c14d80a50406042416f81bb0215032627b80030d9a0bf4064810f814a0932064c10f01921a2475180a501aa042416f81151c1a1f843f287a519362164089893a822b1a2424788bf119213540dd410f8d12123c04f800302120b7c84782fb01aa03a409d80a50dba080c22081bb01ba1dec087410b9f4e24f2081c0031cfd025625f810a805700ac0018095107e26d40fd894e805702540a8871d000620fc051802b06220b7c21a84e51dea21042cc811516d2040c4cb898d10a639d44d34103820613742eb8df50cca199c5b08488822b04544a589970d02267a08ac1030f8a07ec4a2410383f6250a015c02b012a054438e8003107e3ad408a841f0e7616bc04188dd1899025604a894f03ea248204ac1b3014a135c001802b027a025414e8ba115d61c6c178814d08a21adc19b808302ea124427e87e50f76326c08188dd18fe325c0c48915169624620c4c1f5035a250c4a089470dee08420bac3171175025604a82a3123d04f608b8135929607d448e411783f607fc485411591a207ec45f410f928629fc4a3410b894629ac2018a7681f313ac0518145089d036e0518f4c812b02544d880950056036c0a688d5014a266c70487e519361f843d286890d42000c60082f115e603543ac8920812b00ac052809501b603e40a688cf02160624332896d0d1225243eb88430fde326c099891a82172a7c08740f98056025406d80a5029a233c00182f115e6035407989a518263e1a04ac0a50056123c77587e50fde326c08580f9012a0624332813318563c3a04ac117012a1b4c2478eeb0fc6135c78785eb022a251a099c28f08b21f4208bc095014a135c2f58942812b03e406d814d014a042c2478eeb0fca1fbc26b86a100560bf44b387a90c3a02540c486651d5e0a3c4874095891e3bac3f087a50bfe3c3c34486d110d2219c3f287ef0fc61d3c2cc8c3b09ae1a844b580950cce0ca40728ea90dd61a9412082d70baa15941a187f281f3036c0a680a50216135c07c41158e9e0e9c15885cc8217123c06d8eeb0fca326c052814d0056000c1788af301aa03cc0728c311199036e0158003014a036c4d88e7f02161f84709899a82171e945ff40db814a00ac00180db021639fc54f8ef51082210c2cc87ef0f76262c4ca88530806269427580f3179e1994727891a8207101c14c40db814a036c015800305fa042416f82f1049a0c641b0810b1796233c43c8949132a1a0400286b7133a106c1a28b91021e13ac079881f02062f22087c6a1182605d2085c73d021103e646488bf0ca2230a06dc61d0d421c84036402b8056036c38e895f01b625840158003107e036c4ae811701aa1f34079895881b7043c015871d136e036c0878003005620fc27281510d160a1c07c89b502162644412858b0f4a03547cd8a3c81f31a2c2728151083e2da44cd89a3129e0bbc5c240db821e00ac0a8809f000620fc38e80f9116e22e454689070146129480580a502660fac4148a7b00d62a1c06d877b01fa29bc7f089f90b1e035422340db81ba036a07cc10f0056054404f8003107e26d4442888711aa028c25280a50266266c414806b135603e44c8840101aa3d6a087c02b021e000c41f871d0869043e087802b022a041c001883f0e3a0a1c2d780830e76237463e410f8056000c41f871d086a000c015811502a213945b4810f050e000c41f84e502a23e6c09a80d51efa03cc3018d2a822b00ac38e811511a600ac001883f022a234409e80d50f9a03cc466413d8056045e0a884e51f36032208ac0e7000600ac0a880a301f212947ad40f98006028c0a884e516d21dec01280e701b720744098e2a8193000c087402b81922584064895b09ae032401586a100061b4406d849109fa1f843d2822b12ba1c6c5d082df1d1a1c1c343845d0d221a343dc893b092213f43f287bb0c0e07d4431885f12aa103403783650c220d8a06dc0db1181032607c80c9005611444a489a5022a246a07cc0c90056000c07c811715d503e6064802b01b623ac0fd890281e31da40788b74819304f407c80c88377104439c413d81f200ac00188d5110a221c0a680a309562bac4da8411037628f44238c3b0e0a04f44d541bb8d263ee405289ab0406253c24281ba81f300ac34980f9092241d41778eeb0fca326c848890a81f31144001820515d603e40a6848511990816349820484a310442c142058da2135c052831d08a2036c46687e9058506ee30282ef1f2503e600180f8830703c43b4413d8ed203a40788f5a81f31bbc5d040db8006053405190110d861bec575809f01fa114c013406d80060c62015c02b135e036c01589b711a612443fd895e805701b44ad806d0056000c07c89b105123bd442180f3040903e603680db119d01b6015800300da03e44b0868901e613ac0528957179e101c3328c051e590426001831081f3036c460406d805613ac03680f91f7a264424d825106623eec4cd40f9891e13ac77587e519360cc432b849b11b901b624780db030500ae01589af0056256c01580db119e0a1c1448174805700ac06d88ad12be26dc3fd88d28057036c45682fd037601b44b0895910c6217c3448e8d0da2135c775802b086203945a786671d521f843f1828f021209043d287d30e9e0d4c21985ff0dd60b5c2b685450b6a1fca036c0f9050e04f403689aa827b) (ReplayFast.packedGroup 6 0x155c0a9429b87e62e1422e84ae8533083c11b42958af616a2147cdb50d46374a0e3ce7b038d0a262218dda8307052472c40038006060a078c00301e1036e00180da827f000c09f4287800617f212fc00304bd088e0018222850b000c5c8425180062a5a126c0030bc509060018b448457000c23c421180064062102c0031ced07de0018bc883cf000c40b41cf80061b620dfc0030cdd037600180dc81c7000c07141bb800638aa0d9c0030dc1062600185e682a7000c29c40278006009a0a8c4ab0d91027e0a8809f07e60fec53b415187fa10242088a70813f2a042038a72812b17c403940259f2e01ca011c1cf00e5007604f8072802b000c0b18854800700940858003063e2a740f38155002a007458f849b00fa008c425887106c23bba011c003063e2a7400181e7014a042c00180230e56054458f800300460c7c00a852b0a46007424d807d012a169c2178df71be232841ae820111610546011810b0e56148c05285310bf2000c45588a51142229c6fd82e1085d05360858724804b0fd4001c453004a05340018023004a0c8c0858153014a054445588a91146228433383ff113e114c846860102a621842038152814b02940394003804a000c229814d883a1dca001c003109e008c441886f10ee21ac745887a800713840019046804705340118153821622940a8c1f910b9053633e84528047042c27b8023002a0074229815100fa05340a981551dde21c20a9c36108a50546012831f16ad0536011884a827b2bbc039411386ae323a087c20309fd008e2558025063e005419183210046007415280e708a602bc3b98b5f1e260fa431d8fef00fe0bca085c00300e503d61838eea81d73be4133823c80e703d4498845100e624dc2478bbf125203ac49c8eeb0fc21e940858fb905362824493410b80e603d44988451126e123c07589391dd61f9478782df177e24a407984eb117a042c24d8fb30662249414a8af30775042e45e80f51262114449b80eb127201cc26b8f79125503ae5df892901ea24c4228893709d601cc1278eab1d6e22f438a892b126a03ac416410989d62dba07ad07d087e0bf47e7810900e6121426980f5126a104427d87e10eae042a07ac10901ea24ac14e893700e6134c3ab89270bd6248a084c10f0fca326c3f087a5124a04240898f751271044e09d8e251d4624dc06a8e97022622f2087ce1500e50426493810908b601ca084c10900e625744fe8e150dae03d44ff843f0fc21e944fd87d705da3f9434487071402280c300841b0e36129c2d28b5f073a191c5678754821301cc24284d3021227f420884fb0fc21e943384109924e1a4c039848509a6094207ac10f00e6134c07a84f90fc21e940848922821f1d5c03984d301ea13e43f0810b92461e941fc8926821320e449240f5821203d445e4109821201cc2698f7882130d4449a80f5126e1c6c484808311c2315207ac93500e6121420680f5124a1a4c08589370e360a9c38681090629042e03984d3090a103427d80f5124a1f943f78edf1211042649c82df027903d603984d3081a1d5c039892707e219a449b4073926603d45df892902a22b940a6810f0cce136c03980d50d123d2c224407392662efc494815109ca3e6c0a6810f02122b941a8871d01ea249c08581531686427c49282eb00e5042e4998bbf125205442728f9b01ea0534087810915ca0d4438e810b213e0eec039410b92662efc494815115ca22f4037814d0216043c1a88afb0e3e3d4478c84ed125905364998bbf12521c7449b410992662efc494815115ca1c742438493092a24c408488e6827b135c43e411587f612441e888ec821f042c4984109829e03a4572810906a23992085cf43126a41f424c84df01ea1c7c2f08507125a107449786811245042614983bd0a9501b603680c882070db41be848081e3058c42440c9957618a43178dfe80db189c3188df8805706bc62240058da20f12001c06d029a032438e802b0e22000c18980f10d32001433c81bf15de2ad471b903308ca129c0f88095118e3282078c2fb00563974064c06d02a203c44d780f100da053401584f101923db4469894d110622044b88b0113661c542f885e915323bec75586d90cca02944d48203155e26641ff87a30ec103c6036814d005613c406480f11eda2a7c081871515323bec75586650d9e22b4467891b1e2e1a241478ee2820725244b689ad12360a8446740f1805613c4001848f01e21c548148efb1d560b7c05286cf040613f472387e081e303240158f6d00da053417e810f0d12123c7e3813d0fc230ac384890a8193032401584f101e20cd2064c0c902a201b2064c02b019213c40788109136626bc4a684910205042601584f101e203240018109129226b414483551071042601580c9092e13c4078810912961b2c48e41098192125c721890b02071ec47e340c9819200ac27888d3119e123c08180f18e2a03c2081c8d117ea1d42078c003205237bc17d40c9829a01b601580c90e2201b2064c02b0192000c36680f11d9626b2078c02b00063b2c54480c9800600ac3668453019225344d980f10fc21e9441c83f912be040c4b840f188222204706870511a626a405280f0819313dc00186cd05fa032408781030216042416f8115127a1f6c45f41158d1221644238c3b1c1a029408a413d8d1207dc45f828f0579))) (q (ReplayFast.packedGroup 6 0x8bc2af815f08260d0c18a8b5917f5012e050817102161314263800f04520b4c11784731c5a1194237838b071e157c052815f087a11c4209834300d2023c18c80270446012c05b804d03560c1406488db021a2c62026c10b16ce2ebc0cc82b3009903260d5830504fa278c60486790bae0d5205bcaa3157a2a9c54d82b303a2065c12182c680d3003c232846f071e0e2c0af855f08260d0c0b8801d00d215ec2d486b9159202ec57c400f816e070c5fb8413185205cc0858c1106362c74019804102be11bc239846501920e3c1c58ac30686003c1108e2d17b606ac086830511b5003e0508bf70216131c262843d05a62f1415980cb001e2bdc18c8b81033201364ea820113ad003e0ad8089011a013400740c9816e30440e180a117ee104c6148545163a00cc1a8815f113a2bdc0ea808d0eee39343d6877f065a0cac1d48c17070a30843168337048e03245ed8125066903260d68748816f070c050804102be131423784b508ca02dc5f1810b082605cc37f8c0d0a861ba41aa8e1d100239340468ae7113a03241c54355840207fc4f340c9887a11bc232889d06320e3c5588b7106860d5205bc351016e2c2c0e687350f5639340af846f08ca03241c58be7113a02fc57040c9838602840af843708de1194085841302e62fbc1a9808d06862b8444e838e816f15240e180a10082057c26284b50216104c0b980b70dfe1e6422186e90b760d8444e8acd011a1df439b80c90bb20ea43168b11070a2c521b0c43d08de11941c7838b15220d0c05d8acd06322bfc1aac19913ee279a05bc041014a0d440af84c3086e10f40858413038605cc1aa889d06a63c541b08385016e0d9602d8363803a009a05bc0a108de11c405b8585078d02de30e863d185a02dc57c4361898a130c21d843708de12d423283890422174431c850705f630621aac10b086e11bc232838f07160d0c1a9c35303fa07fc52f435393be08044f943438c7616741e34337982230a42a28c290c5a2bdc05bc5bb098e12d4046877d0e6e176416482c5033602da18ac31517de12c45f9862311a10cd659a8afd08862d02198c80d141626b2194c51700f501a6239846f087a01a20f8c3851d721acc0f840bd98d602f4660403f806e00fc09541158c12045204ec09d0b8a008a143c4bd086e126c6058b830d360a1c10885f28647135420240f9814a03e2138c4db04e10c8608582f88633058418c431782ca19740a942fd83361d0212fc0a304bd0bd63e787c3064e13641d7420583f207f448541f782e608120c3c52f045e0b82096c2fd029e0bd4073881d099a131c0de84a509ca13cc6978d43014607dc115812d0a2e061c6a386e9101109762638e9901fe04b4097803700fe097483943078cea054a141c1fd123d09fe0378c9284fb176c13e827f050623d2034c069004d0b362bd840e840f09fc13e85db040d0b265bd8b810dd22daa162c4c509860c5c2128bea8587322465386e919490a064c98403149109e652b84031499081e141861a822323fc65a80bb189503be5268a5710fe279c259888e802303bc04c841d02c6139442d80a50222130c26485cf07ba0f6c1da82c3015e3c04008805f02321934325820704f2140c7cd85290c96226c8058280851b0ea45a34281918e1ecc4044279883a13cc077809909ca029408884c307b60ed4057805f07ba0464325846d10b614247408f8b028a418c0398fc30aa2083c11d420789ca10742508b69172e1fac10881450cb231ea088c20709e61074077809909ca216c80582fd02323c44812903720060ad409d82c5099e0b2408888191f963dfc2838613028a09e4845823882231804052885b083a18e45e18111093203e41494111a01607e40884207883a3f7c077885b08ca11bc2628f2307c20b0c0e28601051903be08c80ef05020b342728345083a11a428386392016216c1a5846f08fa0bf42798163060e081c051861f0642033a166c41d08d2216c1a5864b0c020a3404982cc850303bc20e83e307ce18043078281083a12dc1da8f05051b07e4805811116c21a0c33a8072822322fc088894c850310741f184b71e0a0f9c300841501de128424c84a50502140c0fc88bf0222288c50f83a514510a0620e83e3096e3c141f38601082a03bc0fc84a5117e126425081111446287c514806f08060c9c7848ca082230a344a78111128d03be20e8713138606e4234860f056a0a02070c0ef01c2009a190c1010551081e10381c917290c7e10782a8863b276c20189dc85df30fc0c78c3c840f156c17741b987ce0f9423485a0801739343ad82070412002c28c81b88633023c0308026862f307460d84ce84f311ac13c431588ca159a189c20f052e08d20a8c69902a10c461ea83a2860f154454940179e0202d41d0908d002d0c0e0cd8d6885f7264c20383f314f90bce0d789d285e3101c20489ac800b123c00240c98a8a1772036c06d0c5a0322177c5550c95062609d820482731a5434b81cf03121bfa078ca530272298a039c0f100e5036e06d807281f303e4039413f827e01ca12fc25f00e50bb67a2807285d7203c0394241848201ca170caa900e50b3e7e4807285871ccc03941f783ee01ca0c4c18900e505c60b880728147028c03941c9839201ca15ec5e500e50a9e2fa8072854717b4039417382e601ca150c16502be039c1528234853b) (q (ReplayFast.packedGroup 6 0x11e003815f00aa01a401d8bef17e2091c5ef84a9008d015601c8d9d000e00ec01a8cc7011201546c58bdf01ee0d441bc8dd31b8a14fc58287f71c9a0a4202accc71b3a16f401a856f0e59011e07d8a648073070c0034035806a331c13a8007006a331c01c82470106362c0cd8dd3070a056201cc007038600e46da8129000e01048418bef17e236740238dd3033629946c54047807236d40918cd90252001c0209083045e376c01a8cc717de2fc42aa85110a02208482d8a930eee37141a8835a807306b40d581971ba6321c4df8d8a806b001c7888c87008206bc0cc8dd31b1601840ec81010631001e6bd8035000e00e40238c8700ae2fbc5f880c71ba606540d3824d1b15011e0d48193041100e60238d8b006a3c4401c8c86808f224c01a4039800e35ec56583b904b900561f58bb8800f00d414a8c87000e035c4594007806a35ec6da8007034e06441044007800e0a5464388450069001e6bd801519b200c44098035052a321c6e58601006e01a406280071ba618ac2a085651d1e1d8c3b3823d0e9a1f7c2ca835106ae3cc46e281070aba0cf421f80d8800f001c3ae8168802b00d414a8c8700ae35ec01c80471ba600543ae807f06fe015200ac0471ba60a546438039006a015c0038015007200d406f8e32800f393473d80351b3a327c0038d8a808f372c6bd85870a82159431282b70ece1f7c2c98595051e011c6ed42b782d635ea023c35106ae011c6e2416982d235ea14ac0c11b9500d6663803504eb02ec643425d915e055c6e987e71b8909360bf8db4806b331c01a8159817e372a01accc71af600d46c58051031e05643b5875f02ae37141bc8857010500d601b8d7b116a2f7c6e9835106f215040d28b051b8a1fe401a90408487395477c81e3103d08266c58c9f1ba507d608c8a6883e7127c77e822a825b0bcc0964069806e023c03441ed9c0a380c3118e0083d30edc18841e388d63d62071c01d01c604320a7c14f1afd044e08981e319190796089804503c7378c1ae8de68227044c645835f1bc9044e1ac8112837b023c0f441b59ba6189c6ec41879df2107c72941718c7e18d41a7824c80a7014c59e83fd135905461d48992829f063c6c841158b2e2942055c0ab022904b663e81a518b104ae1018752823f0a7c0a8404b8216270201fc4a5029e00fc76a81352102129401f814f1daa2c6a01fc11f0982402c5da864302b604b4073814f094a1394279814b17462e7c095803f0095056e0af8163004504b6096811f1e56053c25284e509e6039c12e8774825b04b47f18eb5037904b60a7811f176a02947958b8b201613043218fe31d6a061c6a384210982402c321812c823f053c27282a501ce1dd48088813099a00fc11540039d3a2a740019044821b052c77e81ba81931c4c37c40b789e21bfa048c1470b860794048409b8ac62782046cbc301363882034c057004d012e28b81ba801f10dc007400b886e002c007c0a51df1002e007822d0466089c034800b0096174c26384b5011a02dc0d681ab032e0b14164857b15ea0adc56140b7811a01a4005810b001e089c119822d014a131c262843708e202dc4ee85d713c6070c77680a105a6119c4ea8bf705662f1205bc00f045a08cc113806900160324025408d814a003c1168233044e01a4005804b0216070c050808d0192279a046c10b035a06ac0648a57016e02345db8bbd15460ea41c28bba816f2f8c05b8aab07520e145f340c9860a0514597404b978e2f6c5d786e90096023608584c7098a06c415982d3147e276416d81f30cda1e6a034c00f0466131425a84130dfd002e085800f044e08cc116843708e211cc0468275001602840e48bef18522f5418280691dda119c0d681ab183626fc55e4069801602840e4800f045a2f545f78305046630a42388473044e023413a810b086e07b4613806908ce06b414a8c1a80d3002c05081c9001e08b45ea8bef060a089c046847108e609d4085823308ca1b242cf8c9f15ea2bc455e81e303562702005c47108e6003c1168227011a09d411f823302be002c5e38bdb17aa2ebc32a82b300d20824552873117ae1de40da400b801e089c046800b08262fba05bcbf7086e11c423286c9016e2faa005c23f0016104c5e040b7835a119a005c3050566002c72f408d82e6042c0078227046608b40af84c7098a10dc04680a105a6104c5f78c2917aa2f0418282b3016e28ec51f8a2f1836167c12183c70f7a0b22046c10b001e089c11681c917de2f545e08305011a20445bd408d88de11945508abf071d01a62378465071e016c08f8b2a8097070c050400f801e08bc114835102be131c262804b03860284169889d082601a41c280c916162f8c5708bef17ce00cc2a2808d075223943bb40c9814208a406482b315b202fc5dd40c982161314263822905a608bc064830515b903264ea81f5142501a6209810b02be227403480c9162a2c2458382b3016d03260af889d019204345db8bbd17822d8c29f85bb0c5a0bf2086c10b08de11c423984650566043457680b70fa90436159810b1f021ddc3c4876d02ba043405b833f16cd04365e8824316ed03260af803b087a0d9205bc305035a2752034cb0b17c62fac5d98ae117de00cc316853d011a16ec17e877716d61d2c82782468097070c025404d8216236a025c00f08ca11bc1c5838f0096) (ReplayFast.packedGroup 6 0xa0213ac10b063d09c6085882e81e3042c078426382160b9212ec10b10fd093608585be848f042c289423f821610820efc10b03bd08e608583ca8463042c4f04227821621b2111c10b1119086e08589dc8433042c5274217821625da108c10b14a508260858a50840f042c52d41f5821625e20f2c10b14b10786085872a83bb042c52b41d9821624420eac10b13bd073e08589e6838b042c47b41bf82161c8a0dcc10b0e4d06d608587288367042c17b4193821628720c4c10b142904860858a168227042c50c41058216283a07cc10b12f902be0858952812f042c4bd40738216258a038c10b127d01460858982808b042c46240178216002c010841d0c96183c306801702be0294022834509423c541c48ef90ac2054c5c6821705f22c32022c10b030a002c20e8f05014a010402880450b22117c1028a54808b042c20e80a5007e231c022820506390146085841d007e231c61c80bf19310106085803f010500be38986fc802f002c010841d0c96183c30680a5002e39540858185083a00fc04180d0802f057c1a284a107123be42b083071c91002e20e8f050016005c2aa85ad065e15e41f34017802e1074782800b065d005e085841d1e0a002c2aa8021014a13cc020846d011e193401f8017015e422402f84c30992132c0178503152500be085803f02be1074782800b03261874284814b08d629a4116822705ee2b044638223040e31e2005ce9b0c7210741a283e11e0a002c25e815f042212845b483e70742042c27981451d021a6c32f8659007e08e2010c09502160144017841d004218fc31981b905f20bdc7c28185014a20647e8854f0b0e174c10780711e460f8425b84c90996141c16984a5002221140e4908b04c60a6413d88c701de01f4039812113bd01f6085898080e7122c0da4071883a008431f846920710146085802f083a0bdc78284b7097212ec2208a69004218cc20e83e108f63f7c31f81b90a9e171c0df8050805f139401740518b8e071436f8072805f1074010863f0c663e1428384a50106046408580210c66107431f850708d20f842648a67094a3e140c2802f00de0814462402f82162b0464840218042132c264841d005e029403e8bc310323f440c280d108820144586864f0c1e085c12040518216029420e807d1786061401788191fa2034415580210996132401f849d05f208fc07c8653012e086c008805100e231c463a835718e503e601084c90996029420e807d1786061401788191fa2034422084e50a0e090430782cd15a903860858a6881a3042c17b8ac10225025e08582d305a2086c17c4021883a00bc272850708d23c8c232850d014a01f45e188191fa206147ef83e30042025c2ad818902160bdc56081e4812f13cc0a2808101ba0902043c08707c900be085807d178609b431a8185083a104c07c808f0366025c1f084b70992132c017850302960384030878b03ea30ac17b8112805f042c20e807d178600fc31a809707c2130c25b8713082606cc07c82a304da1c642798509028a00bc0dd90630902017c08280d101ee08d20ddc0db050a1202017c10b08260a8c120802f047a0aa406d8b82812f01f420981b301f20d341a58241012e0f6c2378469083a13cc27284cf0a12051406e41b3821605843c58205111903e60858413083a01f45e1818504da1274389863507ce0f942dc834d0696132426580f902c211043c5888b11220b5444640f988f611f4234841305460af438c824101f205140ac8807043208c4069c31701a501f6085841d006e06cc31a81bb007e01f20ddc1b30c6a3c4476141b3854606ca03ec07d1e620d341f341b5821609c452b41b3821602942b582bd007e1074327860f006e206405286c71e6201f400d81530366085c06341b382160bdc560841d199a02fc6f540e389d6038a0d4c7b30c86312a0d3c38d03090366150852502be14dc342805480f3039c84c89f5037601e406c82ea82ab042c080814b02b2055414b89f4832b138c321849c83272eac294857b0aaa054a0c8c10b143506160c2810b12e906160fe891282d3042c0aa415981460d8a002c6671e1e123c26b800505fe0b0206bc63f0c82035a08ac035034a359a07bc10b05510376330865b0475036609d8eb2800337246bb80011b0d035e6e38c8906b23742063c13b036503160858115080e198a056c561014a41b204cc10b04f216fc33382808113042c52e40878132422202ac165047501460f082d6808f073c3924039893e3dda01ac19b031e35e2017c6851dee20c200ac0dd174d001e0528039198e011c0e18d9d0112075401a80bb190e001c6ec802f1ba634dc00a8ddd0c7a042c5f78bf108560f241eb80551b16014419f876f0e8602b202ac57f048e061447483be808f001c6ec8039198e00d4011809303d235ec69b80bb190e00546ee863d02162fbc5f880a5085e0d441c28379028a02046e98dc519b206943938e3d0de20a2201cc0071bb2005401a8ddd0c7a02947d04015802a00d66e580bf198e030401c4007800e372c01a80bf198d00d601a80399e22321a01ac295000f00e464380471b16077405d8cc7021600d400389c1038608046ce85bd010e0f2405a4047800e00e464380410176331c18c810108e900e60238d8b00aa015c01c8d9d0b7a001c01d86010eca031c1a883791ba606d46e2853f05f9)))) (q (q (ReplayFast.packedGroup 6 0xe401b8643028a3b84833834900b217bc1c48f5f07860c34081808120d900e601b86430072049c0e090670ae20232017c02d00ce00dc0178503024e419c04184a7036a02362f7814c805f019c209802f006a06c40468b9301670cec485408d80ce01ac209802f006a00b40a38145011a0fac321850506f20dc415d8269011e2dac5f18b51184a0a3c3c38676811f00dc209808f012306e437a8055054e04e40da408d882600bc01a802d028e05140a0808d00a602441a28f5f07120f0c186809fa0da1bd47384091814a104c0178035011a014c03381b1005a051c0a08091007e3b848338349001a3d7c186809d1ce10246209802f006a014c0d8802d028e050404f801d17ce02740dc405389e613d40298be8811b0d4401784130c3a02345a98bed04c22db2046c067006e00b40a381450282104c0468269071217cc23d846f068e024419485c30de6037409280d9053a08f2046c63500ce00dc209802f036200b40a283c3061a2b3c1b68e790dea007404786b1029a000630e8351006a02347808181138a00041f989c6811f0efc19440818d620532033c02d010a019c030808b07221d5405940618c860aec0304067805a0214209802f006a0514281849b038203bc1f583c10c8602040d3828f03a21bd41054061828e05140a083c10c8614145ec80cd038100be0b0802d00c200dc02d8bdf1dc2049c08d802f0c860dc415d815904be10f4735818c805f018402d8ee1005a046c0938161028200bc5f48be702b21e0c0c6402f805a018402d8ee10236049c29d8147017e023c052805b1dc200dc5ef802f071211ec2378066805f0c34017408f9ff22b8a017c03f00b605840c681030d3600ba030c161005a051c0a28141010a023c1f580c1011603bc5558aad00c1023e0168085027e051c0a28141011e190c04081fb0269023e0b0808b01de2fa45f38061811e018405180a50d8a07042ac85c3004e11f41a380d31cf102060a3814502820f0432185050576309404081c106ea03365b286f51cf102061e086430a0a0aec0a285d304d2069c825810f04061bcc23287e301021f041ca83b2810b061413680d701de0f0443a402d8826338c0a181b7027e311c0ed802d0782190c08c8d0d010a34d42a08e8f0eba1d9c73d87dd0fbe067c67c86151a72189c0eb8b0502ce386a042c143188e076c08c8d0d01460f0409f81b70826338c7178d3102ae1d740a4835107020dbc71e808502da19cc69c81c719f102165988b2f0d7e1ae43598b250dda021424080cd02b105263218c6d032a16c20a1cb31165e00dc0a1863f00f232cc05f81f11a6501e631f803700f238ca0a1c14302fa06140418155007e0f04530414382fa34c42098ce31a6a15040b58351014a007471e81570ece1f7c5828d390b8218d40a18b250dea172a0a1c63516622cbc0a18149034607a40c186f30a3a06e45b48e30834734cc79c833082fb34d401b841319c60f0c1368acf0ad60d441bc8d0d1a660c3c13080bf19f232cc0b080031c6505ee31c82dc827f104c0bd817d0ce61afc09f81ab0342316a09fcc77034635ca08ac569027e06b46c44035806a04546c44079972612a47fc8037007e153c0dd81e108ee14b437980791f1506ee5c984a91ff2089415080fb00d1069e82681e0832b0f042db870f0a39061e06b81a682d7338c0d28d3482ab34cc69883571a6904fe6d78db106ae36ca06bc0d70329042e25c8b9a81df0e3424e818481a30a4c0c3409d8046027437984ce810f13c43d382ed036901e6278822a80bf0d140c2404189420612017c0e700f20552010c2f10412104410840178a861ba480685d8802304040ac400d89420e22005c00b0042008c008818509ca3a6c79d885b007e12841a2800d0016107405284f302c6211478a8e23048a130c1da80370c1e18e40a28389002e016428b802f047609d411e402f84ce0a1c56f401782b2005c2ae81bb064204fa00bc215047500461a88041001b002c010841d014a005c008800d0c1a00bc01f885b00be01f402281850b121644037808718ba320c0b587630f3e0b5c04cc2ab05c1017e02f803f005e005c008841d014a0614022806f1932021e201821680bf216c01f802f030a0034306805f002e00440058021083a029431c883705c20ad4043804500de422c1614087830a077413c81c504ba09fa017c05f083a02941a284a11ef6010c5cb400d90b6139401f805f002e0044010841d014a021c264802f001a3f2c3238553118e422c16180ee801b0084272841d002e021c264802f076a132c42d803f00be004400580a5008a034479d8f510296061406a806f0c96003479987b301dd00362c3908b01de003414c85df05020264126827d0d121aaa068c021083a005c04383b5073e0e84261885b02c6002c27985030c960514068847d069a056410a825e81a30f9c740857701a214842a8869f0476095c11e40d1a0c6054a02fc01702c6107405284f3086e0a4c26f849910323c1402f83451ef61d5419986390b3a3b0c04781451d0206ec56f906c80bf107414980a50491005e00580210045002e272815f0042107405284f30016005c325860d07ba0f7c7488f1100be2f0c121818501a204ec0fb40478216011a147c10b06a50a260858ac0807f042c01f409b8216026a13cc10b04f109f6085827c81df042c07742818216) (q (ReplayFast.packedGroup 6 0x27e01880270c8219140118c550166238c03b8221052e0512018c03b0062070c049c2ef011b066401d9094806300ec01381c3011a00c4067809f012633da04fc0270062033c0e1809f012704a44714031804e024c0e18031013e1afc3cb818f19d2037c09a863f0c7200dc6768cef0b6a3b240698d6119ce15141d4862110021f744f283c903fa0312069c0bf1952015c03f80d3082e415206fc6290c5e33bc0b68cec813f02340c78ce08127070c01d8cf08063070c01d8cf10386023401d8cf7004e1afc018879719f900c601381c3011a00ec67b86bf006218fc0b681350c52340a018c0270386023401d8cf70d7e33745918b2102c600dc68080930c5e04d431c8d030b6a00c407b81e71f16416c1468cfa80632c8c5908123023a333c7c5803120b605bc1d48cfa811b00ec0cb81a119b901de01d86e280b7037c07d812e8077009c4df80270af63a2401381110052191465d402b95ea0442014c1ff0269009e015803902f2050c84b8147152a023401d803700b605840118093004e10f403b8029013d051e08c803902f2050c84b802b152a00e40a19097007603520a1c19b031e33aa01cc02b0292050c01c81c901aa09640a240398286052401580390a6a424c0e180d48073050c0a4802b0072070c54a80d4807305240158039038608bc00d81af1ab2357468f80171a25050e0158149082608bc0a38143045a05dc0a5819b19ea34043168017038633ca00bc2b30b76005a0a5cd5919fe347c0e18d1303a20acc16c87fe8293088401541479a0a066c6ae414399f2066c69a409f82fe01b201dc02b04a6088455f8178805740c42099031013e06b4015803b033633dc02d8b2b165a01ec03f80810286027c0d6819b19ee2bd4015409fa062349c0d58197189a33fc02d818b007615fc036805b16722cec03d807f013e050e0f780ff157d01b60368142828b0c8406a41438c9604d206ac3ab059601ca046cd41034a339203bc23916622ca415680728003000469e406b81ba04d202ec0d500d6046a00cc4f700ba015c00c81df0a2e130c100808d026a02947898076823f12341ff83270cca0d9c2c3811e81fb03ec07e8158827f04d406e810e827305a40a54137893e3f3208dc4ab0c1501ce08d807280ef056403b8517081a15cc5f383051799046e0fe890e821b127c0748e9d045204dc086811b04bd04de275849f1dfa2a7403b812d814a02e2087c10300be043a093c08f00be0452010c62d0041005609b8014821b13ac08640c9812a032203fc35100fd04961a88338822b0e440c2410f87120612081c41b030903c61bb818481df0de40c240eb86d60612072c369030903762d2818481b316740c240d78b460612069c3730309033e1c38184819b0dfc0c240b3870a0612050c3750309027e1c1818480ef01dc0c2409d89360612048c3490309023e2538184811b2f741828bfa81071a8437280e51e1e035416f821280cf108c0c2405387e6319a01ac03501ce00d42788053024a052c266824f1e05014e01a824f01d500d604184f106da0df41bc81df011a00b46b0803d064a3adc39790010cfe1bfc262808f006a03dc35a8328806b0c9401e8d61005a02341bc837d06da3adc3979001011e09ec33f86ff0992131430c81df16fe013c12d8091047638cc1f180d500d6051428488ad006a014c10182fb0bf6160201ac91b12da337c01a82ad00cd024612b8254811f19fc11b823d03be1bfc26285210c323a4c1328b7f019e1494047826b01221c4c45680d5099205a40ce806907c630ac48d8d3f00a60bea048c1b5028a1422047c1df065102365678eb7205900ce01987ae810b10640c240818952061203cc22311160b5444840678606053a030cd4d18a9016609681ad13a6068462f405582760b4a029c4d31dfd00e662381af1a6900be0608c46805b395475b8ef8804314f417e401b8036311a009c5bb0566004a00dcc410f6a31346298c4f0b76004e3168016801b20240e74001805a05040a28147000218fc00680130036153c31f8413014a007408c8e710dea1c3c04e906d02da16bc7bd80791c45006e31f843703820a3c0e686f50d723b12009c02d000218fc0068147028a050420980130b6e1f9c134828f0146006c0e686f50a29006e31f85b70782153c73880910dea1bcc7c68055045605a2009c02d000218fc006854f028e05140a08413184a0294009880d17ce335c73886f5089a41b46e7828f08863702009c1ff03fa00840788d770d7e06846d8400d857604d40ff8052800300bc0008119171d0006017802d028e0514000800d0026006c05284130ad636646cd8d71034a0cc200dc3c10b6e0e0c1b8856b0142023a009c00d000200bc016813f010a004c03084a70369004e07783c3066204646cc400d800200b40a381450282140c282800d010a022c0f18bc3010206f2006c03f1dc2020c1a48081001a3d7c1e1809e8003104c32186350036004c01f80a51dc2419c041856b00b6000200dc643005a02140c3808b03c60f0c362830d08d20d1421440138c8600b40a28413006e006c01c81850ffa09b4041801300fe2f7c5c98115046a08f454e85ef0cba02cc125856b0d6205c200dc01b15a2204a01cc643007202040a2841300b2049408d823500ce08f2040c46f086e07041c440678aae1bd40a381410b860c5c185814c80b3) (ReplayFast.packedGroup 6 0x19e192808100e501860528217012e136419382f5088a1994033823e80570c942c3835d00c200ac628408598aa00b4626407f87de13541cb860908ae1154797805080f702944cd4079811e04fa03bc0a51292253c4a1805509aa098c3a9894c80eb035c09a4073821e04d2036c08700e501a60d4813480cf032409a4065862601ca031c0950269016e3db807280b30a1409a405784a204d202ac13d0269013e30c8072809b3c8c09a404981c201ca023cf130269010e756807280772dcc03940379d7e01ca019cf05026900c636e8072805f1c4c09a402d8c8a04d2015c63d026900a609d8072804b083c039402382d20002010c0d90269007e1748050803b2dcc1448d488027004c10281d8802f0aac0d94013802603c407780070f16001c00980a101de039407880590f7e10e402780648027005c00984eb003e04ec00e855d1d3a03cc09c401f803e001c00e851f05460b8200fc017077a146a00bc0170aba0076021812c802f2d84009c043014a0492007c1030269001e00380a51df2158400580a51df2001c0768561009202e404e815f03a603f4098400b82be0432003c0a5075a029477c8561009202e404e802d001e13bc011800b00ea3f9c042806701ca001c0df850a800f392433a822903a6077c282801702be104c0a08007004a120403180db0025005e0af801d04be036c058801384fa005a005c023014a3be42b0804901720274724822903a613bc016800f02be03440058013022a11f4048825e8027141c72486750452077c0af81eb00f6145c0df80130826192a009d01b004a09bc09d81b28017008c2b0804909de029477c80b9013a141c72481d3005a003c06680eb001618fc00f400b8a0e05ec11481df02be00a424080db04fa004c09a815f0016036405a808b0386036c063827d1f320c840104029845215dc56f810102be070c06381b300e6070c13783190512022c01480bd1b4500a61598c6f018236aa010c0211b2d00962e4857d02a5008e0528ef90ac2012405c809d1c9208a40b48b730386034a010c1b1059601cc15982af1b4d006e0338134802f330c05d8c7e802b05940b1900500e60ae400a82af055a365200ac16502c6401403983090571004e6dc862f1b7500360058134800f07b432481348007100c20682088003000401380a5000e103400181f90446005a001c9c511120e944e4800311c639bc46b4007800e07e47e989c505260e944e440078462086c14983a503a900060038027003602940008023022e00340fc8013002a271420389ca802b01cc0138d3319d2354416a854708961d9c39b85d90b660b82009c1f9055627144e584071c2634cc6748d511aae1f9418083050fde34fc69282bf1a3a112c5b9875d0ec627243ad879f090a0b6c3748d5516aa1aec0ae86a91399003601381d88003009c05280070036174c08c8001026a08040fd82310436026c19184d519d234443f187c1059e0ec41cc839b1fee055a000c0270002046405180a5000e0094151800d038213bc21b809d16e601e400180e30122077c22880f31c9219d412080d90d8a145c34e80f70d1d00360068ce91aae352c31f863502ae15346a780a71aa5003600d809b03f23f4c20389c4800f009c209800d0026001c6a88d29060a005400d80a5013500562098d51014a100c10d4013801a057c0138013002a34cc6928305014a005e10d83a503aa000c02688e31cdd00563178403081a0fdc09a80a513d6002c4f44013801a009c00980a5002e006c00a8d271a9e0c1404d4015804e006c0098017001a02940af80151a4a0c140ec4015818202fc04d8305188a0054658401b89ca01042844015819e005200bc00d02be34d4699802f017e033c659801580d2016c45940138026009c00680a5038634346858d11060a030405f809b1882006c6564013804e104c2c3806d001a004c0528015002e33dc67e8305018202fc04d8c3f1956006e01f88b2802f3fec2bf802a802b34cc67c80bf1ff632ca006c2210019004e2dd8020801b104c006822d0216070c69080071a2a01541598072801b00341178029038600546a78d111aaa004c68e401583860074209815f0c5e030405f801b002a32bc6568017197100a60068d351a3234cc29e822f045a334406580ad19a234c459283a90065003611784130aaa087c11681d320da00340038d31164a0544699400d838608b4085805500e60074117841302be00a406080bf0f6a005465c800d196d005603488b300ae0052006c027045a08bc2098e950dd20032014cd1105663472013c03b0052009c0cc80c119f9009e014808d0076066401384131a01009e01d80270052023401b822d199e00c46798cf9045e08843f38d0519ea33ec2a186e908860acc32a866b1cc6083201bc029007606640d58cf6805300a4018803b0c3a00dc6208093188e30fc0cb8413188a313c117822118a6005c6214037813e00c401380770c7e056c01180370aaa077c059807f01aa238c06c8047029a02dc119822904e2034a06ac6390c7e037435e86b30b363c9c1e3851680ff009c018863f03be008c2aa803702b618e406a80dd0d7a1acc2cd83c70a2e01fa06ac0b30062009c31f8023029a039c74a8ea50452034e0d980d48167009c76480cf094a238a03bc03b19e2104c30e80311a7a345c6b18077045e08846b280171a45))) (q (q (ReplayFast.packedGroup 5 0xb7c00a86890fc61d3c2748013085a048471a8a070bee1734082827b0562036c0128082803f08140088027001e0064047806b040a07d400282050022009c2748b7f020a20f4025401b800a041c006802280330294102821909d20622008c06309e2013c05b801b00c61b6c04c815b0d9e01540b9805704c600440528205001a006200dc063016e1b6c278804f0df20264016800d040a001408381690072076200cc11304120a6c0f24011814a0014102800d018a382c3f087a51d62002e1028005032202ac1034007802615cc04e8b16800b006c002800d1fa6001a002c01b014a0014228800b0022006400f89931ffe255a00fc00b000e384c01a87e10f4a00443ca80068033002c00f4011800a0154019400b800a0a9415084ab000e039c34c811b00320042002c0e70052001424f8683003e04dc005826300c9007e1748006800b00a416f8007005e001401b82e8800b00a416f802f0042001c1738031003e00144ac403181ce0a5c032804300b614ca017c0a50042123c003820309fa1f8c3a78029001a0b8c03b80071566251a014c021091e001c014802f05aa03d4205828b0cca199c74e8918805f02940148021005e093c0e5899a805f02940954029814a0084247800701ce0034014802f0062080c27e87e10fca1e943f78f170d9e00cc036866500921aa40e18065006b07e449d40339012001a018ca9d049e0c9403d84071c261f8c3e084ad1c2100be78780218506001e00680f9014a0034113821700e200bc26a84070fc21f8c3f287c70b321fbc003805109e2015403e805304ee1a2424781f500da00c43328eaf0d4a09ec2c38021012e2a74074849f03e600d409840219fb20ffc0334007804213ac0038e9f00f9001e0528033015e008410b840700e2029454e800701d2085c26a827700c900ce01787e10f4a2f940384021814a1b9401787e50fde1f8c2cc8217012e00cc03e823f10a63c1c1928021015e2ec40ec4021814a020410b8071044e03fc010807f03e9008627a8073001e017c03a8021009a016403c4033814a00bc3f287bb0fc21e943e38217080e01c40298be503ea02bc0198ed900ba047a019c4ab001e00f2017c0a51c26085a013c0a509ae13540ee401b801a05a401388ba801b00fc0ba80a5043a139400d8033040a01f424b800d0a0e00bc0228050801b0034272801b0066010424c8060808b0814272801b006601f4006868100e10036006820503e9006e10280a5042e00340fa801b008a0fb403840458f921eec00d8341007e011424a806f0c6e3ff47d5809680f341bc0a9403d814a03fc02f84f500d601e40938699053e20cc01e83d90cf5) (ReplayFast.packedGroup 3 0x2940058005020e00340b480030cca081410b809707fe00040078015014a081410b80050016101c24880111dd61fb43a3800903b100461028051000a015400580111c261f9464d87ef00061994102807d02660762008c0a50439001e052800d000d002e102800d01f1000e102800d01f2002c002810711c6029400682050016000c002810702d20004009806f0922004401384fd0fda1d1c62a8069010a31240c982730055005610282468017004400582050da20142005c01b001e007c008800d029a08140138019000a124427e87e10f4a002c3448703011207d40028491040a004401384fd0fca1fbc3f087a51e2e)) (q (ReplayFast.packedGroup 1 0x41c00681690016004424880090212132c77587ed0e8e00040098007162e003c234806f018602a40238017003900260018005020e00340b4803a8007) (ReplayFast.packedGroup 0 0x8b800d000a041c0b4800307d60002001c003000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23830 : (runProg 6 (evenMask 217) (s23830,get4 s23830 0) p23830).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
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
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [40] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h15 h16 h22 h24 h63 h64 h70 h78 h79 h84 h87 h90 h94 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u88 := (R u24 Z1201 24)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s23830 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3810,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u24 (R u8 Z1221 8) 24),(R Z5447 u22 22),(R u24 (R u8 Z1221 8) 24),(R u24 (R u8 Z1221 8) 24)⟩,⟨Z2061,Z6608,Z2061,Z2061⟩,⟨Z2787,(R Z7845 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R Z191 u84 84),(R (R Z4242 u15 15) u79 79),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1420,Z5843,Z1420,Z1420⟩,⟨(R u107 Z2241 107),(R Z6849 u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u90 Z2991 90)⟩,⟨⟨(R u107 Z554 107),Z5044,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u24 Z1627 24),Z6180,(R u24 Z1627 24),(R u24 Z1627 24)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R Z7316 u16 16),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,(R Z3210 u94 94)⟩,⟨⟨Z960,(R (R Z5274 u15 15) u79 79),Z960,Z960⟩,⟨Z1880,Z6394,Z1880,Z1880⟩,⟨(R u113 Z2616 113),Z7474,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3848,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u90 Z1335 90),(R Z5557 u87 87),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2089,Z6682,Z2089,Z2089⟩,Z2843⟩,⟨⟨(R u70 Z283 70),Z4560,(R u70 Z283 70),(R u70 Z283 70)⟩,⟨(R u90 Z1451 90),Z5980,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u107 Z2273 107),(R Z6873 u64 64),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3052⟩,⟨⟨Z603,(R (R (R Z5206 u15 15) u79 79) u84 84),Z603,Z603⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6238 u16 16),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2508 113),(R Z7349 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R Z3311 u127 127)⟩,⟨⟨(R u24 Z1000 24),(R (R Z5295 u15 15) u79 79),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u109 Z1931 109),Z6434,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2665,(R (R Z7604 u64 64) u94 94),Z2665,Z2665⟩,Z3604⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3882,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1361,Z5722,Z1361,Z1361⟩,⟨Z2174,(R Z6766 u16 16),Z2174,Z2174⟩,Z2878⟩,⟨⟨(R u24 (R u8 Z372 8) 24),(R (R Z4925 u15 15) u79 79),(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,⟨Z1504,Z6020,Z1504,Z1504⟩,⟨(R u109 Z2321 109),Z7099,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3098⟩,⟨⟨(R u78 (R u70 Z699 70) 78),(R (R (R Z5226 u15 15) u79 79) u87 87),(R u78 (R u70 Z699 70) 78),(R u78 (R u70 Z699 70) 78)⟩,⟨(R u43 Z1789 43),(R Z6286 u16 16),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2526 49),(R Z7372 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3357⟩,⟨⟨(R Z1089 u87 87),(R (R Z5330 u84 84) u87 87),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R u70 Z1985 70),Z6518,(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R u113 Z2708 113),(R Z7776 u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4206 u15 15) u79 79),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1395,Z5777,Z1395,Z1395⟩,⟨(R u43 Z2224 43),(R Z6792 u64 64),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u113 Z2937 113)⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R Z4957 u22 22),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1573,(R Z6134 u94 94),Z1573,Z1573⟩,⟨(R u109 Z2357 109),(R Z7297 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5256 u15 15) u79 79),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1858,Z6352,Z1858,Z1858⟩,⟨(R u113 Z2558 113),(R Z7392 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3491⟩,⟨⟨(R u24 Z1157 24),(R Z5377 u84 84),(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨Z2043,(R Z6572 u94 94),Z2043,Z2043⟩,⟨Z2762,(R (R Z7796 u64 64) u94 94),Z2762,Z2762⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3816,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1276 u26 26),(R Z5494 u22 22),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u8 Z2065 8),Z6624,(R u8 Z2065 8),(R u8 Z2065 8)⟩,(R u63 Z2807 63)⟩,⟨⟨(R u1 Z206 1),(R (R Z4258 u84 84) u87 87),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1430,Z5864,Z1430,Z1430⟩,⟨(R u43 Z2245 43),(R (R Z6855 u64 64) u94 94),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u63 (R u43 Z3005 43) 63)⟩,⟨⟨Z568,(R (R (R (R Z5193 u15 15) u22 22) u79 79) u84 84),Z568,Z568⟩,⟨Z1657,Z6194,Z1657,Z1657⟩,⟨Z2483,(R Z7321 u16 16),Z2483,Z2483⟩,(R (R u63 (R Z3236 u47 47) 63) u64 64)⟩,⟨⟨(R (R Z984 u84 84) u87 87),(R (R Z5279 u15 15) u79 79),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1884,Z6410,Z1884,Z1884⟩,⟨Z2642,(R Z7534 u94 94),Z2642,Z2642⟩,Z3557⟩⟩,⟨⟨⟨Z35,Z3860,Z35,Z35⟩,⟨(R u90 Z1342 90),(R Z5574 u87 87),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R Z2098 u72 72),Z6694,(R Z2098 u72 72),(R Z2098 u72 72)⟩,(R u24 Z2850 24)⟩,⟨⟨Z300,Z4580,Z300,Z300⟩,⟨(R Z1464 u84 84),Z5992,(R Z1464 u84 84),(R Z1464 u84 84)⟩,⟨(R u107 Z2277 107),(R Z7053 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R Z3075 u64 64)⟩,⟨⟨Z611,(R (R (R Z5212 u15 15) u22 22) u79 79),Z611,Z611⟩,⟨Z1748,(R Z6252 u16 16),Z1748,Z1748⟩,⟨(R u113 Z2512 113),(R Z7358 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R Z3315 u127 127)⟩,⟨⟨Z1005,(R (R Z5300 u15 15) u79 79),Z1005,Z1005⟩,⟨Z1955,Z6442,Z1955,Z1955⟩,⟨(R Z2676 u84 84),(R (R Z7704 u64 64) u94 94),(R Z2676 u84 84),(R Z2676 u84 84)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3886,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1377,Z5755,Z1377,Z1377⟩,⟨Z2178,(R Z6772 u16 16),Z2178,Z2178⟩,(R Z2888 u88 88)⟩,⟨⟨(R u1 Z411 1),(R (R Z4929 u15 15) u79 79),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1510,(R Z6026 u64 64),Z1510,Z1510⟩,⟨(R u109 Z2325 109),(R Z7142 u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3102⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(R (R (R Z5230 u15 15) u79 79) u87 87),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨(R u107 Z1819 107),Z6296,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2530 49),(R (R Z7376 u16 16) u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3412⟩,⟨⟨Z1128,(R (R Z5334 u84 84) u87 87),Z1128,Z1128⟩,⟨Z1996,(R Z6536 u94 94),Z1996,Z1996⟩,⟨(R u113 Z2718 113),(R Z7782 u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3683⟩⟩,⟨⟨⟨Z139,(R (R Z4211 u15 15) u79 79),Z139,Z139⟩,⟨Z1400,Z5797,Z1400,Z1400⟩,⟨(R u107 Z2228 107),(R Z6805 u64 64),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z2960⟩,⟨⟨(R u78 Z498 78),(R Z4970 u87 87),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u63 Z1581 63),Z6144,(R u63 Z1581 63),(R u63 Z1581 63)⟩,⟨(R u109 Z2361 109),(R Z7301 u16 16),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3176⟩,⟨⟨(R (R Z904 u22 22) u26 26),(R (R Z5261 u15 15) u79 79),(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨Z1864,Z6364,Z1864,Z1864⟩,⟨(R u49 Z2578 49),Z7403,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3498⟩,⟨⟨Z1161,(R Z5390 u84 84),Z1161,Z1161⟩,⟨Z2048,(R Z6580 u94 94),Z2048,Z2048⟩,⟨Z2771,Z7805,Z2771,Z2771⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3825,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u90 Z1283 90),(R Z5527 u87 87),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u8 Z2069 8),Z6646,(R u8 Z2069 8),(R u8 Z2069 8)⟩,(R Z2834 u127 127)⟩,⟨⟨(R u70 (R u65 Z225 65) 70),(R Z4306 u84 84),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R Z1434 u26 26),Z5962,(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u43 Z2249 43),(R Z6862 u64 64),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u63 (R u43 Z3016 43) 63)⟩,⟨⟨(R Z587 u16 16),(R (R (R Z5198 u15 15) u79 79) u84 84),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R Z1672 u88 88) u94 94),Z6210,(R (R Z1672 u88 88) u94 94),(R (R Z1672 u88 88) u94 94)⟩,⟨(R u49 Z2490 49),(R Z7326 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3303⟩,⟨⟨Z991,(R (R Z5283 u15 15) u79 79),Z991,Z991⟩,⟨Z1888,Z6418,Z1888,Z1888⟩,⟨Z2648,Z7541,Z2648,Z2648⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3866,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u90 Z1349 90),Z5669,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6712 u64 64),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u24 Z2859 24)⟩,⟨⟨(R (R Z348 u72 72) u79 79),Z4608,(R (R Z348 u72 72) u79 79),(R (R Z348 u72 72) u79 79)⟩,⟨Z1469,Z6002,Z1469,Z1469⟩,⟨(R (R u45 Z2312 45) u47 47),(R Z7058 u16 16),(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,Z3079⟩,⟨⟨Z615,(R (R (R Z5216 u15 15) u22 22) u79 79),Z615,Z615⟩,⟨Z1768,(R (R Z6260 u16 16) u94 94),Z1768,Z1768⟩,⟨(R u113 Z2516 113),(R (R Z7363 u16 16) u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3324⟩,⟨⟨Z1042,(R (R Z5305 u15 15) u79 79),Z1042,Z1042⟩,⟨(R Z1966 u6 6),Z6496,(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨(R Z2680 u84 84),(R Z7735 u94 94),(R Z2680 u84 84),(R Z2680 u84 84)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4088,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1387,Z5763,Z1387,Z1387⟩,⟨Z2204,(R Z6776 u16 16),Z2204,Z2204⟩,(R Z2892 u88 88)⟩,⟨⟨(R u65 Z446 65),(R (R Z4933 u15 15) u79 79),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1516 u94 94),Z6112,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨Z2329,(R (R Z7179 u16 16) u94 94),Z2329,Z2329⟩,(R u63 (R u45 Z3108 45) 63)⟩,⟨⟨(R u78 Z819 78),(R (R Z5247 u15 15) u79 79),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1837,(R Z6314 u94 94),Z1837,Z1837⟩,⟨(R u113 Z2550 113),(R Z7384 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3420⟩,⟨⟨(R u24 Z1149 24),(R Z5353 u84 84),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R Z2020 u47 47),Z6550,(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨Z2731,(R (R Z7786 u64 64) u94 94),Z2731,Z2731⟩,Z3713⟩⟩,⟨⟨⟨(R u8 Z160 8),(R (R Z4220 u15 15) u79 79),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1408,Z5818,Z1408,Z1408⟩,⟨(R u107 Z2233 107),Z6832,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z2978⟩,⟨⟨(R u78 Z503 78),Z5012,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1599,Z6154,Z1599,Z1599⟩,⟨(R u109 (R u78 Z2365 78) 109),(R (R Z7306 u16 16) u64 64),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,Z3185⟩,⟨⟨(R u90 Z926 90),(R (R Z5265 u15 15) u79 79),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1870,Z6374,Z1870,Z1870⟩,⟨(R u49 Z2590 49),(R Z7414 u94 94),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3506⟩,⟨⟨Z1167,(R Z5399 u84 84),Z1167,Z1167⟩,⟨Z2052,(R Z6588 u94 94),Z2052,Z2052⟩,⟨Z2775,(R Z7822 u64 64),Z2775,Z2775⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3840,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u90 Z1290 90),(R Z5546 u87 87),(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨Z2080,(R Z6670 u64 64),Z2080,Z2080⟩,(R (R Z2838 u87 87) u127 127)⟩,⟨⟨(R u65 Z232 65),(R Z4360 u22 22),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 Z1443 90),Z5972,(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u107 Z2269 107),Z6869,(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u107 Z3035 107)⟩,⟨⟨(R Z591 u16 16),(R (R (R Z5202 u15 15) u79 79) u84 84),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R Z1677 u88 88) u94 94),Z6218,(R (R Z1677 u88 88) u94 94),(R (R Z1677 u88 88) u94 94)⟩,⟨(R u49 Z2499 49),(R (R Z7344 u16 16) u94 94),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3307⟩,⟨⟨(R u24 Z995 24),(R (R Z5289 u15 15) u79 79),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u45 Z1898 45),Z6426,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2654,(R Z7599 u94 94),Z2654,Z2654⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3875,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R u90 Z1356 90) u94 94),Z5699,(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6743,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2871⟩,⟨⟨(R (R Z352 u79 79) u87 87),Z4724,(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,⟨Z1477,Z6010,Z1477,Z1477⟩,⟨(R u109 Z2316 109),(R Z7066 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3089⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R (R Z5220 u15 15) u22 22) u79 79),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1779,(R Z6274 u16 16),Z1779,Z1779⟩,⟨(R u113 Z2521 113),(R (R Z7367 u16 16) u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3335⟩,⟨⟨(R Z1067 u22 22),(R (R (R Z5313 u22 22) u84 84) u87 87),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨(R u70 Z1979 70),Z6508,(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨(R u49 Z2687 49),Z7755,(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z4195 u15 15) u22 22) u79 79),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1391,Z5769,Z1391,Z1391⟩,⟨(R u43 Z2214 43),Z6783,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z483 u26 26),(R Z4940 u84 84),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R (R Z1541 u22 22) u26 26),Z6126,(R (R Z1541 u22 22) u26 26),(R (R Z1541 u22 22) u26 26)⟩,⟨(R u45 Z2334 45),(R Z7261 u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5252 u15 15) u79 79),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1850,Z6332,Z1850,Z1850⟩,⟨(R u113 Z2554 113),(R Z7388 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3437⟩,⟨⟨(R u24 Z1153 24),(R Z5371 u84 84),(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨Z2032,Z6560,Z2032,Z2032⟩,⟨(R Z2756 u22 22),(R Z7791 u94 94),(R Z2756 u22 22),(R Z2756 u22 22)⟩,Z3724⟩⟩,⟨⟨⟨Z182,(R (R Z4234 u15 15) u79 79),Z182,Z182⟩,⟨Z1412,Z5829,Z1412,Z1412⟩,⟨(R u107 Z2237 107),Z6840,(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u90 Z2985 90)⟩,⟨⟨(R u43 Z522 43),Z5026,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R (R (R Z1623 u79 79) u87 87) u127 127),(R Z6166 u64 64),(R (R (R Z1623 u79 79) u87 87) u127 127),(R (R (R Z1623 u79 79) u87 87) u127 127)⟩,⟨(R (R Z2456 u47 47) u64 64),(R (R Z7311 u16 16) u94 94),(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,(R Z3206 u94 94)⟩,⟨⟨Z954,(R (R Z5270 u15 15) u79 79),Z954,Z954⟩,⟨Z1876,Z6384,Z1876,Z1876⟩,⟨(R u113 Z2604 113),(R Z7456 u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3522⟩,⟨⟨(R u24 (R u8 Z1209 8) 24),(R Z5415 u84 84),(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨Z2057,(R (R Z6597 u64 64) u94 94),Z2057,Z2057⟩,⟨Z2781,Z7837,Z2781,Z2781⟩,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3811,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u24 (R Z1223 u22 22) 24),(R Z5451 u22 22),(R u24 (R Z1223 u22 22) 24),(R u24 (R Z1223 u22 22) 24)⟩,⟨(R u8 Z2062 8),Z6612,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨(R u63 Z2795 63),(R Z7847 u64 64),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),(R (R Z4244 u15 15) u79 79),(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨Z1421,Z5844,Z1421,Z1421⟩,⟨Z2242,(R Z6850 u94 94),Z2242,Z2242⟩,(R u90 Z2992 90)⟩,⟨⟨(R u107 Z558 107),Z5047,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u24 Z1630 24),Z6182,(R u24 Z1630 24),(R u24 Z1630 24)⟩,⟨Z2480,(R Z7317 u16 16),Z2480,Z2480⟩,(R (R u63 (R Z3232 u47 47) 63) u64 64)⟩,⟨⟨Z962,(R (R Z5275 u15 15) u79 79),Z962,Z962⟩,⟨Z1881,Z6396,Z1881,Z1881⟩,⟨(R u113 Z2617 113),(R Z7492 u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3854,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u90 Z1336 90),(R Z5563 u87 87),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2092,Z6684,Z2092,Z2092⟩,(R u24 Z2844 24)⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z4568,(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨(R u90 Z1452 90),Z5986,(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u107 Z2274 107),(R Z6877 u64 64),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3067⟩,⟨⟨Z605,(R (R (R (R Z5208 u15 15) u22 22) u79 79) u87 87),Z605,Z605⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6240 u16 16),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2509 113),(R (R Z7352 u16 16) u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R Z3312 u127 127)⟩,⟨⟨(R u24 Z1001 24),(R (R Z5296 u15 15) u79 79),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1939,Z6436,Z1939,Z1939⟩,⟨Z2666,Z7606,Z2666,Z2666⟩,Z3613⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3883,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1362,Z5729,Z1362,Z1362⟩,⟨Z2175,(R Z6768 u16 16),Z2175,Z2175⟩,Z2880⟩,⟨⟨(R (R u8 (R Z375 u6 6) 8) u16 16),(R (R Z4926 u15 15) u79 79),(R (R u8 (R Z375 u6 6) 8) u16 16),(R (R u8 (R Z375 u6 6) 8) u16 16)⟩,⟨Z1505,Z6022,Z1505,Z1505⟩,⟨(R u109 Z2322 109),(R Z7136 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3099⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R (R (R Z5227 u15 15) u79 79) u87 87),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1807,(R Z6288 u16 16),Z1807,Z1807⟩,⟨(R u49 Z2527 49),(R Z7373 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3388⟩,⟨⟨(R Z1091 u87 87),(R (R Z5331 u84 84) u87 87),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u70 Z1988 70),Z6524,(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨(R u113 Z2712 113),(R Z7777 u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4207 u15 15) u79 79),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1397,Z5783,Z1397,Z1397⟩,⟨(R (R u43 Z2225 43) u47 47),(R Z6797 u94 94),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,Z2942⟩,⟨⟨(R u78 Z492 78),(R Z4960 u22 22),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1574,(R Z6136 u94 94),Z1574,Z1574⟩,⟨(R u109 Z2358 109),(R (R Z7298 u16 16) u94 94),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R Z3153 u127 127)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5258 u15 15) u79 79),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1859,Z6358,Z1859,Z1859⟩,⟨Z2575,(R (R Z7394 u16 16) u64 64),Z2575,Z2575⟩,Z3493⟩,⟨⟨(R u24 Z1158 24),(R Z5378 u84 84),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2044,(R Z6574 u94 94),Z2044,Z2044⟩,⟨Z2763,Z7797,Z2763,Z2763⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3817,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1278 u26 26),(R Z5497 u22 22),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2066,(R Z6628 u64 64),Z2066,Z2066⟩,Z2810⟩,⟨⟨(R u1 Z211 1),(R Z4270 u84 84),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1431,Z5866,Z1431,Z1431⟩,⟨(R u43 Z2246 43),Z6856,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u43 Z3009 43)⟩,⟨⟨Z573,(R (R (R (R Z5194 u15 15) u79 79) u84 84) u87 87),Z573,Z573⟩,⟨Z1658,(R Z6198 u94 94),Z1658,Z1658⟩,⟨Z2484,(R Z7322 u16 16),Z2484,Z2484⟩,(R u63 (R Z3237 u47 47) 63)⟩,⟨⟨(R (R Z985 u84 84) u87 87),(R (R Z5280 u15 15) u79 79),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1885,Z6412,Z1885,Z1885⟩,⟨Z2645,(R Z7535 u94 94),Z2645,Z2645⟩,Z3559⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3861,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u90 Z1343 90),(R Z5578 u87 87),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R Z2099 u72 72),Z6696,(R Z2099 u72 72),(R Z2099 u72 72)⟩,Z2852⟩,⟨⟨(R u8 Z310 8),Z4584,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1466,(R Z5994 u94 94),Z1466,Z1466⟩,⟨(R u107 Z2278 107),(R Z7054 u16 16),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3076⟩,⟨⟨Z612,(R (R (R Z5213 u15 15) u22 22) u79 79),Z612,Z612⟩,⟨Z1754,(R Z6254 u16 16),Z1754,Z1754⟩,⟨(R u113 Z2513 113),(R Z7359 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3316⟩,⟨⟨(R u24 Z1006 24),(R (R Z5301 u15 15) u79 79),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1960,Z6444,Z1960,Z1960⟩,⟨(R Z2677 u84 84),Z7706,(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3632⟩⟩,⟨⟨⟨Z88,(R (R Z4056 u15 15) u79 79),Z88,Z88⟩,⟨Z1383,Z5758,Z1383,Z1383⟩,⟨Z2201,(R Z6773 u16 16),Z2201,Z2201⟩,(R Z2889 u88 88)⟩,⟨⟨(R u1 Z414 1),(R (R Z4930 u15 15) u79 79),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1513 u94 94),(R Z6028 u64 64),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2326 109),(R (R Z7144 u64 64) u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3103⟩,⟨⟨(R (R u78 Z720 78) u94 94),(R (R (R Z5231 u15 15) u79 79) u87 87),(R (R u78 Z720 78) u94 94),(R (R u78 Z720 78) u94 94)⟩,⟨(R u107 Z1827 107),Z6298,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2531 49),(R Z7377 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3415⟩,⟨⟨(R u70 Z1131 70),(R (R Z5335 u84 84) u87 87),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z2006,Z6540,Z2006,Z2006⟩,⟨(R u113 Z2719 113),(R Z7783 u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3684⟩⟩,⟨⟨⟨Z141,(R (R Z4212 u15 15) u79 79),Z141,Z141⟩,⟨Z1401,Z5807,Z1401,Z1401⟩,⟨(R u107 Z2229 107),Z6810,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R Z2971 u26 26)⟩,⟨⟨(R u90 Z499 90),(R Z4974 u87 87),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u63 Z1585 63),Z6148,(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z7302 u16 16),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,(R Z3179 u64 64)⟩,⟨⟨(R (R Z905 u22 22) u26 26),(R (R Z5262 u15 15) u79 79),(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨Z1866,(R Z6366 u94 94),Z1866,Z1866⟩,⟨(R u49 Z2579 49),Z7405,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3500⟩,⟨⟨Z1162,(R Z5392 u84 84),Z1162,Z1162⟩,⟨Z2049,(R Z6582 u94 94),Z2049,Z2049⟩,⟨Z2772,(R Z7807 u64 64),Z2772,Z2772⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3830,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u90 Z1284 90),(R Z5532 u87 87),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2076,Z6648,Z2076,Z2076⟩,(R (R Z2835 u87 87) u127 127)⟩,⟨⟨(R u70 (R u65 Z226 65) 70),(R Z4336 u22 22),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R Z1435 u26 26),Z5964,(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u43 Z2250 43),Z6863,(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u63 (R u43 Z3018 43) 63)⟩,⟨⟨(R Z588 u16 16),(R (R (R Z5199 u15 15) u79 79) u84 84),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R Z1673 u88 88) u94 94),Z6212,(R (R Z1673 u88 88) u94 94),(R (R Z1673 u88 88) u94 94)⟩,⟨(R u49 Z2491 49),(R Z7327 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3304⟩,⟨⟨Z992,(R (R Z5286 u15 15) u79 79),Z992,Z992⟩,⟨Z1889,Z6420,Z1889,Z1889⟩,⟨Z2650,Z7552,Z2650,Z2650⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3868,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u90 Z1353 90),Z5680,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6732 u16 16),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,Z2867⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4612,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1471,Z6005,Z1471,Z1471⟩,⟨(R u109 Z2313 109),(R (R Z7059 u16 16) u94 94),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3083⟩,⟨⟨Z616,(R (R (R Z5217 u15 15) u22 22) u79 79),Z616,Z616⟩,⟨Z1771,(R Z6264 u16 16),Z1771,Z1771⟩,⟨(R u113 Z2517 113),(R (R Z7364 u16 16) u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3325⟩,⟨⟨(R Z1063 u22 22),(R (R Z5307 u15 15) u79 79),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨(R Z1967 u6 6),(R Z6498 u94 94),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2681,(R Z7736 u94 94),Z2681,Z2681⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z4192 u15 15) u79 79) u84 84),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1388,Z5764,Z1388,Z1388⟩,⟨Z2206,(R Z6777 u16 16),Z2206,Z2206⟩,Z2893⟩,⟨⟨Z455,(R (R Z4934 u15 15) u79 79),Z455,Z455⟩,⟨(R Z1517 u94 94),Z6116,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2330 45),(R Z7183 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u45 Z3115 45)⟩,⟨⟨Z822,(R (R Z5248 u15 15) u79 79),Z822,Z822⟩,⟨Z1840,(R Z6316 u94 94),Z1840,Z1840⟩,⟨(R u113 Z2551 113),(R Z7385 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3432⟩,⟨⟨(R u24 Z1150 24),(R Z5360 u84 84),(R u24 Z1150 24),(R u24 Z1150 24)⟩,⟨(R Z2021 u47 47),Z6552,(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨Z2734,(R Z7787 u94 94),Z2734,Z2734⟩,Z3716⟩⟩,⟨⟨⟨Z161,(R (R Z4224 u15 15) u79 79),Z161,Z161⟩,⟨Z1409,Z5819,Z1409,Z1409⟩,⟨(R u107 Z2234 107),Z6833,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u90 Z2979 90)⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z5017,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R (R Z1620 u87 87) u127 127),Z6156,(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7307 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3186⟩,⟨⟨(R u90 Z927 90),(R (R Z5266 u15 15) u79 79),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1873,Z6376,Z1873,Z1873⟩,⟨(R u49 Z2591 49),(R Z7444 u94 94),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3517⟩,⟨⟨(R u24 Z1206 24),(R Z5404 u84 84),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u8 Z2053 8),(R Z6590 u94 94),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2776,Z7833,Z2776,Z2776⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3842,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1293,(R Z5548 u87 87),Z1293,Z1293⟩,⟨Z2081,Z6674,Z2081,Z2081⟩,(R (R Z2839 u87 87) u127 127)⟩,⟨⟨(R u65 Z233 65),(R Z4384 u87 87),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1445,Z5974,Z1445,Z1445⟩,⟨(R u107 Z2270 107),Z6870,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u107 Z3041 107)⟩,⟨⟨Z596,(R (R (R Z5203 u15 15) u79 79) u84 84),Z596,Z596⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6220,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2505 49),(R Z7345 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3308⟩,⟨⟨(R u24 Z996 24),(R (R Z5290 u15 15) u79 79),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u45 Z1899 45),Z6428,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2659,(R Z7600 u94 94),Z2659,Z2659⟩,Z3598⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3878,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R u90 Z1358 90) u94 94),Z5711,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6758,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2872⟩,⟨⟨(R u24 (R u8 Z359 8) 24),(R (R (R Z4921 u15 15) u79 79) u84 84),(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨Z1480,Z6012,Z1480,Z1480⟩,⟨(R u109 Z2317 109),(R (R Z7067 u16 16) u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3091⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R (R Z5223 u15 15) u79 79) u87 87),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1780,(R Z6276 u16 16),Z1780,Z1780⟩,⟨Z2522,(R (R Z7368 u16 16) u94 94),Z2522,Z2522⟩,Z3337⟩,⟨⟨Z1068,(R (R Z5317 u22 22) u84 84),Z1068,Z1068⟩,⟨Z1981,Z6510,Z1981,Z1981⟩,⟨(R u49 Z2688 49),Z7756,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z4196 u15 15) u22 22) u79 79),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1392,Z5771,Z1392,Z1392⟩,⟨(R u43 Z2216 43),(R Z6784 u94 94),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u113 Z2924 113)⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R Z4942 u84 84),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),Z6128,(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,⟨(R u45 Z2335 45),(R (R Z7264 u64 64) u94 94),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5253 u15 15) u79 79),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1851,Z6340,Z1851,Z1851⟩,⟨(R u113 Z2555 113),(R Z7389 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3439⟩,⟨⟨(R u24 Z1154 24),(R Z5373 u84 84),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2035,Z6562,Z2035,Z2035⟩,⟨(R Z2757 u22 22),(R Z7792 u94 94),(R Z2757 u22 22),(R Z2757 u22 22)⟩,Z3733⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),(R (R Z4236 u15 15) u79 79),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1413,Z5835,Z1413,Z1413⟩,⟨(R u107 Z2238 107),Z6842,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u90 Z2987 90)⟩,⟨⟨(R u107 Z542 107),Z5033,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R (R Z1624 u79 79) u87 87) u127 127),(R Z6168 u64 64),(R (R (R Z1624 u79 79) u87 87) u127 127),(R (R (R Z1624 u79 79) u87 87) u127 127)⟩,⟨(R (R Z2457 u16 16) u47 47),(R Z7313 u16 16),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,(R Z3207 u94 94)⟩,⟨⟨Z957,(R (R Z5271 u15 15) u79 79),Z957,Z957⟩,⟨Z1877,Z6386,Z1877,Z1877⟩,⟨(R u113 Z2605 113),(R Z7457 u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3524⟩,⟨⟨(R u24 (R u8 Z1211 8) 24),(R (R Z5419 u22 22) u87 87),(R u24 (R u8 Z1211 8) 24),(R u24 (R u8 Z1211 8) 24)⟩,⟨(R u8 Z2058 8),(R (R Z6598 u64 64) u94 94),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2783,(R Z7839 u64 64),Z2783,Z2783⟩,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3813,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1254,(R Z5458 u22 22),Z1254,Z1254⟩,⟨Z2063,Z6616,Z2063,Z2063⟩,⟨(R u63 Z2796 63),(R Z7850 u64 64),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),(R (R Z4246 u15 15) u79 79),(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨Z1422,Z5854,Z1422,Z1422⟩,⟨(R u43 Z2243 43),(R Z6851 u94 94),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z2993⟩,⟨⟨(R Z559 u79 79),Z5048,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u24 Z1636 24),Z6184,(R u24 Z1636 24),(R u24 Z1636 24)⟩,⟨Z2481,(R Z7318 u16 16),Z2481,Z2481⟩,(R (R u63 (R Z3234 u47 47) 63) u64 64)⟩,⟨⟨Z982,(R (R Z5277 u15 15) u79 79),Z982,Z982⟩,⟨Z1882,(R Z6400 u64 64),Z1882,Z1882⟩,⟨Z2626,(R Z7532 u94 94),Z2626,Z2626⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3858,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u90 Z1337 90),(R Z5566 u87 87),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2096,(R Z6688 u64 64),Z2096,Z2096⟩,Z2846⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z4572,(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨(R u90 Z1455 90),Z5988,(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u107 Z2275 107),(R Z6880 u64 64),(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R Z3073 u64 64)⟩,⟨⟨Z608,(R (R (R Z5210 u15 15) u22 22) u79 79),Z608,Z608⟩,⟨Z1731,(R Z6242 u16 16),Z1731,Z1731⟩,⟨(R u113 Z2510 113),(R Z7356 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R Z3313 u127 127)⟩,⟨⟨(R u24 Z1002 24),(R (R Z5298 u15 15) u79 79),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1943,Z6438,Z1943,Z1943⟩,⟨Z2671,(R Z7611 u64 64),Z2671,Z2671⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3884,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1365,Z5740,Z1365,Z1365⟩,⟨Z2176,(R Z6769 u16 16),Z2176,Z2176⟩,Z2883⟩,⟨⟨Z406,(R (R Z4927 u15 15) u79 79),Z406,Z406⟩,⟨Z1506,Z6024,Z1506,Z1506⟩,⟨(R u109 Z2323 109),(R Z7139 u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3100⟩,⟨⟨(R u78 (R u70 Z708 70) 78),(R (R (R Z5228 u15 15) u79 79) u87 87),(R u78 (R u70 Z708 70) 78),(R u78 (R u70 Z708 70) 78)⟩,⟨(R u107 Z1815 107),(R (R Z6289 u16 16) u64 64),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2528 49),(R Z7374 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3392⟩,⟨⟨(R Z1094 u87 87),(R (R Z5332 u84 84) u87 87),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u70 Z1989 70),Z6526,(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨(R u113 Z2713 113),(R Z7778 u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4208 u15 15) u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1398,Z5791,Z1398,Z1398⟩,⟨(R u107 Z2226 107),Z6800,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z2946⟩,⟨⟨(R u78 Z496 78),(R Z4961 u22 22),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u63 Z1576 63),Z6140,(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z7299 u16 16),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3158⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5259 u15 15) u79 79),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1862,Z6360,Z1862,Z1862⟩,⟨(R u49 Z2576 49),(R (R Z7397 u16 16) u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3495⟩,⟨⟨Z1159,(R Z5379 u84 84),Z1159,Z1159⟩,⟨Z2046,(R Z6576 u94 94),Z2046,Z2046⟩,⟨Z2764,Z7798,Z2764,Z2764⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3818,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1279 u26 26),(R Z5499 u22 22),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u8 Z2067 8),Z6638,(R u8 Z2067 8),(R u8 Z2067 8)⟩,Z2816⟩,⟨⟨(R u1 Z213 1),(R Z4274 u84 84),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1432,Z5869,Z1432,Z1432⟩,⟨(R u43 Z2247 43),Z6857,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u63 (R u43 Z3011 43) 63)⟩,⟨⟨Z579,(R (R (R Z5196 u15 15) u79 79) u84 84),Z579,Z579⟩,⟨Z1661,Z6204,Z1661,Z1661⟩,⟨Z2485,(R (R Z7323 u16 16) u94 94),Z2485,Z2485⟩,Z3301⟩,⟨⟨(R Z988 u87 87),(R (R Z5281 u15 15) u79 79),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1886,(R Z6414 u94 94),Z1886,Z1886⟩,⟨Z2646,(R Z7537 u94 94),Z2646,Z2646⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3862,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u90 Z1347 90),(R Z5579 u87 87),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R Z2100 u72 72),(R Z6698 u64 64),(R Z2100 u72 72),(R Z2100 u72 72)⟩,(R u24 Z2853 24)⟩,⟨⟨(R Z326 u15 15),Z4592,(R Z326 u15 15),(R Z326 u15 15)⟩,⟨Z1467,(R Z5996 u94 94),Z1467,Z1467⟩,⟨(R u45 Z2299 45),(R Z7055 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z3077 u64 64)⟩,⟨⟨Z613,(R (R (R Z5214 u15 15) u22 22) u79 79),Z613,Z613⟩,⟨Z1755,(R Z6256 u16 16),Z1755,Z1755⟩,⟨(R u113 Z2514 113),(R (R Z7361 u16 16) u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3318⟩,⟨⟨(R u24 Z1007 24),(R (R Z5303 u15 15) u79 79),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1964,(R Z6446 u64 64),Z1964,Z1964⟩,⟨(R Z2678 u84 84),(R Z7711 u64 64),(R Z2678 u84 84),(R Z2678 u84 84)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4060 u84 84),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1384,Z5759,Z1384,Z1384⟩,⟨Z2202,(R Z6774 u16 16),Z2202,Z2202⟩,(R Z2890 u88 88)⟩,⟨⟨(R u65 Z434 65),(R (R Z4931 u15 15) u79 79),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1514 u94 94),Z6102,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 Z2327 109),(R Z7151 u64 64),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3104⟩,⟨⟨(R u78 Z815 78),(R (R (R Z5232 u15 15) u79 79) u87 87),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨(R u107 Z1828 107),Z6300,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2532 49),(R (R Z7382 u16 16) u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3417⟩,⟨⟨(R u70 Z1140 70),(R (R Z5337 u84 84) u87 87),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R Z2017 u47 47),Z6546,(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨(R u113 Z2720 113),(R Z7784 u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3708⟩⟩,⟨⟨⟨(R u8 Z158 8),(R (R Z4214 u15 15) u79 79),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1404,Z5808,Z1404,Z1404⟩,⟨(R u107 Z2230 107),Z6812,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R Z2972 u26 26)⟩,⟨⟨(R u90 Z501 90),Z4992,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u63 Z1587 63),Z6150,(R u63 Z1587 63),(R u63 Z1587 63)⟩,⟨(R u109 Z2363 109),(R Z7303 u16 16),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R Z3181 u64 64)⟩,⟨⟨(R Z906 u22 22),(R (R Z5263 u15 15) u79 79),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1867,(R Z6368 u94 94),Z1867,Z1867⟩,⟨(R u49 Z2587 49),Z7406,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3501⟩,⟨⟨Z1163,(R Z5393 u84 84),Z1163,Z1163⟩,⟨Z2050,(R Z6584 u94 94),Z2050,Z2050⟩,⟨Z2773,(R Z7816 u64 64),Z2773,Z2773⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3833,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u90 Z1286 90),(R Z5543 u87 87),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2077,Z6664,Z2077,Z2077⟩,(R Z2836 u87 87)⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R Z4350 u22 22),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u90 Z1440 90),(R Z5968 u16 16),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u43 Z2251 43),Z6864,(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u107 Z3028 107)⟩,⟨⟨Z589,(R (R (R Z5200 u15 15) u79 79) u84 84),Z589,Z589⟩,⟨(R Z1674 u94 94),Z6214,(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨(R u49 Z2492 49),(R Z7328 u16 16),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3305⟩,⟨⟨Z993,(R (R Z5287 u15 15) u79 79),Z993,Z993⟩,⟨Z1890,Z6422,Z1890,Z1890⟩,⟨Z2651,(R Z7587 u64 64),Z2651,Z2651⟩,Z3582⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3873,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R u90 Z1354 90) u94 94),Z5682,(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6739 u94 94),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,Z2868⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u87 87),Z4640,(R (R (R Z350 u72 72) u79 79) u87 87),(R (R (R Z350 u72 72) u79 79) u87 87)⟩,⟨Z1474,Z6006,Z1474,Z1474⟩,⟨(R u109 Z2314 109),(R Z7062 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3085⟩,⟨⟨Z617,(R (R (R Z5218 u15 15) u22 22) u79 79),Z617,Z617⟩,⟨Z1772,(R Z6266 u16 16),Z1772,Z1772⟩,⟨(R u113 Z2518 113),(R (R Z7365 u16 16) u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3326⟩,⟨⟨(R Z1064 u22 22),(R (R Z5308 u15 15) u79 79),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨(R Z1969 u6 6),Z6504,(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R u49 Z2682 49),(R Z7737 u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z4193 u15 15) u22 22) u79 79),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1389,Z5765,Z1389,Z1389⟩,⟨(R u43 Z2212 43),(R (R Z6778 u16 16) u64 64),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u49 Z2902 49)⟩,⟨⟨Z459,(R (R Z4935 u15 15) u79 79),Z459,Z459⟩,⟨Z1523,Z6118,Z1523,Z1523⟩,⟨(R u45 Z2331 45),(R Z7206 u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u63 (R u45 Z3117 45) 63)⟩,⟨⟨(R (R Z828 u72 72) u79 79),(R (R Z5249 u15 15) u79 79),(R (R Z828 u72 72) u79 79),(R (R Z828 u72 72) u79 79)⟩,⟨Z1847,Z6320,Z1847,Z1847⟩,⟨(R u113 Z2552 113),(R Z7386 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3433⟩,⟨⟨(R u24 Z1151 24),(R Z5363 u84 84),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z2025,Z6554,Z2025,Z2025⟩,⟨Z2742,(R Z7788 u94 94),Z2742,Z2742⟩,Z3719⟩⟩,⟨⟨⟨Z165,(R (R Z4228 u15 15) u79 79),Z165,Z165⟩,⟨Z1410,Z5821,Z1410,Z1410⟩,⟨(R u107 Z2235 107),Z6834,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u90 Z2982 90)⟩,⟨⟨(R u90 Z505 90),Z5018,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R (R Z1621 u79 79) u127 127),Z6160,(R (R Z1621 u79 79) u127 127),(R (R Z1621 u79 79) u127 127)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7309 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3195⟩,⟨⟨(R Z932 u84 84),(R (R Z5268 u15 15) u79 79),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1874,Z6380,Z1874,Z1874⟩,⟨(R u113 Z2602 113),Z7448,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3519⟩,⟨⟨(R u24 (R u8 Z1207 8) 24),(R Z5406 u84 84),(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨Z2054,(R Z6592 u94 94),Z2054,Z2054⟩,⟨Z2778,Z7834,Z2778,Z2778⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3845,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1299,(R Z5549 u87 87),Z1299,Z1299⟩,⟨Z2083,Z6676,Z2083,Z2083⟩,Z2840⟩,⟨⟨(R u65 Z239 65),(R Z4412 u87 87),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1446,Z5976,Z1446,Z1446⟩,⟨(R u107 Z2271 107),Z6871,(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R u107 Z3045 107)⟩,⟨⟨Z599,(R (R (R Z5204 u15 15) u79 79) u84 84),Z599,Z599⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6226,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2506 113),(R Z7347 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3309⟩,⟨⟨Z998,(R (R Z5293 u15 15) u79 79),Z998,Z998⟩,⟨(R u109 Z1918 109),Z6430,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2660,(R Z7601 u94 94),Z2660,Z2660⟩,Z3601⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3880,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R u90 Z1359 90) u94 94),Z5714,(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6764 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2874⟩,⟨⟨(R u8 Z360 8),(R (R (R Z4922 u15 15) u22 22) u79 79),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1481,Z6014,Z1481,Z1481⟩,⟨(R u109 Z2319 109),(R Z7086 u94 94),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3095⟩,⟨⟨(R u109 Z663 109),(R (R (R Z5224 u15 15) u79 79) u87 87),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1781,(R Z6280 u16 16),Z1781,Z1781⟩,⟨(R u49 Z2523 49),(R (R (R Z7369 u16 16) u64 64) u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3339⟩,⟨⟨Z1076,(R (R Z5323 u22 22) u84 84),Z1076,Z1076⟩,⟨(R u70 Z1982 70),Z6514,(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨(R u49 Z2694 49),Z7763,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4200 u15 15) u79 79) u87 87),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1393,Z5772,Z1393,Z1393⟩,⟨(R u43 Z2222 43),Z6787,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u78 Z486 78),(R Z4946 u84 84),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),Z6130,(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u45 Z2337 45),(R Z7293 u16 16),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u109 Z3141 109)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5254 u15 15) u79 79),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1853,(R Z6348 u64 64),Z1853,Z1853⟩,⟨(R u113 Z2556 113),(R Z7390 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3488⟩,⟨⟨(R u24 Z1155 24),(R Z5374 u84 84),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2038,(R Z6566 u64 64),Z2038,Z2038⟩,⟨(R Z2759 u22 22),(R (R Z7793 u64 64) u94 94),(R Z2759 u22 22),(R Z2759 u22 22)⟩,Z3735⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z4238 u15 15) u79 79),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1418,Z5838,Z1418,Z1418⟩,⟨(R u107 Z2239 107),Z6843,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u90 Z2988 90)⟩,⟨⟨(R u107 Z547 107),Z5039,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1625,(R Z6170 u16 16),Z1625,Z1625⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R Z7314 u16 16),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,(R Z3208 u94 94)⟩,⟨⟨Z958,(R (R Z5272 u15 15) u79 79),Z958,Z958⟩,⟨Z1878,Z6388,Z1878,Z1878⟩,⟨(R u113 Z2612 113),(R (R Z7460 u64 64) u94 94),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3525⟩,⟨⟨(R u24 (R u8 Z1218 8) 24),(R Z5443 u22 22),(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨(R u8 Z2059 8),(R (R Z6600 u64 64) u94 94),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2784,(R Z7841 u64 64),Z2784,Z2784⟩,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3814,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1275 u26 26),(R Z5473 u22 22),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u8 Z2064 8),Z6620,(R u8 Z2064 8),(R u8 Z2064 8)⟩,(R u63 Z2802 63)⟩,⟨⟨Z194,(R (R Z4248 u15 15) u79 79),Z194,Z194⟩,⟨Z1423,Z5860,Z1423,Z1423⟩,⟨(R u43 Z2244 43),(R Z6852 u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z2999⟩,⟨⟨Z565,Z5054,Z565,Z565⟩,⟨(R (R Z1648 u16 16) u64 64),Z6190,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨Z2482,(R (R Z7319 u16 16) u64 64),Z2482,Z2482⟩,(R (R u63 (R Z3235 u47 47) 63) u64 64)⟩,⟨⟨(R (R Z983 u84 84) u87 87),(R (R Z5278 u15 15) u79 79),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1883,Z6406,Z1883,Z1883⟩,⟨Z2628,(R Z7533 u94 94),Z2628,Z2628⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3859,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u90 Z1341 90),(R Z5573 u87 87),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R Z2097 u72 72),Z6690,(R Z2097 u72 72),(R Z2097 u72 72)⟩,(R u24 Z2847 24)⟩,⟨⟨(R (R u70 Z296 70) u72 72),Z4576,(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,⟨Z1458,Z5990,Z1458,Z1458⟩,⟨(R u107 Z2276 107),(R Z6883 u64 64),(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R Z3074 u64 64)⟩,⟨⟨Z609,(R (R (R Z5211 u15 15) u22 22) u79 79),Z609,Z609⟩,⟨Z1742,(R Z6244 u16 16),Z1742,Z1742⟩,⟨(R u113 Z2511 113),(R Z7357 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R Z3314 u127 127)⟩,⟨⟨Z1004,(R (R Z5299 u15 15) u79 79),Z1004,Z1004⟩,⟨Z1949,Z6440,Z1949,Z1949⟩,⟨Z2675,Z7689,Z2675,Z2675⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3885,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1374,Z5744,Z1374,Z1374⟩,⟨Z2177,(R (R Z6770 u16 16) u94 94),Z2177,Z2177⟩,Z2887⟩,⟨⟨(R u1 Z408 1),(R (R Z4928 u15 15) u79 79),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1507,(R Z6025 u64 64),Z1507,Z1507⟩,⟨(R u109 Z2324 109),(R Z7141 u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3101⟩,⟨⟨(R u78 (R u70 Z712 70) 78),(R (R (R Z5229 u15 15) u79 79) u87 87),(R u78 (R u70 Z712 70) 78),(R u78 (R u70 Z712 70) 78)⟩,⟨(R u107 Z1818 107),(R (R Z6292 u16 16) u64 64),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2529 49),(R Z7375 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3399⟩,⟨⟨(R u70 Z1127 70),(R (R Z5333 u84 84) u87 87),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1990,(R Z6534 u94 94),Z1990,Z1990⟩,⟨(R u113 Z2714 113),(R (R Z7781 u64 64) u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4209 u15 15) u79 79),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1399,Z5792,Z1399,Z1399⟩,⟨(R u107 Z2227 107),Z6801,(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z2958⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R Z4963 u22 22),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R u63 Z1579 63),Z6142,(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨(R u109 Z2360 109),(R Z7300 u16 16),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3165⟩,⟨⟨Z883,(R (R Z5260 u15 15) u79 79),Z883,Z883⟩,⟨Z1863,Z6362,Z1863,Z1863⟩,⟨(R u49 Z2577 49),(R Z7402 u94 94),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3496⟩,⟨⟨Z1160,(R Z5380 u84 84),Z1160,Z1160⟩,⟨Z2047,(R Z6578 u94 94),Z2047,Z2047⟩,⟨Z2769,Z7803,Z2769,Z2769⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3823,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u90 Z1281 90),(R Z5522 u87 87),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u8 Z2068 8),Z6640,(R u8 Z2068 8),(R u8 Z2068 8)⟩,Z2819⟩,⟨⟨(R u70 (R u65 Z221 65) 70),(R Z4296 u84 84),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1433,Z5960,Z1433,Z1433⟩,⟨(R u43 Z2248 43),Z6858,(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u43 Z3015 43)⟩,⟨⟨(R Z586 u16 16),(R (R (R Z5197 u15 15) u79 79) u84 84),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1670,Z6208,Z1670,Z1670⟩,⟨Z2486,(R Z7324 u16 16),Z2486,Z2486⟩,Z3302⟩,⟨⟨(R u24 Z990 24),(R (R Z5282 u15 15) u79 79),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1887,(R Z6416 u94 94),Z1887,Z1887⟩,⟨Z2647,(R (R Z7538 u64 64) u94 94),Z2647,Z2647⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3863,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u90 Z1348 90),Z5653,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R Z2101 u72 72),(R Z6700 u64 64),(R Z2101 u72 72),(R Z2101 u72 72)⟩,(R u24 Z2856 24)⟩,⟨⟨(R (R (R Z347 u72 72) u79 79) u87 87),Z4604,(R (R (R Z347 u72 72) u79 79) u87 87),(R (R (R Z347 u72 72) u79 79) u87 87)⟩,⟨Z1468,Z6000,Z1468,Z1468⟩,⟨(R u45 Z2309 45),(R Z7057 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R Z3078 u64 64)⟩,⟨⟨Z614,(R (R (R Z5215 u15 15) u22 22) u79 79),Z614,Z614⟩,⟨Z1756,(R (R Z6258 u16 16) u94 94),Z1756,Z1756⟩,⟨(R u113 Z2515 113),(R (R Z7362 u16 16) u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3322⟩,⟨⟨(R u24 Z1008 24),(R (R Z5304 u15 15) u79 79),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R Z1965 u6 6),Z6494,(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R Z2679 u84 84),(R Z7734 u94 94),(R Z2679 u84 84),(R Z2679 u84 84)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4084,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1385,Z5761,Z1385,Z1385⟩,⟨Z2203,(R Z6775 u16 16),Z2203,Z2203⟩,(R Z2891 u88 88)⟩,⟨⟨(R u65 Z440 65),(R (R Z4932 u15 15) u79 79),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1515 u94 94),(R Z6108 u16 16),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2328 109),(R Z7174 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3105⟩,⟨⟨(R u78 Z816 78),(R (R (R Z5233 u15 15) u79 79) u87 87),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨(R u107 Z1830 107),Z6312,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2549 113),(R Z7383 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3418⟩,⟨⟨(R (R Z1143 u88 88) u94 94),(R (R Z5338 u84 84) u87 87),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨(R Z2018 u47 47),Z6548,(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨(R u113 Z2726 113),(R Z7785 u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3712⟩⟩,⟨⟨⟨(R u8 Z159 8),(R (R Z4216 u15 15) u79 79),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1407,Z5814,Z1407,Z1407⟩,⟨(R u107 Z2232 107),Z6831,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u90 Z2976 90)⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z4999,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R u63 Z1590 63),Z6152,(R u63 Z1590 63),(R u63 Z1590 63)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z7304 u16 16),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,(R Z3182 u64 64)⟩,⟨⟨(R (R Z908 u22 22) u26 26),(R (R Z5264 u15 15) u79 79),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z1869,Z6372,Z1869,Z1869⟩,⟨(R u49 Z2588 49),(R Z7410 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3505⟩,⟨⟨Z1164,(R Z5398 u84 84),Z1164,Z1164⟩,⟨Z2051,(R Z6586 u94 94),Z2051,Z2051⟩,⟨Z2774,Z7820,Z2774,Z2774⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3835,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u90 Z1287 90),(R Z5545 u87 87),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2078,Z6666,Z2078,Z2078⟩,(R (R Z2837 u87 87) u127 127)⟩,⟨⟨(R u65 Z231 65),(R Z4352 u22 22),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u90 Z1442 90),Z5970,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u43 Z2252 43),(R Z6868 u64 64),(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R u107 Z3033 107)⟩,⟨⟨(R Z590 u16 16),(R (R (R Z5201 u15 15) u79 79) u84 84),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R Z1675 u88 88) u94 94),Z6216,(R (R Z1675 u88 88) u94 94),(R (R Z1675 u88 88) u94 94)⟩,⟨(R u49 Z2495 49),(R (R Z7331 u16 16) u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3306⟩,⟨⟨(R u24 Z994 24),(R (R Z5288 u15 15) u79 79),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u45 Z1892 45),Z6424,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2653,Z7589,Z2653,Z2653⟩,Z3583⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3874,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R (R u90 Z1355 90) u94 94),Z5688,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6742,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2869⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u87 87),Z4722,(R (R (R Z351 u72 72) u79 79) u87 87),(R (R (R Z351 u72 72) u79 79) u87 87)⟩,⟨Z1475,Z6008,Z1475,Z1475⟩,⟨(R u109 Z2315 109),(R Z7064 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3087⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R (R Z5219 u15 15) u22 22) u79 79),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1778,(R Z6272 u16 16),Z1778,Z1778⟩,⟨(R u113 Z2519 113),(R (R Z7366 u16 16) u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3328⟩,⟨⟨(R Z1065 u22 22),(R (R Z5310 u15 15) u79 79),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨(R u70 Z1973 70),Z6506,(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨(R u49 Z2686 49),(R (R Z7740 u64 64) u94 94),(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3652⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z4194 u15 15) u22 22) u79 79),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1390,Z5766,Z1390,Z1390⟩,⟨(R u43 Z2213 43),Z6779,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2916⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R (R Z4938 u84 84) u87 87),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),Z6120,(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,⟨(R u45 Z2332 45),(R Z7259 u94 94),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u63 (R u45 Z3121 45) 63)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5250 u15 15) u79 79),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1849,Z6330,Z1849,Z1849⟩,⟨(R u113 Z2553 113),(R (R Z7387 u16 16) u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3434⟩,⟨⟨(R u24 Z1152 24),(R Z5369 u84 84),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z2028,Z6558,Z2028,Z2028⟩,⟨Z2748,(R (R Z7790 u64 64) u94 94),Z2748,Z2748⟩,Z3721⟩⟩,⟨⟨⟨Z176,(R (R Z4232 u15 15) u79 79),Z176,Z176⟩,⟨Z1411,Z5828,Z1411,Z1411⟩,⟨(R u107 Z2236 107),(R Z6839 u94 94),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z2984⟩,⟨⟨Z512,Z5019,Z512,Z512⟩,⟨(R (R (R Z1622 u79 79) u87 87) u127 127),Z6162,(R (R (R Z1622 u79 79) u87 87) u127 127),(R (R (R Z1622 u79 79) u87 87) u127 127)⟩,⟨Z2435,(R Z7310 u16 16),Z2435,Z2435⟩,Z3205⟩,⟨⟨Z941,(R (R Z5269 u15 15) u79 79),Z941,Z941⟩,⟨Z1875,Z6382,Z1875,Z1875⟩,⟨(R u113 Z2603 113),(R Z7455 u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3521⟩,⟨⟨(R u24 Z1208 24),(R Z5413 u84 84),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R u8 Z2056 8),(R Z6594 u94 94),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2780,(R Z7836 u64 64),Z2780,Z2780⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3847,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1306,(R Z5556 u87 87),Z1306,Z1306⟩,⟨Z2086,Z6680,Z2086,Z2086⟩,Z2841⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z4556,(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1449,Z5978,Z1449,Z1449⟩,⟨(R u107 Z2272 107),Z6872,(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R Z3047 u127 127)⟩,⟨⟨Z602,(R (R (R Z5205 u15 15) u79 79) u84 84),Z602,Z602⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6236 u16 16),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2507 113),(R Z7348 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3310⟩,⟨⟨Z999,(R (R Z5294 u15 15) u79 79),Z999,Z999⟩,⟨(R u109 Z1930 109),Z6432,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2662,(R Z7602 u94 94),Z2662,Z2662⟩,Z3602⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3881,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1360,Z5715,Z1360,Z1360⟩,⟨Z2155,(R Z6765 u16 16),Z2155,Z2155⟩,Z2877⟩,⟨⟨(R u24 (R u8 Z363 8) 24),(R (R (R Z4923 u15 15) u79 79) u87 87),(R u24 (R u8 Z363 8) 24),(R u24 (R u8 Z363 8) 24)⟩,⟨Z1503,Z6016,Z1503,Z1503⟩,⟨(R u109 Z2320 109),(R Z7098 u94 94),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3096⟩,⟨⟨(R u109 Z664 109),(R (R (R Z5225 u15 15) u79 79) u87 87),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1782,(R Z6284 u16 16),Z1782,Z1782⟩,⟨(R u49 Z2525 49),(R Z7371 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3341⟩,⟨⟨Z1077,(R (R Z5325 u22 22) u84 84),Z1077,Z1077⟩,⟨(R u70 Z1984 70),Z6516,(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨(R u49 Z2700 49),(R (R Z7775 u64 64) u94 94),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4205 u15 15) u79 79),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1394,Z5775,Z1394,Z1394⟩,⟨(R u43 Z2223 43),Z6788,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u90 Z488 90),(R Z4949 u84 84),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1572,Z6132,Z1572,Z1572⟩,⟨(R u109 Z2356 109),(R Z7296 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5255 u15 15) u79 79),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1856,Z6350,Z1856,Z1856⟩,⟨(R u113 Z2557 113),(R (R Z7391 u16 16) u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3489⟩,⟨⟨(R u24 Z1156 24),(R Z5376 u84 84),(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨Z2041,(R Z6568 u64 64),Z2041,Z2041⟩,⟨(R Z2760 u22 22),(R (R Z7795 u64 64) u94 94),(R Z2760 u22 22),(R Z2760 u22 22)⟩,Z3756⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z4240 u15 15) u79 79),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1419,Z5839,Z1419,Z1419⟩,⟨(R u107 Z2240 107),(R Z6847 u64 64),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u90 Z2990 90)⟩,⟨⟨(R u107 Z548 107),Z5042,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1626,Z6178,Z1626,Z1626⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R Z7315 u16 16),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,(R Z3209 u94 94)⟩,⟨⟨Z959,(R (R Z5273 u15 15) u79 79),Z959,Z959⟩,⟨Z1879,Z6392,Z1879,Z1879⟩,⟨(R u113 Z2614 113),Z7463,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3545⟩,⟨⟨(R u24 (R u8 Z1220 8) 24),(R Z5445 u22 22),(R u24 (R u8 Z1220 8) 24),(R u24 (R u8 Z1220 8) 24)⟩,⟨Z2060,Z6604,Z2060,Z2060⟩,⟨Z2786,Z7843,Z2786,Z2786⟩,Z3800⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23830 ok23830)
