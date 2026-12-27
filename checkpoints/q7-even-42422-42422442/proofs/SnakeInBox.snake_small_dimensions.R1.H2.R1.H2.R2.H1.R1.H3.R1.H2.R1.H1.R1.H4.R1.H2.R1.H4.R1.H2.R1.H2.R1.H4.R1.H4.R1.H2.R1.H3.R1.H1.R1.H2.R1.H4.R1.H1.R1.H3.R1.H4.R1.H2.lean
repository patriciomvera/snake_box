import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1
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
private def s38764 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211559) (lf 57349) (lf 57349)) (node (lf 1044936279761125512) (lf 1117005970372755534) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1044945627757707400) (lf 9298113876334496874550) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16175145189) (lf 17181696060) (lf 16175145189) (lf 16175145189))) (node (node (lf 110511187370117) (lf 3440993) (lf 110511187370117) (lf 110511187370117)) (node (lf 11289668611578869858322) (lf 8855274908481676066840) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 925769) (lf 9150593972437638709312) (lf 925769) (lf 925769)) (node (lf 7449731119) (lf 6272532573176966791180) (lf 7449731119) (lf 7449731119))) (node (node (lf 10182981044251920580612) (lf 927848735823216664) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 136901614297241) (lf 954865387127341114) (lf 136901614297241) (lf 136901614297241)) (node (lf 14564270233) (lf 1004396184519131144) (lf 14564270233) (lf 14564270233)) (node (lf 16980582645) (lf 8781505941087655018510) (lf 16980582645) (lf 16980582645))) (node (node (lf 120957017735316) (lf 1135014320695902262) (lf 120957017735316) (lf 120957017735316)) (node (lf 1441187619047702584) (lf 1135012667535654958) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1876131) (lf 17181696160) (lf 1876131) (lf 1876131)) (node (lf 210014909153390) (lf 140753058922600) (lf 210014909153390) (lf 210014909153390)))) (node (node (node (lf 1204363) (lf 3309875) (lf 1204363) (lf 1204363)) (node (lf 97318390292645) (lf 1135030264486920288) (lf 97318390292645) (lf 97318390292645)) (node (lf 7315497035) (lf 7600959380553625829434) (lf 7315497035) (lf 7315497035)) (node (lf 16040960235) (lf 6124949611188743929864) (lf 16040960235) (lf 16040960235))) (node (node (lf 7453250302387237781643) (lf 3260781) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12013838485) (lf 9150485864056349065240) (lf 12013838485) (lf 12013838485)) (node (lf 134704470204565) (lf 8265096218100487585864) (lf 134704470204565) (lf 134704470204565)) (node (lf 7584210993) (lf 8560054939110678544396) (lf 7584210993) (lf 7584210993))) (node (node (lf 1237015) (lf 100067102187574) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550665754) (lf 1080973873275338824) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827019) (lf 1004399483322499084) (lf 1827019) (lf 1827019)) (node (lf 16712130803) (lf 801730904363253796) (lf 16712130803) (lf 16712130803))) (node (node (lf 352291) (lf 1116994973108994106) (lf 352291) (lf 352291)) (node (lf 1153027619828400288) (lf 1080977167783411758) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 7315693637) (lf 1071979318001647654) (lf 7315693637) (lf 7315693637)) (node (lf 1157563659344281792) (lf 8781695105466144456742) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 11074084997) (lf 3350935) (lf 11074084997) (lf 11074084997)) (node (lf 26941189349415) (lf 954857689203769368) (lf 26941189349415) (lf 26941189349415)) (node (lf 1062970472097464460) (lf 8265096210403906191418) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 13429734148749317144652) (lf 8559928836122088685576) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 3154239495) (lf 3449251) (lf 3154239495) (lf 3154239495)) (node (lf 93696104730989123407855638) (lf 9298113859841822457880) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1777863) (lf 9150539935839179931724) (lf 1777863) (lf 1777863)) (node (lf 1085498367919587504) (lf 1153051256375050252) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10330573028832560988180) (lf 131952939393136) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 173731159187514) (lf 1080987067414872160) (lf 173731159187514) (lf 173731159187514)) (node (lf 8389369933) (lf 1004396184921784334) (lf 8389369933) (lf 8389369933)) (node (lf 141303956283577) (lf 1071950180540858410) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1368103) (lf 918844288233209928) (lf 1368103) (lf 1368103)) (node (lf 117111478853765) (lf 7600896327959819272246) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892455) (lf 1071972721200316458) (lf 1892455) (lf 1892455)) (node (lf 3178761) (lf 8781695110963702595632) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11208302727) (lf 3375445) (lf 11208302727) (lf 11208302727)) (node (lf 61026049777679) (lf 6863008534118911098904) (lf 61026049777679) (lf 61026049777679)) (node (lf 6510207053) (lf 9298059838636526469184) (lf 6510207053) (lf 6510207053)) (node (lf 130307497500845) (lf 8707655911099364409352) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 106505) (lf 3506559) (lf 106505) (lf 106505)) (node (lf 35737953558553) (lf 136350985551918) (lf 35737953558553) (lf 35737953558553)) (node (lf 8120901717) (lf 9298276019115222040654) (lf 8120901717) (lf 8120901717)) (node (lf 68727329415253) (lf 6494019603950962294798) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 7969822190145161560200) (lf 123158389325870) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 4228309039) (lf 864793387331960878) (lf 4228309039) (lf 4228309039)) (node (lf 141302345441441) (lf 1004407180440879124) (lf 141302345441441) (lf 141302345441441)) (node (lf 16980598971) (lf 882806692772347960) (lf 16980598971) (lf 16980598971))) (node (node (lf 12416508041) (lf 927853686511222860) (lf 12416508041) (lf 12416508041)) (node (lf 4899528773) (lf 8855337975369133785142) (lf 4899528773) (lf 4899528773)) (node (lf 1908841) (lf 1099000916437008432) (lf 1908841) (lf 1908841)) (node (lf 3424537) (lf 1062977062656868412) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 155655) (lf 3162411) (lf 155655) (lf 155655)) (node (lf 32438747488267) (lf 1080980471888609364) (lf 32438747488267) (lf 32438747488267)) (node (lf 1663051) (lf 9150666024534118629430) (lf 1663051) (lf 1663051)) (node (lf 136905372803273) (lf 140752455188542) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1138699) (lf 3162467) (lf 1138699) (lf 1138699)) (node (lf 12550856883) (lf 7527136356769936703512) (lf 12550856883) (lf 12550856883)) (node (lf 942163) (lf 9298276011418640646208) (lf 942163) (lf 942163)) (node (lf 1080995317913796814) (lf 8559928838321111941132) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 10268876947) (lf 1008895936929988632) (lf 10268876947) (lf 10268876947)) (node (lf 1515673) (lf 1135009372222488634) (lf 1515673) (lf 1515673)) (node (lf 761883) (lf 1004407179635572744) (lf 761883) (lf 761883)) (node (lf 139104664461525) (lf 8707908115977032499214) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 4228079639) (lf 918836583665713187) (lf 4228079639) (lf 4228079639)) (node (lf 141300197744825) (lf 1008916274136809518) (lf 141300197744825) (lf 141300197744825)) (node (lf 1990891) (lf 122606552842276) (lf 1990891) (lf 1990891)) (node (lf 1720442135784570942) (lf 140753864228980) (lf 1720442135784570942) (lf 1720442135784570942)))) (node (node (node (lf 7158066364012550996100) (lf 3211577) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130303739125925) (lf 1117024662070427760) (lf 130303739125925) (lf 130303739125925)) (node (lf 7315496973) (lf 9150485882748046737466) (lf 7315496973) (lf 7315496973)) (node (lf 16846282987) (lf 7010393326728413020168) (lf 16846282987) (lf 16846282987))) (node (node (lf 13758472331) (lf 3211631) (lf 13758472331) (lf 13758472331)) (node (lf 16443187365) (lf 8265060162915189489688) (lf 16443187365) (lf 16443187365)) (node (lf 9003002017000365523092) (lf 8855446071655795523656) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7584161841) (lf 7231916387398939181068) (lf 7584161841) (lf 7584161841))) (node (node (lf 188423) (lf 102266124656698) (lf 188423) (lf 188423)) (node (lf 138001528610995) (lf 1008918478260535372) (lf 138001528610995) (lf 138001528610995)) (node (lf 2056403) (lf 950363984375562252) (lf 2056403) (lf 2056403)) (node (lf 16577781943) (lf 1044925284241702948) (lf 16577781943) (lf 16577781943))) (node (node (lf 1400995) (lf 900827140743299136) (lf 1400995) (lf 1400995)) (node (lf 1614019) (lf 1080980466318344238) (lf 1614019) (lf 1614019)) (node (lf 6778560549) (lf 950357389318963242) (lf 6778560549) (lf 6778560549)) (node (lf 9482761497348356702400) (lf 1062942977796046890) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 13221601413) (lf 3522881) (lf 13221601413) (lf 13221601413)) (node (lf 26941189316623) (lf 1135001674298916888) (lf 26941189316623) (lf 26941189316623)) (node (lf 61028197556295) (lf 8855446063959214129210) (lf 61028197556295) (lf 61028197556295)) (node (lf 132507057873069) (lf 792721504474628104) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 113259295359110) (lf 3219847) (lf 113259295359110) (lf 113259295359110)) (node (lf 135802102669491) (lf 9150666008041444212760) (lf 135802102669491) (lf 135802102669491)) (node (lf 2023635) (lf 9298167931624653324364) (lf 2023635) (lf 2023635)) (node (lf 7852679219) (lf 792721504877281294) (lf 7852679219) (lf 7852679219))) (node (node (lf 88520954929289) (lf 136350985551939) (lf 88520954929289) (lf 88520954929289)) (node (lf 4362592315) (lf 1135039059036438640) (lf 4362592315) (lf 4362592315)) (node (lf 1843421) (lf 1004403881503293454) (lf 1843421) (lf 1843421)) (node (lf 9445854497302812229816) (lf 855780696961564720) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10847144912192639614982) (lf 954873077803057219) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 7822338331541218279556) (lf 9150422830154240180278) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7449927751) (lf 140751649718314) (lf 7449927751) (lf 7449927751)) (node (lf 3244301) (lf 1153052358302613552) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13355835527) (lf 3539285) (lf 13355835527) (lf 13355835527)) (node (lf 1450033) (lf 7600878297068635340824) (lf 1450033) (lf 1450033)) (node (lf 647241) (lf 8855355995265201438784) (lf 647241) (lf 647241)) (node (lf 8855504637150434525356) (lf 140746615652360) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1204243) (lf 107212584632344) (lf 1204243) (lf 1204243)) (node (lf 1405158271937331224) (lf 900819992575541302) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 6510288921) (lf 9150666041026793046100) (lf 6510288921) (lf 6510288921)) (node (lf 13724936103172250681444) (lf 6567833601843698991118) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 483355) (lf 864791194952532022) (lf 483355) (lf 483355)) (node (lf 106115691405495) (lf 954865381221548078) (lf 106115691405495) (lf 106115691405495)) (node (lf 1153045214564941984) (lf 140751649538068) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2072701) (lf 104464342564924) (lf 2072701) (lf 2072701))) (node (node (lf 11879620745) (lf 1008918479804039244) (lf 11879620745) (lf 11879620745)) (node (lf 57729259986953) (lf 7822338321638029361206) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282160193960349040712) (lf 1071979318806954034) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3408159) (lf 1099008059235991612) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1138821) (lf 3457327) (lf 1138821) (lf 1138821)) (node (lf 10994736881380117200906) (lf 1135023667417153620) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 99740291179273090748661770) (lf 7527136375461634375738) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9150666052579048063176) (lf 1071984269629177960) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 9597722763) (lf 3342691) (lf 9597722763) (lf 9597722763)) (node (lf 16308986035) (lf 8855301930079440338968) (lf 16308986035) (lf 16308986035)) (node (lf 1990867) (lf 8855355999663247949896) (lf 1990867) (lf 1990867)) (node (lf 131957436235982) (lf 792721504743063564) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1253525) (lf 1080971123154092056) (lf 1253525) (lf 1253525)) (node (lf 16711688377) (lf 954868685662224448) (lf 16711688377) (lf 16711688377)) (node (lf 614427) (lf 140751649439752) (lf 614427) (lf 614427)) (node (lf 9298276040563618513108) (lf 1153052356020912142) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 157234323701774) (lf 927843788759089210) (lf 157234323701774) (lf 157234323701774)) (node (lf 106115288670369) (lf 927853678659469358) (lf 106115288670369) (lf 106115288670369)) (node (lf 1990819) (lf 1004396186532397094) (lf 1990819) (lf 1990819)) (node (lf 141304224686305) (lf 8781695104366632828964) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 4630585349) (lf 3359035) (lf 4630585349) (lf 4630585349)) (node (lf 130304007577741) (lf 1135043458626453624) (lf 130304007577741) (lf 130304007577741)) (node (lf 112713566560397) (lf 8855355991966666555450) (lf 112713566560397) (lf 112713566560397)) (node (lf 15772246187) (lf 1152998479547695112) (lf 15772246187) (lf 15772246187))) (node (node (lf 918828891447050372) (lf 3506547) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 134152768077988) (lf 7822347312344609701912) (lf 134152768077988) (lf 134152768077988)) (node (lf 974931) (lf 9298239987019668127816) (lf 974931) (lf 974931)) (node (lf 141303419363561) (lf 1153018271025725452) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 12282175639) (lf 112163273670732) (lf 12282175639) (lf 12282175639)) (node (lf 1126004372998078634) (lf 954876382243618894) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 2056347) (lf 1062972117002059788) (lf 2056347) (lf 2056347)) (node (lf 66528305946681) (lf 792724804620124198) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 160535408844834) (lf 954868685058244672) (lf 160535408844834) (lf 160535408844834)) (node (lf 46734412161093) (lf 1117015860944044078) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241445) (lf 950363986388828202) (lf 15638241445) (lf 15638241445)) (node (lf 3252619) (lf 8781713122063677227050) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1105927) (lf 3227973) (lf 1105927) (lf 1105927)) (node (lf 61026184060943) (lf 900803493190025240) (lf 61026184060943) (lf 61026184060943)) (node (lf 131405532717199) (lf 9298239979323086733370) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104396091621) (lf 8781388844198808289288) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 113259295359110) (lf 3441021) (lf 113259295359110) (lf 113259295359110)) (node (lf 105015642841255) (lf 102266124582958) (lf 105015642841255) (lf 105015642841255)) (node (lf 1826967) (lf 8855392031758801862734) (lf 1826967) (lf 1826967)) (node (lf 16577896691) (lf 140748226936846) (lf 16577896691) (lf 16577896691))) (node (node (lf 101715094446217) (lf 107214866432046) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362592303) (lf 900819985864507438) (lf 4362592303) (lf 4362592303)) (node (lf 16980353229) (lf 1044957718626762766) (lf 16980353229) (lf 16980353229)) (node (lf 2056315) (lf 1071953479075741744) (lf 2056315) (lf 2056315))) (node (node (lf 127005875298439) (lf 1008916274136809539) (lf 127005875298439) (lf 127005875298439)) (node (lf 1630279) (lf 7600923349557583544374) (lf 1630279) (lf 1630279)) (node (lf 16577798375) (lf 1004403883784994864) (lf 16577798375) (lf 16577798375)) (node (lf 3391763) (lf 1062950674377441336) (lf 3391763) (lf 3391763)))) (node (node (node (lf 1677795333) (lf 3490135) (lf 1677795333) (lf 1677795333)) (node (lf 7583834161) (lf 9150404799263056248856) (lf 7583834161) (lf 7583834161)) (node (lf 6510190665) (lf 8265069192104676802624) (lf 6510190665) (lf 6510190665)) (node (lf 1957999) (lf 8781695088973470040072) (lf 1957999) (lf 1957999))) (node (node (lf 12013707411) (lf 837759151089598488) (lf 12013707411) (lf 12013707411)) (node (lf 1515703) (lf 1008906383632629814) (lf 1515703) (lf 1515703)) (node (lf 15101272277) (lf 9298240000213807661152) (lf 15101272277) (lf 15101272277)) (node (lf 139104933028083) (lf 8560081961807954444302) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12550627475) (lf 927848737836482614) (lf 12550627475) (lf 12550627475)) (node (lf 12886466746) (lf 1135009369000722478) (lf 12886466746) (lf 12886466746)) (node (lf 876647) (lf 122607358967856) (lf 876647) (lf 876647)) (node (lf 14020088513050138345532) (lf 17181179964) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 15637717129) (lf 1117004865827602499) (lf 15637717129) (lf 15637717129)) (node (lf 7047159881) (lf 9298077847537477845046) (lf 7047159881) (lf 7047159881)) (node (lf 136905372803303) (lf 104459175182396) (lf 136905372803303) (lf 136905372803303)) (node (lf 3522847) (lf 8560172060188781084734) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1138823) (lf 3162419) (lf 1138823) (lf 1138823)) (node (lf 837764100167843978) (lf 1080987068958376032) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 15772278987) (lf 8855301948771138011194) (lf 15772278987) (lf 15772278987)) (node (lf 7315742795) (lf 140753462091886) (lf 7315742795) (lf 7315742795))) (node (node (lf 10403045515) (lf 3309929) (lf 10403045515) (lf 10403045515)) (node (lf 8929061901273685835922) (lf 7600959361861928157208) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 102762974726248130400632900) (lf 8265069196502723313736) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7584211053) (lf 8781388846397831544844) (lf 7584211053) (lf 7584211053))) (node (node (lf 1220741) (lf 11543101475) (lf 1220741) (lf 1220741)) (node (lf 34638710399027) (lf 1135012670757371968) (lf 34638710399027) (lf 34638710399027)) (node (lf 1810643) (lf 1004392886252634124) (lf 1810643) (lf 1810643)) (node (lf 8121147447) (lf 140748226986004) (lf 8121147447) (lf 8121147447))) (node (node (lf 123708011454617) (lf 1008913531397734458) (lf 123708011454617) (lf 123708011454617)) (node (lf 869299194036617376) (lf 1117004865827602478) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 7852597349) (lf 1004407181648838694) (lf 7852597349) (lf 7852597349)) (node (lf 141303956250817) (lf 8781442903887011250214) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 4630683653) (lf 3178813) (lf 4630683653) (lf 4630683653)) (node (lf 8707655931444491223180) (lf 864785696656195608) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130306960629901) (lf 8265069188806141919290) (lf 130306960629901) (lf 130306960629901)) (node (lf 68727060930661) (lf 6272532570977943535624) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 385039) (lf 3252619) (lf 385039) (lf 385039)) (node (lf 1499191) (lf 9298086838244058185752) (lf 1499191) (lf 1499191)) (node (lf 974871) (lf 8855365009061525962828) (lf 974871) (lf 974871)) (node (lf 132507057856689) (lf 8707908114877520871436) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1253401) (lf 123156845821987) (lf 1253401) (lf 1253401)) (node (lf 9224227823600260169882) (lf 1008922876307046484) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510321741) (lf 122606285078542) (lf 6510321741) (lf 6510321741)) (node (lf 13872496543862660726840) (lf 792727003643379754) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1351813) (lf 1080971125838446656) (lf 1351813) (lf 1351813)) (node (lf 97926681115943859833552900) (lf 1135043453861691438) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443547845) (lf 1044951123436044330) (lf 16443547845) (lf 16443547845)) (node (lf 3318163) (lf 140749300006960) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4764852231) (lf 3244363) (lf 4764852231) (lf 4764852231)) (node (lf 34637770743823) (lf 1008889885857529880) (lf 34637770743823) (lf 34637770743823)) (node (lf 1071978770998050958) (lf 7822320312737077985344) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 139104396091565) (lf 6494019600652427411464) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 3288457225) (lf 3383707) (lf 3288457225) (lf 3288457225)) (node (lf 9076653869361651925142) (lf 113261241024558) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002143725928598) (lf 9150593980134220103758) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16846315699) (lf 6494001589552452780046) (lf 16846315699) (lf 16846315699))) (node (node (lf 7969714099905612644488) (lf 113262784528430) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 4228341815) (lf 1008906378532012078) (lf 4228341815) (lf 4228341815)) (node (lf 1827023) (lf 1004393986301149204) (lf 1827023) (lf 1827023)) (node (lf 1007723) (lf 855781796473192498) (lf 1007723) (lf 1007723))) (node (node (lf 15637733541) (lf 1117002666804314179) (lf 15637733541) (lf 15637733541)) (node (lf 13490512007) (lf 9298023804341949300790) (lf 13490512007) (lf 13490512007)) (node (lf 16040911015) (lf 1004410480854859824) (lf 16040911015) (lf 16040911015)) (node (lf 3293461) (lf 1062953972912341052) (lf 3293461) (lf 3293461)))) (node (node (node (lf 10268778631) (lf 3539291) (lf 10268778631) (lf 10268778631)) (node (lf 132504104607917) (lf 7527109335172172431384) (lf 132504104607917) (lf 132504104607917)) (node (lf 794701) (lf 8855392024062220468288) (lf 794701) (lf 794701)) (node (lf 62129856700463) (lf 1153055654153191432) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 46730922074131) (lf 900827138058944536) (lf 46730922074131) (lf 46730922074131)) (node (lf 106115288719513) (lf 864793394579767354) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101272265) (lf 1004380791356112904) (lf 15101272265) (lf 15101272265)) (node (lf 16980549875) (lf 8781478919489890746382) (lf 16980549875) (lf 16980549875))) (node (node (lf 10805747853) (lf 1008913531129298998) (lf 10805747853) (lf 10805747853)) (node (lf 35738356260921) (lf 954868679756480558) (lf 35738356260921) (lf 35738356260921)) (node (lf 1892581) (lf 116011228725310) (lf 1892581) (lf 1892581)) (node (lf 1153060609606975708) (lf 1071961175657136190) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 15637880969) (lf 954876383787122766) (lf 15637880969) (lf 15637880969)) (node (lf 119310502109321) (lf 9150512902146787754038) (lf 119310502109321) (lf 119310502109321)) (node (lf 16712016103) (lf 129757338239036) (lf 16712016103) (lf 16712016103)) (node (lf 3260709) (lf 8781713156148537688168) (lf 3260709) (lf 3260709)))))) (node (node (node (node (node (lf 90117) (lf 3227943) (lf 90117) (lf 90117)) (node (lf 1044936280432230536) (lf 1135020368882270286) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 8560262138234951729288) (lf 8855446061760190873654) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136904835899593) (lf 1044957721847988286) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 13490004101) (lf 3490145) (lf 13490004101) (lf 13490004101)) (node (lf 11289920815357227327522) (lf 9150422813661565763608) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 925793) (lf 9298167925027583557696) (lf 925793) (lf 925793)) (node (lf 110620845065368920025317422) (lf 6493893502061884063756) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1243039678052057092) (lf 954852741401444376) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1581241) (lf 1008908582655885370) (lf 1581241) (lf 1581241)) (node (lf 16711884953) (lf 1004399483054063624) (lf 16711884953) (lf 16711884953)) (node (lf 136905641205973) (lf 1153025967741452302) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 120957017735308) (lf 864793393975787578) (lf 120957017735308) (lf 120957017735308)) (node (lf 1441187619047702576) (lf 918844280247222318) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1925351) (lf 950352990869733412) (lf 1925351) (lf 1925351)) (node (lf 210014909153342) (lf 1071986464424575084) (lf 210014909153342) (lf 210014909153342)))) (node (node (node (lf 1335435) (lf 3359031) (lf 1335435) (lf 1335435)) (node (lf 97318390292621) (lf 1117024657037197347) (lf 97318390292621) (lf 97318390292621)) (node (lf 59928551710789) (lf 7822320309438543102010) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846266603) (lf 6272523563778688778248) (lf 16846266603) (lf 16846266603))) (node (node (lf 1155085) (lf 3309933) (lf 1155085) (lf 1155085)) (node (lf 16443138213) (lf 9298059816646293913624) (lf 16443138213) (lf 16443138213)) (node (lf 9003002018649834406084) (lf 8855392028460266979400) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7584194665) (lf 8781415867995595816972) (lf 7584194665) (lf 7584194665))) (node (node (lf 204823) (lf 107214598930486) (lf 204823) (lf 204823)) (node (lf 94905178124558541550600218) (lf 1117002670294368328) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2056415) (lf 1004400582834143244) (lf 2056415) (lf 2056415)) (node (lf 16712130791) (lf 828752502127525924) (lf 16712130791) (lf 16712130791))) (node (node (lf 417827) (lf 1116999922454822970) (lf 417827) (lf 417827)) (node (lf 565315) (lf 1117005965339246638) (lf 565315) (lf 565315)) (node (lf 7315693605) (lf 1099000915765919782) (lf 7315693605) (lf 7315693605)) (node (lf 1157563659344150720) (lf 8781713119864653971494) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 13221568645) (lf 3375425) (lf 13221568645) (lf 13221568645)) (node (lf 26941189349391) (lf 1008900884732313624) (lf 26941189349391) (lf 26941189349391)) (node (lf 8707854107422429315212) (lf 8855392020763685584954) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13429788193594314358860) (lf 8707502788712033533960) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 5301723143) (lf 3506553) (lf 5301723143) (lf 5301723143)) (node (lf 93696104703966975552176150) (lf 8855446045267516456984) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 2023641) (lf 9298113888429124780108) (lf 2023641) (lf 2023641)) (node (lf 1153054011731837104) (lf 8781316789903305113614) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 84628054252196339615170568) (lf 131954482970736) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1564735) (lf 1117015864433901664) (lf 1564735) (lf 1564735)) (node (lf 15101305045) (lf 1004399483456716814) (lf 15101305045) (lf 15101305045)) (node (lf 141303956185273) (lf 140748898172970) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10846928735012479320070) (lf 927851487487967304) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 125908377247941) (lf 7822257256844736544822) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449944167) (lf 1071979318270083114) (lf 7449944167) (lf 7449944167)) (node (lf 3293449) (lf 1153049059767681072) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13355786375) (lf 3391829) (lf 13355786375) (lf 13355786375)) (node (lf 61027123585039) (lf 7084369463003828371480) (lf 61027123585039) (lf 61027123585039)) (node (lf 647245) (lf 7600977398250670227520) (lf 647245) (lf 647245)) (node (lf 139104127393965) (lf 8781442887394336833544) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 401421) (lf 3539327) (lf 401421) (lf 401421)) (node (lf 66524816023607) (lf 138550008840238) (lf 66524816023607) (lf 66524816023607)) (node (lf 5973385241) (lf 8855446078252865290324) (lf 5973385241) (lf 5973385241)) (node (lf 68727597867109) (lf 8560054940210190172174) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1269787) (lf 131954482479150) (lf 1269787) (lf 1269787)) (node (lf 4228309039) (lf 900822184887795758) (lf 4228309039) (lf 4228309039)) (node (lf 1153045214564942040) (lf 1004410478975811604) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 16846315707) (lf 1062950677867495480) (lf 16846315707) (lf 16846315707))) (node (node (lf 15637880999) (lf 954875282128011340) (lf 15637880999) (lf 15637880999)) (node (lf 57729259987013) (lf 9150485880549023481910) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500738633) (lf 140752455073840) (lf 66527500738633) (lf 66527500738633)) (node (lf 3490073) (lf 1071984262045827132) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 155659) (lf 3195179) (lf 155659) (lf 155659)) (node (lf 10994520702000933650442) (lf 1117009266760155220) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 5302231115) (lf 9298239977124063477814) (lf 5302231115) (lf 5302231115)) (node (lf 16712081641) (lf 1062972120760156228) (lf 16712081641) (lf 16712081641))) (node (node (lf 1006739467) (lf 3195235) (lf 1006739467) (lf 1006739467)) (node (lf 12282388627) (lf 7600923333064909127704) (lf 12282388627) (lf 12282388627)) (node (lf 679955) (lf 7600977402648716738632) (lf 679955) (lf 679955)) (node (lf 131957436268774) (lf 8707502790911056789516) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 1220755) (lf 1008889885857701912) (lf 1220755) (lf 1220755)) (node (lf 2039993) (lf 900825490133680192) (lf 2039993) (lf 2039993)) (node (lf 1007699) (lf 1062972116733624328) (lf 1007699) (lf 1007699)) (node (lf 16980549861) (lf 8781695092272004923406) (lf 16980549861) (lf 16980549861))) (node (node (lf 157231907782670) (lf 918836589504331834) (lf 157231907782670) (lf 157231907782670)) (node (lf 106115691323553) (lf 1080973869248479278) (lf 106115691323553) (lf 106115691323553)) (node (lf 1925315) (lf 1004407181514620964) (lf 1925315) (lf 1925315)) (node (lf 141304224751857) (lf 8781442902787499622436) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 1089541) (lf 3227961) (lf 1089541) (lf 1089541)) (node (lf 130303739125901) (lf 1135039058432458864) (lf 130303739125901) (lf 130303739125901)) (node (lf 59928551661581) (lf 9298059835337991585850) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943819) (lf 8559919828922833928200) (lf 16040943819) (lf 16040943819))) (node (node (lf 11610988677) (lf 3285391) (lf 11610988677) (lf 11610988677)) (node (lf 16443187349) (lf 8855355973274968883224) (lf 16443187349) (lf 16443187349)) (node (lf 974937) (lf 9150593976835685220424) (lf 974937) (lf 974937)) (node (lf 132507192107241) (lf 8560081960708442816524) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 450583) (lf 105564660326464) (lf 450583) (lf 450583)) (node (lf 138001528610987) (lf 1080976072298594380) (lf 138001528610987) (lf 138001528610987)) (node (lf 1728667) (lf 1004407179904008204) (lf 1728667) (lf 1728667)) (node (lf 1117028513516142774) (lf 1062939682751217700) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 1466531) (lf 918839888039215168) (lf 1466531) (lf 1466531)) (node (lf 1630403) (lf 1117009263874179118) (lf 1630403) (lf 1630403)) (node (lf 15906709733) (lf 950360687853895722) (lf 15906709733) (lf 15906709733)) (node (lf 3162371) (lf 140748897353770) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11074183301) (lf 3547567) (lf 11074183301) (lf 11074183301)) (node (lf 61026184060967) (lf 819738698689396760) (lf 61026184060967) (lf 61026184060967)) (node (lf 12322920480632667160590) (lf 9150593969139103825978) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 139104127639757) (lf 882793497022201864) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 113259295359110) (lf 3375485) (lf 113259295359110) (lf 113259295359110)) (node (lf 105015777091751) (lf 9298239960631389061144) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728663) (lf 9150666036628746534988) (lf 1728663) (lf 1728663)) (node (lf 7986896947) (lf 828750301896310798) (lf 7986896947) (lf 7986896947))) (node (node (lf 88520954912905) (lf 136352529481848) (lf 88520954912905) (lf 88520954912905)) (node (lf 35738356211759) (lf 1135043457082949752) (lf 35738356211759) (lf 35738356211759)) (node (lf 14832804045) (lf 122605076447246) (lf 14832804045) (lf 14832804045)) (node (lf 9187586568371679461560) (lf 882802294725836848) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 12282290311) (lf 954873085252239432) (lf 12282290311) (lf 12282290311)) (node (lf 8412634141899923931268) (lf 9297996782744185028662) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449927719) (lf 140752455024682) (lf 7449927719) (lf 7449927719)) (node (lf 3293453) (lf 1062947375842558002) (lf 3293453) (lf 3293453)))) (node (node (node (lf 7305658333200028598407) (lf 3359063) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 4362477615) (lf 7822239225953552613400) (lf 4362477615) (lf 4362477615)) (node (lf 7584096335) (lf 9150503900445091135552) (lf 7584096335) (lf 7584096335)) (node (lf 9298240007368015970476) (lf 7231979435594699227144) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 3422724115) (lf 819744752580083736) (lf 3422724115) (lf 3422724115)) (node (lf 1405189058732695606) (lf 918834391085056054) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 8120901705) (lf 9298239993616737894484) (lf 8120901705) (lf 8120901705)) (node (lf 13724918087124272316500) (lf 792711603769704462) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1269907) (lf 918841538581725238) (lf 1269907) (lf 1269907)) (node (lf 105565935583414) (lf 1008908577555300398) (lf 105565935583414) (lf 105565935583414)) (node (lf 843877) (lf 122606553661476) (lf 843877) (lf 843877)) (node (lf 68727329366077) (lf 107762877497404) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 15637815461) (lf 1080976073842098252) (lf 15637815461) (lf 15637815461)) (node (lf 7047028805) (lf 8265060179407863906358) (lf 7047028805) (lf 7047028805)) (node (lf 13282196222757368004680) (lf 122607895019576) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3440927) (lf 140753326932028) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1204357) (lf 3178801) (lf 1204357) (lf 1204357)) (node (lf 102815948431499) (lf 1080987063388209187) (lf 102815948431499) (lf 102815948431499)) (node (lf 13893214411) (lf 7600923351756606799930) (lf 13893214411) (lf 13893214411)) (node (lf 1925227) (lf 1099005867393450088) (lf 1925227) (lf 1925227))) (node (node (lf 10403029131) (lf 3178857) (lf 10403029131) (lf 10403029131)) (node (lf 16308920467) (lf 9150449835259330035736) (lf 16308920467) (lf 16308920467)) (node (lf 1728659) (lf 9150503904843137646664) (lf 1728659) (lf 1728659)) (node (lf 131407344877774) (lf 855771899526365196) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 14295441557) (lf 1116999920173121560) (lf 14295441557) (lf 14295441557)) (node (lf 136902151184537) (lf 1008911881190768704) (lf 136902151184537) (lf 136902151184537)) (node (lf 1007643) (lf 1004380791624548364) (lf 1007643) (lf 1007643)) (node (lf 2023543) (lf 1153055654555844622) (lf 2023543) (lf 2023543))) (node (node (lf 12953329817) (lf 927848738104918074) (lf 12953329817) (lf 12953329817)) (node (lf 141300197695665) (lf 954875276826345518) (lf 141300197695665) (lf 141300197695665)) (node (lf 8929278100447367282850) (lf 1004399485067329574) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 141304224686273) (lf 8781713118765142343716) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 2483134469) (lf 3391803) (lf 2483134469) (lf 2483134469)) (node (lf 130303739076749) (lf 94568200912920) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886871693) (lf 9150503897146556252218) (lf 130305886871693) (lf 130305886871693)) (node (lf 9224444023324234301610) (lf 720654014831771656) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1171471) (lf 3178869) (lf 1171471) (lf 1171471)) (node (lf 134152768077972) (lf 8265069170114444247064) (lf 134152768077972) (lf 134152768077972)) (node (lf 679959) (lf 9298276015816687157320) (lf 679959) (lf 679959)) (node (lf 132507192074417) (lf 1062926485121630220) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12282159251) (lf 113262785298510) (lf 12282159251) (lf 12282159251)) (node (lf 1126004372998078618) (lf 1008919577772163150) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9224371956932425629850) (lf 1071979316256817164) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 13872496543863466164312) (lf 882796797167697958) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1315106069256880132) (lf 954870336271843392) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 46734412128261) (lf 1135030259721961518) (lf 46734412128261) (lf 46734412128261)) (node (lf 16443613413) (lf 1004407181917274154) (lf 16443613413) (lf 16443613413)) (node (lf 3260675) (lf 8707691961886615994416) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1006706695) (lf 3260741) (lf 1006706695) (lf 1006706695)) (node (lf 34637770743847) (lf 918817891967942680) (lf 34637770743847) (lf 34637770743847)) (node (lf 131405532684431) (lf 9298276008120105762874) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507057823949) (lf 1153011673687425032) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1006739465) (lf 3506557) (lf 1006739465) (lf 1006739465)) (node (lf 105015642742935) (lf 105564659515438) (lf 105015642742935) (lf 105015642742935)) (node (lf 2023623) (lf 9150539936938691559502) (lf 2023623) (lf 2023623)) (node (lf 16846332147) (lf 6493992582353198022670) (lf 16846332147) (lf 16846332147))) (node (node (lf 119307280490633) (lf 107215269134382) (lf 119307280490633) (lf 119307280490633)) (node (lf 4362592303) (lf 918834384642424878) (lf 4362592303) (lf 4362592303)) (node (lf 1810637) (lf 1062972117136277518) (lf 1810637) (lf 1810637)) (node (lf 1024123) (lf 140749300826160) (lf 1024123) (lf 1024123))) (node (node (lf 1035927981061849222) (lf 1008916280780783688) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5302198343) (lf 7822284278442500816950) (lf 5302198343) (lf 5302198343)) (node (lf 15638257863) (lf 122607358148656) (lf 15638257863) (lf 15638257863)) (node (lf 3178773) (lf 140749836877880) (lf 3178773) (lf 3178773)))) (node (node (node (lf 40133852209157) (lf 3539287) (lf 40133852209157) (lf 40133852209157)) (node (lf 1369155863667154990) (lf 9297978751853001097240) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 7583932489) (lf 8855365002464456196160) (lf 7583932489) (lf 7583932489)) (node (lf 7584211051) (lf 1153049057083326472) (lf 7584211051) (lf 7584211051))) (node (node (lf 12013723795) (lf 837753098071392280) (lf 12013723795) (lf 12013723795)) (node (lf 12416639129) (lf 1080963977670688822) (lf 12416639129) (lf 12416639129)) (node (lf 14564368585) (lf 9298276029010826690656) (lf 14564368585) (lf 14564368585)) (node (lf 136905641320661) (lf 8707655914397899292686) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 12550627467) (lf 954863187500105782) (lf 12550627467) (lf 12550627467)) (node (lf 12886466742) (lf 900825483422728238) (lf 12886466742) (lf 12886466742)) (node (lf 942183) (lf 122607895838776) (lf 942183) (lf 942183)) (node (lf 141304224719085) (lf 882809991307231294) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12416589961) (lf 1117004870861127756) (lf 12416589961) (lf 12416589961)) (node (lf 7047028745) (lf 7822347328837284118582) (lf 7047028745) (lf 7047028745)) (node (lf 132506789404873) (lf 116011227922492) (lf 132506789404873) (lf 132506789404873)) (node (lf 3178789) (lf 1153029269497610302) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1204359) (lf 3195187) (lf 1204359) (lf 1204359)) (node (lf 1053944578930204834) (lf 1117015863829921888) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 13893197963) (lf 9150449853951027707962) (lf 13893197963) (lf 13893197963)) (node (lf 7315742763) (lf 5239505895649074839560) (lf 7315742763) (lf 7315742763))) (node (node (lf 11476787339) (lf 3342697) (lf 11476787339) (lf 11476787339)) (node (lf 12416606373) (lf 7822320290746845429784) (lf 12416606373) (lf 12416606373)) (node (lf 102762089264516544363790356) (lf 8855365006862502707272) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129856946225) (lf 1153011673955860492) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 14295408773) (lf 11544059950) (lf 14295408773) (lf 14295408773)) (node (lf 34638710399019) (lf 918844286689706056) (lf 34638710399019) (lf 34638710399019)) (node (lf 1810635) (lf 1004393985764278284) (lf 1810635) (lf 1810635)) (node (lf 974963) (lf 1062930883168141332) (lf 974963) (lf 974963))) (node (node (lf 123158188531864) (lf 1080966172666970147) (lf 123158188531864) (lf 123158188531864)) (node (lf 1153027620231119024) (lf 1135019264605519918) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7047258181) (lf 1004410480183771174) (lf 7047258181) (lf 7047258181)) (node (lf 141303956119745) (lf 1062940778772791334) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 4630814725) (lf 3195197) (lf 4630814725) (lf 4630814725)) (node (lf 1062946280693907596) (lf 900814493675225112) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1062970472097464516) (lf 8855364999165921312826) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 68727060930637) (lf 6493893499862860808200) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 647183) (lf 3375481) (lf 647183) (lf 647183)) (node (lf 34638441930803) (lf 8265096191712208519192) (lf 34638441930803) (lf 34638441930803)) (node (lf 12618104419557378146326) (lf 9150512914241415659596) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 141303419347121) (lf 8781695091172493295628) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 31337759285257) (lf 123156846370912) (lf 31337759285257) (lf 31337759285257)) (node (lf 68723839311931) (lf 1080980470345105492) (lf 68723839311931) (lf 68723839311931)) (node (lf 8389402717) (lf 1004392886386851854) (lf 8389402717) (lf 8389402717)) (node (lf 141303956300021) (lf 801734202898137130) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 1876133) (lf 1116999922857476160) (lf 1876133) (lf 1876133)) (node (lf 117111747322053) (lf 7084387493895012302902) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443547813) (lf 1044957720505810986) (lf 16443547813) (lf 16443547813)) (node (lf 3326211) (lf 1153025970023153712) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4765048839) (lf 3293515) (lf 4765048839) (lf 4765048839)) (node (lf 61027123585067) (lf 1080947480969199640) (lf 61027123585067) (lf 61027123585067)) (node (lf 1071978770998018190) (lf 8265042170506912530496) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 132507057627309) (lf 8781415865796572561416) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 122889) (lf 3408255) (lf 122889) (lf 122889)) (node (lf 9076626847213796245654) (lf 116559775957038) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1777753) (lf 9298167932724164952142) (lf 1777753) (lf 1777753)) (node (lf 9224480056519836713138) (lf 8560036925811680657422) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7969822190145161576596) (lf 116561319460910) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 4228341807) (lf 1080963973643681838) (lf 4228341807) (lf 4228341807)) (node (lf 1843297) (lf 950352989795991572) (lf 1843297) (lf 1843297)) (node (lf 1007675) (lf 140749435043890) (lf 1007675) (lf 1007675))) (node (node (lf 12416589991) (lf 1117002671837872200) (lf 12416589991) (lf 12416589991)) (node (lf 15503843527) (lf 7527172402059630149686) (lf 15503843527) (lf 15503843527)) (node (lf 16577781927) (lf 1062972119417978928) (lf 16577781927) (lf 16577781927)) (node (lf 3326229) (lf 140750239547452) (lf 3326229) (lf 3326229)))) (node (node (node (lf 110511187370119) (lf 3318163) (lf 110511187370119) (lf 110511187370119)) (node (lf 16174817457) (lf 7600896311467144855576) (lf 16174817457) (lf 16174817457)) (node (lf 925773) (lf 9150539929242110165056) (lf 925773) (lf 925773)) (node (lf 7449960527) (lf 720654015100207116) (lf 7449960527) (lf 7449960527))) (node (node (lf 46730922074117) (lf 918823944382414872) (lf 46730922074117) (lf 46730922074117)) (node (lf 136902151184567) (lf 900822191598796858) (lf 136902151184567) (lf 136902151184567)) (node (lf 16711950553) (lf 1004384089891045384) (lf 16711950553) (lf 16711950553)) (node (lf 16443662549) (lf 1062927584633257998) (lf 16443662549) (lf 16443662549))) (node (node (lf 14832378005) (lf 1080963977066709046) (lf 14832378005) (lf 14832378005)) (node (lf 35738356260913) (lf 1008911876090232878) (lf 35738356260913) (lf 35738356260913)) (node (lf 1925349) (lf 122608298491966) (lf 1925349) (lf 1925349)) (node (lf 1153060609606910172) (lf 140750240350270) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 828759099600830600) (lf 1008919579315667022) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 128106595131529) (lf 8265096208204882935862) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257865) (lf 130856849883196) (lf 15638257865) (lf 15638257865)) (node (lf 3309861) (lf 1153051262549065832) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 155653) (lf 3309863) (lf 155653) (lf 155653)) (node (lf 1044936280432214152) (lf 1008922877850550356) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1044953874296258696) (lf 9150593966940080570422) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16712016101) (lf 1071979319612260414) (lf 16712016101) (lf 16712016101))) (node (node (lf 13490135177) (lf 3514795) (lf 13490135177) (lf 13490135177)) (node (lf 11289920813158002606098) (lf 9297996766251510611992) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1728595) (lf 9150666030031676768320) (lf 1728595) (lf 1728595)) (node (lf 132507192090831) (lf 639588116927201292) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1243039678253408260) (lf 954870333587488792) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 12953526425) (lf 1080966176693944378) (lf 12953526425) (lf 12953526425)) (node (lf 9150593986187708924056) (lf 1004403881100640264) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 16712114405) (lf 9002893891570336563214) (lf 16712114405) (lf 16712114405))) (node (node (lf 120956615032972) (lf 878307492936286266) (lf 120956615032972) (lf 120956615032972)) (node (lf 1441187619047669808) (lf 927851479636181038) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1990887) (lf 1004396186398179364) (lf 1990887) (lf 1990887)) (node (lf 210014909087806) (lf 1099008062188847212) (lf 210014909087806) (lf 210014909087806)))) (node (node (node (lf 1597579) (lf 3424567) (lf 1597579) (lf 1597579)) (node (lf 130304007577771) (lf 1117024659922944112) (lf 130304007577771) (lf 130304007577771)) (node (lf 7315497029) (lf 8265042167208377647162) (lf 7315497029) (lf 7315497029)) (node (lf 15906726091) (lf 6493884492663606050824) (lf 15906726091) (lf 15906726091))) (node (node (lf 1207006482449645572) (lf 3342701) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 16443138197) (lf 7600977376260437671960) (lf 16443138197) (lf 16443138197)) (node (lf 8117540287063797563540) (lf 9150539933640156676168) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 62129722695729) (lf 1153014972490792972) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 3691192343) (lf 102266124582947) (lf 3691192343) (lf 3691192343)) (node (lf 94905178124557991190806554) (lf 1135017068803883080) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1826971) (lf 1004403881369075724) (lf 1826971) (lf 1826971)) (node (lf 16712130743) (lf 90170691387428) (lf 16712130743) (lf 16712130743))) (node (node (lf 1351843) (lf 1135009371618508858) (lf 1351843) (lf 1351843)) (node (lf 581699) (lf 1135020364117164078) (lf 581699) (lf 581699)) (node (lf 7852564549) (lf 950356289807319082) (lf 7852564549) (lf 7852564549)) (node (lf 1157563658807279808) (lf 8560081977201117233194) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 10000375941) (lf 3440961) (lf 10000375941) (lf 10000375941)) (node (lf 61026184060971) (lf 1080958478770372632) (lf 61026184060971) (lf 61026184060971)) (node (lf 1062970472097415308) (lf 9150539925943575281722) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 139104396091627) (lf 8781289765007005958152) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5301985295) (lf 3539321) (lf 5301985295) (lf 5301985295)) (node (lf 93696104730989123407757334) (lf 9150593950447406153752) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1777815) (lf 8855446073854818779212) (lf 1777815) (lf 1777815)) (node (lf 1153054011731804336) (lf 747685508603494414) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 10330573028832560988168) (lf 136350985551907) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 35738356244527) (lf 1135030262943416416) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101305037) (lf 1004400582968360974) (lf 15101305037) (lf 15101305037)) (node (lf 9445854497302812360920) (lf 828759099197292592) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10847144912193109418018) (lf 954873077803057187) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 117111747289221) (lf 8264979114614571089974) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047274567) (lf 1098994318964588586) (lf 7047274567) (lf 7047274567)) (node (lf 3326217) (lf 8781713125362212110384) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10134610055) (lf 3424597) (lf 10134610055) (lf 10134610055)) (node (lf 91277957943850287122169870) (lf 7379517368183718068248) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 6510207049) (lf 7822338327135587500096) (lf 6510207049) (lf 6510207049)) (node (lf 9298240007368016167116) (lf 1153018270757289992) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 401417) (lf 94568939978776) (lf 401417) (lf 401417)) (node (lf 66524279136281) (lf 837769597792239670) (lf 66524279136281) (lf 66524279136281)) (node (lf 6510288969) (lf 9150593983432754987092) (lf 6510288969) (lf 6510288969)) (node (lf 68727597867093) (lf 8707628892800135020558) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 221203) (lf 136352529055790) (lf 221203) (lf 221203)) (node (lf 516151) (lf 918836583665713198) (lf 516151) (lf 516151)) (node (lf 1013431976714764448) (lf 1044957719029415956) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 16846250171) (lf 1098979474886524984) (lf 16846250171) (lf 16846250171))) (node (node (lf 15637733513) (lf 954875284275494988) (lf 15637733513) (lf 15637733513)) (node (lf 40136939708425) (lf 9298059833138968330294) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642313) (lf 950363986925699122) (lf 66528037642313) (lf 66528037642313)) (node (lf 3522841) (lf 140753058463804) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244331) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10994736881380318601250) (lf 1117009268907638868) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 7181279307) (lf 9298276005921082507318) (lf 7181279307) (lf 7181279307)) (node (lf 16175145161) (lf 1099000917779185732) (lf 16175145161) (lf 16175145161))) (node (node (lf 2885787659) (lf 3260771) (lf 2885787659) (lf 2885787659)) (node (lf 16308953267) (lf 7822284261949826400280) (lf 16308953267) (lf 16308953267)) (node (lf 1745107) (lf 7822338331533634011208) (lf 1745107) (lf 1745107)) (node (lf 1080995317913796814) (lf 8781289767206029213708) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 14295408787) (lf 1008913529116033048) (lf 14295408787) (lf 14295408787)) (node (lf 16711622809) (lf 918839888643194944) (lf 16711622809) (lf 16711622809)) (node (lf 679963) (lf 1071979315988381704) (lf 679963) (lf 679963)) (node (lf 16980549845) (lf 8781713106670514438158) (lf 16980549845) (lf 16980549845))) (node (node (lf 157234323734550) (lf 918836583665786938) (lf 157234323734550) (lf 157234323734550)) (node (lf 141300197744817) (lf 1117002666804314158) (lf 141300197744817) (lf 141300197744817)) (node (lf 1925283) (lf 140752454975524) (lf 1925283) (lf 1925283)) (node (lf 141304224751841) (lf 1062939679261163556) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 1409359877) (lf 3277113) (lf 1409359877) (lf 1409359877)) (node (lf 97318390243469) (lf 1135039060579942512) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827939107644646129676) (lf 7822338323837052616762) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040943787) (lf 8707493781512778776584) (lf 16040943787) (lf 16040943787))) (node (node (lf 13758472325) (lf 3342703) (lf 13758472325) (lf 13758472325)) (node (lf 16443023509) (lf 9150503878454858579992) (lf 16443023509) (lf 16443023509)) (node (lf 729111) (lf 9298167929425630068808) (lf 729111) (lf 729111)) (node (lf 141303419363565) (lf 8707655913298387664908) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10268893331) (lf 107215270019136) (lf 10268893331) (lf 10268893331)) (node (lf 138001260109995) (lf 1117004869317623884) (lf 138001260109995) (lf 138001260109995)) (node (lf 2056395) (lf 1004410478438940684) (lf 2056395) (lf 2056395)) (node (lf 2039929) (lf 140748495519780) (lf 2039929) (lf 2039929))) (node (node (lf 1351717) (lf 918841539252813888) (lf 1351717) (lf 1351717)) (node (lf 1663171) (lf 1135023662652096558) (lf 1663171) (lf 1663171)) (node (lf 16443580645) (lf 1004403883382341674) (lf 16443580645) (lf 16443580645)) (node (lf 3187075) (lf 8707908131370195288106) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221666949) (lf 3178821) (lf 13221666949) (lf 13221666949)) (node (lf 34637904994319) (lf 837753097467314200) (lf 34637904994319) (lf 34637904994319)) (node (lf 131405532717255) (lf 9298167921729048674362) (lf 131405532717255) (lf 131405532717255)) (node (lf 139104127639725) (lf 1062937482117349384) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 13825597578) (lf 3391869) (lf 13825597578) (lf 13825597578)) (node (lf 105015777091735) (lf 9298275989428408090648) (lf 105015777091735) (lf 105015777091735)) (node (lf 1827015) (lf 9298239989218691383372) (lf 1827015) (lf 1827015)) (node (lf 8255332403) (lf 882793497424855054) (lf 8255332403) (lf 8255332403))) (node (node (lf 101715631349909) (lf 138550009159804) (lf 101715631349909) (lf 101715631349909)) (node (lf 4362592311) (lf 837769590141796398) (lf 4362592311) (lf 4362592311)) (node (lf 16980353237) (lf 1004407180038225934) (lf 16980353237) (lf 16980353237)) (node (lf 9445854497302006923448) (lf 1044931881311469616) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 15503646887) (lf 1008916274136809507) (lf 15503646887) (lf 15503646887)) (node (lf 8412670170696942895236) (lf 7379562420672666271798) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6912794663) (lf 1004400585250062384) (lf 6912794663) (lf 6912794663)) (node (lf 3375377) (lf 140749434224690) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1122313) (lf 3408215) (lf 1122313) (lf 1122313)) (node (lf 62126769446959) (lf 8264961083723387158552) (lf 62126769446959) (lf 62126769446959)) (node (lf 794703) (lf 9298077853035035983936) (lf 794703) (lf 794703)) (node (lf 9298226494919463764140) (lf 8560145008904202862600) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 3422740499) (lf 878301993096364056) (lf 3422740499) (lf 3422740499)) (node (lf 1405189058732695576) (lf 927841590339813430) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 5973286937) (lf 9298276022413756923988) (lf 5973286937) (lf 5973286937)) (node (lf 13724936101522781798484) (lf 7010555459613533536270) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1269899) (lf 927841584031383587) (lf 1269899) (lf 1269899)) (node (lf 105565935583414) (lf 1080966172666970158) (lf 105565935583414) (lf 105565935583414)) (node (lf 876645) (lf 116009886548010) (lf 876645) (lf 876645)) (node (lf 14020088513050675347548) (lf 129753110380604) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 12416491657) (lf 1117004865827602467) (lf 12416491657) (lf 12416491657)) (node (lf 4899512329) (lf 8855355989767643299894) (lf 4899512329) (lf 4899512329)) (node (lf 13282196226605860044872) (lf 1004407182856798264) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3473695) (lf 140753461166140) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1335429) (lf 3211569) (lf 1335429) (lf 1335429)) (node (lf 129205167038635) (lf 1080987066810892384) (lf 129205167038635) (lf 129205167038635)) (node (lf 15772262603) (lf 7822284280641524072506) (lf 15772262603) (lf 15772262603)) (node (lf 7449976939) (lf 1071986468652433516) (lf 7449976939) (lf 7449976939))) (node (node (lf 11476770955) (lf 3211625) (lf 11476770955) (lf 11476770955)) (node (lf 133603213631667) (lf 9298023787849274884120) (lf 133603213631667) (lf 133603213631667)) (node (lf 1744981) (lf 9298077857433082495048) (lf 1744981) (lf 1744981)) (node (lf 1974385) (lf 140748226920460) (lf 1974385) (lf 1974385))) (node (node (lf 10268876933) (lf 1134996726496591896) (lf 10268876933) (lf 10268876933)) (node (lf 16711622809) (lf 1080969475228827712) (lf 16711622809) (lf 16711622809)) (node (lf 12765696388744587329562) (lf 1004384090159480844) (lf 12765696388744587329562) (lf 12765696388744587329562)) (node (lf 8121147507) (lf 87970862825492) (lf 8121147507) (lf 8121147507))) (node (node (lf 15100813465) (lf 1008908577555300387) (lf 15100813465) (lf 15100813465)) (node (lf 141300197695649) (lf 1008918473160097838) (lf 141300197695649) (lf 141300197695649)) (node (lf 1876069) (lf 1004400584578973734) (lf 1876069) (lf 1876069)) (node (lf 141304224555201) (lf 6494019617145101828134) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 4630618117) (lf 3506491) (lf 4630618117) (lf 4630618117)) (node (lf 792728653582860428) (lf 819749700382408728) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 130306960629957) (lf 9298077849736501100602) (lf 130306960629957) (lf 130306960629957)) (node (lf 1941613) (lf 6051171642093026263048) (lf 1941613) (lf 1941613))) (node (node (lf 122891) (lf 3277173) (lf 122891) (lf 122891)) (node (lf 134152365310100) (lf 8855364980474223640600) (lf 134152365310100) (lf 134152365310100)) (node (lf 974919) (lf 7822347340931912024140) (lf 974919) (lf 974919)) (node (lf 141303419363505) (lf 140746884087820) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 12282159239) (lf 116559776604244) (lf 12282159239) (lf 12282159239)) (node (lf 1126004372998013082) (lf 1080977171810222158) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1810525) (lf 1099000914021089292) (lf 1810525) (lf 1810525)) (node (lf 13872496543863466033208) (lf 1071947981517602854) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1315106069256880132) (lf 1008911880586788928) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 97926681079912863791333380) (lf 1117024657037197358) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676933) (lf 950367284923760682) (lf 15906676933) (lf 15906676933)) (node (lf 3285391) (lf 855780690384879664) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2617319431) (lf 3293509) (lf 2617319431) (lf 2617319431)) (node (lf 25841409253391) (lf 927825091356901400) (lf 25841409253391) (lf 25841409253391)) (node (lf 1071978770998051014) (lf 7527172407557188288576) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 132507057823917) (lf 6272640657369000624136) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 3288457229) (lf 3539325) (lf 3288457229) (lf 3288457229)) (node (lf 7010591510958326464662) (lf 109962706092078) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1630359) (lf 9298113889528636407886) (lf 1630359) (lf 1630359)) (node (lf 16443662515) (lf 8560027918612425900046) (lf 16443662515) (lf 16443662515))) (node (node (lf 101715631349897) (lf 109962102112302) (lf 101715631349897) (lf 101715631349897)) (node (lf 532543) (lf 927841584031383598) (lf 532543) (lf 532543)) (node (lf 2072797) (lf 1071979316391034894) (lf 2072797) (lf 2072797)) (node (lf 8389615675) (lf 828760198708920370) (lf 8389615675) (lf 8389615675))) (node (node (lf 11879637157) (lf 1117002666804314147) (lf 11879637157) (lf 11879637157)) (node (lf 13893181639) (lf 8265006136212335362102) (lf 13893181639) (lf 13893181639)) (node (lf 15638257831) (lf 1004407182319927344) (lf 15638257831) (lf 15638257831)) (node (lf 3227925) (lf 1153025970560024632) (lf 3227925) (lf 3227925)))) (node (node (node (lf 4899151881) (lf 3359067) (lf 4899151881) (lf 4899151881)) (node (lf 12953460909) (lf 7084387477402337886232) (lf 12953460909) (lf 12953460909)) (node (lf 630857) (lf 9150512907644345892928) (lf 630857) (lf 630857)) (node (lf 7584211023) (lf 8781713103371979554824) (lf 7584211023) (lf 7584211023))) (node (node (lf 7748434236364146507923) (lf 864780748853870616) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16711622839) (lf 1116992774689718326) (lf 16711622839) (lf 16711622839)) (node (lf 16711885013) (lf 9298276037806919712880) (lf 16711885013) (lf 16711885013)) (node (lf 16712114419) (lf 8781442890692871716878) (lf 16712114419) (lf 16712114419))) (node (node (lf 10805797013) (lf 954870335600754742) (lf 10805797013) (lf 10805797013)) (node (lf 12819316918) (lf 918839882200645678) (lf 12819316918) (lf 12819316918)) (node (lf 942187) (lf 10738098236) (lf 942187) (lf 942187)) (node (lf 9445872513900345131228) (lf 1044939577892864062) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 15637881009) (lf 1135019267223158860) (lf 15637881009) (lf 15637881009)) (node (lf 110514274869385) (lf 8265069186607118663734) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175145191) (lf 122608297689148) (lf 16175145191) (lf 16175145191)) (node (lf 3195173) (lf 1153051259730493502) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1335431) (lf 3227955) (lf 1335431) (lf 1335431)) (node (lf 1053936882281627786) (lf 1117015865977405536) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8634004080183119200394) (lf 9298023806540972556346) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449960523) (lf 720652915320127496) (lf 7449960523) (lf 7449960523))) (node (node (lf 13624270987) (lf 3178861) (lf 13624270987) (lf 13624270987)) (node (lf 12416606357) (lf 8265042148516679974936) (lf 12416606357) (lf 12416606357)) (node (lf 102762974726248130400632852) (lf 9150512912042392404040) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7584211049) (lf 8560036924712169029644) (lf 7584211049) (lf 7584211049))) (node (node (lf 1745045) (lf 13087637550) (lf 1745045) (lf 1745045)) (node (lf 33539064487979) (lf 954873083708735560) (lf 33539064487979) (lf 33539064487979)) (node (lf 2056413) (lf 950352989259120652) (lf 2056413) (lf 2056413)) (node (lf 974951) (lf 140747420958740) (lf 974951) (lf 974951))) (node (node (lf 303139) (lf 1080966172667043898) (lf 303139) (lf 303139)) (node (lf 1153027620231119008) (lf 954876376337989678) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7047258149) (lf 1044957720237375526) (lf 7047258149) (lf 7047258149)) (node (lf 141303419248833) (lf 140748628918310) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 9463472261) (lf 3244349) (lf 9463472261) (lf 9463472261)) (node (lf 1062944631225090188) (lf 918828892184739864) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 990904631520952460) (lf 9150512904345811009594) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 68726792429645) (lf 639585917903945736) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 5301985295) (lf 3408249) (lf 5301985295) (lf 5301985295)) (node (lf 31339772796967) (lf 8855392002071987912728) (lf 31339772796967) (lf 31339772796967)) (node (lf 1777875) (lf 8265096220299510841420) (lf 1777875) (lf 1777875)) (node (lf 141303419314353) (lf 1153049057351761932) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10330428896601853558792) (lf 123156845822019) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 173727132655674) (lf 1117009267364134996) (lf 173727132655674) (lf 173727132655674)) (node (lf 6241820749) (lf 1004393985898496014) (lf 6241820749) (lf 6241820749)) (node (lf 141303956283625) (lf 93469226270762) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 11611185285) (lf 1135012670153392192) (lf 11611185285) (lf 11611185285)) (node (lf 125907840344261) (lf 7379535399074901999670) (lf 125907840344261) (lf 125907840344261)) (node (lf 15369543845) (lf 1062965521945559082) (lf 15369543845) (lf 15369543845)) (node (lf 3350935) (lf 8781532981377116962864) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9597689991) (lf 3391821) (lf 9597689991) (lf 9597689991)) (node (lf 61026049810447) (lf 1116976278525034520) (lf 61026049810447) (lf 61026049810447)) (node (lf 8781650092016033906830) (lf 8855337980866691924032) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104127590605) (lf 1153014972222357512) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 401423) (lf 3441023) (lf 401423) (lf 401423)) (node (lf 9076653869361651826838) (lf 123156845821998) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510288981) (lf 9150666037728258162766) (lf 6510288981) (lf 6510288981)) (node (lf 2007157) (lf 8707610878401625505806) (lf 2007157) (lf 2007157))) (node (node (lf 7969822186296669536392) (lf 123151745138723) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 4228341807) (lf 1116992771199516718) (lf 4228341807) (lf 4228341807)) (node (lf 193520556802136) (lf 1004396185324437524) (lf 193520556802136) (lf 193520556802136)) (node (lf 16980599027) (lf 101165807665208) (lf 16980599027) (lf 16980599027))) (node (node (lf 11879637129) (lf 1135017068199903304) (lf 11879637129) (lf 11879637129)) (node (lf 13893165191) (lf 7600959378354602573878) (lf 13893165191) (lf 13893165191)) (node (lf 15503777959) (lf 1071972721602969648) (lf 15503777959) (lf 15503777959)) (node (lf 3375385) (lf 1062957271447273532) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13490004103) (lf 3375457) (lf 13490004103) (lf 13490004103)) (node (lf 131954281685164) (lf 7822257240352062128152) (lf 131954281685164) (lf 131954281685164)) (node (lf 7584096329) (lf 9298113881832055013440) (lf 7584096329) (lf 7584096329)) (node (lf 7449960495) (lf 6051171644292049518604) (lf 7449960495) (lf 7449960495))) (node (node (lf 1243006692703223812) (lf 918841536568459288) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 12416639129) (lf 918836590108311610) (lf 12416639129) (lf 12416639129)) (node (lf 15101272217) (lf 1004393985495842824) (lf 15101272217) (lf 15101272217)) (node (lf 139104933028069) (lf 1071934784022216718) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14832377997) (lf 1080971125167358006) (lf 14832377997) (lf 14832377997)) (node (lf 35738356228145) (lf 1080969471201902638) (lf 35738356228145) (lf 35738356228145)) (node (lf 1990885) (lf 130856850292846) (lf 1990885) (lf 1990885)) (node (lf 1139548161054703836) (lf 140750643003460) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1044936280432230564) (lf 1080977173353726030) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1044953874296258756) (lf 8855392018564662329398) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 136905372803301) (lf 17180549180) (lf 136905372803301) (lf 136905372803301)) (node (lf 3326245) (lf 1153052362060709992) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 90119) (lf 3326247) (lf 90119) (lf 90119)) (node (lf 1400875) (lf 1080980469741125716) (lf 1400875) (lf 1400875)) (node (lf 1044953874296242312) (lf 9298167919530025418806) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 15638241481) (lf 140751649882174) (lf 15638241481) (lf 15638241481))) (node (node (lf 900803497552822404) (lf 3539297) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11289920815357025861650) (lf 7379562404179991855128) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 696403) (lf 9298239982621621616704) (lf 696403) (lf 696403)) (node (lf 132507192058063) (lf 7010402336126691033100) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10268876947) (lf 1008889885857439768) (lf 10268876947) (lf 10268876947)) (node (lf 16711688377) (lf 1116994973712973882) (lf 16711688377) (lf 16711688377)) (node (lf 1007709) (lf 122604673794056) (lf 1007709) (lf 1007709)) (node (lf 16712114389) (lf 1153029266276384782) (lf 16712114389) (lf 16712114389))) (node (node (lf 120957017686156) (lf 900827140340645946) (lf 120957017686156) (lf 120957017686156)) (node (lf 106115691389089) (lf 954873077803057198) (lf 106115691389089) (lf 106115691389089)) (node (lf 1892547) (lf 1004399484933111844) (lf 1892547) (lf 1892547)) (node (lf 210014640652350) (lf 140753327358060) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 1597587) (lf 3506487) (lf 1597587) (lf 1597587)) (node (lf 95119232770189) (lf 1117024657037197379) (lf 95119232770189) (lf 95119232770189)) (node (lf 5167947789) (lf 8855337977568157040698) (lf 5167947789) (lf 5167947789)) (node (lf 15906726059) (lf 630578718649188360) (lf 15906726059) (lf 15906726059))) (node (node (lf 11610988683) (lf 3162479) (lf 11610988683) (lf 11610988683)) (node (lf 12416491669) (lf 7822338305145354944536) (lf 12416491669) (lf 12416491669)) (node (lf 9003002018649834406036) (lf 9298113886230101524552) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7584194609) (lf 792710504258076684) (lf 7584194609) (lf 7584194609))) (node (node (lf 188435) (lf 102266125443130) (lf 188435) (lf 188435)) (node (lf 105015911276715) (lf 954875282731991116) (lf 105015911276715) (lf 105015911276715)) (node (lf 1728715) (lf 122604942229516) (lf 1728715) (lf 1728715)) (node (lf 16577880247) (lf 855774099891798052) (lf 16577880247) (lf 16577880247))) (node (node (lf 1368227) (lf 1135014320964337722) (lf 1368227) (lf 1368227)) (node (lf 614467) (lf 1008922871206674478) (lf 614467) (lf 614467)) (node (lf 7852564517) (lf 1004399485335765034) (lf 7852564517) (lf 7852564517)) (node (lf 1157561459784024256) (lf 8781442906086034505770) (lf 1157561459784024256) (lf 1157561459784024256)))) (node (node (node (lf 11074117765) (lf 3506497) (lf 11074117765) (lf 11074117765)) (node (lf 34637904994343) (lf 1116987275789402136) (lf 34637904994343) (lf 34637904994343)) (node (lf 7449731087) (lf 9298113878533520130106) (lf 7449731087) (lf 7449731087)) (node (lf 132507057873101) (lf 1152999579059339272) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 9597698182) (lf 3187075) (lf 9597698182) (lf 9597698182)) (node (lf 101717107957927) (lf 9298167903037351002136) (lf 101717107957927) (lf 101717107957927)) (node (lf 1728711) (lf 9150593979034708475980) (lf 1728711) (lf 1728711)) (node (lf 1153054011597586608) (lf 765699907113009166) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 10330573028832560971784) (lf 136350985904248) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 4362592315) (lf 1117024660526923888) (lf 4362592315) (lf 4362592315)) (node (lf 16980386013) (lf 950360685974847502) (lf 16980386013) (lf 16980386013)) (node (lf 9445854497302812360888) (lf 96767761154096) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10847144907794593103878) (lf 954873083104755784) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8412670172896167502018) (lf 8855274924974350483510) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047274535) (lf 1099000916034355242) (lf 7047274535) (lf 7047274535)) (node (lf 3178765) (lf 1153051258790969392) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11208351879) (lf 3490133) (lf 11208351879) (lf 11208351879)) (node (lf 91277957943850287122137102) (lf 7527091320773662916632) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7583948873) (lf 8265060184905422045248) (lf 7583948873) (lf 7583948873)) (node (lf 9298240007368016167084) (lf 1062924286098374664) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1225005487863463944) (lf 107213927677976) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 66524816023577) (lf 864791195556511798) (lf 66524816023577) (lf 66524816023577)) (node (lf 8120967257) (lf 9298167936022699835476) (lf 8120967257) (lf 8120967257)) (node (lf 68727329300565) (lf 8781415869095107444750) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 221195) (lf 138551552344110) (lf 221195) (lf 221195)) (node (lf 516143) (lf 927843783054671918) (lf 516143) (lf 516143)) (node (lf 9445746397716005191840) (lf 1062972117538930708) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 1135045111048913082) (lf 140749837697080) (lf 1135045111048913082) (lf 1135045111048913082))) (node (node (lf 12416589989) (lf 1008918477656555596) (lf 12416589989) (lf 12416589989)) (node (lf 7047028807) (lf 7600977392753112088630) (lf 7047028807) (lf 7047028807)) (node (lf 13282196226605860044900) (lf 1004410480989077554) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3359007) (lf 1071986461069115452) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1106053) (lf 3326251) (lf 1106053) (lf 1106053)) (node (lf 10994736874783047434250) (lf 1135023665269669972) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 5167996939) (lf 7379562422871689527354) (lf 5167996939) (lf 5167996939)) (node (lf 16712016073) (lf 1062977070374420584) (lf 16712016073) (lf 16712016073))) (node (node (lf 2885804043) (lf 3309923) (lf 2885804043) (lf 2885804043)) (node (lf 12550824083) (lf 8265006119719660945432) (lf 12550824083) (lf 12550824083)) (node (lf 1728707) (lf 8265060189303468556360) (lf 1728707) (lf 1728707)) (node (lf 131957436268750) (lf 1152999579327774732) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 10268876933) (lf 1080953530968047640) (lf 10268876933) (lf 10268876933)) (node (lf 12953526425) (lf 927847087897952320) (lf 12953526425) (lf 12953526425)) (node (lf 1007691) (lf 1099000913752653832) (lf 1007691) (lf 1007691)) (node (lf 16443547861) (lf 9003083042754686468110) (lf 16443547861) (lf 16443547861))) (node (node (lf 157234323734542) (lf 927843783054671907) (lf 157234323734542) (lf 157234323734542)) (node (lf 141300197744801) (lf 1135017065582231598) (lf 141300197744801) (lf 141300197744801)) (node (lf 1990851) (lf 950352991003951142) (lf 1990851) (lf 1990851)) (node (lf 141304224751809) (lf 140748494700580) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 2483101701) (lf 3309881) (lf 2483101701) (lf 2483101701)) (node (lf 130304007577765) (lf 1135043456478969976) (lf 130304007577765) (lf 130304007577765)) (node (lf 130305886871749) (lf 8265060181606887161914) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846250155) (lf 8781280757807751200776) (lf 16846250155) (lf 16846250155))) (node (node (lf 13758734477) (lf 3482023) (lf 13758734477) (lf 13758734477)) (node (lf 101167016476820) (lf 9298077831044803428376) (lf 101167016476820) (lf 101167016476820)) (node (lf 680007) (lf 9150666034429723279432) (lf 680007) (lf 680007)) (node (lf 132507192107185) (lf 8781442889593360089100) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10268893319) (lf 109964250415176) (lf 10268893319) (lf 10268893319)) (node (lf 855786745484361882) (lf 1135019267827138636) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1663131) (lf 1044957718492545036) (lf 1663131) (lf 1663131)) (node (lf 66528306077753) (lf 765703206855852070) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 160531180961796) (lf 927848738507571264) (lf 160531180961796) (lf 160531180961796)) (node (lf 1613893) (lf 1080987063388209198) (lf 1613893) (lf 1613893)) (node (lf 15638241477) (lf 116009885728810) (lf 15638241477) (lf 15638241477)) (node (lf 3195139) (lf 8781695107665167712298) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221798021) (lf 3195205) (lf 13221798021) (lf 13221798021)) (node (lf 61027123601455) (lf 864774695634190360) (lf 61027123601455) (lf 61027123601455)) (node (lf 113813078204559) (lf 9150666026733141884986) (lf 113813078204559) (lf 113813078204559)) (node (lf 130307900154029) (lf 140748226887688) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 13825597574) (lf 3416479) (lf 13825597574) (lf 13825597574)) (node (lf 135802505339063) (lf 100067101294638) (lf 135802505339063) (lf 135802505339063)) (node (lf 2023647) (lf 9298276018015710412876) (lf 2023647) (lf 2023647)) (node (lf 111830139851395719213236274) (lf 1071944681774759950) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 119307817394325) (lf 138551552737404) (lf 119307817394325) (lf 119307817394325)) (node (lf 4362592311) (lf 864791188308672558) (lf 4362592311) (lf 4362592311)) (node (lf 1810645) (lf 1004410478573158414) (lf 1810645) (lf 1810645)) (node (lf 9445854496202495295672) (lf 1062946279820984368) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 15503515783) (lf 1008916278633300040) (lf 15503515783) (lf 15503515783)) (node (lf 8412670172895966150788) (lf 7527136373262611120182) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040927463) (lf 950360688256548912) (lf 16040927463) (lf 16040927463)) (node (lf 3457297) (lf 855785088431390776) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1677795335) (lf 3424599) (lf 1677795335) (lf 1677795335)) (node (lf 7583703087) (lf 8855256894083166552088) (lf 7583703087) (lf 7583703087)) (node (lf 925775) (lf 7822347334334842257472) (lf 925775) (lf 925775)) (node (lf 9298240007367613317292) (lf 1153025967338799112) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 82814444134824463330082835) (lf 837753097467224088) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12953526455) (lf 954863188104085558) (lf 12953526455) (lf 12953526455)) (node (lf 8120901657) (lf 9150666047623862812768) (lf 8120901657) (lf 8120901657)) (node (lf 13724936103172250566740) (lf 7231916388498450808846) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 1532059) (lf 927841584031490102) (lf 1532059) (lf 1532059)) (node (lf 105565935583414) (lf 1116994970222805038) (lf 105565935583414) (lf 105565935583414)) (node (lf 942181) (lf 116010289201200) (lf 942181) (lf 942181)) (node (lf 14020088513050675216444) (lf 134151156957244) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 15637880997) (lf 1117004868713644108) (lf 15637880997) (lf 15637880997)) (node (lf 57729259970569) (lf 9150503894947532996662) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282196226605860028488) (lf 1071979319209607224) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3490079) (lf 140753863868476) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1597573) (lf 3244337) (lf 1597573) (lf 1597573)) (node (lf 129205167022219) (lf 1080987063388209219) (lf 129205167022219) (lf 129205167022219)) (node (lf 13758980235) (lf 8265006138411358617658) (lf 13758980235) (lf 13758980235)) (node (lf 8255283307) (lf 1099008066416705644) (lf 8255283307) (lf 8255283307))) (node (node (lf 13624254603) (lf 3228009) (lf 13624254603) (lf 13624254603)) (node (lf 133603213598867) (lf 7527172385566955733016) (lf 133603213598867) (lf 133603213598867)) (node (lf 64327135043605) (lf 7822347338732888768584) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856946281) (lf 6493992581253686394892) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 117108257235077) (lf 1135014318682636312) (lf 117108257235077) (lf 117108257235077)) (node (lf 1531963) (lf 1116998272247857216) (lf 1531963) (lf 1531963)) (node (lf 1827037) (lf 122606285062156) (lf 1827037) (lf 1827037)) (node (lf 991351) (lf 1062937482922655764) (lf 991351) (lf 991351))) (node (node (lf 15101075617) (lf 1008908582051905594) (lf 15101075617) (lf 15101075617)) (node (lf 141300197630113) (lf 1080976068271767598) (lf 141300197630113) (lf 141300197630113)) (node (lf 7315726437) (lf 122606687060006) (lf 7315726437) (lf 7315726437)) (node (lf 141303956250849) (lf 8707655927592038826022) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 2483200005) (lf 3522875) (lf 2483200005) (lf 2483200005)) (node (lf 1062946280693907620) (lf 837764098891923480) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 130305886822541) (lf 7822347331036307374138) (lf 130305886822541) (lf 130305886822541)) (node (lf 68726792478797) (lf 6124958618387998687240) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 122887) (lf 3309941) (lf 122887) (lf 122887)) (node (lf 134152767963284) (lf 9150512885654113337368) (lf 134152767963284) (lf 134152767963284)) (node (lf 581655) (lf 8265069198701746569292) (lf 581655) (lf 581655)) (node (lf 141303419347177) (lf 1153025967607234572) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 819738705199775878) (lf 116561320181844) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1126002723126591642) (lf 1117005968829251662) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6510321749) (lf 140752454778892) (lf 6510321749) (lf 6510321749)) (node (lf 113643491687329514818043960) (lf 140748629737510) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1417381) (lf 1008913531800387648) (lf 1417381) (lf 1417381)) (node (lf 97926681115941660810297348) (lf 1135039055815114798) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676901) (lf 1004410480452206634) (lf 15906676901) (lf 15906676901)) (node (lf 3293443) (lf 1062946276330930224) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2617368583) (lf 3342661) (lf 2617368583) (lf 2617368583)) (node (lf 61026049810471) (lf 954846689523777560) (lf 61026049810471) (lf 61026049810471)) (node (lf 999912930287337614) (lf 7600959383852160712768) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 139104396091597) (lf 8781397851398063046664) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 122893) (lf 3359103) (lf 122893) (lf 122893)) (node (lf 9076653869361651925158) (lf 112161729380398) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2023575) (lf 8855446074954330406990) (lf 2023575) (lf 2023575)) (node (lf 16577880243) (lf 8781388847497343172622) (lf 16577880243) (lf 16577880243))) (node (node (lf 6789122479188201341064) (lf 112163272884270) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 4228341815) (lf 954863182198259758) (lf 4228341815) (lf 4228341815)) (node (lf 1843423) (lf 140752454795278) (lf 1843423) (lf 1843423)) (node (lf 1007731) (lf 97867272781874) (lf 1007731) (lf 1007731))) (node (node (lf 11208532105) (lf 1117002669690388552) (lf 11208532105) (lf 11208532105)) (node (lf 15503794375) (lf 8855301946572114755638) (lf 15503794375) (lf 15503794375)) (node (lf 16040911047) (lf 950367285326413872) (lf 16040911047) (lf 16040911047)) (node (lf 3277077) (lf 1153051259327840312) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9740205143286557491204) (lf 3391835) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 16174686381) (lf 7379535382582227583000) (lf 16174686381) (lf 16174686381)) (node (lf 7584096333) (lf 8265096213702441074752) (lf 7584096333) (lf 7584096333)) (node (lf 7584210991) (lf 1153051256106614792) (lf 7584210991) (lf 7584210991))) (node (node (lf 1220629) (lf 878307490654584856) (lf 1220629) (lf 1220629)) (node (lf 12953526455) (lf 1135007173199233078) (lf 12953526455) (lf 12953526455)) (node (lf 14564368537) (lf 1004379691844468744) (lf 14564368537) (lf 14564368537)) (node (lf 139104664576213) (lf 1153018271159943182) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10805797005) (lf 1008906383028650038) (lf 10805797005) (lf 10805797005)) (node (lf 1581121) (lf 927847081589604398) (lf 1581121) (lf 1581121)) (node (lf 106994141370981130044981282) (lf 14966587452) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1153060609606975724) (lf 1062953976402378814) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 15637815433) (lf 1135019269370642508) (lf 15637815433) (lf 15637815433)) (node (lf 128107668906181) (lf 8855364996966898057270) (lf 128107668906181) (lf 128107668906181)) (node (lf 136904835915977) (lf 122608700391484) (lf 136904835915977) (lf 136904835915977)) (node (lf 3227941) (lf 1153055657777070142) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1597575) (lf 3277107) (lf 1597575) (lf 1597575)) (node (lf 1053944578863022218) (lf 1135030262339436640) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1679437) (lf 7527172404258653405242) (lf 1679437) (lf 1679437)) (node (lf 7449960491) (lf 6051162634893771505672) (lf 7449960491) (lf 7449960491))) (node (node (lf 13624500363) (lf 3244397) (lf 13624500363) (lf 13624500363)) (node (lf 16443187379) (lf 8855337958876459368472) (lf 16443187379) (lf 16443187379)) (node (lf 102762974708232082422267924) (lf 9298086864632337252424) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 62129856913457) (lf 8781397853597086302220) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14295408773) (lf 100067101294627) (lf 14295408773) (lf 14295408773)) (node (lf 34638576115755) (lf 1008916279237279816) (lf 34638576115755) (lf 34638576115755)) (node (lf 1810587) (lf 1004396184787566604) (lf 1810587) (lf 1810587)) (node (lf 974903) (lf 792723705108496420) (lf 974903) (lf 974903))) (node (node (lf 319523) (lf 1080971125435793466) (lf 319523) (lf 319523)) (node (lf 1153027620231053472) (lf 1008919572671741998) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 7852630117) (lf 1062972118746890278) (lf 7852630117) (lf 7852630117)) (node (lf 1157563659344281824) (lf 8707908129171172032550) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 10000343173) (lf 3277117) (lf 10000343173) (lf 10000343173)) (node (lf 1062946280693858444) (lf 927836091439497240) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1062962225558880396) (lf 9298086856935755857978) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 13429788193594314408036) (lf 7010402333927667777544) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 5301723147) (lf 3424633) (lf 5301723147) (lf 5301723147)) (node (lf 34638441930791) (lf 9150539907251877609496) (lf 34638441930791) (lf 34638441930791)) (node (lf 1827033) (lf 8855392030659290234956) (lf 1827033) (lf 1827033)) (node (lf 9445818464107210014896) (lf 8781713105571002810380) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10330573011789929414664) (lf 123158389948512) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1423205656265465914) (lf 1135023665873649748) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 8389369941) (lf 950352989393338382) (lf 8389369941) (lf 8389369941)) (node (lf 141303956283609) (lf 855777398426681386) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 15369347237) (lf 1135014321366990912) (lf 15369347237) (lf 15369347237)) (node (lf 125908377215173) (lf 7527109351664846848054) (lf 125908377215173) (lf 125908377215173)) (node (lf 9003074085041038983332) (lf 1062972119015325738) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3547567) (lf 8707908134668730171440) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10134560903) (lf 3457359) (lf 10134560903) (lf 10134560903)) (node (lf 61027123585063) (lf 1134990677302951960) (lf 61027123585063) (lf 61027123585063)) (node (lf 5302231113) (lf 9150485886046581620800) (lf 5302231113) (lf 5302231113)) (node (lf 139104127590573) (lf 792708305234821128) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 3288440841) (lf 3473791) (lf 3288440841) (lf 3288440841)) (node (lf 1515577) (lf 131952938975278) (lf 1515577) (lf 1515577)) (node (lf 5973385289) (lf 9298239990318203011150) (lf 5973385289) (lf 5973385289)) (node (lf 68727597867123) (lf 8781397854696597929998) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 7969822190145161576584) (lf 123151745310766) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 516155) (lf 1135007169977434158) (lf 516155) (lf 516155)) (node (lf 141302345474209) (lf 1004399483859370004) (lf 141302345474209) (lf 141302345474209)) (node (lf 16980599019) (lf 855785095008075832) (lf 16980599019) (lf 16980599019))) (node (node (lf 15637815463) (lf 1135017070347386952) (lf 15637815463) (lf 15637815463)) (node (lf 1646665) (lf 8265042165009354391606) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266164902) (lf 1071979318672736304) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408153) (lf 140750642249788) (lf 3408153) (lf 3408153)))) (node (node (node (lf 10268778629) (lf 3408225) (lf 10268778629) (lf 10268778629)) (node (lf 1466419) (lf 8264979098121896673304) (lf 1466419) (lf 1466419)) (node (lf 794697) (lf 8855446067257749012544) (lf 794697) (lf 794697)) (node (lf 7449927759) (lf 6124958620587021942796) (lf 7449927759) (lf 7449927759))) (node (node (lf 1243039678253408274) (lf 927831143637172248) (lf 1243039678253408274) (lf 1243039678253408274)) (node (lf 16711622839) (lf 927843789363068986) (lf 16711622839) (lf 16711622839)) (node (lf 16711885001) (lf 950352988990685192) (lf 16711885001) (lf 16711885001)) (node (lf 139104933028053) (lf 140747018305550) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 87971266199692) (lf 1116992774085738550) (lf 87971266199692) (lf 87971266199692)) (node (lf 35738222010417) (lf 1116998268757737518) (lf 35738222010417) (lf 35738222010417)) (node (lf 1876163) (lf 17181597856) (lf 1876163) (lf 1876163)) (node (lf 1153060609204256988) (lf 1062977066146562152) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 1044931881714614408) (lf 1117005968225271886) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 972888033719779464) (lf 9150539923744552026166) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 132506789388489) (lf 17181597756) (lf 132506789388489) (lf 132506789388489)) (node (lf 3162407) (lf 1153052362329145452) (lf 3162407) (lf 3162407)))))))
set_option maxRecDepth 524288 in
private def p38764 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x210a8c3c219224d46160868028a30715548c050f7a1ee06328c0c7610ef145fe421884711b222143f38883031a45f6284855ca1e743cc46b5151a2a21f9a8b4d169031945163f79145070545ee246854b094d3ce624684a689470eec2514f319ea23ce412b8f30a2f304ac8885177908e43f40c751759ebe0dfc7a45173891a128a8b8c5550ef145be4428882a2db044c253516b85ea1d228b4d0170281459e0919110a2cb0f6426c516385c20e128b0c4ad0ab9457e37a87050b2545761368384a2b70a2419751598eaa0cec3b7515785120cca8aac50302b5454e33b8784a2a3236443e514f8aba21f48a6c8d90fce235c881514b8a0644028a4c1950a9206028a3c0d9032145164428846a1f7155c0ca90faa28713fc304874ca20f441c4315141825a44fe0978028a21f155c27d910ea27b1d4c8049127227721f489cc8d911ad44de3b091358aa2195c3bd513385120bd416c51318e3e0d3c3c1512f81ee0602896c87d201144ae0888180873f0e7c3a08398a253044c0c051278e3e0d943c1510f832e443a892c4e90ab9448e3c188d7224323644218380a23f0d5488ec53b21de442446684ab119e446e43f855ca233043c0838028a22f155c87d511587aa1012889c8cf119944461a381690319443e2a4879b0acd21964608864a21b121c26e849d221740c480451098ea643bc3c188cd220f233c46d510590c6233c3ef5103a056063287dc4fb21f54406098815aa1ff0a2416c4703891a1c0c31585928dfb1bc437e8592a1fb22143f750fb8a8e1e342b350f99106221446150f7870243d63f390f391b2210a878c34d05c63d7a877c7530edd19be2ab866e836700ec0d950ed89e6153c25250eb8a960eec25250e985ce13bc0a250e78ea61e12872c41b2041177604a90668bb717742ed84d8a1c718b434550e19186437e44287e2a1bb20643f950db8b5619a20dac19d050200140da50d9808a00a2863c2bf0b96431a854c5d52151435e2ec86af0d15430e310823c9017187c12e808f041d1ffe02b8255033a1ffc0e3856b0ae206c486190ce8fff06743ff8801118e23243f9880b036215b486750d585720dca869c09d089e4346063806509b120fe455883ea19f023c12a820ea19b1f5c45587f8a1971c94864c4ff0c1e1d2a863c19d04be0712862c09b0439430e40487f290ab21ec42a50c190061fca21cc433087214ca218c4310a6542fe2e88592a16b1a5c85a50bd87b200a285dc3a3092e0eda859c243011e42ca85cc1ab0b0616240e9801b0531400e30f9002a16f06742d381b0a16b185431f50b3833a082a858c6950cc942be27984d8a15b00cc0d7c19d035d42ae019903b833a16740da474f809a40ea3a3c74709861d3a44bc8b9112d05ce0b98171005142a603381d2a14f20343d89064a14b162434547ab8f560032851c37706e142860b883328f5f1ebc006509f8b861a7c2f3509d8c5e14ca1e7c3a9086e0f3a84dc3a30b4a125c1dc509989e6129a217c435085e14ca45bc7d31033231c40c47e5828a1efe3df87e48ddb1bb408187b9116d425e40e88b910191dde3bb851d0efd42561d483cea127214c45ac8ab116922961bf833c8f7b1ef44524803918e1ffa3d8c7b1100522462bb87bd1121424634a868aa11f1994846c6230c4a14ca845c6210d1542262c9802903a2164c0148729210f04d416e50859002232440547ad90321eb441c833ca107189c10e481f81d60a023dac7b5103d42060b78332a0ff202441c507d84f62b4a83dc3a9009e16f41e547d98752013c2de83cc8f731ee43ec4809918e202240dc801088b232440d443f888a146c21f5079882e110283bd03503091f2e43d87caa0eb13cc839c54f094d41c63e4885191722142837c08d014941b644f87f791721fda835c067018d41a62d180370369419e316821c8cdf150c27885648cd719ac2bd866ea0cb068402b8255038d418e46c87e6819f12ec3f588c110dd03360668019019d418683090631922118c64d506388f611bc6455061890211d42348cb8a0bf01542e381c6a0bb06f408c82b6a0b7027c29950598daa16b43885057832e0c0c1d05055897e12f404c809d0a65414e04d8627043d41462ec86210d25413e38b8739209b0e1445f88c11089412e138826b14b541262ab848d09e21362823c55709f61e5c2b350278aae409a811c55920453766316868c9baf37646eb84d89a5334a469584d8a08b0c9c14c8589043d410e317821ca0830dcc6c5503f8c561a2281ec337080f1d943b185928803101c2608400a0770ea425085b9079d18ae31586290a6540e620c85330c52117281bc50102b940d60b5816d005140ce280815ea06321fc2f7c8cf10c517b62f7856b0bd940be601863b180d40b60d281a7040140ae25c8782a05315641ea90278826115a812c55720470f5422d502187aa155c22b501f8aae15142b1501d8ec21df280dc41308751a46316821e8d1f1a442c1868ea03315540c350178fce23643ee50158602140c0af465d82d21d6c0c783318f0608663f7888511c1058610c821d02de18bc318853282af05842628156865f0cc4298832e8c97192c32e8592a027193432f8592a0230214201500f89de0b9439a500d869a401a805c69d0d323f82804c4dd0a6e1572803c12b0319401604980970a65400e0d0825b06360832800c19d0365) (ReplayFast.packedGroup 6 0x433a40fc1a3103d212e0ce90688387067c0e1428583460a12141c1a305050a1e0d182868503068c14041c7833e071a0e2c19f0389083e0d0820e84170684105421183420842106c1a104190ed61d183b4876f0e8c1db43b987460ee224fc487093d06c60ce81b0893b121c24e4499890e126241bc84b106d216644288588fab22e43ea482b917220aa438c8c910e11ebe46487ae909f2324427483b919220ea3fac8c90fe91f3e45787ce90b7230442d487b918222fa436c8cf10d903be46780ee90bb233c42e486f91b221ba418c8d91061210642088ac90f3210444d48579082215a208c87b08211f0e43d87c2905b22ac41647d791561f5a43ac8c710e91eae46387aa90ef231c45346cf91621b3a2bbc88d0aed21d6444857690e7223c2bb4871911615da28ac8790a2921be43a851490db21dc28a44bb90e612ea42dc86f0975216643884ba8fa321b425d441190b610423ddc859082103be3e880ee801b1eec00647b38f660032938c71724df1d6c8ffc16923fd49b62e381c9833e0722251c4f30a96128a807c719201d48de2819236a3e306548f8514b8602452a876c48d21d946c62ab91b0a13700e484d50a9834e42a2405c1a1101543160d490c4a1970bfc86545dd83521772829c1a920a5410e0d490428d2306a434843c787520f1a1e6c3a907991b6e24886da81eb124c07a41d3834e074a2b4c5570ad1159e2ab85668acb155c2b245638aae158a254c48d0951129624684a4883b0eb420e43c987520f221e5c3a90795115e2ac8456843f06a410f421b8352086a10ec1a9043911662ac845888ab156422a445b8ab2116a22ec55908b90a660d58298a02b04c480a526b89f24942934c4f9203d3e563a487471f2a1c843ba526789fe18243a552658a7615728d1c5550e02468c3a352638dfe1d22930cb11094f13d425346038aaa13fc38087490e8e1de439186032481129e2a7848d023a1c1c253525f89d21f94804525d882611023f2c7e5110d496e3c585550e023e543bc8651248147ce8bc87348eff153c246811d23e51946328870b0efd49662ac83d509b1495e41987e8a4ab01b41d783fea4a717841fe52518aae15142b2486790ce234a466c1231199493e17991f8a49b048c0c6524b8e021d22924d0f30709491e07b8f38a48b45ac579524390860e0a920c75f0eba164a91fc51f247b14c43be52278f16489c3a3523b8ca248ea90dc547243548ee3228592a473155c2a387910acd235e46c88d70f05207645c881ca2d71c94380916a86b31d6c1ac871f0f05453e8a784ad095647ea91bc72506021d3291ac701061a1d1a919c4e70eb60d7c8a752318e321ce28b6c4f722d9126e243849aa2c313d48b0522f8e9a174c26c522d86ce2b4a915c67715a51ede006887b0f6d45b6386916ca0cf06a4833522982460502913c6ab0eed48961b29006a447121c07b849ca44302e45694867910a219a90fc761243b1c043bc508395be11bc23d8ad908262b5a0a3c1a9210504f60a384ad0279486e3c891c4a2c312348b044a3891a128a875c48d21d5486626284d70e913e5639185f10e893b667ca8ed904ba3e6284cc48d0a9a1c3484c521786a60e128b0c6ff22c1208e41188d9242b210c1c2516d891a15348b652138f1644d2908c06d0809483e46f8811915e2042466c7550e2e47fa16bc2d7119948361a38123070243d4888520b84d602e48bbd177070547fe1af91faa3bb13bc8ff47efa3ba1cd23f3c36701721f9c0c888d90fde21f4442855d11c2141c3c15185823e4612904c4d509a60b62903c4130a650b1e15b82c7056948163b09156a38f12342a791c6a36b14ec3a991b48fcf1f9c46b818d2407144c3c15201819a350a431c53f10c547fe0a090e10e690b5e46788bc85ab0b5426b82d690c71d4c38b848709c21b9443151fd82461c5c1af875b23f70cc40c651f9822604c427b815aa3ef147428f8332a3eb121c372849ca3e71c3425351f189fa47b28f7c0e5028947b609882f3233d47ae0c691e9a1ea0e128f3d0f30705479638b875b0f05478e38b8734a3c30a2417982b290c712744318867119e221445e88db11a6477e39987810d2e1db28eec5ef1179476e38b9108a0eb123483a4833919e20ca8ecc487076212628ebc03d0161475646c8822a253153c89447e39176230c46c88850fce1f8c0c880db028947360a091cd0fb9474e08891d182de46fa8bcd139117521ae46c886b097544861a6912122f1473e13f82c0a0e7123483951cd91b21f9c46b90072397144c89351c9891a471e08984f7094d47162ab84f90ac544863f3833b224121264258848a25f1f748978140a38704448df51c184d60e128dfc555030146f646f885f915e217a8ddc075028946e6386854d0ef1465e1b29196a36f0c140ab51b58f0644ee89d855ca36709fc17282c0a3631e542a38566a35f13ac2f28738a35b0d9c8a951ab86d20e628d4c4910a65469e8028028a34b1a3c6be51a38be21dd48d0c75d0ef1467e088815aa33b1c943a4519b8ea6449a3bac5fd0eea164a8ccc075027d1dd6322875f0ee9465e3a99187a30e401a8b0c54d094d220e421884711b222143f3888322c206328cad1250246221c0c687f190961fc28c9c2c1104b2304412519191021f8646087e0a31f1c8c8c6c7210b25462e2a48f38a3130e043ad8169229a)) (q (ReplayFast.packedGroup 6 0x7640eb8402a6532d14804887d20c61b745698af726524bcc584836905120e6c997c2d503aa0ac2994c6dd0d2a432c3cf4851a64e4cbc9948a428f7721443dd532987be44f451a900910fe14fc99f93310ea6453c1af9328a67f1b7437290cb148d4cbe241812308f62ca49978add06ce4a5c46c533d86d22c0c56e88d926770864979533980224cda997c0b301764cba99bc553015241da8efc7530e2e477a99ac6dd21954cce307874ca57f4afc0a253318a2605a4994532fa0522cca996c19106ae062c2899328a65702ec0c55329a22617bc29f8499093a1dbc3b68039067a18ec31c883d10a20ed2979c16925e54c9e9938a4109d22ce2993c4e309ba290a992d0012647215c3fe53218c161d1a98dc5b5079528e609592788a0b4c6c2828a3924f713f493d531f89fa494298ec05d0195216642c88c2a63728e40ca8504a63316e41e348d58c1a101241bc321106e235298bc0b91ded4c563f888c4a62745bc2ae53118612055a987c87b0e694c369608184a6170f5422a530980f204bc0ac530780f204bc587530580920f222dfc3c90b7d4c0e26b815aa60314bc22052ff8b720f3297ec0bb031d4bee281860b062a1d3288dd11b09394be61e685b508813e563c58f94a5df15548fe52a980ce074a8fed23d237d2c4e2a98b0ba06a060251cca39161611fc58950798e3e4a1258bc6050b252c5636e918296231e943a64b0f8a060c540ae4af98aaa195c0549078947314145898a39010a2be2586c2af20b20ada57cc60d0a0a140420283d508da2c3a573c35702d2401a569d2c910f928e65898483162924b603081fc8a0b2b9c569855525de1414495c7910ad1141651c892b162e14140b1816f23fa2be2282c505023a2b4c57391be9257129c282cb1315a64bbc588892b125a2c5c282847908da2c3458792a920521c5c0b780b30cba2be2496c92b09fe11fc585492b8a6e4be40b78af91256226c58b492b95a64bbc495892d24b54be656992ef08fe11e458592a916194bde05d865ca5eb1fbc24e52efa5de2c52979c35f24994bc636e849ca58301241e54b1990ce1db2569cb1915ce28e456984e309d22c443378b1295a74bbc58a8ae715a62c4c2a4866f25da411c2b2856916222c2c58b84c10a7e11d423486e5161a2c3c3a987170826115433886ad0f0210ec46d83af25812b4e29d847f08f211b45858b0d161e0f5420984550ea619c42ae8ad310fa44e41b38784a5df2b9c241848116262c2c976c54925d713e42b25105a20a1272974c2ab03014b9e1788f66a5cb156c0cd52e38a5a110a970c1cd0e52177a96fc7250e994b760218086a5b705bc3b092d4a4f305a493c52d980ba021a96bc8dd024a216a8b2c06522c94b563bd87790a6616cc3128668a4471b7491152cf89e60474875522189721cd2573c19b15ce4b3c91046518f2222bc2a3921b0cae44d432892d38a5a1104968c43b00920f32967c5470f2222bc90d8b0b08ea11a45868b0f0cae104c220843b00920f34966c5b90eed4b2e20a8592a4a71c9c14686daa45b0ebc9295221962a066c9108ae6a457401405852218a8e4a4458b87171472048c916922124554b2683191392397472c91252c789e21dfa915d22b032122be27888aea58b164c961c4190d0a1152573c19b15ce2c6451c854925262c5c09187530e2e2b4c198c0b906ce0cc40c85127a24e45e480747d1890e101420083d1075e1f44960c5ef0931438695190e12461498601f808695cf066c5738b1109e222bc3d08ae724c14afe3df88e295cf066c58a8b19090211ec2378b0b161a2c3c93483d5205202cc3d084f90a7e28e427181230c1e0ff41d78753256a2b9c86586dd09322184831922d03214af601e843ca5071614388413382664a0a20bc0a9082d4aee04d9066a5734a8c870900ea56f18e43b652b586ca4a5c89352b3807a02c400c8086a5631c5c3c152a98a6e195c2aa8a3909d224ac496846d161e104c1ea845508761a1c2ae83bd248221fc2f792a8a48f1b7492352af8c56114420e523185ca48c2956c3d508ad4aae279877ea55315541d7849b093203dc36e8185086e1df2953c7530ed94a960e981fc882f105c21e52a3824a0b940a252a18e2e46d294fc5e710e2225294ec04307914a6e2d98666a53310542994775826a1dd294bc8e1252b43f40c8529389f61e5c2b1529189f61e342b1528fa12a16d42dc877ca51b418c43e855ca51714dc3729031a01240c424c511b8bde446a944c11d0e214a1e38b92858ea61e0a85ac4ff0c1e42d42015283851603d2940c5b9079549fe2098454a4fb13ec93dc5490ac949e63ad835723f50f9638c84e3090e1b9429f900f117622f443585ef07ca126293bc5d903a549d6254907b056d49ce3db8872a45743f4470922b0f0d4416882813ea10f072c84352338f561f4a8d1c6e5201d443615081d905b5433e14482d4a16b134c3a55069809a0f2a822c67706c61e1a81cc60f080123663a991ac919f16bc1e348cd837606e484a48c98e4a1d2a463c3d507f9230636e876c917f00fc02184a4917304d4458c06309b122be2a18562915b1b7431a876c8eeb04cc01447038be21dd2379c6f30e0522ae3c591a282c306a40b048a782d2233244dc1692465223e29b910c911b156481c488b8356411232ec35f0cb906ce2d481b29113165c85a4885833e) (q (ReplayFast.packedGroup 6 0x49329c0d1130fd14df6137835b1f754de60088086a33b0bec8ce53778cee1e1a9b2c09b00514d2603e8028a68b0da41cd52798b561dda037c89100de00323f1c3690fc546ce18c833e962b0d9c56d47e38e4a0bec87f82890e960b540ec82b0841314140cb82088e6f1d4c89343e18a36158a104c2090a0a1cdc1f0435d8eb60d743c14737a64e1cdc3f18b1514862d0c09191b2962b2c545208a470a6e226c9988a36962b2c5459e8123266249c45804b15a6624544091934526911f8e3f18b14a48b11fc51d47e38e6e4ddc3c782b908fe2c8427f92448e6f4c9c3f18b4114862bc4091871f06ca2c545a182e50e6e2c0c97987eb0fc2209495182c500da01d40e0827b06062c7c30682028e6f0b941b2871f02461e4c2aa876123061dec36e864527020e1c1c58add23fe1fac43d87e1104a1cdc95182c50bc201b40e08202962b24ec5a0893f060e22aa3f1c7e314824dec51a47e3a6ca2bbc59d81230e3e0d943c99377167a0b943f192790e6a2c545805365a6f24df49b28793201221f4831830304f60e6c1a1924d02d24b24572537d8ec215549be879323061dec36e8645201221f483193810686048c92681910a2602e45709127159d4e060b78333066a0a940c2937f812a08729becaf326f72b4c8045379a6be4d949bbc78f0e020c1c990537588f211fc58d5365824614dc2438af3160a1c7c3ad836525e605a43f487eb21fa21b442d88e108120f443c4846d0ce2115459a53578aaa487a83ec043212919e61d6853287c34c9c104850507c241f433c8a411486292452385370dca4d2c8048a3710fe05bc2f7849d01ee4dd233cc679168a2d0c09187170ea64d5a33cc12326ca19e459e536582464d945a5871726db1f9c57153658a6e121c091900910fa21fc4409063222621ec9b286e5251649c438b90ef10d61ccc19e859b0b8a4db29bac36905de0a2419982b326e70abc3b193698b761c429b2c12326d62b8283ed07d1482290c524913d146941f61f0907d16722d145788b430ea61b94893507d87c24c9c104907d167e2cf4577871926c941f6091850526d24dcc57b8b4b05ca1c641b2935124be1f9c162806d00ea41f40e08b250c1a0c0c10153738a6e048c9a58537090e402443e887f110244e49aa911310f61b9494587170ea61e04877886b0e66172419e859b26db0f8c2f4889710794d1e17b9346a6d32d245798b472347468c818d0f920110f86282820907c229045218a49148a14dc3cc913d146a4d2c17d936d146d0f86104932720620f842829369167e2ce459d853b26e64d2c58053698a0a0824993903107c20bec9b4893f168224ec58f879908d22ccc9a3838b0c161d1c36286c70c421a1c8af53698a6e4da49b9847f26962bea9b9c79905f64db61b49346a6d311fc590534784f60e6a1f0d3690a0a4d1c5a08af1163e2d1409183070e3e14fc3cc848715ba47fc3f487eb0bde216c30587470dba0f8424c534788fe4d1a818c505041240c417d872526e22cec9b68b40a6e31e648a1536fa6962c129b6c72505f613fc99981230f32402443e906315be4dae1b38850a0634c9c8189369967e2ce457793678e3e4d961b291b4a06313fc2829327041240c45a08b450f32182429f9365060e2c0c8a1874725e6134c36e87e90bde12641d783fca6cb2d1429f8123264e4d9a818c4ff0412141429b93650f32182418391430e8e134c36e83fd075e40c29b3c6090f3213fc0b7830722861d1c26986dd07fa10142dc804300da4254882855301ee061421b827b0d8d4d965a4913d15e545468a89008841314140cb8208a6c708643c351b38e2e4cc48d953618bf249029afc55526bb1e3c90f4209890608249adc481163d4d663a9871f26af0cc456e534795d244f459250e180ea1794870533d86ba454a99bc2b3056e0a2c0dc933700514cb617d816f06d20a2419982d505661d940e6915ea3ff0d84428c0b903211eee804835702d221f483190068413141442882090906290c09184ff16861eec578871705de43fc8d9d26f16051eee09191b3070e0e548ff46798e2e4d1a31cc631013e0872104c85109fe131426183df264e14141818483127a290c59c8b4516861b949968af1267a0b7416c81c104fe2b7413780b9041243fc5814209824614fc243875502d20d6c0c587e90fda20cc2f7911310da2044192849d09321db413382090c3603ec31d86390cf21eec1da532d82461b941ef900f257222ec45e906301b64cb287fc4c509860da487f5355a5922bd29a9c35b031d214642885050606120c52191b315e24cc458192f30eb643f447091ad15b946ce0918555127624fc38f836524f22c0c0b7876126a246cc3bc86dd0c062d0c912d00f224e22ec2899063244946ce3b0838f0f1e0ccc8d98b42a6a3209c41290fd269f23748e5534d946e4d2e0b4835f0eb6453a9a4d2f3160d4d1e3f38adaa68b1c5c97987e715a14d0e0dd81fca40b05bc902533182de0da490251ffa66247fc93c8b0302de1d8499fc29f066547fe2aa91830ef22c0c3a891fea6631c5c38f8b4305f62bc2994c5b30c42164a428c85109062ce2428c505264e0c0c4288a49168a402443f85ef10fa44e483185372652126424e83af01ee4cc499f92f316124d061b4828907360b540ea82aea67f472c57b5331871e472c57b92f316120a2416a9209055e) (ReplayFast.packedGroup 6 0x202c0668d4c9a33156434786b51c11340e1058e0b0fe620242ac86cd04f20e2c1c680cd234a372c4058d568d9b34641b9428b841606dc2ac8d21051608dc6d38d1f0fe6200c40486cd1bbe202c6a1809101a2019c0288d9304ae3612366c55920a2364c3ff920085170834690820b0456376c2d181b10fe620646ea86cd06ee0dcc1b882b905151b366ed85a303621fe441f8dd51a060c5c3664d03867a374a366c3710d9735c41c78de285170c5c1938dcd05060a0436580ed8d9a03b40b291fa841b082c0db85250a460d0c1068317066a0ccc144828b1a42374c1158ddb0b4606c43fc883f06aa0cf2145c22504460d9c1b2939f06aa2d3a106c1b7041a0a2c112822306be0d541b3939f16c10a2e106820b1a42374c1158ddb0b4606c43f987f9100620b404a81a9043e1a442c1858b1bbe36b46c9828b03964f12145c343099e13440e982b905e20b646e8828b06f20ba4014803d008a340c09d8d5e9b5b15642e5825f038e014402b80d11a85083610581b70ab208346908dd3046e369c68f87f31012400c6ef868f0d5a378a68fc19d099a133c26884bf036606bc85b8dd7006e378421b874f1abd08361058559041a382c3f987fd100620243de88791a3e36b4801880b019a352a6d6c5a30aae36b46dd86970b8622242f387690e5a372c3d18dbf84f21e7a6d6c1f503be36b48638d909a3f41048018d1f046236fa705c19d036606bc0d8802f006e16742d385a320fe359c1188d2d19ee34546c48d349acf342c6b38e171c1636262509434841b082c6c4820d0ab209dc347507f9c1e08c469750419bf208c46934259819a355a106c5591a66370c7088dfb0462167418d8e150362186c3f98809041a09640668d549b13082c6c48d331b8637ec118831b1c2a186c2d181b10fe62024a1181df1b4136262ac8d889b1b1ec40e34d898d661a3a6c2c5cb038d35ae2ac86ab0d1d3466a2f8370841706dc68c820b1b0a1564a2b8d89019a363469d945f06e2362c18d825928e1082e2ab820b033635aa6c6c5250a4641041b983352789082e6b58d8906ee36142ac80cd1a76023c6c68d8728de090c18b833d20fe082a6c6c3971b1951be2ac80cd1a76361c1219471063651bc6c554718ab202ec5b3546f871e3632a2bc1110326515aa36c64f0b25519e8329085101534660db8d190446361c2ac80dd28cd51762ac945ca8d70c240cd545d8c5a5172a34c5590c5a173c3495467819a34eaa32c09b0d21518e0668d12a8c3344c04d931ca8bf14942918289066d51762ec8692a8b71564066545990f2201aa2bc5250a2e0602a2ac55928a71a5434754518ab2026ca27c06701a1513627e8566a8970ac425082aea89300bc80054478c4e0894862506da0da1902a22c0332001510e2b585710c8151060c9817ea87f1a043c2419989fa06640ad543d8c421992a1dc4f50a9a1bfc8b954398d0e0f6c22a54378a96104c32983c3087550d61fd85af00860f32a19c19525d91d162d585b30e894cf63ad933ca863154c05781848437086c10f8095047d50be302874aa85b010c2d783fb079550ae31385b7045219a28bcc71722f150a608984a4a59b16d49665427856e50960788298a847094c10654218132031aa0fc193041150760dd870b0561506e1818275073550663fb9000a82f28644e9846713f550560cc91b0a82701fca08c07900514aa62ec92a8a77f1c5c9df540f88f2120c555540d87fa07e41ff540b89ce1572a04c60d22294e860d381a503fd012e025804f09491a362bd868ca46704ac38c84e706ca4e84569cad30ab9014e016924d032214340b3816500a6216c08183a52465491e43d87e1248d501e2a793cca80b13bc0a0540382de060a923c4ef201e491c0a054018ea60cc29ffd0130ef54ff628e851f06694fee3a991798e6a45e43c053f9883600a2875c4f321d54fde2798404a7eb03d40144187808a0124252417f82fe147c0c353f38eaa1dba9f8c09101954fbe80093ed8bd24fae43c87fca2a3131426a8402a00f45448035031a062403a9f4c48315014f9e3c99134a7cb1c7c8da5257a4ae0c8288dc53722354f8e38f82c0a7c3198c3bd53df8f8622629eec6dd23b94f6e32c877a91ab13e446a53d98ec20cca9ebc4e109d62a6a9eac6811d9d1fbe37287eea7a715142b453d180da0ffa9e7c3b11ef91fbe3f78498a79b05bc0c053cb8fee1f229e4c23520a608fa9e3c659047d4f161b2836706be2d329ddc4e727754f0e32c8236a2d3048c8b453c1809a42529dfc71f14e14ef6283855ca77713842778abaa77314f424e45d38ba6174426c53b78a6e12729dac4dd09c6137c54e4ce5957e13a467252798b5a49e20d0c1a103654ece32b865901614ec60928140a75f1c5c9cd53ad8762126a433c86721dd4eae883919aa75309d482151f38ea647cc3c153a78666410c19753a58ec21dec19b93a38456051a9d0c5090a0e47ea9cfc275047d4e7610a8592a7371384372853f25e94e6627c8566a3271c7c8c988dc9cf739ec71980df1d914e5e1a6812b22fe0e021e0c08505fa04c4819411b8782046c87653958c120c1c9b8874709a61c142029393a0fa0ff2969d21b0a8e195c9699134a7230da414491f6a71f0bec3929370a71b226c51b538b8aa2195c21d53898dca1cd29c3c4ff0c120ff29c2c5d503a54e0e1b3867726c6)))) (q (q (ReplayFast.packedGroup 6 0x33e41068d8701aa34ea67ccd291bbd083600290ad0fea20543f98803036e340413a80a3273e08d418182471a4608341bb8d0901ae33e2691c09b1a4d33e66a48d431a46431c69e80df03ca33e2684cdd51a12026c06a8d4c9a13156406a8d4d01be032402e8d089a5303546aa4a398e3e28e2693c55928a24c740fd4d239a8635446aa869f04e534868608d1899f733ec6e983791ba1346e1938370849f0de46b9420d841a346a123cd6b28ba07f2106c20d049e091a106c20d1ba9346e6aa8e05049a377a689c53b2695340600280a31a02343629285171a0e0612685c8190505341e2ab8d058222066a680c0050a2e1494051818299fb35dc6b8837f1ae533de2728ad2902f149429184cf09a20ccc16d83729027074416d46e98a6e4d2a266c35f16c10a2e1b882d884c701546c2424784c6097c6a194511b250836128824b1a9a51446cc4005841a0394002420b80aa0722002c005041a09a410581b7048e08dc145945b0ab2133482886e91a82090469e46e9848609246c844cd9b86090c6aa428b899a370c6fd8d0d28b635543ff8da103ca38442ce81b10fe61fd4404881521660c5c18e831b1bd23814168836f06ee0a2a266c5591ad613346dd86e9019a3542374cd6b0ab21ffc8288d9c899b15642668d0128b633e43ff905119f913362ac80cd0b3a06c43fa88151a460a2e3548272848f0014106820b048e08ac6998cf71ad634bc2ce81b10fe6200c14584cd28ba346a266c5590b8e071c02880571a26026c068428b8ab2414468d824928c1091e002820d04d2082c0db823f012a1ba43f987f90ffa1fd44018819107e1ef440a828b099a091c686881301723552123c0950ab251741238cfd0492033467c42478d220c5c31685590d261704347869528ba204c1238d3d1b3e09342d18d99064e365440b881f050635642ba86c90c82368c20f874f084a366a40bc2b906e60ddc19e4247862e09241238d4d064e351440b81c900120a0240bc2b9057a0dcc1818d489027156498e44cd8ab237ec683945d1b2e092498e8d4a85170a2c13994550d4e3852145c55906ee204c1458df91bf637d42d1862d28ba1a4c1b981b11b2e170415c87f310060712145c377099e13441bf828b06e20dcc19384cd28ba0bc416d44cd8aae37bc2668d7c90270ddc2ab837b19f6204c68340058ab2033400248139a1635da266c2f303350a2e2ab8d7b1a12342c6f64005836e082c106828b1026001411580e5102e155c68286a1099a09cc1bb8d2706fe1ba43f988031a323482374c19d036606bc0d890b7006e16742d186e89a4f37e46a585a31a32349686081b09a47348c06e8d4a9a470ddc2ab837f01ba348669c8d491a1705540cd4d059a0e342c34d827306ee0dec1bf8d091a0a343e1788372899b06dc105820d0516204c002822b01ca205c3508273041a03742664d0382f20aba67dc37b06fa37aa266cd4b06f6133240bc095035209a429285170496094412784cd28b633e46a98d4b1a7a353401e85a300c206c43fc883f1aae0cf418b821b06e2162c1c7802902160602266c37728b6352c69e8d4d06fe0dcc1658d4884b3156412c4005841608341458269036e08dc00287f30ff6200c4048855102e133245ac61f041d133645a803b0b52133467d83b50d4233ec2ac855708d211fc66b865b196d33ee2ac855708f2118c23a8c98899b22d41ef83b50d42133425f83fd0ab2155c23c84630c1a335a45acd030c3e36da40bc005009210dc2da83cb07be039468b8816800b06bc00281b0902f343c2da8049086e0f2c67d861f079e1fcc3fc88090fae083c00188b5023a205a67dc0e519f5345e2ce869f0b864fb40d84d158d3e170c2f44d0f8ab2091412582511b22350403393f09a0715646db82451016083c6a78089000e3614a278d9a916b012421b83cf0796125467d8245116933ee68083fb1b7522d6107800b020500162d3859d0b5215bc2b685950056000c002802f006e22d4122820f101a207467d8df71ac638341528de7063a0a1a67dc4370796205c3a78e13285a343a40bccfb07f63592409c19d102e204c3fb8809036606bc0d88003005e00dc2ca856d0b3a169c2d186e9045622d4122820e916b36dc6ae8dc7086e12849e046e99ace383a145c20d04d2082c0db823f1a4e08d468a828b0d2a4f1c37488170fee06bc45a81b08dd3155c1398d3706ee0dfc3d18d251a2e0c340cd428b9a4e1334267855709a212fc68181b105161fd440a8d370dd20ddc1bd837f0f4e34a469282f51a3f0c9c1b746e98d421ba268ac24b04a2346ca288d129a07155c2ce85a71a5e34d469b873d0ee61e7a45ac5a71a6a167469785a91a5a00bc01b8cf71b123452374c5590dd209ca145c1b10ff21ff441f88b510f20a2c69b46e984a2518a145cd231a4e155c1458d3505621b2468187690dd21cb43d38377071246cc6954d038aae1e7c18387a48517155c3b9879f0e5a1cf484f8d2e841b082c0db84cd099e155c26884bf041a0a2c70587f30ffa200c3de8d03044a088c6988d290b46347c68d945d1a66185469b838d06e60b4416582af056234843d287010f4d348669885210a2e1a543208441084a1d3c6964d1f84461564a2d8d1300ae346469994690d1e34bc13c90d524d9346602b82611b09340e105828b1c161fcc404820d0ab2340c6d98d191c0a) (q (ReplayFast.packedGroup 6 0x642a27d0632272513aa2bc34d02460b9c83f900f11762314831884928ad516e09182e706aa235c94388dd11c21f8487e9147a28e43a287bc35521ee144c8915457832203641c24143836e049438c887b104a050c80782c101ee1b7413f82b4a39b04948e6545182d20d1c8f550498e520f6c82448d78e2e0d541c291eb1086144c46b534989f20f541fe840500864d22a27c355289b4ac4289924ca8530d249248e0aa8470d1c0918d49202e43a2a0ad0632272063c28992b085af0b5c3b65411822245d29fdc0ab27f304640bf53f182da029c0c153ed85e206dc0fd53d78756123c26c53a59b0e13dc9409172a7470a3c9c5c12d01e94e1e25e84cb02b54c0e2619302a63b04bc03552fd8b6e19a2969c16d0836028295cc1ab034e0b6a95ac555255f14c40c152a387b201aa948c40507fe4a2e2d79094a46304446c3854f09ee45cc2dc83cb030e05fa905c16d02d60444184815723fb00f48fe520182d606ac14c858f206947fe243853d10d9372e2708dcaa3fb02c48d9c1b7234b0adc15786d505310566097807b02b1467e0b7912aa2eb02149885173822641ca86cd1bf021643640c151098e2e0d5488451578a9e05bc87fc11d030143ce2a083b10fdd437636e90cd8a92433286ac4c10ac94336278811d1e7142de29e93ac8287049438c84ef10f61f84412848b02860b142f0806d038206dc0ff50af8e2e4fea84fc79125a541fe27792b89beb146c6fa505f82564ad2828c351241535961818d6484b30d9c12c44cd86ce1332822c71f208941062ce81b099cb4eec6725003825647fa367c4dd2515122e2779230891313bc95140ef891603ba208c4890d9d0e9e1d384109a8b16e46a24f458ea644c270bc5552805385627793d69c270bbc87f44178aa6105a0d9c19d0365353e2788d4e9c23065469d4e0f89fa5052706c5472521382e3ad8349256138263b091b89c0b0be409881989b431d4c1aa914e906b0c8441a883321fa236c6d04e0388b611641ee93f89abb0a240dd81b91ab937ee24690ae9bf3418c3aa911102d212cc4374df78a6637d604e92ae9bdf0adc15786d50e2137b61d4854f023a12921bdd17506f20dec7a24deb8f1e37a638087769bcf28e44bc4de389d2138c5024de18f320e826edc4c305b5375e2aa81829bab04448a54d878a9e361a6e9c4f10a8645ca6e8c3a91b0d37363b385329b971b9458c4dc78aaa047438691fc9b8704440bf4dbb8d1611726dbc7791b6714c40c04dad8a621dea6d3c6750d02258a6d1c3a9075614042014da182d2367e1af91029b3b12e40c64d9b8a6245c26ccc27b0741365e10d82369b2b15541d6848f1b2705bc3b085329b230d7c97e4d8b9af636246c5846108e2270a6c5c9e108ca27026c4c3a9075a4e2a6c3c4f72851361632c87769af70ea41d593869aef140c8b54d7189ea153c2524d6b8a06123c1d58725026213626b3cd5f066d35960db82750409358e17394049abb0b540e581cd02e6101c1994d55836e0ac258cc53f163212726a7c5430949351625083cc962f17e458b46298b9e18a42c94d3b8a92513269bc0bb01722b6268dc0bb032134362838513232934263f88d0791c61e121e7c0490b6a0f3a67ec305233d33ee33a80bb1aa9205e35a868e8d9b02ec5cf4517818a1a046aa424f843a0014282421d800a0ddc6868d090a2e358c67d8817049e0dcc36682891a36072c04a821d055e162c022810b0051093e1278d76902f145c67d8d8119fa0ddc0f588171a76351469b48178a2e33ec67e81d51a120ddc151881699f7353c683858b1a120014292852319f6356610e833699f7145c6ae8cfb1a120ddc6a14d4f8a2e357467d8d0d06ee02543664d079a12358c28b83771a0e35646a74d638a4a148c6b0c1ab03520cda6afc09527453576684851706ee343468384bf09a2155c0cd815d03d20abc14481ab1ab20014292852306e60cd404a821d0b16353a0cfc19f20bd1bb636486ec9ab31494268828f01e9145e684830905e20ddc29285230aae145c1b98333053a066c0c04d57870a43cc3c34d53812a4e92684c37706e234226a7cd0d06ee155c26884bf1a0e066c0ae803d282135162678557097e1aec3b98d449a130ddc6a78d091be9353e6a78d53049f093c6bd4d539a9e0ddc6a98d7a9a9f0ddc2ab946b1a9d354e1788d309a9f0ddc267855709a212fc67d819b1a0e04e40ae8d4f1a6235460ee82dc9a9f33ec26784d103ba07dc16e8e0303d235846c582b7055e00dc36a82990b3a03a480090cd01f933ee67d8d4e9a8335048004d4f9bea37541bf8dec85970b2c1b94d4d8d920a1a6a5c29d1a730dcc1994d0d9a1a34e26a4c169249935163a587a69a870a241b94d0d86ee34326a0c7c30ff534f62c186689a77148c28b877d1a6d34e62928517030534de2678557097e1e8c3d286bd0e9534d605380289a6702ec69c4d3186ca0d54697c35f177515be2b782849a5b425c1424d2b8c36083a68dc4cf09a20b7416d8d1b0d9934a614090dd20012e9633a8ba49a4f1a0466f4d2385360cca684c35506ce133412382589a0302ec5d04cf981762dda365c6150c8109661aa8365169d091e292852322ad08361578227030900161068d01000a028c0db8275060608d4691824704b20e3c69c424781aa1b2a106cd01000a028c0db939f04ea0c0c11a82471a46) (ReplayFast.packedGroup 6 0x449c55e4f1789c213bc55e45958c4a15240cb872d000a1da40c0816d02d6107c0bf94c929aa4f34a45802b8ed20ddc20f872d04ea02c40158047007a37bc157857d0b2a0a6415c94970c763d8c72682e910521fd48008f2a9c9b3c5c09d8e4ca92f2c144538a44a917065c3968769073215240c0816d02d6107c0bf93cd1faf525c6f78b0d055e07f42be82d105311896181862529d600147eb4ff5845e19aa7ebc377056e06dc104462586061cb40028769083e5324a6a86dd29d60ddc2e4863b0a82539c7eb862507163fd4a4594a329e1522e396841f0ed2535436e948a8c4b18941cd54f983fa521c10254eb860653aa9fed3fd279953de01e94f5844618daa79c5b900924252a6ad4d529c10016a778004a657048c99554ef832e19ba002c30329ce0ddc2e4863b0a9e53242a0841f24ea1b7438794eb000a3f5ca45934129de0e2c7fa94f1a9e20d9453654f185ca0d9c5ac54ef9fae3f1ca7682e504de2d62a76c26f14b1522e31d85410c4a53747fa462586864a9a002c54f091a1da43358665000a1894311853302de5374953d48b11964a9aa75c41f29ce0ddc2e4863b29921da41d0817f1f0e53a6118866aa9cf53243b4872d0f3d53962d985b5095153562be85890cc953261bb8695298b17240cb879d06063662a56c4e109d63282a4dc637066d4bc61ec840491a31b749dc45c98b9248cc2e494ad113623449788ac70f261554a7394d4a5e3172417284ef295a477607b885091a303dc2a088d12336236c2f7811d277647d455d48d182561c6407b82e527360474a0288778fba418c8018ba690a30d948e6463d85ca04ac8ee45c988f2172231bc09501611726a5685c914da03dca648a7f023a4cc49dd8abb158e14f48fa88612272531494345c9913652b4978816f024613bc07b811d0b9218dc6038bfb29361d8429e86dd054a1274199886116b20d0c83188508c6f05bc091828926620da419987510e2e0cc45d945c9a95a226c08e92f1062e03dc38b875329ca0f4e3a987170a82048c27784870dca47d46e588610bde219431e8637227221ac45e88d1250e1e042e4873321de0d9c19e883d1072225c43b85e907a61a0aa72c12306622e9a978d4bf024613bc07b811d298e313462087170f2614f4a6e8b6b01720cc40c887510fd245c42f792f0a9bf05a43aa94b4a9bb0d7c1b38b6aa95b52b423c889b29be5374a728ac70f261554a73c7610ef6196452154e582561c64a00d40114b147f62a7907523f9538e45d9063200553862d98710a9bf5354a6ec12b06ca4d3c18194daa69f1fac9a754db85ca1c6443d8825201e0b04a6cc6dd29af09fc15954d5947229faa69c3871ee1534611b875f043553362a78532a95b11e4a5694cd14d9533e05c865ca99b107ca5194cb94fe532638b865d01722962a62c36714b152f62ac83d51bf552b623c889b295a52f4a608123083e528c9388123189a1e4c2aa871716d60cc43a893db1605530623a8bdea95b11e444d94c1298a107ca5194c7189a1e4c177827b268e52b458154c7824649c2a62cc0702461c5c9378bc50aaa1e4c3b0877b0cb22bc2a61c1cb0051530623c94bda97a52fe09188a70e2e1d4c1988b6aa97b048c23c841f29461c5c3a994bb86622d62a5cc54f0951473e41291ce925b24b410254b786b63522a5ad48911b64a1aa59c367149952c62368a68a95f09e41cd54ad8c1a06dc15782d103f952ae0e694a98c92164aa53cd65036e24b64968086a94b05ac09951e586be4792a51c2ef23ef0da410682ef06d2527a106c16f051247dc106832ea9430d9c5b8549f82de0a248fb832f055e0614a4ec095008e02c2a4dc793230552660918850a92f011c0db80b0a92b25ec4be8028a9270d0c9434d359a6a1412a47c2fd02b945d60cd91d09137226c23c8c7e9137226c8ba948ea36f064c08891b6a78316d49e0547987aa4a428bac19322ea47b42808e1328f135466a88398a2eb0444a208193060a055c01e8541083e11e450c8a15180652448cd8ce311b6138437285ef09320ec48ba8ca8a9230444a485489a22617bc2a084e10dca1264a4491fea92313dc918912902b240d2a47c4791586226c0918717291b1d4c1988baea91744e49435275a4ea3ce29a0c2ef26815226211876ca4eb13cc93a50ed8a9e123427990ed02360f5479c85b9206a1bec4468592a90f01840e9489b913611e467851fda0f612a244dd1fd113552160d282aea3fb47f40c98555233e47b42809479a8f251ee23a8ca8a8f314e49a58471184d47f60c98555083e04448cf91c31aa70c14a20815702d605b48fe489ba8f251eca3c889b0ec205bc09184ef0aaa1c5c23c8c0305ca4d441b282c1239a09fc07b8337066647440c2838f1aa551e69989485024611e4a3c5485958614e438b84e70aba21f4831913914b60d9c3c194838a26520605c818e9137226c6248a391805226e29c889b24662f1aa3fc555023a1c3493a547d9a1a1e0aa3dcac3246629baa3cd271189151de9149475a3224492a39c513031d2c2e9fd8b0aa8e329445b193f9824649ba982d30527f20f22828c16906764142a37c77d28d750ac158546986764832a31c35324924a1aa30c6dd0dca43345354d5784da1c5c33b83531aad459627c8557204a4c2c293841b22ca031aa2fc00f0022031aa2ec4f9222947a605c835123d2))) (q (ReplayFast.packedGroup 6 0x4a9446e88e111761f7487e873521d205043728052a7fb09ac8f453878e12197c3be52a5a0c644e4a2651cd86ce2dea8d8c5310309354e6a990a986a20d1c5b54d53982e0d6c5bd438d85ce51a2002c41f000a064c1c6854923e204448cf8d5322910b462bc82d09b9b163c2c583ad1b993c160fd90a9040922e60b6852b02624ae49eb88b9223136ee2c383ab0b160eb46dd438d800a0ddc20f838d02220c148d887931e0946c60c983a10aaa51040ab8181270e00f42928531245608c43bd438d800a064c1bb838d060a0e8413d8f0588f6226a1c6c38d1e0a00127ebc09129453c160c9941108ea32b21c6c005060a1cb43cf8005022251048db91b1083e1cb47eb93fd071a0da48e682b7254a00f420f80b101223c143728b389e0b2ce420f8085119a2b7458f80b907623c128e6c41f02224ff40c9919f0a3a05bca20872d29ee47341518227066d47366f782af0caa4732952c079036e37bc58692a4a9ef1cb420f811127fa0da40c9919f0a3a05bc8db9441007a02c431b8019066e0a4415190590e224a962bc92a4a9d70ec461254df82620b727ebc0052362064c20f872d04f60e64a6f8fd706e952260b4875529113f5e0889441014e064c1cc94a51fad537e1a18b0329be2ce2a67c2250cd5528e02e80c6a7fb064c1cc8157288253dc9fe51b1800a064c08994070a9e374427b8d87083e528c20f91b10009528e08d815922520c14927949124020694a2551b1832648c26bcc197236100ae181827507410016002802b1af253aa9e7c54923631e542b44d7988f635e27c2c3c9078e41ec02185af040935e67c281971af246c43ca84f9083e540c13d827516423df41d88b3a9af33e142a48197083e09ec13a8ceb1af24e646589305279d35e65db8549032e155c1c694a302de4f3438b94cf06ce060c02287511af248aa7c2cf852a0a0c0ca4b550595961e7482b4f8586063e12a81d2cd078d3e162778549032e525ca8191ab279a0e641d080f706861e747c28c0aaa07525c0cb94a30f3a0e82a4bc1970f2a0e8299fc16f0aaa1d84a4b8395070e4cfc8c0549782de15548e88e17053a525aa80d35106ca0b02a7fc7351176418c89c9203249953f61378b6aa9d70ddc23d85c8a9cf0ab43be542782d60a62870c1b7056d3826a1382b085ef0244063402b9c121b748668e090dba153c01590e1203a0bda9bec04903094386015816f1c121b7420f94fe805753f470486dd083e00ac1c894e6805753f470486dd083e00ac8708777072a539a870c00506ee1724a7e8e09189a43841ca838726fa2eca015c00529fa382436e854f083e53ac1ca802b0ef214c4a7fc11d261b153c254907529ca4c32a7ec2f71b8e382436e841f023a53ee2a784a920ea05fca7292c0a9e324b403e8204a1c31b7420f94e685ef0014563812309de0ddc2e4854f29d60b7c17b8c0721c232b427992470fd6400c5d954eb883e382436e94e78a9e047493a4e09a9de3822a67cacb176e532609183309a9f13c48c592811a9d531608e817ea9472b2ca638c509c13047470454978ec20cdc1998d5f07121dea04fc09f043d37ee1ec8dfaa73f072c0fd5225834a06a411a4e098a9e001420f9497279a528c912939f072a3822912cac7244a301aa61c36706ca2d62a4bc303292d4c56807931515cd52d63ba82d8a92f153c002841f273e00aa9d5c717299d4e7e386927480572b1ca638c4c800b00ac002532f8fee06c28e6c327046d00ae23d802a9f0b0b948e64f7f84324a1a726c1690eaa0c9239bc4e123e918f60db939e8c4b00ec2d49325076d1846313866485a3160c332402b860604741bb85c9032e1cdc7b18f17005603dc16886110c7a1b947b28abd10a22ff2308c2d1062e04741bb85c9032e1cdc7b18f17005603dc2a08f651f090b4608e83770b92065c39b8f63292e1cdc08e802b01ee042c08c854106ee17240cb8f630c4a18d42a493f10e5a09d40db83991c9a08dc158857b0b0616342c5888b05a200a40fd81fd00fa18427b1c79d1b9709e41d0473781ee0ddc2e4802b023a3d8c78b81971b960c5c52287370dca3d945fe8f7f10a11cde07b811d1ec629141bb85c9032e00ac6e583171eca3dfc39b4f6586d246ac144932e9ec70ddca624f2b8f3a15a231ec3770b92065c7b2402b8e5a1da408e82ab055a0a9408c91270dba0ddc2e48549032e03dc2a0841f00563c5ca6a863d27e23cac18b816f03063d8c39b8f859efe2af453793ab23e93dfe17283d317f93d8e1b491ab04460cba39bc71727362af439b8bfc9e5709d4726c21f046d18f61bb85c90a92065c20f8dcb02de060c31b832f06d21c5c522863d15e5372e3a98b0502d252d2312c7531b96310c1af92a68b2b131426182db2572530a015c2ab06ee17240cb879d1b31001600286250b2a00ac181819702fe0adc20f87692992522c0db82b70c763cac3728f630e5e290472681f11efd3cae31d8f84805718940cb8549279a001401582df0302058c17794c9292e3caa015c5950c4a065c2a493cd000a53240bf818102d605b4a738635005653aaa5ac35f296953ae2a481970302058ca64839906861d4c15b81b7296b52d459d54e7883e1da4a64819702fe0adca458549279a3e14a4bc6e5157a229c621548b846619aa2cac3030b29449e2bd85890e213cae78b87530e2e1cd445e948917fa) (q (ReplayFast.packedGroup 6 0x29d452783d3150e13ac2a0841f0e2e1d4c1b3878311b617bc6c2905b151936160b78d84a3170f4c9d58a4ea1bf1c5c32e50bd89e2462a6fdc4f907aa0ffa483c4192092164a434c3ab217904ce053828902661dd40148dfb0e5221662c9821520790f4ea7f83d28fa31e449ed47bf86ae4d3a1e9c47b10d2241c0b784ef0a92107c3df82df05ca541c1e98761243631e45eb920505120d0c19b92a528de218436e93b901ee545c0c243d385ca048c90882df05ca541ca8a82890e2e0f4c643860d0fa21b746aa85048fa314f427c812309de437c3e880f700da44121e9c289062e0f4c07b8858aa0f048c955811d21be484638b8bd90ea60cc45a750df851221669d682ae8f7f21a427c8907024613bca83950d090e1efc90d871710b248445eb48598e2e048c277920505120d0c95288bb0fba1cd40a086dd01ee437a3dfd50d0a7a121c27c812309de1efc38b885917b248469a7887b0fc2484442d485989f2048c37288588f7f13e4a86853d0e2e121c09184ef10b21b74a8780f7280a1f743ef87bf10d617bc46283d1093648b439c550f8512437e17882b290b3121c27790df0e6a0f4442c550d824631e490d950ca4230f4439c81450bc24842a83c90709de433436e95070e2e1cd445d82592549541e08e90cd0dba13bc38b873511764a94282834305e208328b2c11d0236123427c925922ca04d43ba8687012243b26b4c213047521a623d88689a231d840b782891acd21a620f890702de3614277951305ca543c68880f71ad221a462e8bcd0f2248148c183430dba4a9443093b890d314f409184ef10d135a609184ef18b22f4c03a9205027e0d0c95287dc9a231d8416f841f02de15240c295170f221dec32c8d11027635a4a834d11883e1d842a487910ef619649598d112a0d545e5eb8289055e0cdca4ec1b729394eb60db850490d34eb443487bf23315456091950daa1a31f2a89c90709de543c23a8c5d0f221c5c8c186dd0e6a22ec43d92a5269e0d0c9028bccaa1f543ca88c47518c1543e09184750e2e1d4c1988b72aa1b1c5c3a9833116f1361608e8d84aa170bc4843550782de15242ab87ef1a8536162a481851a9f13c40c38d4e920f241ca8394c71b0a54261738123235f09c446b5175917646ba6c2c2e70246361490d91749b0b048c1aa94ab254a1b743ee90e900ea309c57d87911b094e4e1ea84f927265172a83d4c7120e541c23d8c18a4ab16d42d583fca1bf13bc39a88bd118617bc86f849924aa0512a83d21b08ea303aa82c2711961241e48394ff85ce048c1aa88d7254a1f7407290e8a9ef21141c254ab85ce13bc38b835529fd47f60538774a2eb4ff45b649078246241c9388c1ca0b71b948ec490782461d4c38b9271120d35360db860d04ee18aca5581fc921321b43f4490786622d82315c5490aae06dc13b860d047e08dc360821b02ee18aa0a1c0b3204101660028143151e24344848d4d02de01645638761120e47f48ba8abb023214f482d82df05c629b4144941d1aaa0cdc37c82150426164ca65c7750e52073416d505b951e47f455d917501ee4eec2aa8a590e2e355c97a8ac30dba242e32c901c920f050c52147efa0b6058202ccd4d0286242c4838005151e150452191fd27762aec24386e5289a29b438c82e3069a04ac39a92f50fde22ec01c906310d606340c8805902ca059c3d9c7b30fae03f2a26c6e505121c5c1aa928711b623742f7887b0e6e1cd407b82df24eb06dc157512f8e320b8c39a4d4d8286532a412c40b23fd0d5e173887b0fc22094245900f1ac643a416082c50d9203aca264143a25e050c3b4835705ce048c002880524ea0c5c8ba80f7280a1f743f087bf20c6475442288c5249a0e040b28341107a2074a7b87190582353480754f7a7fa2d62a2bcb4104da2b72897c1430aaa0d5c173812309de0014a2b816f240a0d0c0cd92a5225d515e1ab927585ce048c9389274a89b0a1c40d819ea5cf04748e751b18a3a46c20a1c35705ce048c00292e70286066c8ab944d29c62d645d386e528ad538e173948982464ff2a26d3fd1765393615b85b31bdd050e1ab92e7100a0b9c09180050e5a0dac726819b1ef61ea413b927505ce048ca349111180e050c3f552e786ae0b9c002872d03361e8c9735275a7fa2daa726cb4528d22c0a1abce4d0aaa00141ab82e517aa13bca26816f0ec248141448343066e066c8e88e1722ae03dc6af8c77254a407443088d09c9b00141ab82e517aa0b7c6418e4d051247342a0928711b617bc28291fd036e31dc15780f70e6d39360028c8306ae001460b87550a820b7c20f8d530a0a06dc6a487e91066444ca448c770a9e047493a82af0dba09fc3b68e4d0c6a18ec1038c7f04ee08da1abd44d06ae00145bd876102de155409184ef0e2e0d9c95288bb0fba1cd40a086dd01ee40740c294739abe350e19b8d430669513600294c7182d4c56297818486af0014641944d17aa0d5c60b8b7b23fa31dc37294e3201d47f60cd9156a39f1c3c839435786ae1c640918005083e2b9c98a87eb239e47f2a26c005190613bc20f944d05121c5c8fe8735117644e48e69286a3fb1b743728c77023a47f415a544d800a320c00288a7182d20161a8834d16b11ede3db8804a8230d5438b88bb118a418c89c88490f0e4ac41c2825128e5014e173812309de1c5c1aa87530f06) (ReplayFast.packedGroup 6 0x16ec0dc81b711ea1e8c89387110b0a163c393903d05b618dc0eb90c503aa30e41358adc98733ac473280d31ded23d60b787612936416a402c05925ee01640988d3506aa1c5c3ea841f100a04441799109295a1cd445d80dd28291f5669a80590faa23d436e92f50e2e30e402c8d350222354c98782710a02197451c80bb180640bc5fa530f978a04aca8091738612535a6a9d42911ae04ac5e248f5800a1f546a98d3500b24bd447a8c3985be0b8c5e2808524e20444090903691eb140447a880504e2118c6248c39205f0214a0448058e2e235c256862a8fab01642808d350faa4bd438b8805205e1b748b981110e634c3c1718731180e4eac5fd530f8dba4c3c3a992110dca238c5fd884920be03741c2530f980e04aca80827f056a06dc5a2502f9a6a4bd440287d500b2140498782e3180e15049538463010a40bca048bf4a61f34d497a88050e5a00143ea87a300b20c241b98fd4a5ef1b748f0c11123c14bd68e780588fab0164002841f0e5a1f5436e92f6a1db04ac46b47d59a6a016420f87d5095a1384876930f27fa45b45d3516584e22eba3eacd350faa459497a82e308f6300a97ac8050e2e1cd4315887b04e24d3c60150ed8ec205bc08890ec8fab01642808d3522ca1c5c40280850c1a44543ea92f50e6a4c3e171916d17f54bd643d88bb269e505405d8bf48fab34d48b2860d00b2021440287170ed20c5c2808139000a107c39684950faa0b7c08892f720b640dca7991508fab14f424392f50e6a22ec45e88c50bde212424c8381075e0ecc1a08403107a0f443ea886b024e03f28b2c05902221d840b78059083e43b682d813105e60a2481b8337055e0204808c2270c6d34d68b28d3500b243b4002841f22da31dc27084870222416c39692f70dba53cc808904917a9404638b850102564d3c42d887b07a21ccc2f09010a5ef044482d824f22da1d842808555230640743d386b70cb20f3c20083fd0102131c9154d3580b243b48b28555000a305c51c8bd5022226dc4da8131294a0bcc81b808100f634d483b520f81720d9ca0a5165800a320c9078bd52336238487e9164a41f016487691cf822241228b2d00316f544262a784f7274a22fe45f815ca1db001423a8c5a878f16d41e3505b8aaa241a2eec5dd06694126098808505fa40da70ac36f1ef535362a09158920f05bc0c248f782262356098948e80b3001402c88d511ee04cc1e98475120e412470a82df05c60d5423d8d4ca09b483c1324d4d8e2e152420f8a9f1e2e2a0452d8a6f02de1d8405c8289282a0cdc45d946f0dba1ccc2f08d4d08c62ad270ac47b1c2941262a483d30266235423a8907243629dc3b087d11475241e82487170cba02ec23d927109662a7c55e8ab50a7a241a824d21b0e2e197405c8a50a0431c5c97b4e158286296a47fc791115d23de09983d311fe23da6a6c3d509f24e4c1fe85b924aa1df2483c71702d20d7c3ad865d256202cc46d9021081221b247fd21b08ea2a1a46ad2c702652166539812b27fa297a099c3d30266216423d8aca90b3216409983d311aa0b7c1718a73120e385420f8d4d150a0a2447f8475154523fe27c88fe9a9b1c5c6a649078e2e107c4838e1588c62ae2483c9171a9a2a144838d849a9b197405c8a5e91ab216409983d311a9298e2848507031e28fe10c92b091eb1c5c705926f11ba12b498748d594be050e1aa826b01720e14a0a8842826721641e9813302861b9436e83552422238c424905b070a0e0c16f82e30676518453e918b148118ae8268734828704cc42c83d30286118c3158ab082873854099885909f215041e9841f028623541aa88f505be0b8c38b87532422236c46e85ef10f628fc6a6873320920ebc24c8a63051229aa6a6c717095a13841988a5694c71ccc2f093930b72355251fc62b148123fe30688c7272623342dc82b091eb1c5c90888dd11c621ec4248735070a138482d48d594fa18ae27093aa8267437447a862b1c2a13e46f6811b10b20f4c2a4855711aa433408e91cf0df6298c16f82e31a9a05bc0c2846311fe29a40998a3e9a9b433437d84f9023a473c976848d11e229846a68a3694c7484446e88e111c621ec87e884922c923562a091088c574374457872d0c561e820a1c169068e45644659063028637e2315ce1507aa13e46f6848d10b215041e98549221204749088a6311ba2384471863510f643f4424862b02de06148b282df05c6241c4758a350c1a09dc46a807d014e1b04a51868721d9241e08e8289290a241a8b2c3550e2e1cd41c284ad01ba0642315c54925d618ac51b4907823a15240b78185219a1bec27c91cf091a155c8b284d70e52241ca31c4070a65442619d9108828710240a1818ea09317844634e1590b20f4c8248e1508ea2a6c9d5c6e50a82298c90888db0bde109424c47ab816e1eaa8f4c26b05c604ac8f4522da27248461aa9286a3170a246aa505b84d6295a824c54110b20f4c20f847506aa4a1c46d9113219a361436e915914ed2a2e135946294c70d549534a4f81ee061247bc47b152123d639687a1115d21661e98a4f07a62a5482d87530e2e13e48c58a750a8202e41b3833120be4a1c09084ad14c6236c46e85ef10f6118c54583d510b22a343728499245a1cca42cc505091a13e40b788f511ee412492c8727051204748e78858a0b70f4c54a83d32316))))) (q (q (q (ReplayFast.packedGroup 6 0xebc07b9315087954c6386811d23721ddc298930ca89b0c24a2651a7899604bc8d3552f87b61362a96c2f30222055a923c2e5248e4d3a468c2af056203dc468552b8b6a4252a94c16f1ac1549e40d8f66aa4b168c0d8552385c60b9c536552187622aeaa8ec35116b5513e0268d44a2eb1c5ca279174a8eb220c1c153a38aa2547240dc81b1ea548a645d93a3118521068b492290a1251d2403c841100d547e25292811e714c4e9898846aa3b195c80e551ba4a6192c3be4171821205c2a7dc4e729f55466095834d032153ee4218847274744e48b793a2a8ef001454b546196c609b4613545186f20df47a35411a30a41d2951c1cb254550160599028a7130dec7b451c1835606a41975195a59a42528aec35122b9448608e870d29f6371a879c5b50ccd43c61b38b72a1471c5c1b3947c9ebf0444a204f5591ba21ec3994d53a50e441ca474a5f8a5e060a4e8c6fb24a5245629d919490b314eca3b4839a4e230420a1c05d005104ce270938881db13ac87940538266050ca02805301da27440a188590265050e099855b01da014c1bb836f02860c2498f90f128a1050e076805313a204cc8e08a39298e29ca099d12101db04cc8f8813301da0bc41bb872d0f46050c40d8f530512044415781e902ad206e1bf8f7082870d5439683770f46206a099c05301da0b9c41c8a850512050c48b82f106ee152409994d702de2abc0858119030602a42ca85649073050c07682e700a6245448b871706ee19740598a490a9204cc9fd93f1155e545c085802901762ae41ee9026828703b4173835500a60ddc39687a3158e3dec8518a5f028621f405c9414828740248ab8ac081db03b4396837705e23d9c3d18053249e13f4a2683c124a20f247b0814328c22e3c1d88bac81db0bc40298f5f051203b40918a5f2822354c52486dd1aa903b6178871706aa0ae47af831705123d5407688191072014c38b834121ed3d7e1bb82f106aa0dc47af5451800a2fc29d1d3bd256144861bb83550e5a1e8c890417182e24e8a076c28101da0a0a97cd2f90879410682090c124d9513603f811502ad4bd643a88b290b3156c029800510b2014c09193fd25e94706029837717962a1409583d30a9230d49fe80532a321fac8068163030602bc584512186e63dea4cac0b916bd22de42191c090370dc47bd473785ce048ca1180e528a1014e1bb872d0e6e0d543d18f7b06e60ae490888e122de526c46d85ef00a604e4927811122023c644ca84db062e0a2440d8f5b0a7e1b9445b8498932b0d548518f7a80a74844470916f293626541448f5b0346014c8ab93bb157614fca268a42932b4844470916f2936265469ac33b1ee126564ca805314fd206e00286df19790a1e41084e724ca221c424888110f621f48ea90630e320b8c14346df8aa6467a143c34d02564bdc9be900d058a1ce41c281910dbe059402b85c704920a1c40d81c69043448469a40ff903e03ac41087b901fe03f401c86ceaa33048c38c834d06ad43a63ee90e89a6b139c9328887109221fc889887d1062418c29d8169068e0cec69a48b7807222daa8bc0af02fd544e8ab8abca2b3048c9fe8b5a9bf328e46164737a4f61cda69ac75522b237e48888323031e0e0c19087710dbe1864093808f048634d41425381a7024562a2dc7d301f922de0758281116e03f2880c2f3220150162a4919e94af084c19b4737a8b6501490888db222617bc2ad8a570a7e1b9439b915901ee05fc51b8005015e29e252bd4052422238c42488db10661d4c1aa87170cde29f40b4833b0cba0c8c1c1824314ad36460b48d90a80b484446e87e12a260b9c09194ff2809544ea8b95130a8a19bc0b78183015e2902a89d5170ab6455ca895517a422236c2f7853f29fe1cdaa8ac289055e06dc13e5513800a2a9aa86c0b3031d541e07b93cca9ff03dca6bc54927991076802841ca28b45140c654ad89ce0d5438b8123289e34348bec87d22fa47eaa4dc4e724c9523e29f8736a8df0eec6c3546182862e6aa04c4c70a654ece29f9158a2430b8c89050d58a8a435493f517784e202ec8bb53ab8786374a97bc71902560b04413916f21fa4bda9bed12f1176230c987d06322de4bde8be900ca5eb2e6c571922182de44262a980af0305425e32d8ef7815e11026e7c351069a2d7a6a9c4ad2441351e1aa91b49a6b425c1074d2f8246062a61cc3512381274617182e714e5273627382e3272d23d627e856480b30c24878400580b2001445ec4fd0a9206542b247d586ca34ba3d9d20b02fd0ece1d883b28e630c2487046378a9206548cf43b389c214f424c4005800a1f541d98475184a28e45ef43b388ea107c02c87d5026218dc16f873107661b7408882b7036e2c7a398c11322110ece69a80050faa016409c8475295a1c5c4e68c2513a23284705865d24de14f446d80b7016a049c2f7849927720ecc3d946378faa34d423a8143171100163ea8d350c6e001417194c0800b18dc69a83550e2e05bc3ea8059000a107c39688bd0dba471c088821d0e62416c2aa876122e240743d386590d760c2415b81b9276648ac0488dcf01ba351a45ecd3506aa1c5c02c841f100a52b439a88bb117a21ec89c85ef269e1e0c5fd8bdf0a0e4762402cd87274a153c089937c8c6f34d440282df00b204c40b787d5000a107c39681110512478488482af034a) (ReplayFast.packedGroup 6 0x40dc040898291df0bcc0988111294a154c0bb80a9015e02b412788ef130652941448761240a36546b08337068600a40b09415039601e426380b3263923be63089bf137a25ba475c87f0222154c396855b0ed223bc479890711d630524c1c9851306303c4b7d03712db01ec01448f3815e1412477c2f3026204442a984f71b0e43ac0ae8c5d181e0a2448387a3289610dc0f481f10d8d23ae29b85ef09ce1b9498a483d8e3204ac43e888120c6475443d8ae703220b1439c834100ae171c6c6883c831348cc0c4487381fe4b92367c70d247912fe0918d628313156c07f819b022212fc0c485530cc61b3a0c4c18909062bca429c3b501fa1f5c429486f8a6e12623ddc4132812117225fc0ff0312156c0cd84bf0f76120c5e3882118151eee2418bd6897f1cb42a9816f0222241c12784bf0ec202bc282855b06aa1e9c3bd843906e6381a25fc1110aa6241c05784bf0a091ebe1388af28f03120c2368bf6897f139c38b8355236a0f0e2418c0a831303fc273855b07860624171834d26fa4bdc36e827f0336044430e41898786062407f855b033645b408886570aa612fc367c0af260250c225fc3550cae139c577900910fa12fc89c86dd25621d443be44bf90fa12fc05b9414897f1c5c34a887d10fe22048319139241e50542f7887b25621e1c05980bb016a1ccc28985070eb219c42e18683031a22a4093955317e625b44b78499093a00e43d743c3a46603fc0c4855b0336195c2a984e722da2f4c29b900910fe4d2c2f78bbb203a1b7424c83af203611b45e841898e2e156c07f819b0222139c1e184bf03121b3c5e589950cb906260c490eb08fe318225fc3c30ab603fc0cd811109ce05bca1884bf15ee1b3e171834d26fa4bdc36e91728c3b0c2415944bf81fe48cc5ec43c381fe0f0c25f85c989ce4994916887c897f48cc273926510fa418c5dd9353169d0f0e273926510fa44e490883c287c7021481b43c381fe156c0cd816f022250c4282418997b231f43dd8c1c81ff156c1bb819314c61a542e4871724660f8c07f8a6703122abc9988a790cba02e452941898ab60ddc2e4923314ce1c5c273853b24ca46d49a5887f068629e42f782ef293e083455380f723e903fe0c483c301fd062607f8a630f260f8c919819311da23aca9d94b081ff0f8c0c984bf10e6293407f8a850dd22b0207fc127096648cc38b84e70a7649943a991b5269621f443f888122de062447788f314fa44e42f7911310f621bc8fa86cf0dca1e0430e80fe949b04748758a4d08fe2a8a526c71709ce14eca8d91b490e71c5c27392710fce293225fc19307c651c4919871709ce104653991b506ce292a07fc0ff00721db4399841101fa165c2e1887287c71c5c2ad819306ee298c34a85c909ce048c93884bf2aaa139c531855b03260ddc34a85c90e2e48cc09184bf07c64cc489a43e3824649c438b855b06ee1a542e484e707c655563f38b6487c7156c1bb86950b92048c38b84e70fce5554091855b06ee17245c983e317355556aaa949f86d20bbc08e820d841a527aaaac12324661c5c27391358fce2d4a25fca6303260ddc2a984bf0f26195c89a9463015e08242e2c70d0eed12fe2ad819306ee298c34a85c90b8a12fc08e9554aaaf50dc1d5927eaaab43ac09184e70e2e1f9c919955188fe2d425abc60d07f912fe091871709ce1f9c9198695097e0f8c5ab504386d2410a2e2c19314c61714a38c3690e5a410e1778e132085171609187170ab60ddc34a85c909ce554493283e310fa418c89c85c50e2e139c09187e7023a43ac23f9470aaa7104c22c555182461c5c27387e724e22dc21f1c4e724ca220443d887f0bde21f437283e30e6550de2468559082650e4a1b52078ab2481a252c3c509490f0e2aa8a630f26195c89a9463015e064c1bb83c30411428e2ac84132872406c32986472351410e144832f035205bc1998763214615fc0128ded20861c446aa50a385120b540b783330aa635740e682b1055e101c2d9817928c5298e0c984e70906428c52d80b906ce483c43e8a630ab9428e24184e70246428c38b92332a9f1f9c5ad50a38ab6120c273872d2a9e1da429d92650f3e21f443f91390bde229c8518b6d268203dc8fa811d1751553e241954f0e2e048c27387e724e24cc45b6554f82461c5c27387e7176d54d6209953484cb09bc05c83670cee09929eed0eb094603dc9ee44bf8246139c38b92330fce2d7a218c7610e1a1dfc25f8430886710cc22a51df8dba477aaa6c1b7046d546e9a594b2a2f7154c8bd523d8aa6198c91e943087871c341e1517b8a5e05dc22143c38aa6047425483c322f6131426182ef056606aca8d82dd071e46e43bb8531086e0612a8dc3a90aa6546c0e69240aa370ea40e6951a8b8b428c9798b6887c714ec273848723ea1b3c43580390b3617141f1954b8bd20ed4aa4c84f112921ce3dc8872aa8f03dca188208aa8b20ec40055438a9e54ca218c55302de1234a99811d086212a2a52c10b294955062a980af0cc208fc2de8442a6a705a49a9553f88264c2aa9ec4130aaa3bde3318ef6aa77155432b8413203650e489a92cd248154e62ac94392351518e2968440a86f50dca315537882650e42ac83d5258646a432983bd203546a62c98407235154d62a983bb21d605e421e535381724d4aa99c11d120d4c562a98499093a)) (q (ReplayFast.packedGroup 6 0x2eaa573ca5d235a2b22558c8810fc221fc2f7887d20c6156c0cd800d02464dac2748ae7094e13a41b4816f05120ccc3b2832f05de2eac01293a727522ac40db941b1aaa01b439e820497570a2416a81cd238235748af82b095cf0da414482ef05aa156c3cf9341073603dc08e81d517562b9c158407380e603ec09f4a4b91e60034821887d20c644e48a891cb14de29cc46c8a4aa2a30034479904310fa44e483181230906472c89ad36b16b5410e8049043226a129c2418abca26b120c564504389d2120c9328d63094e33d2558c16f2a8e04fa479cab111e540de2ac8413287240dc70391a90bfa194c3a38dcf8b7210ea558c55b03360da48218799268d29a605d905e92070d9ca1f48f3801a156c0cd816f0aa629a480488f30f320c1c253846d1562104c81b8e071b9e283c439890295632e745588bf306c202e4686905e91e740240b7855308da11fc47984131c0e412450592cf13ad4126a9b9437194929a62ad819b02de154c006887d179a1e6418384a714d2104c70390371b9e0074011801511de031c0bc92ad25f140de3b286850cfd381e00f80250756031c22b4dcfa87254e48af8d8d8bfa1d1a534d06308da4b245aa836716aa52645344bcda0c64b245ae8a7106ce526257cc123032123ce6708ab710e713a4932483d8f320c1c1cd467f8ab2104ca04927e8bc7139c91443e39a1a048c2738717254a45f21d9c119030900361f185e3001a0ecc4398111209245b423c86470a6e40249a5887d241e2d92323c47f191902fe05f867f24e50ece07f800d07660f8c97285e30ed245b423c88f30a6e402441e934b177d0f8e1d980ff0bc60034439811120b61d840b7864711d6044423c83e292db0c24042860d13390f8e479900910fa418c89c83552562144c0c68309024211fc1f1896c907b139c09582e3069a27349fe883c92db48cc5ed48f3a4662fa2475c16f0aaa0474386930d203919e62db82b687670ecc07f85e3001a21cc8b686790a72139c2ae88f310f91f4e024928e8cf330443748c648bff17fc47543b38bc621cc088905b0ec205bc00680ff0766191e14482f31a86527415743b38bc621cc088905b22da05c40b787611ac203fc1278d950aaa003427387170cf21f4c804887f110217bc43d8d4306e6357c04a83330efa0a7c36e94f307661ccc32385e1133a02044b6499d8a0245440ae45e381fe178c2ad8d0493370bc410245e3801a03fc2ad819b0bc6266c4ce84e7179a2be4824847f19292f3623c8b9a970314e49469352933b139c4ce91e917e22be629c855d241e21f24cecdcf09ce2e6c5af853905c6273441e855c933717242f1498f86ce4a1a2f1c4e70bc621f44c7920f1701263e27385e310fa44e44c788f3a2724794479498f931e0bcca49820c931f139c38b8259236923ae2f9859290a70b8c1a683848fa748cc5e94679a4662f3a323d2331799178e932855d0a7231b20c4c663047904a62478678801b2be4323887311d6062407f87d30e5a156c3d383550e2e08740888161001a1b748b887510f0623848b78128801b107c0068129a012120c23f9049194500361aa871709ce21f443f888120c644e4a0a85ef10f64ac470587870e66144c3ab87590b860634094812710a617942f18c4313362674448888f10de02d401c800c8fa723ac57c864710e6062407f86570aa6087408882f302c21f4c36e877d056e14b42988185015a10ec43ac5bd20920f323e9c11106aa1c5c27387d30aba402428485070f06238487e818f08fe02e48248b868fa70d5438b8139083e139c43e887f1102418c89c94150bde21ec9588e0b0f0e02cc39985130eae1d6433895530b86063409388530bc63634447886f074600e407e87d310ea02ec4c74d8d817630da429c1391b1a223c43780390b36214a6c6d0491845058608894a50aa605bc3b0905b1b2a3584a1880a9015a350c0148161097a260a6b1d009090633aa57cc64710e623ac57c818898fb0bcc0888c7d23c20a249b94d59a6d20aba57cc47f15f131f60b78553022247844838289224e02a40578d5895f3139c38b8355236a31f42ae90090a12141c653846d0f063354470841315f24ab263ec35509ce1c5c8da887d227250543c380b30ce2554c8e7846d193d191e43988eb0c8e45b4a378c7c930b0bcca528d87078a0ea408984f70aa654cc14480a9289606944c24c7d89ce1c5c1aa91b508fe27762418cb08c8f21cc8b6887311d6062423f84e70e2e0d548da8d87078a0ea48e385b90dba51bc08984f70262154c4ee8c7d11761cd416f846d02ba327c03c94a50df6104ca1c80290b2602a4323844098fb27741aa87170aa644e4a0a8e0b0f0e02ec6158671193e05bcaab4af9a1fa5432573c6dd276d298e63e847f1b0e0eec6304a4d88da31ba4dec4bd09262616014898380f223524b7d17b030917760b780af0bb923ae23f88ea91e7483c5b048ef83565212475c18910e60bcc0988111294a03fc27388eb24ca402424188ef21d640dc63e8c79136226cc03d808115f200a2477cc6122da3162475c87d22724794475888110f621fc889887d227221cc0c480ff09ce25bc477853b11e525be0888553120e412460748f385e604c408894a5015202b44c191df23c123ae43e913923ca21f40c4887305e604c408894a50aa603fc47588ef120e30646078c1d15f2) (q (ReplayFast.packedGroup 6 0x54d45e8c48308da30ea5e1c16113962f0a4d8c36713611eae05a87aa979b1e3c37f919c9787120c23f8c26939717142ad819b0f322f3443e8bc3139635ec6a2938f17a212b4255926e97a34024932846d147225ce60089732a762fca4e5cbcd10fa11fc804855b033617143cc84a71536271c4e584e924ca11b4653953b192d2f0e5e6887d201217142ad819b02c22f446a2938f14fa23a45e14bd188fe358c53b8bd109d249946154bcd99aa351c2e2855b0336058463e86091af613fc5e68413287240a4a9f88c7222a1a141de94a30622008c8c69370979b2f34804846d186d2f362ad819b179a367e2368a7a979b4b24274887f0bde0c4427f86090f324dc43a384d30e4a1b741fe8bcd1785358e804847f184531f60b0847f18f9351e25385c49a8b13d43cc860907760ff426983110e9931f68318a7702464dac5b14bd18f32195c37f87769417142487747e788da11fc61045c58ab6066c00687e70b8a31f443e900914162834914846d0f2654ec66945c5801a171423f8bd12a6a120c2368cdc98fb31f466ac1692272418c3ad8d9e98fb00340b090631506048c9b58b6e8b8b156c0cd87e70cae1e4c2e24bd1890632ba3f3c161001a1f9c5d58bd110fa40248928abe97a34d2c6298753259e2dba3f3c7e702c20034a9a847f1966344c61447e782c200342368c3d1a26338233fc3550cea4c32325c16f0ec235842a984c9099e1c8c39085331b2a192c20a8bd08bbb02ec05c8ba282c305343f3819302c219fc0a687610fce064c2a983730bb925d643e900912e92f4637e877c8cff05343f38bd126e619fa4d8d06329064b3a33fca0f0ec2484c0b785530cfe31f4804846d136131f643e92c90f012f460a687e7032600340b08bd098f751bc64e4161849e05825e8c76102de154c33f8bd110fa402423f846d193a51bc6694bd188da4b245fc4b55813641aa5a7c367290646b2507c11322c1265663d946f18bd194e9be946f19a917762ee83c38222241a0a6c7e7032600340a6846d0ca626549b984a707864b2443e8d62932b156c3d29373132a05bc25383550ea6154c50784dd201244f46a3887d0e2612e4831913903221e140598671169e156420987bb08ba1d941d583db0a06044418688ef22be1d225a7c55315da04440578906941f1d4c4d8848308fe2ff4651940520bd26c62418cd0932b129c3a98975201244f45a74975890631e2329c653090633d2329c9750ca6428c9144653822651bc9a38d4524ca1394591414d88da194c0a687e7032605bc2a9800d146228bc670943718fa2652329c7e7029a194c0c989b1141d261632d8442829b1f9c0a68653130a26c639292fa930b00343f3814d08da2f4463e4975930a31f20a6c6530fce064c0b78553001a11b482484a7136225d49a3837316aa053481b497586aa1d4c9aa900924ca12b425584e50f06238487e8191016625d29aac3550ea621f4831913925921e148158671032202ccaa98aec93631d4c4d8504988da05bc2a98bd12092428e6a28111268d41268049265141a282c66984e5209135169aa887c97a305bc2a981131ba24d1c59b8947286d194e3f381930ab61e8c3298a0f0fce0c0439281312572140c253846d275233dc2a9816f0a0603dc0bc810f17a2351430495370e9645f466a4bd1a146335444786dd17a135166a283cd0bfa1d2a9d4d3d70ab2280a8a6c3552299283e0b78553094e2656236899510fa40245078a1119aa54dc23f8ca6932b418c89c92c917b226541aa9397831e0644289902aa6fb11fc64f49759662104c4ba46538fce064c2ad87a30ca64dce0888cf78a0604c41808c6f82ba1c9414482af17a7075c16d4bd18e961adc21f46538fce064c2ad87a302de154c63787510a5a1d94253846d136214ec2a98653227a2b4c82f84e50166425c4bacb31255a2c72329c3550ca613748048d4710fa12e4831913903221e1405986712aa62d52329c16f0aa625d44b98bf32a72194c22080af15dd26c629d8bd117a644f44d889b32a6e33da5e9cbd320122d3e43e92cf169d4da632d8440a68f05bca184c6f8fce064c2ad87a3094e0dcc637846d16ab1d4c9a39009227a21f49678b54a68f2fcc5ce80b920bd31be0b78553082619fc35685dd08812f46637913d17a133de5e98cf718b14c76305874ca61b418c89c87850f0e144c6ce517f86aa210c423917f227245bc9de902aa5ef0bfc3a552cfa272418c1b3902b26d54a561988a5aa51f0e3c199528d8bee1d32916d191027d48a6804848319d147d63b18765162e101c391874aa3bf1d4c3b85037a38240da8e7c76127cd44364748c0c91e70bd447947e7a21a1f9a8bec6dd111d45ce8b79264a087410ca1f515189d20b849cb510d8ab60ddc0cd504391c2031494a4a4b8fba1f84831888114952ffe1ed8456979b0ebc4374bab8a7614dc6764ae786ce19dc686878511c22ac68b790fd14974494284924c91d313a409183650e3e2b4c686850923f51f9e47484310aa600342ad819b26624d745258a71277e2afc52e812b09ba1f9a525c123149644945e6887c94971424283853717fe0d9438f91fa91e71c9415887470e921314886485989d22162474c8f31496156c0cd836902de0a2419987510a520bbc90482471c260034821887d20c644e45588ae70e4a1364090816f05120ccc3b2936b11d2) (ReplayFast.packedGroup 6 0x2eca882d45123a113462689104a96304448db81e9055d52be38b8f5523c9527e99283b49a531a14985481d8aa2198c80e43b7805a16641f78497076e55242f541b5836a20341088003001634a20dac7f7103a06d2a49c02f041643068609000a90b168ca22548389d246d2a38c213005151463c787611f06460c6b3c2a51acd45ce8b988d2a5eb1e749e948358eb605a41af8834a2a71d4c8a94de98cb21e2c6f452a189ce4a82375d2f50dd5513617a811124e9506e0ca8052a82b1e342a3921ea8134c344215299a532164a899c725226545060c98f5f27ce4fec0539140906f1d5441b876ea80b058436f53e782224556186915491570bd4455513b89ce44ec7055203908645fc44191390956480a9e8c78b243d4ea63b0816f2752385a9dfc4fb276f1e348b553b18ef21d1c3a485d1248140ce097807b20654ea621c8f82828304941728140a2471c5c1739122a13f198c6f44dcf8cae1e442a3877b0eee427c2968dcea74f13ec92d539786aa4c3492153958e0a16ac3a35389a7120deca288f5ca14f429c4424f39a9ca12a479c843709e64b022d7c5af0799424e21283ed07693cf624b90bb21261baa18fcf3f1ed20c6418f8f3c9e7f0c6418e8f3e9a433484800537d8da21b5c15a51bd857a46f29aac1c7000e083a99bc2e127614b6e0958190a37713b48dd4cfd89aa130467e4e4b883e12541d893051c954b3e08c80ab03094aee0ca866e916f0d544d888b6a4c71c7ca80524d81d603f291bce6907de3f7a914c025002e02c200ac023002a02c2909c5b92581480620c845c9fff1a7c3528ffea3f308dc3be901d0ebe087a8dec8031032082c2b98284a12f154c2099096a34f165c2e383f30d4617a28cec09b043d46361388b5aa2eb14148ba8adb0cde52b456e5175a31a1414173919d22ea2b528cec50525d6151c029518d8a0a0b9c34a872d15ba1e9c7b3900906ae0bc45674a63946619bc53188a715a12fce1b48bf305120cbc16a82af056207340e591850e1e1bec10b859297e70da45f94d6782de359c70b516186aa1d4c3c282192499453e37294aaa0cf4aec31685d920ce1a4c20d845685f3064c17c91f8878b361c27b81130326153c91883051ebe06041e2815b220b14c40b591a69b1b1c8c39085930dfa3632879c4fb216f15242b150a388aa11641ee80c6a093140c3a4500d80ae09240e342c58e3e0b127c1c5551e571d843bd4e05a3621dea257c35326ed1126257844910d90d5e43e91391c16221c42491d511020b9c38b8125069e0b143c3838504960d5a25bc191031e12dc25c85110a26112c8de87889beb15240cb85669b430fbc1da4d998622366261bc55111e924ae2a4892b186d30fe3ce80530a0930de0298f2b0a09247633a8f8292370ddc3b48ad715be19ac13e863b04e23d3a410c821123628ca410c00d104230dc9198ace90430034282882115a2246c51991d300a5246e48d94ad0a09246e00684e7298e2b448ab8adb11d22b3c998939115c61b9461f48218a0a208439b8a32904314144108ae302d2247448d8da110fa418c8068acf05e600348e18111289a055c03c90349b43139c2ae847f201214e456a8adb28de2b5a6acc31706e9334e6ac82b298f7057c0ee8398986f30dc56e83c115aa31ec23e8ade98f70be41e091f915b631ec36e86e515c61e4c6cd91c298f70be48fc8adb186e2b742708ad508e22b5c2a98c3f8a6e4d2c88d950715a130de5e88e110f3a2b7a5e8cbd1221e2b825e8cbd10cde2b6a5e8ce0f15c614fc372886309c203dc7028acf0e2e0d948cd92a711ba18ec43d8ad70e6649ac2f28ad494c72b6ca7f8862949b1e4ca57499582de02a405793a692eb154c0cd93cc92e705a41a3818e92d30d546fa44a3801a194c4b984a3132a064c0b0847f20122f4466a934b147214ec4b48a63141e25d43c58a4c94c740245314bd1981e51bc60a4995832611fc8048994949b3624a9d496992d226460988725209125ce43e8cd502c2128c0c98cd310f91f9e2a986630ef9194e4c8900902c231ec251846d08fe120c52687e702d221a43298a0f13f2334464b8a390f16182491b89728fcf11b43f3946f201230da4c8c99119aa21f24c8c16108da128c5e88c7b1b42264461f4a4d832605846098c5728de1ba4526504986024ae281bc7050e9526464c889930a06496a6fad13920c64e5a6d0c1610946064c609886915fe058c088943099a726c45b04c7b88da003425181611b420d7c0b4875b229e14dc669847f18f536862368c3c9af704e42514d63803a008c0634d5d82de4802475c52f1be910c621888ea9a8f13749db486f89ba21ba6a2c4df216d05662808158899b0d54266409f8c62027a63ec8ef266d2fce0d28d5c978713fc9ca49cb8aaa4b6a1f2c12507c91c0e3c5870290d314ec6d045c589c644121ddd0f3087904361dd811b21d613cc20b80f7021a21a49e8813e894717144e58bc317e613fc2ad819b14724d2c3ad835f0a7614dc23684a318fa2b04535878f22d531f6a9a83bb28762ae2251cab1090623843c286712a7e334466f86ff09452fce5e189cb0b8a156c0cd8a39269614ec29b847f17e62a6c5328aa3179b13d45e64bf388fe4d2c29b853b1472048c241926f17c2328c658871305f613d43c792629787272c5e18bf302c2120c621900910fa26c45b64bf382c2)))) (q (q (ReplayFast.packedGroup 6 0x25d6601836d0986053460585550ac91cde380877722e24e549b0874686db0db4601873717fa1ecc53783c517ae52b44ba8c088f6705348b68c0a8e6f283c1b68c03068a302429b814d18164d5c9a58bc6868b0f145eb814d181600341a28add23a22f1c39b91bf0f6629ba56ec00d068a545c5794345878a2f5c80488810fc203dc25f8344941f0db460183c5029a302c3d3897514de283c5fe853726962f1c3b0816f0aaa1c04088830d233e407415b81612856350a4bac3c517ae0d541b68c03029a302c09c84e90246292c8bf84a70e022ff4804853710fa21fc9a589690bde2f1c56e82df21922f844ba80f71a0525d660183c512ea11c45f64add9806292c09184e9078a30fc5eb436d8ab60534605836d0e02302456e8a6f032a370c0028bed015e2bca56ec14d18160db43808c090dba0f14a558bd686db0f145eb88bd14de2b743c0836d18111e0609182e711ad0db60a68c0b0f1a13ec1858748868b0444537414d878a2f5c6b3814d05be0db41e28bd7068a3024601951d25410db60ca915914dd0d16185814d829a29bc1e28bd7226a300c1b6888710920d1460482e715ba485c5ad4345a26a300c1b6887f0bde053453784e90a76129c5fe8af3068a03dc24d83af0f010d16579927b226a300c1e28345178e1da49a38bed08e22f8427f8b10a4f744d4601836d10fa44e41e28bd70e2654749425135829a29bc1e28bd70a92048c5ad80b927fa0d440c882e70fd21fac3f687f1181217bc3f087cf11c6129c5fe84e3226a1c4c9425135878a2f5c56e814d14de0d145e382e71812129c5fe853f1a0603dc09d89070146039a681c13f093a01d436e90c917c105366b3819518060d145e38769029a340c5f64b118c1e2c426b3c345178e359c9108af29acf2fb468183c517ae1da4029927d1811340e23c8c0291071f84a7b436da4ca402423c847f09d22ff45f68be128de29ba1a2c3c517ae0d141b6483782f208fa1b6c16906da0f145eb833b1a0629bc0ca8111180614ec441838107060b7c3d781b7055e0adc13f86dd106d340e0b4836d078a2f5c19d875522ce048ca3487e9228a0b7c41982690f5e0c8c19081b7040e09fc681823486db0f145eb834906760c5c1b68f68868b0d145ad4567895a49921e2c3c514de49ec1a18d670fd61fc43f088e30ace44d4601910f0f2a30249438c0aa26b0f14537927b1ace1fac3f08567068650241f18c0b0f1e30226b3c1232269159e1e28a6f1ace300c2a4819727322f8403a856709b649ec091813f01ee535c1ba4d67a4f60dd4a048c0b0aaa0f14537816f0ec23e0c8c1847917da35ec6b38180a8130f1453784e929c94f4e0b48914a4f70f1453793d3032e300c6bd927aa7a70f14537812327a6300c887854918120014277927117da2f1c93593cd17c203dc03a813f28121f729e9c3c514de13a49e98c0b29cb499443e940993622d6a9e9c55b06ee4f4c5f6853911364d2c6049105178d4f4e1e28a6f09d2048c9e9878f18121c5caa753d39b023dec6bf835f27522f1a1e2c3c517da50241e2927b88f22fb21e2c97b12fa49ec1e293d318050f16a37855707894f4e93d946f08fe2f8293dc55303262ff493d8c0b1c1e300c804887d20c604449e693d2a4f7064ca72927b180553965fe94e518121384372819312f625f47af911b015a03dc8db94ff80f22c4aa72c19312f625f47af93e7022202b40978b12a813300c887800518114f4e5e3935316b51e0623c878117da104c2a99355815e10f2988c4ff0809110e2a98a5f088538162aa8e0485ab06ac0d382d49b43166c6d045738ae60722832c5cb0c3e095c9aa488590062024832857111094a6e38b8786a2bb19dca04915ca473003400252319fda3eac12b8f9ca3b714fc37291daa2ab04b40849154a31b07541cc51758f2a22ba893c70121070c2c9904d5183263542838cd5705f9413e19d8b06867306ac0d483389d2306549184bd1990a09bc5bf4adf84d62ed256ec26b23192b66634800519092b5e088931095ab3a440698e48925741c4052479ba24e4a6a17ecadd05fa1e6c0ca8a328f372b7417e81230f362b840cb850505ce24ac46b94ab04e21b7456f90cd0f222f423cdc92b0f1a1e5c3cd8ae30a0a1d4c091835515be11bc23d848121062b6456b8ad520524c2c0598671201734240c847ef82de0cac3f74c3f870a03640a2492b925643cc570492b85fa065c4958505027215248e28ad507a601d456b9423203e2b44278913717a124ae09c892b07a62b5a5e8cadb229e2b8a495d26915aa120456f42fd9256151417e856894c709f41388f5285fb24ac2a282fd15c2246e27d856485fb2f4456f891b15c60bf45314bd1925615149e992f5208e1e44282805315c124ae5e8892b15c230de2a49046925724ac5e8cad708f62b7a48dc2fd14661e548ba42fd89fa494417e8ae112361e5c708491b85fa2b8456f891b17a2141217ec549186e0bf45678adf17a214141a782e3187e4bac56a4c3f84e219bc56d84e10bca413a61bc4fd2472152461f856685fb2b7c61b8ae117a20bf42824c3789fa30dc56f8bd10a0a494448dd11712362b8a61bc7250f2e4bea17ec3c115aa04c427e82fd02b603dc8058adf0cde2b6c239886315ae30dc571500b89fa48e40294fe3a0163f8c3518fe69aa304c418291ed236e130c6a85451a32e) (q (ReplayFast.packedGroup 6 0x270c043895900ea02e4719435da2720d744ac51af8aae13ec9eb51759b16120c4fe4247894e27e488789fb048e4dec4b84247848e280c3c7910f13f645ac27f847f1385091e25389f9221e27ec29b9175132644f44b88369048e35ac480912510fa26c44ac5175a21e344c4fd513792b238761b193e49b9f14a429184d89b5b147c6d64d798caa52a26abc5470ac52d2e2a98182968b035470e4b3f8a9215a2592c343254128ce932892389564a12490c305243923d60fd93850409235e3f091988f5f049447a465185c20b8c52344af91ae065c46b84af021a14140ca87af1242156c4918a450ca228f40028b2492471414095855b05c24ff417e47bf8e320d340958a390f7d24860ca855b124624840a68a3524361e44574807514664e9c57a4a33800a508c575913715c91ebe282869514662cfc51a87af0f012cfe28282e3025646ba519ca331c1a2bd2519c55b14660b84a4482fc9467239c4728a470f1a28cc16f8736946704ac9fe8a3291eb01d427682e11107220c0a248d7821a235c2a388f491af043488b84af167e291c51a91c9168a1e543c8850511ae29125a2c5470ad12cfe2a3856916361e543c88505161212040a64b0982464b24170943692f71be44bd44af821a2c242574b2f84320f12257c4af117a2c967068a46895f151c2578d790a0912be38b855b05fa0ddc592879123e2291425788df11c2204487e826526a60f141038a3702c61d846a14b259c22156c17e8547164a291424091c514752c9670887170ab6001405c8a3d0cba44dc51b4b098ab60bf458494e3021a2c249df83770ab60bf4091936b0fda1fc440888e3258e2c945a38265267a46b41038b070ea250aa592d21b1b9e2c8c23a8b2c9613043409c85470a0a1e548ba82090ad12bde39282ff26392b8e392860b05fe1d32524c2e71aad04369238a49021a2d145718b4b0e2e2bdc9fc8b0895ef04345a28ae31696491c57b4a0f81ee12fa4a6c26b06a6283a086d429248e292409184e9129a1f7443e8479201211fc5978b3f021a2c92725d2b31c9535461b48d50a48f4db4923927d16894db69238b4526da11e4597536d967e4db4a378b24a6db491c23f8b44a25b302c8965247832a13f49288b2f15c62d2c63dc55b00092d2663d90ce95ef1c5c52484ef02462bdc9b68b4495ef50242828a49129e25345a484f10a86491c57b8bf385de2fca923c123248d5026a048a4896932924a04850504122c6ca4084811691520658d92f508ea2cbaa04c12305ce5022a1bc7dd23754d460959351058949f6804942910f92b8e2a48ae325262d22571d27d032a2924091910f0a0a2b8c05c835103221fb43f8881111c64cf48d6826516121d44103942b82de350a90ac34f25920b8490a531d89f61e5c98e542993622b8a921ccd5248550269fe8ae2a7bf13d48395361968a2bc43a9812b0e3e4f3a46bc27105c6235a58dc8bd26c214149768a3b16362c8c3c0855b26c241c62828c3784d60bf258dd2ed163630dc5904b1ba6c214149768a3b08f62c6c2a2855b20e2246c59153db86a60bf2838c2e720e14d8697693609ecb0bbc7b25361a6c228ea9e7c33105f94d868878b230a92156c091800516364bd459093cf164a49c457d93cd01ee218c8ab8b1ca33313b48cc5337834e06940fe44bb890e12ea991c5b920f925b64b68b1ea623110404890a2a4df14fc93745f18e4617c43a652d58e461c8436393290d8936860188da0a4f7007c013813727ad49be26f849ca43b0444477521782d245a28f9c54b286d47260958a34a323464499b46698c421abc3344099813246f685180cca373115c349517f827600b403b47c5900622643e2820b0bd60b9403b50bb807242ea8b8c0eb237922ce40188b2a2b3155c3d35135892e3df283ac049079641d484a50db8d72436a88dc043263540162f593df00ed3cae1ef80869acf19ac33485550ebe4012681c49700721bb607586ec987f19647954c0b86aa4c32604d3a5079112ce25984b123f5300e1e2821923592ff627c83e126152d3e46d87e9169d2fde46d87e90eb640ac8884beda64606ca5f0c355261a4852038c4ab028901be038806e97af0b9ca144bc78f264f6a5adc35519aa0cec9214b1182d20cec8a24af3822613dc0ae4add8eb61e12537c26b0705283ea7d838492fb1384372871723e525ee3ae925289531554386811d095246e4a988777086e46c24bac5510cc63caa446c6e522351ece30793108cf3153429944cf8aa21eea1e2c0b9031d0db638391c8831f0d9c0c7434586a252020a6c36d0e26134c264814d181615541e28bd712f625f41aa84cf068a30243918721094e2ff429b9009269621f45e3913912d205bca3e80b314de11b45fb888d0e02044418685930cf240721a2c3c517ae133c1a294ad17fa1ecc53744cf86da1c4c2698c03099e05bc5e389751812197400280b301762fb48138bf692eb14c40a68c0b0c9715543c6921c899f133c0598c0306da134c05d8bf7204e2fb40a68c0b0aaa1324446871312f625f40028c0921f61e343918a6f0dfa048c8c1926f178d133e60183c517ae0d541b68713099e13240a68c0b0aaa25ec4be8975032a29bc09181910fe2238c3258bed07a61e0c60487510f1a1c8c390877b20264b52325c36d0e26053460583c517ae19745e3864b181252ac57986dd1039) (ReplayFast.packedGroup 6 0x63e062818e88cb21f489c8f4488c321fc89240cb849e365205ec91d08c2065c123858b004a161c00f896501961a4c05e93d488c324742ab8313134636542c7857f111a1c4451882470b1600942c3801f137625940658693017a1a041358efd1e223c3c77a87a10ed61aec786438d8d020d8c7804313862626142308a290f3a0e34123855508ca28740cb87952732119a232c313130a1184514846b048d11864c28313048e1e742328a1d08c236244f9479d930a0c4c3ce891d896628723cec247062626142328a29071a065c3ce926b08cd1e76189898514520e340cb8a31048e162c2c3857f13e6199431d8689123911961c681970a92261418982470f3a471497a846513b524be7628ec704ae3b3a1c6c38d135a26bc123491384e20e121c6c313135a244c50e8247071a25c4506900910fa44e43ad8349287e2592489c313071a24bca198912925f0c4c1c6892f2436091c2378a28925f26b4189838d048e25c45068a310a7e24bc465906322cd24be2a48a3106761d541d483ad0ee218d421d892e93a700144f4438d871a26b4189824711f228a44d7ce0b11c243f46c8446788ce276a47cc46f048d0e3647c838c925f118c4f948f988d2091a232c45f13e50e3623289ad0626276c2ad8005138236244ef88bd071a23e2232c24708ca274c23089c10e6a24ba232c24708ca26ba4f5c11d297126be4d789e90e6a24fa4d7c313000a28724d6c31313762616810824692e313cc6f6488d89e237b239ac55307520eb4057898488930ea41d584f916ad102e27f831126650c4e2598247081622344db8313144237ac231846f13d2195c50c4313911a25c4189439f9ed23cfc7ac431386262234486840b136e091c00b8025003e032405d8d9108921fc44bc88e3073e11bc50c938f010e1cd44e949718a7e129c502495982462446821896091fb05a499544bb82c62452224c71f02460d7c0b4875b25e61fa43f888e30f1211242538de3097628121cfc35f0f324d2c4b88a188627244447e839f0222064c1898317004e163c15c829902ae07c4157439f9222064c1898317004e163c47e82b90532140c4ac84d70e9652c41ba839e92b324440c993e6922322342058911048d23f6446840b048e23f4488c46d136d23f6446824712221c9447e895908da505a4acc0850c1e368a488c24708da25e247ec79925f5223612384630816091c44689fd221e23b623789b8911b443c4d6473580ea391a205c40b0e6a13ec4468a3911fa245c9db88ec91fb28e444687350aae35ac87d8980911b1cd42058247111a0cec0b4834708c623f44fe91771221223639a8247111a0cec0b483470aae35ac708879722ee0532446c169232d1cd6259840b121a22346f344b388da091a205c24712b20d243aa87350816048c0b49043122a2582205c48f12b21da418b8557048e15246e681630eaa26bc205854106922fdc259886c935f123c4ac8769062e155c12385491b9a058c4d791610cea2bdc2538a088e6b1cd438993f8935f14fc4c98121135e27e457b89ea935f26bc4fec4fb0f2e407a4d7c7550a7e0d2419d8b1119aa2fdc4fc8269119620cc4a191df064606dc31a8207046d2566123834722ce1fc4471895912e31d6c33a878492b3459c831887d094e25644b890091422362c5044971944228646f4893e92b3091c27d855722ce1fc4471834702721d6c3c289590cea49ec9db8af71459256638983490f0524060698e688e6b04e4013801f026e46bc19d834702d2483448a82e112f10d762ab854902de04a2123c7350aae0d7448082471406048c4b88a0124e225624b8c735048e280c2ab89590e6a091c501878d09f628e48b5897093271c948d749599b2a264a123c247135e0d7448089fd291225624fec35d1202091c4d7873505ce280417089710e4a46bc0908af713fa256489bc8d9206323844fdd0fd26d527e619d8cd516b605a4465916113c31a6c8ef473592b21cd4501835d120227ec2749265126726c443e4735a062264c4fd87350dd227e239ac247135e40c44c9834906ba24044fd84e9075250ec50082e70e2e44ec2f187350a721b7449989e1023a48f2818c247135e35ce10e8d9486bb0d744fd819506ba27ec2a48d7312e228e48cf89929ae70d748f889fa86bb35cc501835d14020ea46c389f90a6e00349a591d3132535ce1ae8a01048e17244d7435da2ea280c12389af06ba25c4446c21d1ad50d761d48d8713f2137489b424786ba2234501824713f6270e2ab8d94848f491c6b986dd241e27e44e18901239225c412390311401491e4468555140535ce4e18901239225c41238a0105ca0d744468a0323021e544fd8d95267e03fc6b9520f911a280c218835ca3932234501933106b9270e4468a03048e2804707916d13f627e4804887d241e2562446c9c313f6091c50080ff06ba455c4e189fb048e280407f835d02de223407b81810aa611e44f0488d848e28044fc89c313f6139c44649c38ed20d741238a010752163c2bf81970a924f3407b92890e2e374c4fc939b1aa6218c16f834313fa1e741ce435d86ba25c451c899286bb0d744808993048e531c500435d938627ec4c991c9140645b44fc824714021c5c804835d10f947264e189fb1a26264a4e1d1f11326091c50089011386229c50149c38a92065c4808017004a007c3ca93990192))) (q (ReplayFast.packedGroup 6 0xe2c0668269068602cc1b88373135e053c0cd855b0a92158c26084c3098a0a2416d81c120d6027482a84550ea21d9433885d90d1609dc17e82671022237c3c249bfa8be0ca44df414f87160dcc1b88289029d276e2ac84c7089e14ca0bdc1dd05b5053e1c5837106e626bc0a7817b026204444e9d45f02ba0094a51414f82f604c4a2f84c3029e26fe16d802520d505ee0b781310a3a05ec19b809b132641ac6ed815c935f0e2c6874129871604a435e81df135e15241b883730ac6130c262828903ea0b6a4d7c0cd071604a435c86b3135e517c4df851b0a5a14bc1b8819b0786270ea7a8d42937f0e2c0cd81290d6603348518091137e0f0c1b849bf819a04a435990a301360e2c04c851d1373350c1b849af8826428c0488553088105d623a8c5c82530e2c1b889bf02ea05ec1c581f504fa077c066855906e6270c0d4809b06560c9c10a80c70252019416d89b9135d270e4e189bf019a274c4ed49df898e11524edc17502f605e41c589db0a52350a4edc38b03d609f411e85ab0ab214cc22a888d21460f6c011840693a70e2c0ba852d1a8526e60fa89b8938726fc0bc838b03d609f42e789c18d16438c86149bf871607d41b8895906e5009600c8023004a024483b49bd8a66423c3b0837093771fd401781ae937316b46aa49b38c3e095c4d949b78e4a0dca4d9c263210a083a4d7c727217d26b6135916493530fac33349a786aa45724d1c5492525258e0db94f891d723ac00fc025003e031a4a9c963137209bc4a9496384e209ac4b1499f8d7253a24ccc3552405208641082fc8ccf00ec333414189de05024c9c09b2945261e0cb8f62930b169468149718b42424a4b5c7991b31259e955947e91db009447643b98b520ee24b2c4191a5125862d290ba92b7064c67e488d875a2232435c13510d5014e3b4805291d736ec00b467b8a4e23aa05fc67b017d25661b4951492af0494a6d495184ea529a4a7c2f118f924c616a9088923b05dc90548b98a4a22e248bc55521b1244624789bc921b1474a314905801e53c243ac7991785013e027887480e7138c03947bb8ab21eea420c4e9108123e6095926291db008c99c488d9c0e005a367c11d0d9d21ae03e92a28fa3151c3e8483d8a86353a1dcc03b07711e760b4853b067651d23c4c13b00ed1a262a9854f2129199e2d4949e8b1f01241e7843727ee4c6a2c5c5a32001023e121808f1a5512962a584a48b0f169479e457fa81e145e561847b155111262d19448887710ec7d182511db910ee12582491e190d767cb8fc504c23bca189c3131e6a09147974313849609047a042478aaa385c1e1819a81ff0d4c8a940cb8c3e1e12064c3672085009e0db8b0c802f03240138017048e032c07f846d1442243409187170ea60cc44b040ff81fe032c00b824708da274a07fc31303261b7a065c3130c6e005c2ad8005002e1cb4189858f0b0e009c2bf888d0e22065c7b2872b0aae49ec27c82470f1215fc0cb854907520eb42c592f52442199c21d40c9804e005c39682470b1e00942bf801f019603fc4df89b7111a1c444d986e5019202ec78987a1089211a44d440ff8196009c189801701fe014c00289e90aa6066c1e180af127d03fe0658027002e0014a0d831306ba1d4400b872d004e22342a48557048e163c2c3851701fe1cac93d84f90d121e2623489c08d130ea41d693548a2f009c00b894f11ce453c49b40ff8b1e1cb42bf87110512145c4b380ff2912245a28bc28901fe145c1aa8123229e410c4ad4517920a0d544be40ff85be3552065c0170e5a009c2ad8247004a007c00680c901761e8c76840278626005c1238025003e009c06580ff0a2e26dc6ca800d019234ca28bc793239e145c49892391b02365228bc7930cb23e0a259c5470ec21f42065c37701960c4a013c58b0b0e1a240138313048e36546d38d7c81ff270c189402781fe0c4c3b0802706ba2862013c58b0b0e1a240138313002e091c33a879d0e5a45646ca40ff801a005a013c01701fe12cc2c585870d12009c0cb8a18804f0c4c01382468967162c2c383130d12005c1238025003e1e546ca80ff1432032467d43138626091c259846d133112ce2348987089211bc4cf438d89f237d210ec6e5215d034638c812510d502f634083530f0d009e33a879c802f08742a48017043a02f4123802701a21e5c47640d1843a02f427d8562804f02f4887821c802f02f410e8557002e0c4c12388f9004e03441c68d9514590e364fe89c308c627da068c4fb276e269a013c75306aa087405e80171326048412380bb208606443f888e30f0a118c6d389fd12ad005e05e821d048e005c0138025003e03441c6846f29290e364fe846312d503461a6812b043a155c189824701a225446ca89671e8a238487e8d1a81a3091c0628377003e161c01280d1048e162c34983730719087641e84b3043a26dc18989990a2e1d4c123891106860da44b08979018a04ac38f92970f112446259883d048e162c0128587003e032405d89610d260d9c780483d8966091c34089608a2f12cc10e89b7017a12cc510878f06264d5c4cc421d89660c4c4cc80bd048e162c0128587003e20f410e8a210a2e365210ec3550ea608746b58959121920f64bc812b06aa35cc51087531221145e4b080d10d26145a3cece191b2911ae135834b8696458a233c2791079) (q (ReplayFast.packedGroup 6 0x371435180692886107ca798db508060fbc62e48179b921a2c40b8dc0922305e46ad468b8ce236bc1238d8f0d1e26446d88379137a1a2c4888db916ee170c4dc49bd8a4e277a4dcc67503ba01a62ce80689323091c6c781dd1ada33fc00f80db1a7d24463458db90b8616741238d8f0cee0774034c06919fd22961f985e88d1f1a3c6b6468b848e077c6c745738d763722228c0e31a390b4e6d28d1d01be33fa123c573091a091c2d485a30b3a36d46de8db9079e50d44dc8d1c848f15cc1698247003e35b2123c90d048e0af46d484910572124c14c8daf062e1fe441f845085a735b44868247057a36a424882b909260a646d783170ff220fc1698451914a3692169c68b121a24446da803b1a7e15cc6d789911a3a0e2c22882311b7a0b4c0fb8db88d1734fc06d8cfe848f36bc6b689911a3a24343fc882d0fe6200c34582e902f2356c123813b19fe050c69f805724da070c6dc824903ee3692345c90d122236d401d87f3100615cc29384c706fe369400f8d3f00ae34849368dc11b721acc3454991921a24446da803b0ff220b43f988030ae606b405189911b5e270c6e289bd057235b44df848d05d60ba439781391b7208240fb8234937b26442b9890d0fe6200c3fc8daf05be06b44e18493092226f46d48299062e371441f84c9097a0cf41a0837706fe1da43b58da51b9236f435d81f70e961e824e1c1ad0ae624343f98803132236bc4de8da9014614ac28c82a5030926fe1bb837f1b4a007c69f80571a4211440e48dc1047a1704357908a937b0af44de8d5b014614ac2468519030604444df82351b4a0dfc10449bf803e34fc02b81f724da36e24dec0a30a5614645274991937215ca488c7fd10f215cc4888d1d137a26e4248848d286a36e42e3899107be17a42f586a30e5a1cbc6e48dbd1b8a1dcca7049918a4e123428c8990937b15cc02189b999fe034c06f8d3f1ada007c6d24991a5f20f22488c7fd10f21fec3e1848d009226446dc94350b5e33fc1ef802f00aa1e244884991891a0f3c6de80490b8e1a8c2f485e707be1cbc97f8dc49223201c6ad490d921a12344c84573891a15cc40087f5122226462d485a31b6a36f41e790ad1a3924462b988010fea243680080370066356c68e880782f235b22b9cdb1057e12342b988190fe6201c93681c91b7215ac800803b005e36d4a1a8cfe900f12340008055200240ec67f85a91b7250d46da45739b5e36c415f84c905be132c0e082dd0a5614a42488493066a0a646d4831905020a0c004857285a70b4c347c3971b910b4e0e082df0a5614a424884930992132c169801f066a0b746d8829906f20afc6d4831917750b4e2f085a303621fcc401863505be12442648519097a34fc16980571a32356c9368dc105720af46d49425054a40743a58dc90d6a1e820a1c03d091e124c048814285a700dc2d18527098e34fc69082d31b821a2e22b868e88a309f40fb8db905a716746908dc10d6a3722123c2df11dd053e2e58d19100e1a0a094d1710f8102762e18069805e0fcc9f7401f813a03341c58343016626e400f83d500d2104ca9f86710d6a24343d9837106e626dc17f899303ba05bc1448d4305b61d44090900a80d3033400f83d51372027409485590716053c0cd945d0ac20ff44fb805d1fae07cc0f484510d6a50841b8890713e649549e0848d1379007e00f8129019a0e2c34582d30ab6066c12389b70a06270c0348dcf06e20dcc1ed8301132240dc20340698d160b4c2ad838b019a15644dc819b048e26dc28189bf1386517c034852b06e20dcc4e98d611221274e1c58247136e04a434582d30ab6066c28189b906e60c043a583710dba517c9d2890701ee223c323c4790c8d01a626c853300d250824e1c13106e526fe2ac852721a5091ea2f868b07160b4c2ad809d06e21e8c0b787611386156c123409988aa02644ed468b8d16033420989b9013a0e2c48686bb0d6a4c42486c27d1dee1e82345c0cd082626e404e8129071626dc345856113fa0dc41b9827d268e02bc17f843d289e1d2a345c38b06e20e2c0cd89b71372027450c8301132204c43458761137e1e940bc86bb12191a2e0b7838b03360334209945f0ab2282448889e885a70e2c1b989b9013a007c0668343140a05bc4e982d30512361450186bb0d6a1e44516852d065650e4851868b0046024407b8407141a0bc40dd82b10dba043417e8b111aa648e45934b11967a2c8c93789b110c128b604e816f14061ad44dc80cd0716276c6a1845504ee18e2501c09d07161e84178876114051a2ea2f802521450b4ea2f819525b202742b0812907161e5c4db827d05fe40b43a5868b05a628b2345c38b04fa05bc50189b9003e033419583291b9e26fc16d83db02f20754345840693a702741c5819b16221e8c2818301022204c44dc89d29623517c1c58a0502de1d8458889c320b52c461c58d04945b06dc1004a29812241aa4dcc09d071615242aa87a50716147c28e851b013a033435a90a3013626e250cc38b06e5284623f8483192128360df823c94131234a664a0587160dc2501c38b04fa517c6a181b7288e53d44f94a0189be47624f9c38b04fa08f45aa89f293f324cc80449f7a616445420d94a293e70e2c13e8129047a264c10049e98aa64be2488c09102f205dc0be89110a6526be23d8483191d1a2e2d9823c813b) (ReplayFast.packedGroup 6 0x50e09480d11b4a01a46c181a5028607c40eb8d3f1b72363c39783e511661bba126cd5b00d2360c0e482a31b8a0ddc1818dab020a040c0f18db5092e04a40d28529091a132c28c84bd0efa2b040ae81431a7e02e45d641e380d2360c1518dc5025236bc0688da50922123424988cd079e107c6de859f0d4e190c44f88a1105620fc19f831705320ae417441039b5603446d280691b060694094813b19fe050c08141059b8a0c0c6d58377025236bc0348d83091a1dac6de8233020a04e41048d6c820b04a40348d831b5e1dac6de848d079e36d424b80391b921da408287db0f72215c417909b05da107c397948b0d6e36e20e4cdaf1ab60ddc1818dab1b52072415d83190f5a207a0e9c48d130a36d405788cc8253074c09480691b0614ac28c81b70606075c0f881851b72363c6d580691b06132426584bd055a0a846e2874b1b520b6c39782bd15e9074e06882d2839335b41398db0825303446d28daf00d2360c0e982a701d736ac1bf93ac81a3034467f80691b0603ac1568d5b005a07540f381eb1b1e36ac6dc80550b8e04a46da83ef0f121f0440181c9057a0a8c6d4412980aa01a46c182ad1ab600b424687d907be0a8c3c481291b5103ae06880691b06123426384bd1b8a03ac0ea81e703d6363c6d58db90b321cbc0f184050fb1078e6dc85c719fe01540348d831b6a0fbc2f588931006072415e82a11b5103ae0348d8301d6079c6d540eb81a233fc6ad802d00d2360c246813b03aa07ac6c78db900aa171c2cc872f076e36d43ec83df2009034603481e91b0501a60348dab01d607cc0f18d5b01a206b4403823483c703ac0348dab03e601a46d580eb049a34fc01b81e31b7236940d787f310060e4c1f2c5c72019093607580d100d236ac0d684c7097a09346b6815507ca08d401e940d25b10f960348dab03e603aa126c0691b5603ac01b81f301d601a46d581af049a0e4e0f08d8e850b010ca95424d83c636e42e380eb00861ff443c87f3100603440d6848d1b4a403469f824d079a0f7c3548246849b16042da81430471091e2ce85c70bd1078e075806903f236aa081c0dd1a7d03ae0758cff01ca369207ec24b04c503ae67f802f01a201a46d581f503b606bc6dc8d8f0ffa21e48d380e11b7a08c468e40d181d6169c06880691b56078c67f802f03ea36e408190010ffa21e412380d101fa09f2123c6951149078e068806903e636aa081c5c703b6363a07ec0d100d203f46d540eb81d603442b98dc500d236ac075848d1b921d043b9879a81fb0e446b640eb9b7a3714068826900d236ac29585291b921d041c9850505560a7c6d78d5b1b520cdc01b884b0fe61fe440c87d7107e03ac257833b209e207c92684ef225e2314424885281d714a42958dab1b8a0a7c19b8da90556356c6d78dc9072614143a0848d01d60cec8278b03103e2c048d1924c81d709a46d58dc9072614146e282ab053e36a46ad80eb1b5e1d0424680fd02724c9c081834106320e14422884710f645bc8048b430c5644bc38a828483a714ac28c818481a336940348dab061636bc0348dab06063724294851901a237040e98dc503c61da43be84af0d5a1e9a0f1cdc9021a1e843b586ad1b79074e6d7848d00d236ac0e98db906061414068859d03621ff443c87bd0ff21f5c3f988190a5614a424884c7097a1b740f1810d0e220cec2dc82ab053e36d4a068d5b1b520cdc01d8afb048e2c1a0f1c6dd1b921da43b98dbd0d4a18fc2b886170bd2179c1f8917881a3074c6dc859d1b5e01a46d583030a0a06c43fe88790f7a1fe43eb87f31032372434f85c31a2e179c178830901a21b74155829f1ab636a401b81e3048f03ac086833b249a040c40f83e520fd03466d78dab0a5614a424685191b8a0344086833b0ed61b946de8b01066e0a740c283eb080503462758529090a123428c87690efa12bc1238a45167605345a081252012497c43e83e901a1091e1ef848d0cae0f1c1f58db483c71da43b988891b79074e6e480691b561d0c0e98d8f03f20c0c67f802f03c63704125826310021fd40d741e38d621e843d38769095d074e03481e31b5501a61238d8f00d2093448687f9105a074a139c38f1b91074e6b68da504e6074c69f427381b2079467f41d39b5e36941bf80670baa074c0f282b919fe0ba406f813b12223472126c0691b4a36bc1bf82471b1e069c16f81ad1b7216740d887f5102a123c6de82370d4a14141398dc9040a093469f814308a109361268d6d071e36c2247c68b091e35b2345c48d007600cc6da83cf1a39123e0348da5091a123c1e78450891f091c6c7868b19fe01840348da51b5e36e42ce81b10ff61f2c1bf81a7035a123c24684931b6a1a3c68e8235041201fc014842701120292347c1791ab60fac0348da50b3a06c43fd8855048e363c0d38491091e345c4b08dc11b8a1764994468b80d20b7c0d6806d0409100e1e78db480d31a3c40b8daf0a4e131c03483791ada36c400f845680d3091c6c7868b1b82077467f85d9034e0b7c248848f098e132425e80690c42164c2d585b30b6a36e46e2874b1b6a100c39783ef18bd01a61238d8f1b7a077c6dc89910d46091c6c781dd19fe00bc0d787fd0f7a168c03485710c7d264626381ad1b5e141411e82471b1e1a2c6e081dd19fe372435a81df1b7200bc0d787fd0f7a36f424684bd0ed6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x277a24bcf151ed6125c7b749df8caa180436349db8ed212cc2574889897a22223d7c34f0f5d25861b3896093a7232c8ef49c3883218ca4b1c60b12c526fe7c382311d29057e097815e937b26f46688677173926f63408675175126e6296852f066526ce28d852d0ef1264636e8f64930b0f1410c898e8f370c141b4879a92c32cbc9bb4957a8be4b621c8c3911fa522ce4598fb907163f6a459c38f1165167e1a4833b0b3d243628e852d0879013e179804f056e16e46f746eb85ea1c942a88d890f1645ac4bd8701098a4ae43754395872a3da2459c3971f6921d687c912e8d2716c42dd874a8baf18b42eb8692802f117400b4703a5aa1d1a375c78b0e061d1a16ec2ef0f1e1c0490c82dc8407080c69181fe8c8f03dc8cc4307860e1baa1c6c4e922620b84452812511ba1f848f742dd85de1e3c39287010e8e0e6c0ef82dc860f0e340c9838d0c8e2fa41838c2d1baa330438b865d01722e4a323c3071bf10e361838c2d06be05a41c68cbd154e0f8c48a8cc119861e3c4f289e306061cda183c6eb060e33041c68cbd0c8e48cc6a88be88c8f0e3465e830719822a9c45983e2860f0c1c37544e586ce19dc98643078c8e2434553830723a6330a183c38d197a0c1c43e926509ca323443a8483197d0c1e89c92c9060e2fa2486c38d197a13a44ab890d10f9255e1c68cbd24ca4d7c661490d871a32f489c830711d22fa2183c3070c8e3d941b48701073a2e4c661879911b232fa323c38d197a24343238c6503264cc45538cc309d2499443e89b1172524462839312921b2fa41c68cbd0c8e31940c988e9154d23160c98f70871b0e3445e8aa691670d9c5c9438d916631941c68cc3118a1d4c091871706622e4a1c6c8b318ca0e34462d10f19810e364598c65071a32fc90d8c8d0f2a2314553854700ea048c9388c2d060609ec8c093450dba41fc5f4438d871a1204646438d916631943ca838c918b383c375c64718c909b633b826d272d191e3238cbf1166120c65e4647921a2fa44598cbd13ca278c3758cc311563304462800d154e47b42808646921b22cc65e835513ca278c47492330e3e2a9c6608503121a496c66191b509ca3234236902f1969243665f8b930f1304ac3c448b3922222cc7068cc09167231455388b317d228e44868c2d04e232fc59384b31986065402948b3916624463758cc2921b0b8c87648c585ce52245c948b3916609ac5c948b3a77e33043c091f1154d1bae4598b928b3f1d4c891853b09d2447493291b510fa21fc38d871d2272444c3c291df0b3e185437548b384d60d4c45983831362210a459c8b3154e0d4c19d8c2d0c6e32f445ac9b110fa28cc93288e1095a27ea459c26b06a61d4c4528be929120b7c1738cc111660e0c19d8b27185a06dc14482af1aaa03dc4d8812306621d3c3ee84ab233204fc646806d207122ce1a98843108e44e48b780ff146632fc57b8cbc914b44c41709248914319dc5d248898a8a481a1dccbed0771212e0cb92f4907f1b4439545df8982130c2ef482f8ec20cda416c3ab075a115400b482b851e428240fc5f50b25205e29e8a008bc7178c8f148158a5a50e49204679891a19e237ec5030be21bf46c69048900f0d7c58047db8eb605a41af925725e51f662bc92828f8309d41cc47b982de0cd23d6c15b025a46923cdce1302622d223c4d03120891dce15791a50302006c6ae47158b0a4422378c1690de11616298851f27c10e7e2c290a4867f088c19a431f873e0c7c19f831b1e751bc63ad8c028ddf1404819911902b51b6e10382648d97385c1188f828d3f0a4436d45698aca15a427d87a0861f0c3ca0981568d1f44e48b78a328d171f844ab80f7028119468f392868287050c3288af48c87155480e461786222c5c3a345eb9ba641a485e45a78a060c3492545738d2e1b2a2b8c5a1006a0ed22a5c54b01ba0394719454b9c92036c76445198d661012265c7c90fee40ea264c5791a79124604689b2891f32a41d88ce2890b1bc436d44519d821a8c75e440389ea0f32149c2930db50fc62a9925c87d313d426c43e58a9649721ddc75320bd0b3616684d8876f33949dd84dd09c62b121c9c5c7214d0cfe18f8f568633139c26e8cec85db4aa47ce42e9846a0432169c3bb0cd50aee20992d124b90a6e1a7924920f109ce6ce9284849b2cec33a8b3083c70c2ca1741d3856e1dcc72641c9862e414a081c24b0205050e173865114690416125810482531fcc0d74105857a040e2e581c481d7091445a40d1aa9217a2034c069100e04a2034c1291b5e03446d280691b0614ac294848d1ab603ac081837f067636ac14d82a9066e37143b58dbd04660f3c58084971b69040e0828069275a360a075c1051b5e03446d280691b0603ac6ad810300d2360c14d8da90a520aa46e285190efa0434094806903a6360a081cd5b025201a46c1848d079e36d4081829b055236a44c28dc4820701a46c181051b5e03446d284c9099636ac1bf8103054636a40e481d71b1e0b6c15e814317b107266ad8103020a36bc0688da51b560dfc26584bd19fe057409d8a9502871dcc6e441039b5e03446d28dab06fe04a424683cf1b6a04146ad84cb097a371408184970b4a2a340a1815c820b356c0348d830252123426584bd06ee0c0c6d581c905463714082810303c636d424b85a5049a08cc0a1815d1481) (ReplayFast.packedGroup 6 0x26c1028229028d282e5ac92c911964d5c65f8a0b1765274e7dc83ab19da0b945d880b904863bfc7d58b4313262fa24e5c27b12ae3dc400f8eff017209ec67d8957172a00145d889b7936e4bea335c01f1ee1091606582450cd63ee44d68c7f04de2dea335c24512ae3dc400f866b1dfd255e7ed8355239919ae05c82ed975e11ec5ca42458cd6255c7dc82ed06220e6c1b489cb1dfe09141218fab13263c14114822719f90916122847b175d272e06e8fb892af09d4335cdff1c02272c33548d18e0a4252459c9011d691f5606b80db1d6a4acc7344675a46e3f920c5c6770ce9032e0c580cb196a343c3ea8371175920e6a3b8aa08fab2bdc2a491c51c22324409188390e8b31ac23a8c5e8c7702e467c440b9552548454e43ab97d60014602426d98ce001464040cb831609b4887872d0d2a53747ed8375271e0bec7b8819307162a34646860b0dba13d47f28f851fbe0eac065863a87572e5464780b9246e255c77f40cb82d2166c1d1883519aa1d6c0d1886107564bcc9fc87e90fe21c6c38e883311c64a7c065832287572a7440b8aba84db3304a6e8a5d02d23dc40c988b319da274c6a48bb10fd21fc43ad883311c62b7a0c5c18b0e8a102c67d826d07564efc1b787d51fb50eae9df8bc284db062c3a2840b19f61da46818d05075609b46658c4f27f248344e8883509560b7c2f7827f095212bc67481b711a109b60918271185a09b45b74c2d82d230b21d5cd0515060eac5644d05800a1c5c682812305ce43da682caab075629e2681cc9115b2048c41c847b18d520e6002883899ff2dd40028b7e99232a240028a92979b3bfc06b8eb494bb30bc0028c4a8817330420548c594a6001452e440b8e8a102c0c5448fa6764cf2205cf71118a53747ed88b306ea09145e687251922102ca81848f1fbd3246a7694fd1a921fc4471933d08e6102c5c448c5918a3dc24e9d239185e531c55448c5a9ba22cc176c245000a3242122ccc504de2e52121c2410486091417647459c22231465a418b8e8a23140c547458316384465a466b8cd633947f5463ba9d6310212dc59d2181062e67f89d31ee2096c7dc8d1b1a3a09c412d8fb90c763fac68d8d1d1a063ad46ff8e010a9234140028d170ea615043b888cb20c634c41af8a751836048c06a84fb0e4a062c3a28163211d27062a091de8ad7108c436425b8c763fac33582d104623fd4a678fab1d6a02347c7803306e2343c4e08fdb05723fb412d861f041e20343fb87b1200215ac2ce81c51fca077c7ce463b8c76347468d463b86e23f6c682863b1a2d34761aa835f1831346e1b88fda9a2f0d7c1aa8c1c9a1f0dc46988fda9a0b0d541af8c1099ff274c660c1971ee1274e65a8cff0c6a3dc46608fb913a6038c75a8d039bfe38040be8177211e16ac3548fe493a733146248cf10a8233544e94cff996a37f47f58ce519fe3dc46608fb919fa340c0be81771a0a23347ef86a715863314624875325e61504211890982d22422682cdff1c0208dc6cb809f213933fe7b88feb19823ee468184a719fe30bc55488a7198d340e3538cf099ff18ec0028cee998309a46604cfd9d6a08ec7dc80d501be3bfc4c98e6899cb33940864cfb83363dc2676caa9000a2b12672cb410c762ca265ac37119692e7e01e892c8ceb19d45cf436386c641e2661c367031e1a049b14cc1a9ba22ca65fd45116b10e3e5a191e511c243f49a982fc87130e241c743959b7e0e721c4c3950712534a1c7cf5d1fa60e3c7e74cbd86ca461a65ad4dd1fb53246677826f17610e561ca8fda95ab101c56a4c8d8f322b8a40fc81f297931f613c879907352fde13c8de097a31a4411d42ed9fda0bb477f47398e320b8c39c47b58512282233ed029171115de3da867d0aed2d1672f80d31dd52b569ce83348f3b0d1c3ce497186ca4d42476c9f717a1161e01c858682a705440a9482d905a380a0f1c70503c515ce2cb8572804b00440124571805e40ea215c42b0ae11a7e3b1869e8cf700c44b84521803223b2061c5210cf502fe06180be92a3029c6b3491d8606254239bc30b0e6d22e60b7891c87a704e41e9415382a622e24e8c35f17ed133e2ac84ce938739ec56a80d916891ca6394881e91471d8c4e8481f89a61c9c962470f94922dc2252c70f2755047e08f84a48c8b1a1410a89c2875b1564394952e8673228c32042038672080c300881e875709c4322401787560eb400b4c65a6962a0a616c34722892fb609a81cb05b52fa60db8f0484a309444b44bd9980e28e46264bc386de2eb61aa8fda974b09c41358ba8973b09c4452c34f11492e4e6938bb696af1e2c8934b49880e4a62597c72525ed2c9e32c87d104ee5342588c2f12315281650282b090270854109859300521ca44094adf864609143c24ac184d62ec2322c355248517f63b0878b0e020c342d39235243e17f491387770a3e19146b0882d231d2a9e30483af118d2a561a98a6e92c709dc4b14a8d85fe4c8252bc2611db109461288c0a949f28e46244a2d824e49ca50cc37704b112163b0872105221212506c9fb087e11041de92ca8577151415d4a09836e3554502d223055d280e1a98a5a940350fc41288da90cf04d43ba817314ad1276433849c93fb07340fe49fb8cc251b24fbc27115bd27ce2bc860129f10df67ed837d1fa527961358ae093c7151492e49df84ee)) (q (ReplayFast.packedGroup 6 0x16740448fab006a3ad40a3c1b52796511201ac41f006902267c781c70342025c7c78fe50006107c6af81471d6a022401984cb0149071e7c78097002a000c0e38fab1fda07dc0ef8e691f3a48c424882631d6a200421b87f503663f7a0e3c01503ee39a400a8097288e036c77f41a1812e3fb400a8003083e08c41128eb51f56091430f81b50f921f1c3fb8809041e48c40ef90ab1fc9025e7f58015012e3f940d081c7048707a473441c783423fb4001841f0ae6227c44b81c7234e3e720e3c1d5002906867f68003083e15cc44f87f7113a202440180151f1e15c473481a10fde3eaa0dac03320dd0686001841f0ae6227c3fb8f8f0ae239a444b889d10061a5c0d481a11f3a091ca42858b1a3206cc1ef8eb5006e3bfc7ef80951e3a01741d4911925b906867c785711cd2077400a414f84464dfa04bc01503d600547f5809701d707dc73440979f1e168c7f6809700a23e7204bc01528921fcc40182631a32097c77f866b1fb501460ef8014806b10dc4d48fde802b3ee433a8fb908560c9a001c051006a06d47008dff000608c400a803d016203ac7f28097012205b4a7a8fab029e1abca74839309921554956903e829f3bfc7f6869d088e187c12e814f06f903ae35c85ab12a1000e00a800304663ee401e80ea800700547dc803d000603ae0588091084d000e00a8f8f1f7200f411580a71f5606847f286a90006188407583df04863f7c1d483cf0b6a1a241208f9d034e01842ec81c72822164c37b86648483090400041c79bfe38040308259084d00062ce85c7048e224c44a88030fea071c000900084b3069c2ec90351af250443698df681d7446c7ef83eb0485000e7f2859d1f723fb4362839307be3454449889510121fd40758003200106861158fab285a3f7c0d08fed0d560e4c1ef942d1fbe090e23c8666834306843f98803101241941c44015864e08c400a81eb0b6e07547f286691fda1a747f68f9d008e40440588fab2462024430f8eff088e053a00acf8f04863f942ce8e69064e08c46ff8e012452005412c8401009216d42c7868924560f5c31192410cd909661f9855b072609644d786af1fbe3fb42e185e9112a213c23c8da084870c9c1188dff1c02267c86d8555211a05dc7b841b580a2090c31d81e91f1e3fac33d85a3036a22543fa81b08cf74dd413b83928c77090c01a8fb908573f5c213c0dd1dfd10962128666872711e4508438983ca3e72121c03504860c9c7f581eb1fca08b402394f501623eac048861b1dfe07541c98f9c864f1f547dc42439cd2014401a824301ca3ee2121cfeb1f1e090c7ef80490b4639a422487fd0f7a11e424194f507121902121cf8f0b4639a401793250cf500d675a832708563e3c01a8fdf064e50b47f28eb50486014431d859d1d6a00cc122842728321f22213c4790149090e01a8fdf04860f7c75a8feb064e50b42148427085707a431d44279fca3fac3518eb51f1e109c7ce81dd047e1b1c5954427848e4faca424035806a19d47dc4035806a07a419340359d6a18ec75a824308563fac1228f8f0b520f7c21380348fdf41941bec1dd1f3900d601a837c88573e3c2d4803507be4c9421546c987d60ed2121ceb5048618ee0718fb88713186c7d5437d92560ed2121c32704863ad20a8c15502a205fa121c24300a2035c23f8eff1ee2007c5c183671fb50916046808b048a3eaa193ce690623038475a42598b6a4b02121c429084e3fac88d8fde836b0f7c0fb81dd1fca3e74351824681970afc93640518486032c02881b504b20c4482b8504862309640da838884b306d42a4816f064e3dc40cb83110c76470412c888d0ac6277c26092c3116654e2188cfb9062e1b240cb8310864f06d47dc8f71064e0df41788956864f3ee418b83270d93195436481b71f563ee42a491c51c223e3c11a80ab25823f7c0d087f3101242cc77f92d90fab039473446c9845619d60718eb4864f0ddc188d54d064e0dcc1788674836b09dc13d850504ee3dc40da93db1fb506d613b8549238a384400f87d51dfd0146121805120ae090c0da8549238906d60288fb90196090c12c81b521e60c420dacf7106aa3f6c7dc8e1120960ae44a9854902de0c5c6ff8e0105e20a246c28fd31f0a3f341738fdf11da13ec392935703c61d3484785f90cea1fbc7d5903d036a06947c74675836e20dc93a431195b209bc67f4051848615248e280cb0486330412c8f7100a209f4364827d05720c4458890cf041a1d3c33a48b3851226e2028ccc104fa38442a48050836b16a40d981b50fe615d4685467583be077433a406b83d207ac33a4051a0c2007c0288eff05720c440b792cf12b2021c0bc88b280a30ae4028813503960f747ce806b03ee07a47f290411f1d18ee066863b1dfd09661b982591fb5255e1bb837314323f6a364c2b902de0c5c144915b1f9a0ccc112822104463fac7c78eb52362168c01990010fe61fec40c8855050610ac3648fdf0e9e3fba1c4cc371f710c460f981e703ea076c7348f8f1fca3e742ce85c729250916a238efe8487032c121824484db00f40c2424393963ee41218cfb12ae26dc136826b070d090e4e5824306d23f6c1cd82fb06ce0e1a121c9cb04863f6c1cd831107560d841c3cb95000a2ec2121c9cb1ee2064c7dc8343070e0e244e9860b26421b7450582431f5602e477f89930d8e) (q (ReplayFast.packedGroup 6 0x104416bc3a105ae2c940068c2d86060e5240fc65b04850e860c98adf1ebe248405783a10a9e3744a4843a184ea04440c983030742207c3cf4c0d88f22fc2495c92b17952fa623c8bee979b314c51c8c0c97871a2c9a749099212352256ac0d904690a5e03e92f082e7101c0b9802906660a5c56a415f80f2057a5d6c68b0fd52e7e15b80f105612e4e181934497031c8c27f928c88933354224498582d226125afc0b916d50e561ca839896bb0dd41cc4b458e2e1b947aa9286964f14e429b83068943198c057844322124064250923e9627311426e853711d92b7e055810f28812b465638a9588f22aba0acc11302360562546c483158d29ee44d8ccc94230014664415982b240d2505c483029927ce919814c843b138410e49d3800a0c1a4e5c7530e2e53224dbccc9000a33ca16bd233159904ce38b87530dca0b5c09949af82560d948c9919a933f26c45ae499988f22ab24b9d10d159925660b0922092af2ee467a8c0d0e3e4e0a4a9c399068624524a8c4e9024648b4892492b97e22e045af48978dba225a480c9b116e123b62ae887d19aa4b245e448d393622dba467cad3029922ce5698af491634e3452348a19aee1c042d387211c1248640f88b0e913f0d9c56844e589ca2b4244ecad314e1045608a889702ad2266144836905de433c8c68a04912f010401f82b68e071e649b886090e0522560d581a51409215e37392b690a71c1415b484f88da31ca426c1ab034a0ac241ec7931b950c4e1898f308e2306ac2c081a50b221c441584837836e0ad2418c30b036e1c046aa8e090dae432240fc1b713e637ba314c5450c510c9ea918326896712cc593438d869e0e32322c7650c8909ee13d8504902706a44094773a79a1dca3d6d1010f59026604c84588dfb1e2c37e47cb8e4648ba3e1c69f162e1d2a3cec6630c791dc64508b9287070d541c146e186aa1f2a1b1c00d18a50c8e51c8c0486431b743f74127a2720d8a047c3470f3a05a43aa853b09ba402480387c310fa21fc37090631062444c888897306460c843b881271a5a023a3fac46d18c517662ec86c48fdf1e64841468f91961a3c46947d58d024134a1f438387061f2e421899920c644e4284850722051f0e29d87c28f8b1bd492947c3a2e64fca3a3c4870a7e21b2364d06320062dc2344c005156d19ee98c88cf0e8d19d61b78ff28cdb1b7440b43e587ca0bf2335cf19226a3e22334d4c71869199696e92bc80c7018c813464186b20532215c53f0855132e2658acc859f0b3c565463b8eb60c8a314d25d0d5a49fa2f2c5e5295d187e23d848118a9186e430849e8b2f0d7c53a458f80a62c1a2c5c58b15910b3e0298ac8859b0b3c166458b800a2aaa2b9c0051999132e0028aae8993048c616449d88de29ea248c3bf103d112646590ee87df39247a583ef1e99111e38f92d71e8910ae2a08306884f1384372853f0939109606e80e31c3510760708e8287d3214c87a951887cb26c44218a94879f0f3c22d426184ba098472a43cf88b2130428d85648767036c0708e8c8723038406d8e808713029c81a817927e90df61d989e884c7195c13142a188c611e4638422b84560a82193ca8f05ca2f5200cc01926f10c462aa8d92854302548eb427d833605fa131c5552455075605491191625022604481d484bf094c00f8fd884b33f6400f8f6c80bf017c45842478ef6091628e92e28487147c980420b890226ba0f5c48d07d1079e3ae92790c5107565a28ea6838f05f420e800683435194316809f237103ae0fe85d929f1037e0bc883c81b32e7c10240d585fe4b7a068d459033d02963ba82da811749fc260901e8113022471380d51c79022606c80df1d0901ae404906480a30fac212403582aa3db2018c6150b4641b4224401587be0f2a003c17d02ee14ca001c015000e00d40f48e6900060c440f48e69083e10dc0f58fdf1fca07540f3806b0b3600c46d08f9d1fa6213442a885700aa171c3e240359f1e001c00a8003083e00d473480511f56022475a8033036a1f243fb90010b3a07dc7f240899f1e10dc7ef85a9007607dc7f29325011101460038015288e357c5e640359f1e00d400a8007000601b40458f9d00a23eac188802f0d5e107c21b82311fbe16a41f683b5109a200c06d8eff1ee209f4068839080a3001c00a94471abe0142045c035000e188486b801480a33ad44808efe800f001c00a82430006005401a8feb00a23f940758310800f3e3c0018015006a3fac0288fe501d63ad4019841f290a1fcc3fd88030f960294003808b1dfe03847348f7103ba007c7ce81f31fb649b415f8fd281d703ac7c7824301d63e3c0ea8f9d0342079c7e941a180aa171c8d383f31126226440187c3041645fc15e8f1d05423f32075c41f012e3eac30d85970d461904997889e80a3005402881eb1f1d01460018015006a01447ce80eb1d6a173c3598feb083e52143fd87cb036a3eac6ec83e5087e0384a1a8e6881d73fac0f58f8f012e3eac2d181a11dfe22143f9844901d5068604b8fab03d63e3c0fa8fd303423f5c73441a1a8921fcc40180d180aa3dc400f8fdb04a60afc0e140978c5a053a01ac01500063fb404b803503d239a40d08fe50622170c734841f086e3f7c91b869d0b3603446d041a1802a07ac01a40898b3a107c21b8fdf00761b2201acf8f012e000c20f81c71fca) (ReplayFast.packedGroup 6 0xda416a8244842b0ddc19e82ed04290cf6251910882a71c9405784a3221205fc0a9901485d74d2c9f44245805a5294181836902de31f4899939122b623ac09a92cf28e1022629d815f048a0e54122853b02be00b415c830306ee0c5c1b48959041a433c8ad8c2d01ee05e45aa885912a201b4175882910760cf4001839701110e562449124848b14ec0af802d072a119c13c824518ca064c088910109b64994244c87d2696234a233c15f0a760e543cf822100550e5605789591ebe3192122c02d060646ac110c193133108566bd839482bf1cb40af81930442119c5088ac7298e31349a3811d04290886110846702be1cb438b8753032633b4a64838684430914057954308ce52fc12280af2a86119c0af819304410916233815f03261cb410a94dd0442048c7bf8876844329644c28a7e842b00b4a52855306060da40b7915b05124b3c10a8213066626e43b1822104f21cd4aa08930844300b41b4816f05120ccc3b1915b042608542a992cf294a02bc181879f11d62e4c49882250442091415883bd25fd0666372853f0aa617bc889819888cf00340af4199a91e12643b680f7075e18d44b7415f805a0c0c1bb819902be119c50884e714f609e41cc91ab0686122417c8b270917157443e934b120112261f18ad088cf057c0cc802d06061cb41bb8467097609e48d58a5d0912119c396815f005a0c0c1bb8199097609e48d58a5d29ba4a1c46d82f90ea6122c0028169191e0c1c3a384691ebe46dc4ad8409196e029ca5184568977226c662448b82be00b43968c2d06d2119c52e83c10913229c67644678e5a2c9461642d7a6962a020afc72d221214bc2a980af26d2057a0ccc6950e5a057e3cf802a805b0c0c016898702be05342a4910f032e0664975848117c506660cc802d02be065c2ad82d7000a531c5f8922117950b5e0168303130e057c0a6855b05ae166428b419982be00b41818467130229cc56f8111033204bc244415f89760c0c0168987221e057c092848b0e3e2ee44ab85130661057e25d802d032e15249f88303221e122c5178a31159a2b7c27e815f22321222245c02d0976122c2bf8197058115fe2ad80050606261c0cb92210ae6120464a44bb805a119c2a4910f032e12ec2bf863d024a466c8cb88dd1472058c3f08c290c8e060231ec549221e065c9e680f70ea61c7c092919b2992237446b8b8c8aff00b423383030a92065c2bf93cd030205ac8d9457f89de0b948ee44bb891600b2239d0172331119e01684670606261c2a4910f032e156c25d858b0afe2ab49758473107115fe233802d0ab6443c18189870976162c2bf859981ee218c08e89d28aff00b428bc19702fe15240c0816b279a0c0c8d2822d16b912ee088802d08ce510445c91488917065c9764489a29223bc81a4467805a0b5e0cb922105830c0c13a8b5c805b0b0416b802d180e3034181837709462fdc50542d7858200b416b875316b20d9c05c841114da2be43f888e311b2053413c80b906ce2be43f888e312f225dc181890317ea425c38194c117d50bb61a184ba85af14ec160802d06060b5c2748483029a1e6463e8343236a1c4c8a1955109d224cc2ae42d794160c0c63e8bf706ea064c23c895914cd0b0616082ed005a288450f914106ca0c0c5d980b920061fb413a81b710220b5c678826f0cee12041338cad0382183c0fe42ed88ce00b424482ec86430c8440b448982720b5e1818c7d0f3209e44b1860b036e2e046b2890505ae2b5400c9261111649d21d0c16b23490bb6160846707421d4c38f94c905d90e8616084670ea6122407b83a1286112263a9871f024a5324964905f09121f7405991990cf912263a9871f20be53243664467858200b4181848917ee064c23344898582122401684110a2d12260578f5f08cf466c47090fd200629621d0c163197905660ac9128858323a4016841107420b02208c30303262b7c7af93e7124245545fb80a7025e23ac01443a1805a0e841ba846706ee1044251910902c6465a1d0c02d12b20c0c2088bf703260e82208c8eb0afe064c56f8f5f27ce24848aa80a7227d0e8629d812b15a612ac3a9833108f2294a1cac3030f810d8623c847f17b50b5e00d8013010e23d2160ca9508da2ae42419097159500b601683a105820b5a191c32318950b061d0802d12e614ec160836109d223b21b0cd1315050b0616084e924ca21f44cf84e926cd0b5e31e8c04858325644cc4141815e207ca18402d805a1c5c1d0836102820c0c1b28bc2828300b438b83a1158e04aca00402d805a10441d0830314e600349508343072900b60a0854f092a0b5c09282e50e320c0c0068f670f3e09e41cc834314962ac442084891186209c07b802d0916403c16081810b32058c48a86ec8823139c0a0854f0606003408e915727f6545c0bf81810ee624ac0b1822d12a505062088141180a0e8431ecac5024a33cc3a9871f06622ec20a0c4110e2e0e840a08361980e29b43a98123297505061818411074218f41b28361024a050444e463d958e33b455d8365015e1b9429f92a70c6a18f21b0c3611765227634587eb10ef35245af8190828300140a080f7268e2e541b0c361175a400a0a0c2e50e324e6c43b8140882310445d583a1076e157443e899f175623a444e4411801a1044181802b0f3e09e41cc834307c510461d083b70e2e)))) (q (q (ReplayFast.packedGroup 6 0x65c0af420ba4824ffa0afc20b04422ec410582210056064c5628123005a057c2aa836726d61fc447183230582312c677875b04f21e4c32c87850ce21b0a191c02d158a048c9b587ed10221d841b4816f178e0cd436d8cee8443082c0af802d266200ac18183770442128c1ca8967164d09d623c8cca84430ddc2518220841700ac0c9802d02be09d4998820b19da531c52e4275801a00aa122d1a11c11082e057879c82bf09d4105824502be00ac016830306ea29340a6819716b20c8c5368717064109d6105824502be00ac13a8197180909d6015819714da1c5c091827485db28e4541420b848a00ac10582ed032e0c8a176c20b048a057c0158197005a1d840958ac51762155438f8331178e144c9c18cee84170914015802d06060bb41ba8a4d032e082c3c48a4e85db1c64095802b032e09d60168761005605bc2aa8005178e09d46628b9505da0cc213ac761268e25d43f382a5251d09160af802b001a09145388d7b17d10916015800d06ee128c4748220841728e45b5415f832600ae016815f0f1e00aa0afc303005a20f40af833f048a09d419e835b041633ba1adc02d060620f40af833f048a09d410582c18de2312a13ac483189e4d2c23c8537199612846744245805a057c19f8303107a23ac160871706b6091413a8b6d27f2296a13ac245005a057c1608717067e09d2122c02d02be0c0c41e88eb05820d6c38b833f072e091452c93f916d50e5e016815f060620f447582c106b61c5c19f836726ee091446f881104ca081c1cb8ced27f229721cbc555015e198c80c92b529ce08f21adc303107a0ddc707813106b612ec70780050aaa4fc4181848106b6323c4f386ee86b702bc6e142c1805a057c19f8303107a0d6c241839705822db21cbc71701720d9c32e83e315010d6e38b833f060620f417c848306b62db43748ba886b702e44d8865d10fa4024621433f8606385c1b4816f23561d8419f433d848a2ec2160d4c714b509d6181883d0172197462482458f2a00aa0afc02d0606057ca4b8795073a1b2c1ba415f848a057c0168c0504ea28e46254275860620f4677922108f6331a122c303005a20f4505815f005a28e423c8245162612846194245860620f491084831995057e016830302be082e13a949682bf00b42aa815f04160eac05786630942488495a90190efa110c5fd8bc501ee1b741d784e123ca441c24f420b860600b441e8a0b02bf00b4181883d06ee057c91984bb2442293a0afd233058200149108789172902261c9820a805b057c181802d0112065c4c38549221e156c12291f109960cf467a848125d632ca19ec573000a1c5c5cd8321a9920bb6289896082bf09d41768089032e00b418189870a92443c8d582450642057c66592eb08ea32ba0afc75325d6057c0b48c0308f62e62190c55b000a1d4c38b88a729922d92176c089005a47c41818197130e443c122855b0b16152424092eb10710916044819727f602bc93591092a2e14bc08e89e882bf313c2408c2882a7062c6b48774811302240a98a1f1442057c679802d176602e425382452282339c6268ac706b6048c57c87e90fd617bc3f082ed195a12048cc8cf101ee0cf41908cc885db4e3c67887f111c61fb4408933d235a09946268751040e0da43dc420b841632a423a8cc4842b153c05581792a3d062e05591fc82a708540a9812301120c0c2538245031609e463e834310ee1fa43f8911311c61d4c3c2867105da10ac3cc860b0fde22b435f433d84f202bc32d82ed0a422f420c5c215048a129c0a9812301120c0c3a994dd10ee1fa43f888330bde444c47192850f0a12ac258871d0e36062c215833d172a2dac4af895d175e2e9c0b489090ce6215c2078891101e083c192827f14110cf610a84a70112054c122818b085653743a9812310ee1fc447187850ce24a1425880c911b2335c6248cc51212102422c947b048a04e41818275036e183c48282f72791062ea6e8753024621dc3f888e30f0a19c43f587e1067a2ebc0c5953f09022e2219ec6710ea6048c06488d919ae104ca9f8ca9233203dc187c52121450bb63cc82790cb6182c35f421582a6048c044815f17620854625875502d20d6ca5b87f111c60cc40648c030f0a12c466c8cef0ce2425c66385410a2a1024985847519550856044815f1762287450d8153024600b4181836902de1d4c19887132722456c14492cf042652d20a9c153011200b41818215094e104453f8a5901720bb4554847b15861e649c7867b08163c1ca2f860b12390bb605c81690ea6300c32e8ac30972425c0648ab285ab070409082da842b09140a9c08902be00b450d8a1d158a064ca528f5f0222029c187408982be00b4044815309d2085412282d50916120c29c8ccd08fe4e3c64a42d586ee154c0578d7b067a05fc9f8852f01ee0b541af94a085ab13a40918d0d1562292c470813f0f0a01b43388275237a270a10ac21518a64d2c241853919ea11b4667909719c108564ac8479199d054e0af8089005a0854122815305da4d2c16a42ed8a722c9c17c8aae85ab11e461a4153805a0c0c1bb84a302a62fdc5468aca842b2b340c982f9185a2eac1b4934b18a5022629d82d5224a21f410a8089048a4d2c4d8847916c90b5604482450a760c0c1bb841105aa2fdc251934b05d711e453c42d58a760baa122c02d0606) (q (ReplayFast.packedGroup 6 0x1b940028b1f254e2ca423486350aa6406c59942098942044404a8b03127624fc1ac88db04122d0c00294ff1651082688985ef09420444981850322aa1eb434981f1093e1d2a04ac209148602540c986df1ebe46dc4ad919f16523f5c28d846308ae2cca04ac20914860ccc5a18503061a044404a8af1026231ba04ac209148602542aa810d02564d6204ac111233e0f0c24784a1012a2bc2199c2fd000a2ca42a985050412290c8f48af10916467a181c55506062c0c8cf820914850c0e5a18303000a2ca2181cb430e2e0c0c056893b127e4fe452191b700f20752181cf5f298e290a104c20915e20d9409c80f90a0a4d3c1698753021a0c0c2aa935d0d162d0a104c13901f21414091816f05120da490282ef065e48244dc90cf066610cc31790671686431422e8005094a1c5c5998b2908d202ec58f8ecb27ba0822219c10d027203e428282fb15e21d4c169c71f05a503e6521837701f204342588b0308662d0c002878129562ca436e93a328ad10ce1bb80f9021a12c42198b0289630ddc52194c71686066c258443394861c042aa8377243e40743c58b4108660b84578819b1a22500a110c30b0c0a4d0a07cc505148624e449e875301f22bc4170897120be2294124805b0f7e09342538b4281f314140cd805304422d0a02dc75309c6121c1708971088e21448cb905f00b6173407c80fb02ce1edc80644b786761322258c1690eb632f4578893b127e088408687011156432c9ad8b40894b290c16f82e70a0a12941b494c71605129628280051652154c521893b127e1294a638b0317e60824a0144a5800a2ca4a52893b127e02a405680290396531c8678b02894302b4023803d165204440028b43061a140c15b88d50e024d8204ac12b0a0a05c449d893f094209fc38f88f905c62d0c9838029012a05bc17e8d430ea20cc2250c1710a0a0c2430e82af0b761b7496488bb10c2232c24f8b43000a44bc59484e109d609348758b1e893f1b7449d893f094e1c04983824d021a00a43a9853f01521db4594909519ca205c4b6448f82f20a241798131055e122c5a1872517a62c3a245c93f1276141414494a5000a2ca424581790152066c17982af008e00a42ca898289170014594855306aa0f0c4838a4301ee119e95287dd097d088652182fb0a0a119c19d8b0304422c7c838848e84430bec28283550ed2129c126848b05ea1c9493386dd05fa13fc3a98a43024603249b58b33154e0882247c16f00ea0bf44d880b908ea1f340738b2901462d2a245c50516821e94531448981920bf2233c3e50a090bee25383770412290c17d8b0312d62d0424782fc85f7129c1bb820905f6290c12684e306d24cc41ce810d0f3214fc5a082fd11b2236c221c5ef113110ce4d382fc882b53649f94341948e13a4459427b84f61e7a16ac0b905f90b1618587c281fb13a49f2812505c245441628359070a05141a0954501f9099e05c867711b2237c470881121fa099c16a936a8817240c10cc219096d047e08f824c87374844a5588dd0dba1f8450790bc823f047c1cbd4ef0a090b4ea6482fc823f047c257921111ba1f8447090fd05a60dd6029855b032a28dc82882fc823f12bc90888dd0fc2238487e82d300a60dd40958195023e0bc451a411f89e2150c2ab855b091a37b4002819502de28f451a88e5023e129414488a3023a2d2429094ca86eb12bc38b87530ab64f3a169c3550246451c3c0424d849a2ce42578753072e0b4c1cd81951482048c1ba8b3d0e2e229ca55833116021b743df950f15dd0dd61268b390a920dd49498b3a86eb093459c839b032a290409184af226e2b6a169c39706aa093459c854901ee04445208375163a0b4c598846f01762cec57c91c50fd61e5c3f084bf16790b4e1ba8b1d073605e41268b390a9212bc3b483d5238a102c20989e324fe18a431082d28817093459c8549060e001459e929308f62cea1bac1111482048c07b919906ea1f721cdc397049a2ce4257854900a62cf48238b3b09022c6a1cbc505049a2ce48878b3d0e2e12bc3a988bd1482532456d424d849a2bbc4748a4114722c041cac3950dbe0e2a1cac161071711e4183424d872a2cf41268397071604341cd837708160584208c55502de1d845ab828905ea1c046a1946b2039102e1c5810d072a2cf412685551c2e1c04688901c87371414104910487170e5c52084e9071649921cbc24d072a4dcc59e424d872a2cf4392824d06020e5c824839b0e0204321cdcd1316010e5e58083971a2604321cbc395167a1e2c2418b3a849b2c043ad8807072a2cf4520934b27a62ac4593810d11c21e1433883970f162cec126847d2a7e2c721cbc67126962c9c29a8395167a24dc49a87010dd60bd48b586031b3626cc3bb824d098210cc1be4395a4662bbc58a83e3148200341e0847f16390e2e43e837593622b6a160c6a905810d6e4108ae0831302bc0c4433f8a9a4e1a19ec46f08d23172191c1a927390b7616e8fbf0d323f0216ec6a30d3a3f12160c6a10d4e3fe213cc4150881045e27b8117117d091628d8a5e844314fc3f487f10bde238c491849882bf1614a18402d8eee366c1188dd6805700b40af878f00560c0c110855504f20e2c38082dd1bd608bc122427982be00b43c78303073609e43808de91bd625ec42688eb0c9a185a13cc375044300b49af815f8056) (ReplayFast.packedGroup 6 0x24c05486dd1a8e126407b8039074602dc8e8810d0ea6014c43491b50eda25140b381650e3a1c6c2d0861524e603041ad40b7804a137429b804f0a0a157443f85ef01521b7424c83a31a8e00e4440887b10fa25a489c9063269644b41aa8925160e1c5c95887330a261d643ab859b0b8602d405b8a2d031902a601284dd0a6e013c282855d10fa44e4569934b06aa024c2ad80a915ca2c1c2c794ad2562043451b87510aaa370c12791ed05e61de43be84bd022a098c3d340a9804a14dc26e804f0a0a2b4c05480f9146a52b445940f9809e141404980f900a6041c08640f9812603e4083ce171a22190a07cc04f0a0a009426e85370aba02a4523828910fa44e41aa947d0e361c744a4894515a64d2c89680930ab604343d18f891eb61b9c141857706b502a6012804f0a0a14dc9a5809309ba02a40868053023e22ca054c04f0a0a009426e85370aba21f44b480b3225a19c404991d10ec2043c0839529105a013c282802509ba14dc2ae887d1a6e25a2049c0250a6e02a40498143004a137429b855d01f221f438089b106b503e60128093015214dc07c8143801a4d2c08fc13123c20bcc0888b070a06082458740f9821a1b7401284dd0a6e157443f85ef09321d4c889876d0b420e8c6a38039009e141443e8355225a25a44d88869236a185405a80b702ca1c7438d891924e5024e01284dd0a6e157443e9139009e14141aa809301f204343a990790f0a2ba4338896908da02cc8118aec81f3024c05481110286047c0278505004a137429b855d10fa155407c8ae9001a44b40b0896908da22cc33880b315da0c3438085fd07aa407415b920125f9050e3748024823f009426e853715a62b9207ec1bb10a502c626e85370aba221c42488810fc221f489c91d5069e1c7c07e87868153009402792e4812b009499a888e809f12541bb941f004a137429b8093016202540278afb11321e6c2f784611475025605883c1004a14dc054811f269a0254058802509ba14dc998889906b604344309139131d047e04a802507c60d9c1ad40a981620bbc01285370e4a4dc408f80f711de02a44a1932d26dd047e012917d01621c941779371004a14dc3f180a926dd02c605880f9a6f60092058c025201221f44d88ace8153120c0124095804a137429b8a47224a4d2c43f88b308862c1a049c47f0049013e9a58025809e12bc054811f004a03dc6a9836705f9009602780250a0a065c2a493cd0126212c058931f012902c602784af0ea602a438b80250a0a065c2a4818102c64f3409193f9113e47ea04ac04f095e02a408f86e5012a00942828197163629142f28a36812702a4002804f004a14140cb817f0a92060404993cd095e02c457e803d114e46dc51e40a9809e00942828197221e02a452384fd01f245240bf809324a2475c8db40f9809e0094282910f0152044452340a9809e0094282910f095e02a4126853f0ea6065c58d854900ea048c07c8b07279a0b4c07b8af51322171207cc04f004a14148878123095e1d4c0cb8b1b06be4bcc66a87f10fba238c8cc878501ee19c40bf81431096435407c8b468287013c0128505221e065c58d8075027202a412683df1c962cb2054c04f004a0e5a04ac04f004a14140cb8b1b221e137c27584ed049a4aec5234025804a013c04a80a9117a291a054c095004a013c257822102de050c03a812307be02a404a80251296251c02784af0ea6152417e89e5017226c406487cd166e11d40738b2d014647cc209837c828702a404a80251296251c1aa804f095e1d4c58d8b23032a291c09181c1166e0f5417e88b726d6050c3f894a511c618343c293490ce2106c22a4221a09e0f920e0c095004a013c58d81950666291a054c025012a0ddc02784af0ed215243d080a9238a2c8a07cc46f166d02a604a802509022d1a012c04f13460d542578753004a22f45228c3716b628dc17e88b701720b7c82f8a350e4a0a241334025804a013c25787530382268c054848101f102a6012804f095e1d4c0e089a305f60d54181847b01510706257875313460bec0a682e112e2229482f8b09038209a40598b21094e088481480998c1e4e4a012c37720e2013c4d182d512862504392812309f60d5425787530a922d6c5828359166a0bf445b936b299226c416f87f10956218447184a7294a0a240f18785049a2fb4338853f140a06e441680290836009404c82ad23e90d660278333895e048c3a9848885ab013c257835505aa2be43f888e301fe0bf2181d0292a7e02cc3388d0915f10bee17d8b3514d2053217dc46f04e2229457640f996422e7457440a996562e745754095812a0b9c02784af023e4f6c4be4095809e12bc08f84e1092a1cb43b480950ea618dc47388e500a600149088355147a236c6a9897d033203dc16f8143015a02a414494a50052334c3938bec812b013c1ba84ae809f0254581804f14722bc2068c0d10bd1013e04a8b03071e013c28280951606274488980f90602140c0988111094e2c3c12682090dba1c049d9810c84130adc0f88b2e809f0254581804f0326290ca638a3916860bec578404f84122bc40278a43012a2c0c38f93f88413013c17d804f1486025458194c71685013e08883052606013c08683030f1e169a027c769236e0c147af8111012a2c0c1af820915e20be46ea91ed049a2d0c02785010a7e))) (q (ReplayFast.packedGroup 6 0x284c50b8cf10ea613b40a682e120be25c445282490f7e33bc253805b19c513b667887530f4a05bc26f8ac3002e31fc50a8289175e1414967819b2912532405c93f105be1c4c276450599e2137c5618017051205bc63f851d0a9e350c6718213229e33bc39282f5175e1e9426f8017142a066c05c93fb09db3b4483580a489cb23e413f837327b1137e26f814d02561c7c272948d19e1139600b811109d9137e00b811109be312427284ed8992005c67787a7000a057c66244e598fe005c678833b106a09fc25d44df8222136e00b828909750756411834f27c503462e380d08313062400b40ad815a0752268c55527e1133e247874a899304443808730897f33a43748c4e86d33f443978fe085df0da4177918d219d01ae401806a897706dc17882ae827704ec03bcd4100ed05664468158831722340c5420b911a082a191c88d064512c64468a0c82a722340a94173911a05ca248c88d09210e26446838883cf22340f341d5911a0752052c88d014912be44687288407223410144a5911a204a250c88d13f5127e44688668933223440a4497911a1bf2247c88d231d122e4468d788913223491d4477911a1cda230c88d0bfd117644691a888872234a9c4433911a47ca216c88d2691101e446891687cb223458543c1911a1dd21d4c88d162d0e8e446894e873b22349204399911a496a1cbc88d22bd0e3e4469118870322348c24375911a1bca1b2c88d12610d6e446907686b3223481a434b911a101a1a0c88d20790cce4469012860b22342c94029911a00a2181c5db05b50bf6281874a85f70d5487842d589ea35c4a8f83f503d50b1616982c508c611b466242d388de11ec2418cb6858b335c23c8cb884f7196400b426789ce0d542f14263a786005a128c959002d09362c28016847b1d043d1423ba44a005a11bc237002d08863b09528842f4fc400b4209903a005a0e0c4e90696244445241bb8af21a320cec843108e418c8b785670321065e44681a926c9064e4468777272a151c27d93b0815f02bc00b418d80561e8a0b3c65b002d056e84b80168287151c8e2411f8ea6342208ac3eb1cd904363a988a4820f44f40a640fb8476005a07cc701103900ae0158016818308f400b40bf89ce21d4a4d40b78e0a1a4c15b40a9a42605fa04ac8cd29e60ada012c6e106aa0e0200bc017049a00942ad84a7012a1414054819b001a471c8b686dd021a447c827816108f22cb2054c0950a0a005c126811d0a9e0094a62809302c621a4086870d0151025600b824d004a02dc05f84f3248a005c126811d004a030400694070129030600b824d017e13cc253802508fe2c8a05fc017049a02dc08e80250efe043429d934b017e0bbc060800d2466501c57240c1802e09342538341004902fe0128017049a1dfc086853b269602dc08e84a7017e00345238b071af613a48fb88b2817f009400b824d0efe043429d934b016e0ddc08e84a70ab6501c4588b0707c60d0c1ce827b073102de08e854f09ee361c1828f5f032624840c383a902b6134404940a99e724bba04ad4c7113e0f8a049c54f21fd01ce1c683572779013e3b4833b0f4a3dc200bc04f0a0a009426e8537225a4d2c338855d15a621f44b480b3002e02a40608ae5124e03e4455804f0a0a0d5401284dd0a6e157443e9139020e1e0c38d871d229a05940b3934b018224a44928ad315ca02a44b480b310fe444c2f7912d0ce2024c0868dd5146e01cc04a8aff017e1b9c24c80b70ed9025601290232aa62bec2388afc80e7009426e8537009e14142ae887d22720d54083902b26962b4c0608ae5015222043f0807301f6025457d40f9804a137429b855d10fa4d2c06080f8820f02a4012804f0a0a14dc9a584dd15a603045728927225a19c42ae887d12d202cc00b835501261d4c686810d146e1554281914b060203dc44786dd1f2a03e62728b04818302a401284dd0a6e013c282855d10fa2b4c8968671012605bc0608753021a474470b80f7111e1b7432191830f1634443a9810d0ea200944b480b3029a19fc23b8aed099e2baa060c0f9004a137429b804f0a0a157443e835515a61b8406082df070a094456740c181f2013c2828355004a137429b855d10fa44e43c1871301821b748a6851101522b4c0498495020e47449e6855315d6045446682b6822b05fc051810d0dba009426e85370aba21fc42e855b0cd6125c3d2876b24ce10b41d88ae8820f009429b84dd15a61b74054855d10fe17bc07b8111093628d41d7895100da42d403a8ae881f3030436e804f0a0a0d5401284dd0a6e157443e91390f061c4c054912d0ce225a4059801710fe17bc04982f5112a041c31c80f905ea0a240b780250ab62cbc3a4860b17da0b143d28217122d041e012804f0a0a44b433884dd0a6e157443e89690166005c054835522721e0c38980c10dba0bd4144887f0bde0ac444a816f1a8614b4083869323e9041e0278505004a137429b855d10fa25a4059912d0ce203e6260845d1a6d0306027850506aa009426e85370aba21f489c87830e361c748a6816502ce05bc43f91130bde25a4569912d0126351c24c80f700724744086876d02fe060428e8553016e06740d1891f05120cdca4e8f20816f18542d083a324e602fc43880c111521a6434140a9804a137429b804f0a0a157443f91130bde21f44b4912d06aa) (q (ReplayFast.packedGroup 6 0x21ba05ec16f088502861a880b9033a29ba027c1210142013c083802b152210c455e80bd029a4b2445d937b03361e34564858b09c244bc36e8208817b02840278107005602f4208941502c203e2090c121153e054c23a8aaa82a70284314804e82430284083812102c249a407c41218142013c2aa8107155648e490f8ac881432a040278a3919aa053443e8195017a40249df80f8809f2b2c0278a81147205340ca853f05f1013e565804f029a04ac38f87532529013e0158107033602f417a8289294a013c015824f1596065429f872502de1d4c083890f0a9213ec0c280f70232296c4d88861059e0b5c16c8337068214a4296830302420f0419880a10956007c24d8153075e10f416842d98e4a0bd4167828906561f1424f84a485af1a4c38282b0859f0a2416c8275a2b6084c1e04107862209d4555802b01f214e49a58a81020e1d8470b82d7029a2b4c26e815f1579041e0158a9101f209d4555853926962a0456587a5059e455c0838abd02fe44f407b814d111e0a2436e88f2862309d4555855b0a924bac54f858b222e2b2c2a082f9150205bca01818101ee013c0a692c910c23514a8942f980562a441aa816913a20cec5ad8833222618ec8ef8269040e18d40db823684eb00ac2a982750ab2104c17c9251097a130427d85690622409c5648a810166437a17cc27501f20be4565853b2696185c54042f98826156417c8195157a05342468a3906222a0217cc02b1522154c29b912d20124d2c338887d150225a40b7876101661eea13acab504ea11b407c4275956a49ac13a42ef91124942083d157009e041c55e404f921e0b5c3b280bd05de0e5c17a82890a4614a401580bd121e0be45c08a9f06da013c23880af15550db627d818b0f950be6392873f014e062c05585db01490bbe05e82f505120b5c3b0851d05660ac40bc88f305de246c3d242d782de02f448794a50f8a0a2417a833705ae1c140c580ab09490b5e11382b084cf2fb401441998aaa1c0480e40bd817a06641bb87a70ab6162c05780bd03320ddc3d08ac90f4e156c2c582671502416c07b8195092a3c5c28a8209087e296c36e83af1362186a133d0df01762ad4106c0af0a2a278a05ec0bd033300ac54840bd959202f416781990b1611e455541999afe36049d4820d23ca2a0205ecac906aa0ddc38b8195092a3c5c0cd800d0b160664565820d253619c40458ab5017a296a106c8e121fa17ac3148ab51b222a020ccc7532422236c0578198832b065410680f9005647c455e84f104ce1e8480f858a84eb11a454f4267841a03e48f884a7157908360ca820d157a33ac29d934b072a310a106c54f04ce0be408991c70dba0db492782f305ae1d4c29d820d0d1e4a843b78c850676313c1288274841b0d0c68e95430512265410642d7801a33d2133cacb0a76156c08e84a70f3e2b241338a9114064a82133d34105ad065602c8abd032a4b1c07c419580b2047484c847f153d057e25484a70f4d01660158059117a03e40af84a308f231a20afc05902be474c60c415f917a03e402c934b0a6e14e463c8c6928de11fc62e405982be065487d863723e205341b78a3900b2313a0afc15f09921e9a0afce1109ca03e42aa815f0cf619f48c18f830cfe0f0c688814d05c61b74133467f8cfa3e0c2aa84a907863444674937b029919f60af867d189e332c29c934a8cfb11e46188e0b11c212a48b79009060d19ee634889b1909057e088815e89cb4d5c0889235061a228200bc4e5002d134626880168993132400b44bb8976005a0afc15f002d00b60168016867f0cfc00b418b8316005a191c323002d12c6258801682a7054c00b4215842a005a0b9c173002d05060a080168ce74f2400b466b906e005a331c831002d0e261c480168c8b191400b46619216005a32fc7b5002d196e39880168cb349d400b4655987e005a252c4a5002d12ce25980168943128400b464f9622005a24fc49f002d193684f80168c9326fc00b464793be005a320d2cf002d18f688480168c731c5400b4027804e005a245c48b002d18be6cb80168c5325d400b461da89a005a30bd221002d18568fc80168c0b1f9c00b4603a68e005a2ffc6cf002d17f691e80168bd754f400b45e5aa2e005a2f1c7d1002d17369f680168b774fec00b43e587ca005a2d3cd55002d1666a1880168b2b4f1c00b4593a0ba005a199c333002d163e32780168b0b193400b42338466005a117c22f002d06f60de8016844f089c00b422d845a005a118c231002d02ae0558016845308a400b4225844a005a111c223002d029e0538016836f06dc00b457f8c92005a13bc277002d08fe11f8016847308e400b45778cc2005a2b9c65f002d159e32a8016837f06fc00b4235846a005a109c213002d153627189d10fb617bc13f85179412005a28ac663002d0f1651f83c48417082c00b45118dfe50ec96685ea8a0b1d6c48444ed83560694088830d055d13960db8213046a456c00f92d280b71d4c02d88a489bf2b2c03a8cb081f300ac027cc7f09be03e462484e519e2066c02744e589be2b0c63f80f91892459c3f888e30c8231fc07c8c4909be2b0c8b387f111c6382c67787010fd61f84091801705ea432c8708647195103e626f8ac3002e31fc27684e5029a03e467789ad0f0103e607c841089cb05bc15c82e109c913b626f8ac318fe) (ReplayFast.packedGroup 6 0x156c023800500150826231804680171e5c07d8047041209dc174800b04d6118c5d1400b819a17743b18765062e0ddc34a8eed1dc211d4231832906e627fc64e8ee9057211840058ef1112617b2174c0fb04ee1d8c3b2852d02de1524a1c842d08b21ab411b81a505d110b6a1c8d6305d3110c24581bf046d08261a1915b143103ee45e80470f2e139463d80fb294a0ba413b820900a2118c61e42e98f2e0b7c2994209934206dc11b84490d6e029c0558905005103ee2278047117a13941aa8c7b0eb633544e88169119620cc174854106762d6c6a689c1041220d431d82690dba18d416f827f040e4334159823701f623340bc8f6b1aea15aa174d4a5008e1e443cb8a2f08c6338413b82f1036e01441748237014e02ac35b842d125914ce45b8b6e89cb1e5c3c88047117a156c002837706de34c45e685410ea6139419d8cd513a205a46f888cb10da108621089c089cb2a0c5e4905f01ba2292224c4e50469011e45e8046823722dc5cd4047889e011c18387910f2e156c08d837905ee0e6c33484ca87370d548a791db067629e21bcc35506f2453c4be82e314cd0de62658bf129c61efa17bc3550ab60a241bc84cb29c60bda1bcc37912fa03dc16f86588237113c02383070f221e5c66780c9885627b46678aad13e2016c5f784e3089230cc17b948913620b7c430865e808f1e5c22785332866046c55681230f22333c3a982f7008e032465d411b8a6650cc3c88797089e156c08d84cb21ba52aa08dc533023650cc27885430f221e5c227839b11f60474306829706b6029c01494a514ce47a417b45338f221e5c2278e910a47156c17b8d85219a1b742918ccf20a230ca291d4ab0996414453c4449867651a416f854c85ef156c4628b991736453c1cd83068597268c2a4844f0ac6130422b85230a5a178a023c0510a92113c27c91c525da2594224841b008e231ca2e94a320461ad4356868701f608dc0bc81a50b7a233483a86fb0609011e2a491c50892149c1ea8965089e1af435b86b101f608dc81182f71fae06940238065059511261ea845708aa1ad435686b101f63f5ca2e4427889e109c70889a30ab627544ec8c9310721504224811d194a016c2718be305e214cc614833b0a9914ce178865f10c213d64d88b8c8893324c2a08448884f113c2ad87971926150421388bd1072112627a8ca51b0a433461486dd0676112227ac9d913aa016c5f184db185241445c64427889e1e5c64989d913aa156c08e811902160444652883900b62f8c1788277036e24b435b823f02f24e244ea89d900b62f8c1788277036e24b4358812309c6109c4eb882d08c63272213c54106aa0ddc05981910fd217bc32f837086f3354c2138379275d139635d80c086db104c2a2836c84330d9c34082190f0d11761798277036e01e49cf444f82ce02bc13b844d836e08fa1f0c5d50bb10cb67348e790ed639da10dc30708ea31620b0d51118d9030e02e819680a3014404d83770352056c10d852d0a5e18c4061809f29462d5413b81611abe0cb414885cd1a710cb636085f507c10b2e2a484f925d64a4492c846102f21b4485e41618a92086c04f80510136241c13b8b55294614b40ad80c30c6214bc1bb81a902c21b0c11485cd1a9607ea0b0c245018e0194a51844f02b6030c29383770aae158486882cb06e60eb425787270916058411f42cb8a5a14bc4dc86d70405086e028809b237a09dc10d80510a9206a4316946502de110c2b381a08437014404d854902b606a47eb949d16aa428c316946502de110c32386b103fd06860df823e80a301441ee84c1035215242b181a10d6a088c10d41a180a213042a4856307ba06a40d08d5f0d5a086e22c852f083613840c241a180a213042a4856307b60f741bb81a903421ac422c841b013e0924300882d02e652941b941a1898215242b283db07ba131c26a86c1089a18b42a48557035209241ac8533034206dc10d41a1835209241ac85490aae117419681bf071208fa028d02708ae116c28d868700a2158c35a86ad0d620682124c0ab037a08fa0d0c51b0a5e106c04f85650a5a0ddc0d48641034206dc11f817909b60dcca7c89b910560a4414f842d0b7e0c8a0d0d0cd25ce1bec191405188ae146c94990270342156c27c84f109fa014427a88c480a3116c27286b10d5a1ad42b084f109f2115c28d809f204e500ca4e8353260a15b402883771e963dac766837f04923d841658f3280a309ac78f8f4f00a23d322b6cf771eea3c9c0288f7289cb115c28d9293204e068427285238ab613f446284f109f213d627a8b9908ea2e3227ac37707a62e6c8a7830689cb09dc135931683431e446ab821109821a1c4ed81a0841f036c107426da4c209b404344e18232042c01444a9821604640cb428387b60a0a1f0c48b060a180436042838bea4b820b0c5b702c1084622d845909820f82005c80910320a04141800b0aea0842212c09100ce00a220ec0e508490dd614482f3055d0bf639282fc86db018c332808680c70174031434785fe27f2195c31505f90c4606e80d71c49083e072841c811b00cc04681b50f921f1c3fb8809200215b410742f988f211ec07c42dd909e0b46241846f18e10b062a782c0859f1e2c57142c189ea0dd48394209868e46220cec2c105b905862d886c082a7166c1f585c32a9504861d78107a216))))) (q (q (q (ReplayFast.packedGroup 6 0x2604b80e11d65000602b8efb00ba02747cd85c700023f9c04b8eb31eda007c7ec81e91f1a0304019903b28ca1fcc3fe83171006206443c81f31fa20afc06580e900123f7414080431f960a3c0cb4057812e3acc04e8f9b00ae034c73381e91d663e34060803303ee07cc7f08fd104b21fcc40180cb24da3f6415c82bd1a3e3f2a04bcf6d01e2399c081809d1f363f4402a80011fce025c7d4822d1f1a036c77d801f1fb2094c15f81c313762002081c1f501e2399c1168f8d1eda00047f380971f5202747cd8fe10ae21fcc4018885033e097c77d4101917a013a078cf6d00023f9c04b8fa9013a3e6c1168f8d03ee07cc7f085c70b3a03c47ec801f0ffe3bea078cfd11f1a094c15f8d25038903a62ce83eb135211ec2f4409d83ba399c07080db1d6628a477d40359fae399a000c1b7013a399c07481f3013a399c07481e104b6027473380e91f6e08fc35081f91f1a3f8401e824b006a4b641ef800081d303a404e8e671326096a074cf8d01e23c6c01b88ef04b602747338671018200f404880e902063f847f1859d0b8640ec3fc87fd056e1f5c43c85e907be0fac96c8fdd027216e41e684950201040e29187f304b103c67e8809d1cce0da47f081050fe603c40fb823681e30274733803f04b601740f281971f3603a40788fcb057a07dc7db8103100206c4222856e820b0da47f0809d1cce200c0f28f9b007e3f4412d8511054a3f2c08281f71f6d148e40488031f5208dc0ef90651f35144602e884d173e148a1b4cf8d0bc216742e1869d03621ff443c85e70bd20da42888fe8836306c47c64523832e0244060451187be0faca278fdc84b306bc7c6409d9f1a00bc0728fb7013a077c2888f9b1fa206bc7c6825b0fe6200c8638258813b19c47f08fe30b3a0272288c0e503ea3eda12dcefb04b603747db425b84b63bec2918e6704463ea4405880d0f620774288452380da3bec06d8e6684b73bec7598523047e07dc7598523047e07747c68fe11d6600cc7cd825b1a31148e0698e668a2334647cd41e183c23e6a141c283294a4aa2286cc29295a29da285c7970f162f643c5850d094e142a286c4dd0a6e4d2c5698bca8a17300451c8c4680bf04bc02f815c85330ad415b86d90531112613b8204812300f40488448887710ec7fe8ffb0d363f0a21dcfff1f8e1a5c3528fc885630bd41cb828d05610fce10b83810931045608a8e6b07e63fc208ac3ed02290d7621d835c8a131bdc384830489cb11bc07c42a18542319a16ec7530eb63072168c2dd05a203e217ec30105f9133e01382048473026c04882388997188c3b3429985e20a621e2cfa11f221ffc7d74077805e01da19ec1a5035208da104c07f06b1056619e8c730902315a087c367041102a68e381131b0e056405440ad815a0f14087817e893305fc0c0818706b1125e2a48906892315543be443982fa423421c81c689133b4406b8e9488e7048c2398af88897217c22544778c5a188411b4461823a1662224c05d0051111e295805f06b10ca609883292749110e380884d08ed10b63f886711a0d01e603c8028884f029c01444258aaa36da205cee70d3a3b8a1b2c97b06c9054e01d8152878b154c056835903050ec601e804502ad0e6e1b3839a874b0c04023439b936221f4a0585090a0e0f121c4c34f070a210c987884686f313a48c88872808f140c2aa878b092e17c42bd8589008d0dde36e85c4868f1eaca2d432992ca123427994bd075a1c9c2488461118d0c46688819880e3048c1aa838523d6210c422851322721f84038878281f704ac07d41538d3a054a0afd2c702bd0856057821485ef213426741938f1a064a176c5f9068d0ba606d8310826714fc09942cf80560dca141c1a7084909b62bf864481fb0c2c07e426783561b5418241a385e2197a064c0ab0711016e27180c905c226bc1d281a300b5082606286810815046e3438282808f12241ce877a8017011c0058549238a3844227855b0412268c265811b196611d4667411b85ce001408d420996ae0824167826700161524227865504f61ddc36e94ab187a118c619420984ce08241aa800b0a924714708875b298e4bcc3f888e30bc609ec13b87850a621d7433886bf24f2182c2fa820b003a069c4bf826d0b990b3e00580510bc609dc3238263034a1262165c12306aa4a9487442678412002c2a491c51c22113c1678267134611d4556871713b629e432e80b301720b2a167c44f0ab620e453284fb059d099e133844f0016384423a8aad154a1c5c05d821914a5099e1048355001615248e28e1106ee113c27d82cf0a22299ca818a6b0762195433a420984122d5c104934f10ca002c2a491c51c22113c2ad826705d200148f48a5285d315248e2855b089e384441c82ed155a23fc8c1866d157d099e51c8b0905c222dc3df865518510826023800b0a924714708844f0ab6268c2658b09192a001465940fb81f614342858cbc81f71c7c42d934e8193465c2868446808f1524949800b0a92471402384271c22113c23a87690a46032418340478ed2002c2a491c51c22113c2ad80050a460c1c1bc82f70735002e1748753001601440d4879701f605bc2a480470ab600142ee8209174622dc31b905f05be2adc109864117f25324a5282890e26099a174c00b00a21e5c3c880470ab600142318ce080170ddc07d816f1a86) (q (ReplayFast.packedGroup 6 0x2b9c0a68ca30a6e40241d4887e827b03fc5b1404781a6129c13e813d117a07140cf8383008e0e5419d886902c604442cc8479183d0e5661586e9194d011e16f88bd038a034c27680470906016209ec3950786309c53b8431027a0712218c0d304fa309c53b9215177a048c9df8c2b16c60f4e81880fe878705a413e8b5b0eb60d540698cd510860e1416f83c3038a064c6588c03171d064e380884d03250f0e01592e4872b00ac13e800b033504f65738b6281a7034c13e813d072a0ec40058caf298e309a1d8c13904fa071403c850d06aa4f4c374934b1966329429c85ff19250e5613e8101038a01e45508c2902d21ba44348ca522da32ca080c00b020104f6069827d072a04f42ad88bd107229dc138846f16b605041068aa2872b09f4a84836101a709f41b488bd01a6002c657804f29c62e2a069c02b02de0da42a48641117a156c34a8395107211bc057814101a608343d0439584fa09c41ca827d0f022e321cac27d04e2292433b89d717c20c84237921505be1c4c0a08be3294a0a2426d8bed0656005c2704369805609f4065819a86c330a40b4875b18062e3215fc0af02ce113213ec2bf04fa0714128802b04fa071423c8c54857f00ac13e81c5181e120c9a58c5d0a7614dc29c8c6118b2315432b84a31b8d09f6015827d18aa22f454382bf005609f44d1861f18b90afe1e98c5e84fb00ac13e8c61117a2a1c2278c5d024644dc5b9411fa5e60d7c08f427d805622f4543844f18ba383462f871706422dca129c46f0281055e380830b0325032e03c81c502ae14dc26e80cb04a6046ca028392819707140ab80cb00f2402443e913926e60af4657819981fe2e32065c0cb038a055c804887d2272418c03c91cb19664dcc5f2415782de055c2a78113100a02bc0c24157872a0712065c0cb038a10c41ca40cb86d6088403c81c50a6e1374088815704a60c343808199090a0adc2c285b70195094e5698be282af00ac2aa83c326e634443d38f82827b120c0e2407980f2094c13e4079827a071400681111b86470c0b5816d061223bc1d8807902ad09f61b481c4827b04f439681c50a1a0afca568483009d09b653b8a4916c504f670588e122de0714a4d913b201214e409e8aa3153617fc54b413d8056382c5eb81c511ba0b9c89d85390fc22534072813d01ee09f40578b8284a7094c0e2411b86d60714253836126e6046c5518a9b06aa137480491b510fa12e4831936b14a1046e08d8ca70246402443e906326d62e3a08dc2f505121d4c21389c7170e043c0a0826d02360e5c2d3442790e621fc2f7853b09d2068a1d4c5ef03450e3e305830b036e11221b0c1c506d60e3c25383610e3e0d3c1d48427194e02c45514427869e1c7c70e948309ba2a6a1b0c1c508da05040ad836087532e3ca418a50871f129c1ca900910fa418c89c91cb13622d421b5c2bf0aaa4f4415e42bf8e5a0af40e285c9057e0da61cd8b8e857f00ac006816f0ec2385c15f86dd28e6190a15fc00d23a203dc2aa94ad02de223c8958431153508660628218857b07142368141057a13d443e42bd82de275c8048479194a10cc64941c580560af461281c518b507561a782e1024a075215ec2bd06d232ac51c82bf17bd0da60158c5b1c16238487e935317110af601582bd18b50cc6015819a857f00ac62d861d04fe20d419d84c919590af601581c5184a2a748b387f111c6382c6558a3917be0bd40cd8b8906e24cf49c4827701f107160b782bf153a0af4655800506d20a0464780f703890af615f8a9d057a0cc465684a719420dac02d8bde86d7029c05589cf0e4a0a2417a94a5014a072c19543318aaa0af405793d101110afe15f833119560da600280af191d0cc60888171057e273c983832b8156109a15fc3c3022215542a98cad191e1d4c0028cab19ee2f7c095871f06622e2215ec2bd17be0b8445b8b88857b00ac09c82bd195a066c70b42bd857a129c65042bd82724ed429f8b89054326c443081a285030d54233425f88da139212cc1b71259094e950802b05f5092e1358b62828300ac0a08253193905060158c570282326445e8a9904b2327c0058c9b06aa092c6108271242a2f7417f84a70512325c5c284e30a7e145c2f78b4e84b300ac0a08c99117a2a6462b8259193a0d5412594151841096601582538282326445e8a9918ae538c5c2414184a630840a08d13193d0506015825318424d2c3748539192e322c08e814102bd094e0158c5704a62a64a5688e9193a2f7412c8c9f04b700ac128841084b300ac1298a9918ae52b464e84a7192e21cc43f85ef0a7613a44748bdd05ea197a129d40508f2322a125c02b18ae459c3f487f12226238c1258c990016326c51c8add17ba129c9df8c97193e14fc19d89e1096d092e0158c5722ce418c43e9009094e325a121c03d008208fa0f0c6d90da60ad20edc16f284d07162a98184838705bc1a041b180560a8423c87f482431b74090408f8676023a0cfc3550dc20e12096c0972116554a084c12d021205720cbc0af0c7a145412141058616110a081c02b06d503c60ef81db0e9903a628e92ae8137026c8de40d38a8a407c20984f125f1032e1d4848f065502760068bc8812f104c5ff405782fe45ec2cc403582e201e2004c38f271500060008fb701c63acc06e8efb01ca00d2000c02b0012399c0fb80011fc1) (ReplayFast.packedGroup 6 0x1e2ab823502f2001c0f0848a808351942b380bc8033004435d86ad003206dc11a85670082026e04d8458808308d42a4823b0aae149c296852f0836091404f81850ac20814015864109c2042c14e83dd105a43442578d38803b00a4033882c8033004435d801d003100fe0c584af09b100761198a2903fd0066008945d0d5a1aec22d8459079e0f741ed852d0a5e4e8426984d5098208cc2b3857f0f2e122c10a81790656074c14982ab04ce03d2008c011007a0064356801d117a021a00ec01100321ab47eb9022803300442b3801c8023113c2bf8567002222bc9c981b70082006413b823b0d8a08d434386910916125c2a4803f0ac624b426182ab0d3d010627e8d3b0ac605540a5851b056e0abca1c82668023159c22786bb0d5a08ec0088041117a1524043902327264c2c02e841b07020d6a043c08725b20f7422d40118d7608d4356857f038a004401f8497043d07164c9902308b60f7445e8086803b113c115857f046222f43628687007a22bc227939325b2021c00e8305038a0a440e141c580560dc42668fbb01ba3c0a0e0c4ff0805067e2a783f28337432c0234199836e0bc415b418f8802011a0a0c52f0a3e02bc220413d9f020fac7be411b810a011a062c10f0a260314087818f1986143c3f684b5089503fe28a925c81b3104c069d30b008d032e0db8204814b00ac5bf408986a2526203cc63513c5011e065804700f2071488b8089014a0d840528079038a022413e88bd04da09f470588e310920d2405280d305ce244a069c079038a22f405280cb008e445c41c846f041a0502052c27d014a034c03c81c5001604040cf8bd681a701e40e2808904fa002c61340a58196011c03c81c5222e09f40058cae80f3120c052855b00f202241d840a58056032c0528089184e057c3748ca2814b2d5c065407984fa156c03c80cb090602945508b57009d0296241827d0ab601e404480cb008e01641aa80a51852275c374819701523292052c02b0f1613b41d28e148113032c023827d23a6385c8ab8089153602940e28079276a14dc5698aa106222992052c11b009e05bc0658761008e156c88b883905de094a044c0cb014a011c8e880f722ae385c13e82810112328c657911706220714058814c811309f402380cb23a203dc14080a50c2e11ec64991170111029613e89db06d50116392828905ea0b5c0b781810216011410b82f505121c940b7832b05b202940e88340819700ac0e080d9038204f4069827d038a01e407f8caf01962a84439887d2272066207fc04701a6455c0cd81c5027a09f412c887d2272092c7a2813d04fa07040a680ff16a1092e015813d038a066c02380d322ae096443f85ef10fa44e40e0853b0ea60a2417a82fb0f06092c25585171945096680488731535092e01580d3008e0bec8ab813d04fa28cc07f887f14a22e1c2f783a88383034c08dc11b04f9066e06980cb04f904f6069827d027a046e005807902360af209ec13d13ba071209ec02b01b3011c09e40d38056034c02380d9027b15242b440d984fa071403c80d9033604f42538394827b09f403c80d90336034c0e2833b184e129c611900910fa44e409e419b84fa32cc19d8c2881b300ac06987a5008e3dc2069c0d904ee034a06cc02b008e09f400580790f4632cc69a8c2881a7011c069817f0232370c305830b04b1034e023860b061606dc06c850302221eb2023c19b01a62d5c0e0830b008d070613e819b0016034c08d84a7038a092c61189c9138a167c65340478382066c069804704fa2d5c005824b0272046c0e28269201202c443f8bbd17ca444c30581b72766081444b892c8383066c069804704fa2d5c135800b049604e408d84a7038a09a417a8b8716c62e3c1a4860b036e1a3c9d981fd133624b436e803f058d066e12580d30336096c253941504be07045c5425f84fa09c4023425b86d2066e023827d28c200ac13e804703360d2412580d30e5a129c12d9505277e064c3c687010c9a0dbc16f950302d24fe47f98ff709561c6c2c3916884b7034c253824b04fa459c3f888e30fd217bc023834928d20cec94282df106a12ac13f8271194606dc29f8a04833700ac12581390335092e023827d0496096c45e80cb038a09940b4886904be0224a8285eb02810996a30827c84b7011c12d824b81a609f400581c5094e046c1258a770dd22a6a125c27d0016034c08d84a7038a011c28184ed07320e5429d934b0495096e825827c833f09ac5c540478056034c2188725008e09940cf816f049e0bd414494a504b6152427d82d712aa11bc0a0864105b2350c1a085290606062c00b83c084eb09d4899425b81a6011c0cf8431038a096c25383c314a22e3c2138b86886310c413e819f242a2d42218c0470786067c52843c384fa22f4065426584fa0994005819f171509960cf804701a609f408d8b8a833f011c069827d033e099408080cb0236013a132c19f008e05bc06982650a9222f42378141094e11ec54b8641082602bc97c4265833e011c13e80cb038a19dc06984a7225a2a6a0cfc04702de034c13e84a7033e07140059415038209941c1878917c9099613e8353051202e457c87ed0fe220444718265235a081c3a883368753138c29f81a28707048c1e941c184fa328c65884e300b614fc150814c833f034c253827d008e156c274811b0382))) (q (ReplayFast.packedGroup 6 0x7cc26c823f014e0cac27080f305690a5e021942d07520f9c1fc83f5255642548ca82f101871c2c15b877d0afa40747048b2f173e14b43a8858101861e441988217052e1382061c2450aca05e411f80c104d2081c061845708020b1410a85dd19ba1f545da43e7850a4aac88d42e5829a013c17082e503c10f061e08330875f1cf41d742c5858a156c45e821507e61e04027421588f611bc65d8aa50f020e02042c27705e2549a004c1130a9e06148948215014e0cac042800901e605721eec277036e18ba1edc0af00ad0f3e2808046878308eca6f43bf9ea61aa47c0428f86160aba03fc28f055d00d603f8034875f1d0410043a9a0f64aac46643a1874203940708ea68743397c0718e26851b08fc2d9828c87330634a9343778a3a36ca1b3c55523061984122434b8b3206dc1d0432d815e4ad430242dda556011a16cc12f00510b260578515047d0ace36e85fc851b08fc308823480bf044430185990a42469429581bd00be00a213ed45d008d09ce03e80468387529414482d90385092617a884d0b262cbc0578249075e16bc24d85f701ee12c414682b2849302bc486843f082e10f43e284a10782149c2e942398ea614fc58c876d01ee232c2cc90632272058c139421ba702459a0fdc0f706ed06be11d950a82e752942dd864f042e08ec8438028808b13ec2a48045280505861ea804681bf153c08984f726121262067c70d1b8e53144f584372241027e7c78f1d1f9a00dc92687d70ff206ba04dc4f9008d021e8e2804680a30834129808a807f0d2466e8ba11c1a02e43b881010ea62d6c82f89b11876053443084a7075226f2008d4a50655001e04d81b7000e01440238549007e08dc0608fd7002100fe02880470a92471497684f907aa026c0db80070aae06a44c992ad002240948728527013e08fc12186870d6205e41fe82970656021c2dc803f059e05ca043c28f056901461ef840300a2033c04d81b7000e22f44d1827d014a12cc091836704ee092414a936b010e1d4c21640cf819e06dc22784b301bd053e11489cb0525037e1ef847502c2272c11440cf8e5a113c2ad88bd078d026e227855b0806014406f814f117a268c04d83db078e011c275821b08ea0f9c24382290e2e048c067936a81eb0c5c317409b8806268c0a78051089e0f6c0a7804701be001c227809b03f61e447c1950301e907ee0a780df080601442278161008e13ac10d847505ba08a204dc9a3117a053c023809b0d0e1a1406f840300a206a40db8007089e156c35886b3167e08fc317817913b605841e38075065a16b482c8b0d05e20d2c1679080829f026c06f81b7000e113c1ea84f91bf64a4428c8049047d026e003809b04ee1b0a04dc5490806026c296809f083214bc0db8239030606041e7814f16aa07ec14e85cd073108e600384030136027c20c841b0a4e268c0d481b70aae158413b823f0d8205e411c84d507ba0cac14780c88473116c86885d1047215f42d6872b056a0b2415b4239a6fa0c1206fc403035206dc003844f0aae1234337854309e222bc94980df07aa37ec88a83bf0d621af42f99023047e08e40bc90d1007e20fc83a40df915e100c0db800701be08fc35a809b2a86027a06fc66f089e037a201c1b7000e09dc11b42dd86ce2d12015c02b05b9100601584cc82b300ac0ac43f380562b6211ec02b047905860158160843700ac10d415f8056057a1f6c02b0cf50b4601582d087c300ac20843db80561d121e3c02b19210c9e0158326878700ac68e43b1805615a2145c02b051505d60158174874b00ac8ac4399805634e2127c02b049d0e5601589b4870300ac6314373805631aa1b8c02b179d0dbe0158c6886d700ac6334369805626aa1b0c02b18e90d260158c72868300ac5bb43358056304a188c02b18e10c0e0158c1485f700ac63b42ef80561ea2163c02b190d0af60158c82852b00ac6444293805631b2148c02b151109f60158a9284db00ac54742678056306a132c02b1775097e0158c1084b700ac53a42598056305a129c02b0f41092e01587a4848b00ac3d3423b80560dc2115c02b16c108a60158b74843f00ac5bc421180562dea101c02b16f907860158c8483a300ac64041c5805631e208ac02b183901060158c18803300ac5ea4011a38a1ad481240078056004400386b70d5608441b983710512006422a851b0a5a14bc2b1833709860a2417884db17da12a200cc0070d6e130485b40118a92001c35b86ab17fa08442d58563098213f4961801900ba07e493085f503e2004200cc0070d561adc2b184c108aa106c297852d2586084435c80c700ce00648ce90810522080a00cc02b000e1aac35b85630982115429687b909fa2ff4023801900ea010400585968083001c35b86ab17fa011c22788af078e0fb47f94019805613347374011856e099c1574007800e14bc2968019089e0044a2e88af078e011c07a8d6100821ee44dc82250d8a1a1c148848a808300ac227801128ba011c00c88af078e03d4003852f0a5a0dcc08a8041045208944cd4115800e14b4297844f002251740238019115e0f1c07a8d610a92158c05e848b044a1a1c1f085de817b00ac6a1404180560cdc19a829506e5001e00c85490ac6130496184bd167e113c008945d115e0f1c023943908aa115c3578d630082001c2db80bd01eb00ac1b884cd0229) (q (ReplayFast.packedGroup 6 0x1254865806f0dba086c61d80c516d9010601f8051117a013c02082e1029a0b9c00b802d008a33d4666849508c6337c0378246808b00fc00b853f00a222f4027812300820b840a68045007e005c29f835500a222f4027804105c205341738495090e01c466a833b20a214144658421172d01c66188b6d018a30ec23a8047189e01be27d872503c60262022c4db03f6193a020c03f00a222f40278017008a010202ccf45024a4afa022c4e302460d540a287dd20c6037457c4041807e014445e8071009d00fe01682c70ea6005c02888bd009e0104022926904a600fc0a6905f016602ec8148348807f14fc27190cb0dba00fc43080af26290116020801700a2156c01683f3058e183c1b78753008a01b4a2e8058808b183c1b788bd009e138c24a80450e0a4e4c02cc4630691011630784f902462cbc0a6934f20be1f8405d813f069203dc07e9392808301040ba836e808300b4163875300a222f4027801709c601040a6905f01f602cc05d83d1204e0d22020c051117a013c01682c7002e048c02384870ea614fc02280410786047c66a89090ce21f74204919901ee0c3c0ac4045917a013c27182a10405005e00b80590389005e028802d00b233ac45e804f00de310c0b78753140e15245d288a50f02053467494a505121c941788bed175203146688641008a0cac00b802880df2e945ad4059805a01442538253115d014607780cf00b203e4037813909d2499443e906300a217248b38ce9189e0cc48ab40ef819e016407c806f09d2499443e805103c20714952800d22ae0f0a067c05901f201bc274926510fe17bc43e8051019e07841f692a5291e00342a995070785033e02c80f900de13a4932887f0bde125429d80510b920d5425f93e503460532037c05900a2033c02780f90a7617249a58c4f280a01ba067c04f019e014407c81e1032a27ca067c0f900b214ec028900910fe17bc06781e107da4d2ca47800d0aa6541c02040cf80b2014407c84dd092a14ec2e48355236a4f949a58713029a313c098811105e60a24a02837505b6332c46681d908e2075c4ce804680b3014401680f919ea0e6c5db405181f2129c016805119d614ec9a58c4304a20e2a028c0f90a6e1374467805907860bd43928051005a092c11d8fdb1ef63f5419883c106fe140c0788fba80b30bd407c900910fe17bc26e85370cbd014625380f9005a0b1c0e284dd24ca21f401fc9b1040500b602c804f024603bc0168555007e21f406780ff0f1a471402391bb05be014207fc04f01fe1d841e1802d008235243f888e30ea24ac40f040ff805a013c01f887d019e156c32581e10e2e080c1f9820d04320d22028c19300a100fe027812320c600fa077c02d0fba418c02c804f024600fa067c0f9224a11e429a836f05a202bc07f4051805a03e41989009019e071201fd36b040500b601f8059009e00b402880f90f1a03bc0a682e529121efc5da40ef807e05bc2aa86410ec254a414494a5017a127c178897b05125074252405180b2013c2ad825111d209141f0814c807f03bc01681730ac21e342ad83c300b2013c091815f020a313c674916719aa1d6c27187f10fba238c3c28671028603dc08c9199027e011c0368bb513ee043c01f805128f1050e01680ef0f1a156c0828c4f147205340af82f1036e2744419875b02d20f0c0cc81d3055e09fc1928207018202ac0538142820b0164027812305020414a5580f7056505ce077855b00b2013c091818102e60a0408280f70bf905ce02c804f005a03bc3c681810aaa28946278a3927f2053438982f102e5060626885bb02870164027802d01de1e3436e8143295628e49fc8a25029a1c4ca5281af0051050ea558c4e81df0164016824506621c04122832d01f20e4c865866280df0be4665402d82861ddc28a918300b2013c091802d01f201bc08290f301dd04160029271186103be6278a3903320532037c1430aaa1de401680f900b2013c091875d0ea2460c3bb85150ae603dc140815f020a0b7c42681930416313c6748a271446332c2d385c127f205a44e88cd509c647fc29e827f0e3617bc3ee93b9081e1034077849b027e1694037410582860164027828123060f0c0828c4f19d2138c90b402d8286016402791830786156c1988425005a03dc40d884082870164027814309d2156c0918555066209340c591d103020f0c6d68a4b04623d4c40d91ee831709340a1855b00b20cc40c5804f02461b7407b874f111e3df414b8f830786292c4209199103618941168f2c852f08cc7968479077109360a1855b00b20cc40c5804f0246155436e80e902fe385c3bd80f70e9e0f0c4478f7d149621048cc881b0c4a08bc796418b866218e20a1c059009e03e414b815f0e02062c0a18ccb048f11d4023418b8aaa02bc9348515049a062c12342978dba52aa0c5c64125fd052e0a5835a82ab0e9c19c41358c1e011a01ac277036e00d41098234818b1a0406240f381e638a406b8e3e81e7036c0708e86812b0e7404a40c3826a062c1ad409586661df203ec07d022201f42aa809502a205540c0853122da1f4a04ac07d0086302403d855511de0d6c8b6809480fb0ea4021807d07964a0494e833f0ec2047496e801b053101f62aa83f507f20f9c1d4942d00864aac84a91950af215f42c0870b0efa407429480c3052e198c127872b00fa) (ReplayFast.packedGroup 6 0x46401281110a06002446a8479177d009608884ed0a0602bc01c85990bca46c4098872511aa1f142958653023e0eb402184a100ad002600480250232012c5ab80728097046401284a7188e4024364887c804b009408c804b09ee1dfc4d2836301bd012e012811102320d34025805f188a401c0b185990141017e012811102320ae400691c31b86179445c404b804a044408c8c4718a60c64804888110f644bc36e865a8013009415c8111001202bc2cc81630072017c184804a80bf04641a68287200e311201cc1110b3205ac0578553049e129c2768503061a017c8d284d70e421c8c0de81bf161e12841ad83db01f2016a004c009004a04e408c809f0ed602c4253803f131a26241839009111e041c1a6887d0072401c8318165068e5462058c1190012027c3b580bf014311e4619409f823200fc04f82871865027e01f80250222046429d84a7060e40241a6887f200e444c28988c10cb500fe23c8118804b0464012803f013e1724541409f804a00fc08c84a714fa1194804403f804a04640af803f00da0e3c08c802505c20494274847f007e057c34a837901ee21cc43e91d5110221ec443884908d62dbc38c80bf0e721b74371866b04fe03441614025804a2a1408c84e9071a141c2ae80b106ae311c2538c52804b046401280738906005a012cb5702320094541834f09ce0b8c09f8269036e0b24175402596ae046423f82dd0162046427480731889002600480a1023245444e68a8280130094089916d238e0024154829f027208f404f4009804a13dc2a782b9243a012c0c3800915e6042405382d8801313dc90e91c70df6044c9738d8701fe512c8d281db0036002207fc4f70226471c151812f01fe0524064412f8a9e13dc0c38d8700b6040e05780148097046490e811309ee153c15c818502d64694025835b025e2bcc23f805a8143129c012c119004a040c0cc82e3188a132462380a116d1040e08c82e309ba0ae49e293e5023214dc26e82b9278a040c7ed8483002e142c4764025804a04620ccc11922a229f20c0c16101dd046608c8a7f0302312c277825905ce06645b590a904d604fa0ccc11914fe09640c08c4b05ce31345458b6a820b06dc17694a50616182c0fe81cb065608d411f8627020a122a0c0c11914fe048c1988181189a0c2c12c8b6b04760f4c9c4819584ee005a09fc5550e2e18ac1c286dd108644e4958875109221de413d82448233046462583150a0604fc6178195178a4b2443084a7022206dc62091a50cb6042436e88170235065609f8c2f0232312c18a850302621c9414581950c160bf415288d508ea046a0cac13f05f230ba09fc1191896265c18a850302224c1c09f85990412235208cc2590e5a297408c8c4d2422238487e81110b32058c1a28b6a82331cb452e8515015e04447028599023209120c9c04501dd06065ab825909921c041858a7f0b4e09fc0c08bc503362d5c0c5c481002d060600b827103a905d62a7818482e709c490a416782c2116a0afc01704e20b84274838882b301040b08046829b11944394143808e4a2c067414182c2115a09fc603069504ee0bb8438823f1494223411982ce050200ec1a70039043e8e08274820b164415840ff8a9e126207dc4d1080d03e61ef83cc81e30f7c1e44047880a011a077c3fd008d033e1ff804681770fdc02340b78c1a011a04cc609008d020e0418046811717ec0234081877a011a03dc607008d01d62fb804680e30fec023406f87f2011a02dc07b008d0166040804680a313cc023404f87b2011a022c3d7008d010627f8046806f00dc09d403f90e613a409282e10fc900b61708058802f010401f8051117a013c00b84e3005a0d54022853f00b60534037926904a602bc86586dd262a08e4430863520c626c44f18d0115f101be00b8051007e0114020806f117a013c02d814d09f6011c03a83550a92155c17a853f0246138c24a80710a5e166407b813f0b8a1f7c36e85ef049101c6057849508824be431a85930dba08e2037c045008200fc00b849500a222f40278549005a094c0378413011619c48b080af02c60df2037c051117a013c00b803f008a453c66e80c5176901160168051117a013c01f8041008a094c67a926909be0b2a022c02d00a222f4037806d09be183ca2e804480df00b40378045808a337a037c04100a200b445e8017007e013c271806f06aa048c814953f07aa02cc3388af918161fc43ee88e3027e2b7407b8c510f663f5c24b406f86aa22f40278047161205340228cdf00de02e45db406f917a0db420984fb203e1c940238a2b009e048c24a8af908e61fac3f680f70fc21f3c8dd82f5016e0aec03780e7014627a48d8800f03721f141d183af039a1282037c26906fe02bc1d04045818a2eda020c03f0082005c02888bd009e011402d814c8083014445e804f0ab6010403a804700da00b4666800519ea183ca2e846319bd0116a528051117a013c0208075008e13e40368017092a152401682f1008a06dc26d864f0e9e37ec066886b00de1c4419584e129aa084c060406f85120bc4392860f05ae0bc4816816f036e190410081cd03850116028855b117a013c0208075008e005c24a802d008a33340028cf508c601bc66f404580a222f4027804100ea011c2a4802d008a094c8e24045807e005c29f8051117a013c0208075008e)))) (q (q (ReplayFast.packedGroup 6 0x23406b82e91c5a38ac112822f03be01bc70f87ff1c41023600b869d0d32107423d8e3b1c36390c7208225045e077c0378e351c6e021612b808c80f338bc06b8e4480eb1a64721406f9c46035c71c405184ee005c240808b026a01ec23d8483046209a40bb817d0b320144198836b172a331c1e780b907d223545f540518156166400b848111de155c45e809b0ac6005c2408253042a0e743be8161028619e420c8508807b06ac0d2828e80630c5c339401d88761afc00b401b8d6a00ca00ac03b08ea11fc23480af196e03fc24080170156029c019801b172a09ac00a81b71e3e007435880eb039607f200ac03b015e03fc23f847501562e5413582df00623c7c0df81ef03da00541f74031807602bc07f847f08ea02ac240801708d232dc5ca826b014e00cc0d6801d0d6200f40288cc8803b0074189882d1ea2357c0488f4f00623922028cf471e9a0cec1f580091e96455c078403d96ae155413d8cc709d61c5c30a8b950dba09ac1a9862a807702bc029803b00a200f403740518076014c057801705f2120c1b5805104e207e40f68f4d1e3e1a7435186671ea23d3c7a585b500fa50f2037c03b00a600cc03781a50352098c042406f807602ac1ac80fb00a602140194067898a13540774051815e014c01d803d014e031c2a5403d8066013c139854b00ce00f43a180b703de0e9400b848305f202cc1b58cc704e235bc78f8b950cce0d441f48f4b1e922fac05d82cc807b011c0c781ff00a2233201dc053007600cc05b8135048900ee0db933700a602ac057820504e60cac1ac803d1e4a3ca478f8f230d520dfc00b81b1173e0584961806f00f208dc131803a80df02bc037819f29e500f61028053015e00cc01e801705f2120c333836b04e23d2c03e824a807b02ac99b820504e60d6419581fd007a357c01f94a524ed00f65cf80af046e098c2bf803b8126042c72682850082002c1cb4033967e00cc7a980e501ba038c7278ed11d2a00f4057803b1f020efc03a80171abe08cc32386c51e863cb405f824105063cda01dcf5301ca393c0f881f9285a3cb4a938f7d036616a401d87fb10aa03fc1da80b705f103fe23a847f06d501de25482348067065459f8481090611ec07f80331f0e1a8c7c08109045a3cb42d181f7021208b4796836b1c9e077c79b813503ea01546638f6705ce01da084ce9501c207dc727403388f618d411782250c923cb47a180e1006606d472787c903ee1fdc81d8f8081ff02bc2a98e950912085c07094a31c9d02fe00a813c81431d3c0bf40858616063203ccd5f007e01e402080ef02c2175a03ccd5f048606a4139835900ea03ec0c64075877e1b1c00b405f816e005a029c549017d00fe0ce86c1002d00ae18f832f0011009604c8016801701d40c940098056005c02f800900a600ac00b800b0902066a005c053094e00249df80250dba002c057803f022a0c0c11584e30a7e26c44309314807f014c057840100124efc0158017004a00fc5b88b6908de138c11c807916cd00fe057800900a64efc0158017004a19dc091808913620c841e987f110c212ac62388e3262a141c3c2400b80a600249df802b002e002c012825f186a0e0c5b240098056005c0058009004a09945df803f024611bc5e0820d17960f4c5a6403f8056017c00b402b84ee002c15f82770012014c5df898b0209002e01f8085001600aa042c03f00a600241328af7005711ec00b4009804a002447481188013002401580530a921e5c2278007010e097c22f8334801300ac00580088057005c02f8017004a014c0b9846f066a12040b08e0d0056417c059902708f6097a029c05302320214133802508020f8a029c053010a045413380a1002e156c002825f041a11bc19a40a18aaa001c3c8808708d20cd2042c053010a03fc08c800b002e02842378c3d041a11ec61940ff810a0464012800b2a12005a068c0ef00fa011a050c00b002e00943878c52810b00940298139010a314c050855b0662065a042d4ad0049014e02980d101fe046400b8769031a0424012853b09d223b409c8331010904262e4811881ff034402980df8016005a068c75304ce1c5c01294c90455014e02987690d2a094c240802502720cc42a4808680a7009409180d100a60f4c5b740d184ce034412f85530906046424080be81a3120c00240bf8136159202bc4130281009602b8025117a0462058c44f002d009602b802508fe046a056c14b01590276089817480730bcc90e402580ae00942ad80b1001200e404e8ad68073044401c80bf2a5a037c8048887109204c40588471079e057416f800d01a1037e08880df0a2a17f409083da81bf003461940bfaa5a00e48b680be81a330e45b740bf801a311201cc0b1017e00e462385c9188902fe08888d505e60f3c05f847d002d02fe24a81b704ee133a012c0570ab60094058c111016211e42f2825e816311e4251825e813f2334429909480e7005c04c818080af01cc08c8057002e027c53c815b1b3d027e01f807380ae040412d405780ae11ec53c405f8906046202bc481093a104c2ac85530d2a058493f84570ce202cc02f80572966026c80f8a8521ce094c46d88e1094e17bc87e8a7d25b6064429f8a61095a02bc12486dd2629017e9f4811880af015c53c820d0939015e4788c7b02ae2a0a025c38f002d00e627b88f6804b) (q (ReplayFast.packedGroup 6 0x1600188bd0a9204642ad800502020f1a002c003000e156c02a8057000a11a401f80df0525015e00180550a92046406f8373052a11d401f405581be152408c855b000e015400280c50149015600187690a92046406f814f06e5001e2a48119000e015406f836080ab000c02b80070ab6001402a838080af000c2a48119117a001c2ad868915490156a718b908087000c09881610ab2009401081590e4a0c04464804303d62342026c06d00f9011e0ca805f00a900de10281fd00c23caa018c003001a333a011c0d90341007e001801f06d500860208072803f00140e840038162023401b8021013a12040018021015e0162001c0af0176107c0db803100f2000c7188e7301c61674351806f1cee08940a38e5c800702ec01880750046000c05780e501c2036c019806f08a23a3c1128435003e3a9475b831b0279008e05d8023031e013401094530176063c040803702c2011c1e783310121008e05780bb023a008c03a4031804202fa011c04d01f216d41f881988043514c2a280af0826278c21e8577036e021c021806b0aca008402b8031003e008a02bc545015e104c21e804300c6015c45e8f2a804702bc2a28413087a021c02189e30aee01ac03181b7004200c40f981c90ac6031c290816d0b1e15dca2a80bb006e0574056835f03360bdc21782a500b500862a280af082610f44f18577010e010c03585650ac6018c0db858f006e04b422988bd019e031c0108023010a01fc11a80bd015a007c6e7810f026d021e0828097015e1514209843d13c615dc0a580cf009a021a04bc545006e06b40af80af036e025c018801f06be03ca0d6c0af13c6163c8484105817609f2079c0af017603cc24084530136011a02cc059066200ca05fc037013902ee058808d0b9e02ec8484037816202fc01b85150aa24974a29808c817f1454057844c81231a5405f408d8d2a024203fc6950119002603f8008802f041400b407d80fa005a038c69500e100be34a802e806b002401a80168037006c00b403f807e005a0d3c6950519068e18b83dd002d067e1b38008833b4dcc004410f821e0022096c6950259066e18b84ca83331a540dd4197892e00220c9d08100110646194801683170dd4004418989b600220c3c45d002d06062ca801682fb193c004417584f6005a0b9c221001105c6191800882df20bc0044165a80600220afc6950761057634a839e82b7122c00b415796ae005a0a8d01d0011052e30180088293474c004413fa79a002205ec0bd001104f64838008825f416c0044129862e5372090c1710011047e8ab800882334a4c00b4115862e42e2089c761001104262bf801682071af400b40f18c16005a075c5f5002d037618b876681b3159c00b40d7866e0022067c16f001103361448008815b1a5412940698d2a091202dcdf300d20c746f240598aa6054402d8059243a02b2065c09b019d02fe0e080be8017010400540bf85de00ca048c18b012102ee2a980af0b1e09e2048c0d9019a00ba024c049012102de83a818481670cc4a62409d8d2a092a04cc317047502462a7809d01210126024810281230cc40c1408d891e094a043c46101f10216109800880fb02640ac40799d36038472940758902063a038c01705f2120c4f3406f9d620384732406580ca031a035c09b09e203e202ac3090236032a01fc5470f22021a01bc223045a0622003c007002d00be00b848108de11ec0b3802f00de08c4111822d00f200fc03581f703be07d4038892f00ea3c3476f8ed71df201542d1803702f23b0a03ac6991dca095c76e407180ea391201fc01708de11ec2408167005e01bc03c822d044608c406d803f00e201f434c869d04ba3eb203ece750d4639c2038c1df04c2396c72887ff1cad01be00b846f0902059c037802f08f601c406d803f1cc61a647308d5f00f2097472c4071802e11bc240816700de00bc23d8ef50cee01e2037c27104de0d02035c02f002e01ac35086990d3a3bc41188f0880d700bc00b8f0b0d521a8c77a82311e1900fe01780170902059c23d80dd00d601bc0388ddf1ea200fc6ee8fc9011a005c23d848308de16d421b8cb700fa157c0bb908e80e3005c11681dd0462088c03886a3078901c67c98fa30ffe3ec2037c1f7002e1204237847b01ba02440388f5100de01c47de8227010901be7d3823703b23e6412a806e812301c4118808d9f7a08cc042c6671f1501ae06e802f002e12040b3847b08de1a6434e806b1abe08c404681e5010902366af8fa504ba01e2042ca5700f302bc5c8406f972205e41ed406b82ce046c035803f03ca04d40fc835d17463ecc1a082e714a901ae0ee81f704463e7c0428fac805f005c240847b005e01bc03580dd01ae01e434c869d011a3ae40fb8eac811b0234755807103e23aa43338e96811b077411281f71d3a3a84042c5cb28cd01e606b80dd002e3abc0ee81e903ee3a7c74c8ebb0d461ffc75f82251d4501ae00b802f00de11ec0358e8d01c63bd40f481f71dae3c2c351859d1e1a051c112840a80d7005c017806f0d421a6434e806b1e1207dc779406b802e1a743508481005e01bc23d806b1de201c40f88eef0cce3b4a035c01703ba07a411281f708163b5474480851db500be00b80e101b6083c1d986990d3a3a2c7448225045e077c1c88e7d1cfe00bc035812880df005c03c86990d3a) (ReplayFast.packedGroup 6 0x2e00181610e0201044d9877901a200260f380d2800b0004001848105a6058400240078002000c240803300a60b4c0b0809d000b01a4020813501a100060018005000e04e40008331001202cc07f819500750026005800709d2004c932887d20c6000400a816911fa4d4c3aa8d2f016a087c00486dd0016004c29d800709d2499443f91130eda041c3a385a10c32108c0aa40158006002c00384e90026499443e90630002005c1a18af90172005411440178006002c1c580030016001c0098139000a0cc400486dd0002223c07b83770326033400a913d06e1005623c800a8027002c23c800300160004149815700860dca005c0050002002c00f400d80064c8a005c003001a002c00480130e0a005483e8020802b000c000800500260bec0ab82bd06d6002436e8817002e218400c81270421004e3838008801b000c000800506d6118c188400b80960004002801e80130004002800b072a001c09c81b7032a00240e8830b01e2012c2c9803704e6008a004c005001600040ca81b7001a0bec00482bd000e04e4396818d00260b7c19382b702fa03dc0948d528027000c38b8001000a002c00682fb06d6002415e8133043a03b431a867100be0072006c11d0002001400593df003d002e001800709d2000400480250aba21f423c89b1045100260ba84910ebe15540d181508003001c09c80050662001400481570aaa0004067813f033e05cc0b280fb0e161be415292e9055a05bc1118171039e03ac0fe4001801205d43b4800d001600040ca81b71e4a168ca9287fd0f7a18fc30980f4801b00240ba8015002605fc9778223053e0032009c015001215540ba829d055648fc0098182802b0024268855502ea005415582a70c2900560048175067a00142aa817f002a0f92005c00b003602641bd401b801205d4977870b237e05ac297837702fe16ec2688555003608b411180990c660d943b9400b8006002c0048175004e375c91f874f055a060400d810301320d7c7938f771ee63de47ba8e930852054a013c10b001205d40028195067a005419540138446003604c802a801700242aa81750ef636b43bb8f7101d20ddc15292e91eb6549c18e82231e850026004811d0016047c00681ab035212ec6ac802a801b024c0b58005000e04e405980a70156065400a80288017001400381390661002600584790006001c00584e9164e157443e9063001202245cd400b801200340028cf30016005c603400b8012001c002800b0026339c2718bb300060d3c0028cc9000e0494170846304d6336c3d7804d1105004e001800b000e049417084e9164e157444087e100260512005c003000e00240068139000a33cc1db8b270aba221c424846b177100260068007000a0024005802715820432013c009029a001a005c009000e053400480070016138c003802d002701b4025400b800e00145d3826b021900260018027049e001c09c803101e20c2c0ca81b700964cdc0fe806100461bd401a80130926042c0048f2b013e0a3c19d83551ab2045406e80210016068c09d8f68806b000c078830b032a06dc025933703fa01840038139000a0cac11f8285001600dc19885ba801703c41858195266e06dc02581fd00c2008c37a823f0016056a011c0070272164c5cf8f2b06560104011823f02120bda018c027001a000c0028be91809009e0038139000a0bc400b819506620e6200bc0f105ea065499b8016801b1cb40038139000a0cc40c68032800f001c0068031004e00e409084ed022200d201cc30d0222015400184a708560cec66a883511961052013c03100aa00e406780050ed2011c0138d8709ee4b9c024402782220c2401381b7032a196c0fe82050fb20624a434039a0a2015a018c00300aa00140188169007233244db84a7147227443ad8ce7180e209466d8475007d00e60ab8a3900b2529401c8187036e065419581808063044402a80cf0242016c0ab8173025e044c0188355065602f402b82cf0446089c13580b9116e3bb416f805d1e09016e00181210222001450f89b7006b4c1c025832b006900360038055001a016c23c800306aa172445a8b9880b7000c003800d00b601542538479060e402443e808f033a26c45a9400d88f20032018c111019e04bc089818b019a089c06b400d80060034253916d13ea00c4054400d8006016c183900910fa1ba44d8806300d605240068b9880d7000c5cd40638006055c0ce8bf080b7018c23c805b0006129c8b69233199d018e02a84790006172402d84a7077602e45cc405b80064dec1c54059800600141d54057800600141c34055800a015400f8057298600640028157057a41e447090fd025600149b5821080af001402a801f094e001402a82110006001402a801f033a04a40b482fb02ae0af43a9836b14020c4407f803e80ab000c02a84790451015602a80b900ae11e4001837306e2055c1dd829280af000c02a80390262015c2a7847906e60c0408b80c503220e0202bc479000627e41834055800611e4021c39b045100fe2818042804b000c29d85390525001e0018005000e09b423c8290800f000c0028331000e33b45548157158e118c23a8ab3004a01040ac802100da296413580b9136222dc1dd87cd05be29b407388c901460282003c003000e055c23c8aaf06aa22d4529400788f2000c529839b1559))) (q (ReplayFast.packedGroup 4 0x4001830b026a2cbc39281a70e9e0a940c7806702f5002e00180010a92120404d856304e200140568007001211ec0058185032e058c5ad875b18062e6a005c0010006120409a85490136158c1389215000e155c237847b0156029c0bb80fd0016160c0078161009e00445f3400f8006000424080ef212a02dc24682c10e761364032802e8017000c055800b09aa131c0b08045009e03240e386d90609002e00180ef094e4252004c001000612042c081a50352163403890b10a92026c060856302f200f4056400580060004240847b000a22f4706800902c2002c1b488fb2a1227ba005c00b001e3f5c0018001001e1204002809b01a2002c0f8827303ee020c2aa807706b5003e00180010902001404d80d1011622f47068009028210640078166801700040018481000a026c068808b117a3834004800b0282059c20c9090801700040018481000a032c0db809b01a2001c03d808b117a383400485550016034c00785890b0a11dc316809503ea03043a78050801f4244000400b8002000c2408005013622f470680090836031c00792c702850026001800108de11ec1c0827104290016000800308f6120c1b5807105a6155424080050016331c00483cf155229245ca4009800615540b080d124f2002437c808b041500264d980090ef1) (q (ReplayFast.packedGroup 3 0x120c23d800706d600146648271013a0024663800b17d64a1c32888e3067621240c4838502220b9c554400b85c60a6a004c001000611ec241836b04e20b4c2408041026a03540ac8beb02360434554400780060004240846f08f6002c1c08161000a001c2a4809b0ac602b42ab8009026a05640778083001a0dc43c482288017000400285490902026c2b180ad117a001c2ab800900160004001848108f611bc5528161026a05640778083001a299c3c48a52801b000c39282ff11921d3c00680c305a9002e00080050a92120404d8563015a001c00581790002000c13892150246120423d81b7001e2fc41e98b52801f) (ReplayFast.packedGroup 0 0x4241847b000e0014001836b06a62e52002c0010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38764 : (runProg 6 (evenMask 217) (s38764,get4 s38764 0) p38764).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1854 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4485 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [28, 37] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [28, 38] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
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
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h15 h16 h22 h40 h63 h64 h78 h79 h84 h87 h90 h94 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u26 := (R u90 Z1307 90)
  have u104 := (R u40 Z2049 40)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s38764 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3500,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z1039 84),Z4664,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R Z1886 u104 104),Z5696,(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨(R u84 Z2667 84),(R (R Z6600 u64 64) u94 94),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z182,Z3760,Z182,Z182⟩,⟨(R Z1275 u26 26),Z5008,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u40 (R u8 Z2068 8) 40),Z5780,(R u40 (R u8 Z2068 8) 40),(R u40 (R u8 Z2068 8) 40)⟩,⟨(R u63 Z2807 63),Z6888,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R Z483 u26 26),Z4096,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1449,(R Z5458 u22 22),Z1449,Z1449⟩,⟨(R u107 Z2277 107),Z5980,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u90 Z2985 90),Z7149,(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R (R u78 Z720 78) u94 94),Z4508,(R (R u78 Z720 78) u94 94),(R (R u78 Z720 78) u94 94)⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z5549 u87 87),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2510 113),(R (R Z6292 u16 16) u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R (R u63 (R Z3232 u47 47) 63) u64 64),(R (R Z7391 u16 16) u64 64),(R (R u63 (R Z3232 u47 47) 63) u64 64),(R (R u63 (R Z3232 u47 47) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3560,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1122,Z4704,Z1122,Z1122⟩,⟨(R u40 Z1946 40),Z5718,(R u40 Z1946 40),(R u40 Z1946 40)⟩,⟨(R u113 Z2708 113),Z6717,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z244,Z3814,Z244,Z244⟩,⟨(R u90 Z1341 90),Z5026,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2201,Z5802,Z2201,Z2201⟩,⟨(R u40 Z2850 40),Z6966,(R u40 Z2850 40),(R u40 Z2850 40)⟩⟩,⟨⟨Z512,(R Z4322 u22 22),Z512,Z512⟩,⟨Z1489,(R Z5477 u22 22),Z1489,Z1489⟩,⟨(R u109 Z2319 109),Z6056,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u107 Z3028 107),(R Z7296 u16 16),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4542,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1677 u94 94),(R Z5568 u87 87),(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨(R u49 Z2528 49),Z6392,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R Z3312 u127 127),Z7558,(R Z3312 u127 127),(R Z3312 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3613,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1149,(R Z4960 u22 22),Z1149,Z1149⟩,⟨(R Z1993 u104 104),Z5738,(R Z1993 u104 104),(R Z1993 u104 104)⟩,⟨(R Z2757 u22 22),Z6743,(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R u15 Z317 15),Z3861,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1383,Z5045,Z1383,Z1383⟩,⟨(R u107 Z2228 107),Z5825,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z2889 u104 104),(R Z7033 u64 64),(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4354 u22 22),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),(R Z5499 u22 22),(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,⟨(R u45 Z2337 45),Z6120,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3091,(R Z7329 u16 16),Z3091,Z3091⟩⟩,⟨⟨Z936,Z4592,Z936,Z936⟩,⟨Z1772,Z5656,Z1772,Z1772⟩,⟨Z2575,Z6438,Z2575,Z2575⟩,⟨Z3351,Z7679,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3707,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1167,Z4991,Z1167,Z1167⟩,⟨(R u40 Z2051 40),Z5759,(R u40 Z2051 40),(R u40 Z2051 40)⟩,⟨Z2779,Z6825,Z2779,Z2779⟩⟩,⟨⟨(R u40 (R u8 Z366 8) 40),Z3885,(R u40 (R u8 Z366 8) 40),(R u40 (R u8 Z366 8) 40)⟩,⟨Z1419,(R (R Z5428 u22 22) u87 87),Z1419,Z1419⟩,⟨(R u43 Z2245 43),Z5850,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2952,Z7095,Z2952,Z2952⟩⟩,⟨⟨Z617,(R Z4404 u87 87),Z617,Z617⟩,⟨(R u15 Z1589 15),(R Z5532 u87 87),(R u15 Z1589 15),(R u15 Z1589 15)⟩,⟨Z2480,Z6204,Z2480,Z2480⟩,⟨(R u109 Z3141 109),(R Z7355 u16 16),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R u84 Z1023 84),Z4624,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u40 Z1838 40),Z5676,(R u40 Z1838 40),(R u40 Z1838 40)⟩,⟨Z2628,Z6488,Z2628,Z2628⟩,⟨Z3434,(R Z7787 u94 94),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3517,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1056,Z4680,Z1056,Z1056⟩,⟨Z1890,Z5702,Z1890,Z1890⟩,⟨Z2671,(R Z6628 u64 64),Z2671,Z2671⟩⟩,⟨⟨Z194,Z3765,Z194,Z194⟩,⟨(R u90 Z1281 90),Z5013,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5786,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R Z2834 u127 127),Z6896,(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨(R u90 Z488 90),Z4102,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u90 (R u84 Z1453 84) 90),(R Z5462 u22 22),(R u90 (R u84 Z1453 84) 90),(R u90 (R u84 Z1453 84) 90)⟩,⟨(R u45 Z2301 45),Z6000,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2989,Z7163,Z2989,Z2989⟩⟩,⟨⟨(R u15 Z736 15),Z4521,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1658,(R Z5554 u87 87),Z1658,Z1658⟩,⟨(R u113 Z2515 113),(R Z6316 u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u63 (R Z3237 u47 47) 63),(R (R Z7397 u16 16) u64 64),(R u63 (R Z3237 u47 47) 63),(R u63 (R Z3237 u47 47) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3582,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1128,Z4712,Z1128,Z1128⟩,⟨(R u40 Z1959 40),Z5722,(R u40 Z1959 40),(R u40 Z1959 40)⟩,⟨(R u113 Z2718 113),Z6723,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u78 Z282 78),Z3820,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u90 Z1348 90),Z5031,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2206,Z5807,Z2206,Z2206⟩,⟨(R u40 Z2859 40),Z6975,(R u40 Z2859 40),(R u40 Z2859 40)⟩⟩,⟨⟨(R u43 (R u15 Z530 15) 43),(R Z4327 u22 22),(R u43 (R u15 Z530 15) 43),(R u43 (R u15 Z530 15) 43)⟩,⟨Z1505,(R Z5483 u22 22),Z1505,Z1505⟩,⟨(R u109 Z2323 109),Z6070,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u107 Z3045 107),(R Z7302 u16 16),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4556,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5573 u87 87),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2532 49),Z6406,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3316,(R Z7601 u94 94),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3619,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1154,(R Z4964 u22 22),Z1154,Z1154⟩,⟨Z2008,Z5743,Z2008,Z2008⟩,⟨Z2764,(R Z6767 u16 16),Z2764,Z2764⟩⟩,⟨⟨(R (R Z348 u72 72) u79 79),Z3868,(R (R Z348 u72 72) u79 79),(R (R Z348 u72 72) u79 79)⟩,⟨Z1390,Z5051,Z1390,Z1390⟩,⟨(R u107 Z2233 107),Z5830,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u49 Z2902 49),(R Z7056 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z596,(R Z4359 u22 22),Z596,Z596⟩,⟨(R u63 Z1576 63),(R Z5504 u22 22),(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6132,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3101,(R Z7335 u16 16),Z3101,Z3101⟩⟩,⟨⟨(R Z960 u20 20),Z4599,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1779,Z5660,Z1779,Z1779⟩,⟨(R u49 Z2587 49),(R Z6446 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3375,(R Z7686 u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3715,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1201,Z4995,Z1201,Z1201⟩,⟨(R u40 (R u8 Z2056 8) 40),Z5764,(R u40 (R u8 Z2056 8) 40),(R u40 (R u8 Z2056 8) 40)⟩,⟨Z2783,(R (R Z6855 u64 64) u94 94),Z2783,Z2783⟩⟩,⟨⟨Z406,(R Z4068 u87 87),Z406,Z406⟩,⟨(R (R Z1434 u20 20) u26 26),(R Z5445 u22 22),(R (R Z1434 u20 20) u26 26),(R (R Z1434 u20 20) u26 26)⟩,⟨(R u43 Z2249 43),Z5857,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R Z2968 u26 26),Z7107,(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u45 (R u15 Z634 15) 45),Z4474,(R u45 (R u15 Z634 15) 45),(R u45 (R u15 Z634 15) 45)⟩,⟨Z1599,(R Z5536 u87 87),Z1599,Z1599⟩,⟨(R Z2485 u104 104),(R Z6230 u64 64),(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3158,(R (R Z7362 u16 16) u94 94),Z3158,Z3158⟩⟩,⟨⟨(R u84 Z1027 84),Z4632,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1847,Z5681,Z1847,Z1847⟩,⟨(R Z2651 u20 20),Z6524,(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3462,(R Z7792 u94 94),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3540,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1067 u22 22),Z4688,(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1913,Z5709,Z1913,Z1913⟩,⟨Z2675,Z6680,Z2675,Z2675⟩⟩,⟨⟨(R u65 Z221 65),Z3774,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u90 Z1287 90),Z5017,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5792,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R (R Z2838 u87 87) u127 127),(R Z6920 u16 16),(R (R Z2838 u87 87) u127 127),(R (R Z2838 u87 87) u127 127)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z4108,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R u84 Z1457 84),(R Z5467 u22 22),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u45 Z2310 45),(R Z6026 u64 64),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z2993,(R Z7171 u64 64),Z2993,Z2993⟩⟩,⟨⟨(R (R (R u15 Z749 15) u16 16) u47 47),Z4526,(R (R (R u15 Z749 15) u16 16) u47 47),(R (R (R u15 Z749 15) u16 16) u47 47)⟩,⟨Z1668,(R Z5559 u87 87),Z1668,Z1668⟩,⟨(R u113 Z2519 113),Z6352,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3304,Z7480,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3589,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1137,Z4724,Z1137,Z1137⟩,⟨Z1976,Z5728,Z1976,Z1976⟩,⟨(R u113 Z2726 113),(R Z6730 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3840,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R (R u90 Z1355 90) u94 94),Z5036,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u43 Z2217 43),Z5812,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2871,(R Z6981 u64 64),Z2871,Z2871⟩⟩,⟨⟨(R u107 Z548 107),(R Z4340 u22 22),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1514 u94 94),(R Z5488 u22 22),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 Z2327 109),Z6088,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3068,(R Z7308 u16 16),Z3068,Z3068⟩⟩,⟨⟨(R (R (R Z905 u20 20) u22 22) u26 26),Z4566,(R (R (R Z905 u20 20) u22 22) u26 26),(R (R (R Z905 u20 20) u22 22) u26 26)⟩,⟨Z1742,(R Z5578 u87 87),Z1742,Z1742⟩,⟨(R u113 Z2552 113),Z6418,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3322,Z7627,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z88,Z3635,Z88,Z88⟩,⟨Z1158,(R Z4970 u87 87),Z1158,Z1158⟩,⟨Z2038,Z5748,Z2038,Z2038⟩,⟨Z2771,Z6790,Z2771,Z2771⟩⟩,⟨⟨(R (R Z352 u79 79) u87 87),Z3876,(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,⟨Z1397,(R (R Z5420 u22 22) u87 87),Z1397,Z1397⟩,⟨(R u107 Z2237 107),Z5839,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u113 Z2921 113),(R (R Z7067 u16 16) u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z605,(R Z4380 u87 87),Z605,Z605⟩,⟨(R u15 Z1580 15),(R Z5523 u87 87),(R u15 Z1580 15),(R u15 Z1580 15)⟩,⟨(R u109 Z2363 109),Z6152,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3105,(R Z7340 u16 16),Z3105,Z3105⟩⟩,⟨⟨Z982,Z4603,Z982,Z982⟩,⟨Z1784,Z5665,Z1784,Z1784⟩,⟨(R u113 Z2603 113),Z6456,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3403,(R Z7737 u94 94),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3722,(R u8 Z152 8),(R u8 Z152 8)⟩,⟨(R u8 Z1221 8),Z4999,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u40 Z2060 40),Z5769,(R u40 Z2060 40),(R u40 Z2060 40)⟩,⟨Z2787,Z6875,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z440 65),Z4078,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 (R u84 Z1441 84) 90),(R Z5449 u22 22),(R u90 (R u84 Z1441 84) 90),(R u90 (R u84 Z1441 84) 90)⟩,⟨(R u107 Z2269 107),Z5864,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2973,Z7113,Z2973,Z2973⟩⟩,⟨⟨(R u109 Z663 109),Z4488,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R (R (R Z1622 u79 79) u87 87) u127 127),(R Z5540 u87 87),(R (R (R Z1622 u79 79) u87 87) u127 127),(R (R (R Z1622 u79 79) u87 87) u127 127)⟩,⟨(R u49 Z2495 49),(R Z6248 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R Z3182 u64 64),(R (R (R Z7369 u16 16) u64 64) u94 94),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u84 Z1031 84),Z4639,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u40 Z1854 40),Z5685,(R u40 Z1854 40),(R u40 Z1854 40)⟩,⟨Z2659,(R Z6569 u94 94),Z2659,Z2659⟩,⟨Z3467,Z7798,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3553,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1089 u87 87),Z4696,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R u109 Z1930 109),Z5713,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2687 49),(R Z6708 u64 64),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3799,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1306,Z5022,Z1306,Z1306⟩,⟨Z2176,Z5797,Z2176,Z2176⟩,⟨(R u40 Z2843 40),Z6943,(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R (R Z4313 u22 22) u87 87),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1467,(R Z5471 u22 22),Z1467,Z1467⟩,⟨(R u109 Z2314 109),Z6044,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u43 Z3009 43),(R (R Z7187 u16 16) u64 64),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z822,Z4536,Z822,Z822⟩,⟨(R Z1672 u94 94),(R Z5563 u87 87),(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R u49 Z2524 49),Z6372,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3308,Z7509,Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3598,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1144,(R Z4956 u22 22),Z1144,Z1144⟩,⟨Z1989,Z5733,Z1989,Z1989⟩,⟨Z2745,Z6735,Z2745,Z2745⟩⟩,⟨⟨(R u15 (R u8 Z308 8) 15),Z3854,(R u15 (R u8 Z308 8) 15),(R u15 (R u8 Z308 8) 15)⟩,⟨Z1360,Z5040,Z1360,Z1360⟩,⟨(R u43 Z2224 43),Z5819,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2879,Z7027,Z2879,Z2879⟩⟩,⟨⟨Z565,(R Z4349 u22 22),Z565,Z565⟩,⟨Z1518,(R Z5494 u22 22),Z1518,Z1518⟩,⟨(R u45 Z2331 45),(R Z6108 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3077 u64 64),(R Z7320 u16 16),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u90 (R u84 Z923 84) 90),Z4576,(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,⟨Z1756,(R Z5584 u87 87),Z1756,Z1756⟩,⟨(R u113 Z2556 113),Z6430,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3326,(R (R Z7659 u64 64) u94 94),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3665,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1162,(R Z4974 u87 87),Z1162,Z1162⟩,⟨(R Z2046 u104 104),Z5755,(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨Z2775,Z6806,Z2775,Z2775⟩⟩,⟨⟨(R u8 Z359 8),Z3881,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1409,(R (R Z5424 u22 22) u87 87),Z1409,Z1409⟩,⟨(R u107 Z2241 107),Z5844,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u113 Z2937 113),Z7083,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z613,(R Z4396 u87 87),Z613,Z613⟩,⟨(R u63 Z1585 63),(R Z5527 u87 87),(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6180,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u63 (R u45 Z3119 45) 63),(R Z7345 u16 16),(R u63 (R u45 Z3119 45) 63),(R u63 (R u45 Z3119 45) 63)⟩⟩,⟨⟨(R u84 Z1019 84),Z4611,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u107 Z1819 107),Z5670,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2614 113),Z6468,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3418,(R Z7772 u94 94),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3741,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1242,Z5004,Z1242,Z1242⟩,⟨(R u40 (R u8 Z2064 8) 40),Z5775,(R u40 (R u8 Z2064 8) 40),(R u40 (R u8 Z2064 8) 40)⟩,⟨Z2797,(R Z6883 u64 64),Z2797,Z2797⟩⟩,⟨⟨Z463,Z4088,Z463,Z463⟩,⟨Z1445,(R Z5454 u22 22),Z1445,Z1445⟩,⟨(R u107 Z2273 107),Z5960,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u90 Z2979 90),Z7134,(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R u78 Z708 78),Z4496,(R u78 Z708 78),(R u78 Z708 78)⟩,⟨Z1626,(R Z5545 u87 87),Z1626,Z1626⟩,⟨(R u113 Z2506 113),(R Z6262 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3207 u94 94),(R Z7374 u16 16),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R u84 Z1035 84),Z4652,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1878,Z5690,Z1878,Z1878⟩,⟨(R u84 Z2663 84),(R Z6588 u94 94),(R u84 Z2663 84),(R u84 Z2663 84)⟩,⟨Z3493,Z7843,Z3493,Z3493⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3501,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z1040 84),Z4668,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1887,Z5698,Z1887,Z1887⟩,⟨Z2668,Z6612,Z2668,Z2668⟩⟩,⟨⟨(R u84 Z183 84),Z3762,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z1276 u26 26),Z5009,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u40 (R u8 Z2069 8) 40),Z5781,(R u40 (R u8 Z2069 8) 40),(R u40 (R u8 Z2069 8) 40)⟩,⟨Z2810,Z6889,Z2810,Z2810⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z4098,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u90 (R u84 Z1450 84) 90),(R Z5459 u22 22),(R u90 (R u84 Z1450 84) 90),(R u90 (R u84 Z1450 84) 90)⟩,⟨(R u107 Z2278 107),Z5984,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z2986,(R Z7151 u64 64),Z2986,Z2986⟩⟩,⟨⟨(R (R u78 Z721 78) u94 94),Z4514,(R (R u78 Z721 78) u94 94),(R (R u78 Z721 78) u94 94)⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z5551 u87 87),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2511 113),Z6298,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R (R u63 (R Z3234 u47 47) 63) u64 64),(R Z7392 u16 16),(R (R u63 (R Z3234 u47 47) 63) u64 64),(R (R u63 (R Z3234 u47 47) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3572,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1124,Z4709,Z1124,Z1124⟩,⟨Z1949,Z5719,Z1949,Z1949⟩,⟨(R u113 Z2712 113),Z6718,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z247,Z3816,Z247,Z247⟩,⟨(R u90 Z1342 90),Z5027,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2202,Z5803,Z2202,Z2202⟩,⟨(R u40 Z2852 40),Z6968,(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨(R u43 (R u15 Z519 15) 43),(R Z4324 u22 22),(R u43 (R u15 Z519 15) 43),(R u43 (R u15 Z519 15) 43)⟩,⟨Z1490,(R Z5478 u22 22),Z1490,Z1490⟩,⟨(R u109 Z2320 109),Z6060,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u107 Z3033 107),(R Z7297 u16 16),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4544,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5569 u87 87),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2529 49),Z6396,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R Z3313 u127 127),Z7561,(R Z3313 u127 127),(R Z3313 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3614,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1151,(R Z4961 u22 22),Z1151,Z1151⟩,⟨Z1994,Z5739,Z1994,Z1994⟩,⟨(R Z2760 u22 22),Z6744,(R Z2760 u22 22),(R Z2760 u22 22)⟩⟩,⟨⟨(R u15 Z318 15),Z3863,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1384,Z5047,Z1384,Z1384⟩,⟨(R u107 Z2229 107),Z5826,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z2890 u104 104),Z7050,(R Z2890 u104 104),(R Z2890 u104 104)⟩⟩,⟨⟨Z589,(R Z4356 u22 22),Z589,Z589⟩,⟨Z1572,(R Z5500 u22 22),Z1572,Z1572⟩,⟨(R u109 Z2356 109),Z6124,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3096,(R (R Z7331 u16 16) u64 64),Z3096,Z3096⟩⟩,⟨⟨(R Z957 u20 20),Z4596,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1774,Z5657,Z1774,Z1774⟩,⟨(R u49 Z2576 49),Z6440,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3357,(R Z7681 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3708,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1168,Z4992,Z1168,Z1168⟩,⟨(R u40 (R u8 Z2053 8) 40),Z5761,(R u40 (R u8 Z2053 8) 40),(R u40 (R u8 Z2053 8) 40)⟩,⟨Z2780,Z6826,Z2780,Z2780⟩⟩,⟨⟨(R u40 (R u8 Z369 8) 40),Z3886,(R u40 (R u8 Z369 8) 40),(R u40 (R u8 Z369 8) 40)⟩,⟨Z1420,(R (R Z5429 u22 22) u87 87),Z1420,Z1420⟩,⟨(R u43 Z2246 43),Z5853,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2957,Z7102,Z2957,Z2957⟩⟩,⟨⟨Z618,(R Z4408 u87 87),Z618,Z618⟩,⟨(R u63 Z1590 63),(R Z5533 u87 87),(R u63 Z1590 63),(R u63 Z1590 63)⟩,⟨(R Z2482 u104 104),Z6208,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨(R u109 Z3150 109),(R Z7358 u16 16),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u84 Z1024 84),Z4626,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1840,Z5677,Z1840,Z1840⟩,⟨Z2642,(R Z6492 u64 64),Z2642,Z2642⟩,⟨Z3437,(R Z7788 u94 94),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3519,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1063 u22 22),Z4682,(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨(R u45 Z1892 45),Z5703,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u84 Z2672 84),Z6640,(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨(R u1 Z195 1),Z3767,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u90 Z1283 90),Z5014,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5789,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R (R Z2835 u87 87) u127 127),Z6897,(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z4103,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R u90 (R u84 Z1454 84) 90),(R Z5464 u22 22),(R u90 (R u84 Z1454 84) 90),(R u90 (R u84 Z1454 84) 90)⟩,⟨(R u45 Z2307 45),Z6016,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u90 Z2990 90),Z7164,(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R (R (R u15 Z746 15) u16 16) u47 47),Z4522,(R (R (R u15 Z746 15) u16 16) u47 47),(R (R (R u15 Z746 15) u16 16) u47 47)⟩,⟨Z1659,(R Z5555 u87 87),Z1659,Z1659⟩,⟨(R u113 Z2516 113),Z6320,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3301,Z7431,Z3301,Z3301⟩⟩⟩,⟨⟨⟨Z35,Z3583,Z35,Z35⟩,⟨Z1131,Z4714,Z1131,Z1131⟩,⟨Z1962,Z5723,Z1962,Z1962⟩,⟨(R u113 Z2719 113),Z6726,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u78 Z290 78),Z3823,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u90 Z1349 90),Z5032,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u43 Z2213 43),Z5808,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2867,Z6977,Z2867,Z2867⟩⟩,⟨⟨(R u43 (R u15 Z531 15) 43),(R Z4330 u22 22),(R u43 (R u15 Z531 15) 43),(R u43 (R u15 Z531 15) 43)⟩,⟨Z1507,(R Z5484 u22 22),Z1507,Z1507⟩,⟨(R u109 Z2324 109),Z6072,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3047 u127 127),(R Z7303 u16 16),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4558,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5574 u87 87),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2549 113),Z6410,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3317,(R (R Z7604 u64 64) u94 94),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3620,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1155,(R Z4967 u87 87),Z1155,Z1155⟩,⟨(R Z2022 u47 47),Z5744,(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨Z2768,(R Z6772 u16 16),Z2768,Z2768⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3873,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1391,Z5052,Z1391,Z1391⟩,⟨(R u107 Z2234 107),Z5832,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u49 Z2908 49),(R Z7058 u16 16),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z602,(R Z4360 u22 22),Z602,Z602⟩,⟨Z1577,(R Z5506 u22 22),Z1577,Z1577⟩,⟨(R u109 Z2360 109),(R Z6136 u94 94),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3102,(R Z7336 u16 16),Z3102,Z3102⟩⟩,⟨⟨(R u84 Z970 84),Z4600,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1780,Z5661,Z1780,Z1780⟩,⟨(R u49 Z2588 49),(R Z6448 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3378,(R Z7701 u94 94),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z139,Z3716,Z139,Z139⟩,⟨(R u8 Z1209 8),Z4996,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u40 Z2057 40),Z5765,(R u40 Z2057 40),(R u40 Z2057 40)⟩,⟨Z2784,Z6856,Z2784,Z2784⟩⟩,⟨⟨(R u1 Z414 1),Z4074,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1435 u20 20) u26 26),(R Z5446 u22 22),(R (R Z1435 u20 20) u26 26),(R (R Z1435 u20 20) u26 26)⟩,⟨(R u43 Z2250 43),Z5858,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z2970 u26 26),(R Z7109 u94 94),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4484,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R (R Z1619 u79 79) u87 87),(R Z5537 u87 87),(R (R Z1619 u79 79) u87 87),(R (R Z1619 u79 79) u87 87)⟩,⟨(R u49 Z2490 49),(R Z6236 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3176,(R (R Z7363 u16 16) u94 94),Z3176,Z3176⟩⟩,⟨⟨(R u84 Z1028 84),Z4636,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u40 Z1849 40),Z5682,(R u40 Z1849 40),(R u40 Z1849 40)⟩,⟨(R Z2652 u20 20),(R Z6536 u94 94),(R Z2652 u20 20),(R Z2652 u20 20)⟩,⟨Z3463,(R (R Z7793 u64 64) u94 94),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3545,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1076,Z4693,Z1076,Z1076⟩,⟨(R u109 Z1918 109),Z5710,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2681,Z6684,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z225 65),Z3793,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u90 Z1290 90),Z5018,(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5793,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R (R Z2839 u87 87) u127 127),(R Z6924 u16 16),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨(R u78 Z498 78),Z4112,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1458,(R Z5468 u22 22),Z1458,Z1458⟩,⟨(R u45 Z2311 45),Z6032,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z2999,(R Z7172 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u78 Z815 78),Z4528,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1669,(R Z5560 u87 87),Z1669,Z1669⟩,⟨(R u113 Z2521 113),Z6356,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3305,Z7483,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3591,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1140,(R (R Z4952 u22 22) u87 87),Z1140,Z1140⟩,⟨Z1979,Z5729,Z1979,Z1979⟩,⟨Z2731,(R Z6732 u16 16),Z2731,Z2731⟩⟩,⟨⟨Z300,Z3842,Z300,Z300⟩,⟨(R (R u90 Z1356 90) u94 94),Z5037,(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u43 Z2218 43),Z5814,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2873,(R Z7005 u94 94),Z2873,Z2873⟩⟩,⟨⟨(R u107 Z554 107),(R Z4344 u22 22),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1515 u94 94),(R Z5489 u22 22),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2328 109),Z6092,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3073 u64 64),(R Z7313 u16 16),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R Z906 u20 20) u22 22),Z4568,(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨Z1749,(R Z5579 u87 87),Z1749,Z1749⟩,⟨(R u113 Z2553 113),Z6420,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3323,Z7648,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3637,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1159,(R Z4971 u87 87),Z1159,Z1159⟩,⟨Z2041,Z5750,Z2041,Z2041⟩,⟨Z2772,(R Z6792 u64 64),Z2772,Z2772⟩⟩,⟨⟨(R u8 Z354 8),Z3878,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1403,(R (R Z5421 u22 22) u87 87),Z1403,Z1403⟩,⟨(R u107 Z2238 107),Z5840,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u113 Z2924 113),Z7070,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z606,(R Z4384 u87 87),Z606,Z606⟩,⟨(R u63 Z1581 63),(R Z5524 u87 87),(R u63 Z1581 63),(R u63 Z1581 63)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6156,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R u63 (R u45 Z3108 45) 63),(R (R Z7342 u16 16) u64 64),(R u63 (R u45 Z3108 45) 63),(R u63 (R u45 Z3108 45) 63)⟩⟩,⟨⟨(R Z988 u87 87),Z4604,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u43 Z1789 43),Z5666,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2604 113),(R Z6460 u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3412,(R (R Z7740 u64 64) u94 94),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z156,Z3724,Z156,Z156⟩,⟨(R (R Z1223 u20 20) u22 22),Z5000,(R (R Z1223 u20 20) u22 22),(R (R Z1223 u20 20) u22 22)⟩,⟨(R u40 Z2061 40),Z5770,(R u40 Z2061 40),(R u40 Z2061 40)⟩,⟨(R u63 Z2789 63),(R Z6877 u64 64),(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4079,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 Z1442 90),(R Z5450 u22 22),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u107 Z2270 107),Z5866,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2975,Z7114,Z2975,Z2975⟩⟩,⟨⟨(R u109 Z664 109),Z4490,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R (R (R Z1623 u79 79) u87 87) u127 127),(R Z5542 u87 87),(R (R (R Z1623 u79 79) u87 87) u127 127),(R (R (R Z1623 u79 79) u87 87) u127 127)⟩,⟨(R u49 Z2496 49),(R Z6256 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3195,(R Z7370 u16 16),Z3195,Z3195⟩⟩,⟨⟨(R u84 Z1032 84),Z4640,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u40 Z1856 40),Z5687,(R u40 Z1856 40),(R u40 Z1856 40)⟩,⟨Z2660,(R Z6570 u94 94),Z2660,Z2660⟩,⟨Z3488,(R Z7802 u64 64),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3555,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1090 u87 87),Z4698,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R u109 Z1931 109),Z5714,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2688 49),Z6713,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3800,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 Z1335 90),Z5023,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2177,Z5798,Z2177,Z2177⟩,⟨Z2844,(R Z6945 u64 64),Z2844,Z2844⟩⟩,⟨⟨(R u78 Z503 78),(R (R Z4314 u22 22) u87 87),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1468,(R Z5473 u22 22),Z1468,Z1468⟩,⟨(R u109 Z2315 109),Z6048,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u63 (R u43 Z3011 43) 63),(R Z7261 u94 94),(R u63 (R u43 Z3011 43) 63),(R u63 (R u43 Z3011 43) 63)⟩⟩,⟨⟨(R (R Z828 u72 72) u79 79),Z4537,(R (R Z828 u72 72) u79 79),(R (R Z828 u72 72) u79 79)⟩,⟨(R Z1673 u94 94),(R Z5564 u87 87),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u49 Z2525 49),Z6376,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3309,(R Z7535 u94 94),Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3599,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1145 u94 94),(R Z4957 u22 22),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R Z1990 u104 104),Z5734,(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨Z2748,Z6736,Z2748,Z2748⟩⟩,⟨⟨(R u15 (R u8 Z309 8) 15),Z3858,(R u15 (R u8 Z309 8) 15),(R u15 (R u8 Z309 8) 15)⟩,⟨Z1361,Z5042,Z1361,Z1361⟩,⟨(R (R u43 Z2225 43) u47 47),Z5820,(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨Z2881,Z7028,Z2881,Z2881⟩⟩,⟨⟨Z579,(R Z4350 u22 22),Z579,Z579⟩,⟨Z1523,(R Z5495 u22 22),Z1523,Z1523⟩,⟨(R u45 Z2332 45),Z6112,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3079,(R Z7321 u16 16),Z3079,Z3079⟩⟩,⟨⟨(R u90 (R u84 Z924 84) 90),Z4580,(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨Z1768,Z5653,Z1768,Z1768⟩,⟨(R u113 Z2557 113),Z6432,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3327,(R Z7666 u64 64),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3668,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1163,(R Z4975 u87 87),Z1163,Z1163⟩,⟨(R Z2047 u104 104),Z5756,(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨Z2776,Z6815,Z2776,Z2776⟩⟩,⟨⟨(R u40 (R u8 Z360 8) 40),Z3882,(R u40 (R u8 Z360 8) 40),(R u40 (R u8 Z360 8) 40)⟩,⟨Z1410,(R (R Z5425 u22 22) u87 87),Z1410,Z1410⟩,⟨Z2242,Z5845,Z2242,Z2242⟩,⟨Z2942,Z7090,Z2942,Z2942⟩⟩,⟨⟨Z614,(R Z4400 u87 87),Z614,Z614⟩,⟨(R u15 Z1586 15),(R Z5528 u87 87),(R u15 Z1586 15),(R u15 Z1586 15)⟩,⟨Z2435,Z6182,Z2435,Z2435⟩,⟨(R u63 (R u45 Z3121 45) 63),(R (R Z7352 u16 16) u64 64),(R u63 (R u45 Z3121 45) 63),(R u63 (R u45 Z3121 45) 63)⟩⟩,⟨⟨(R u84 Z1020 84),Z4612,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u107 Z1827 107),Z5672,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2616 113),Z6480,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3420,(R (R Z7775 u64 64) u94 94),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z176,Z3756,Z176,Z176⟩,⟨(R u84 Z1245 84),Z5005,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R u40 (R u8 Z2065 8) 40),Z5776,(R u40 (R u8 Z2065 8) 40),(R u40 (R u8 Z2065 8) 40)⟩,⟨(R u63 Z2801 63),(R Z6885 u16 16),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨Z474,Z4090,Z474,Z474⟩,⟨Z1446,(R Z5455 u22 22),Z1446,Z1446⟩,⟨(R u107 Z2274 107),Z5964,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u90 Z2982 90),(R Z7141 u94 94),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R u78 Z710 78),Z4498,(R u78 Z710 78),(R u78 Z710 78)⟩,⟨Z1627,(R Z5546 u87 87),Z1627,Z1627⟩,⟨(R u113 Z2507 113),(R Z6264 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3208 u94 94),(R (R Z7376 u16 16) u64 64),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨(R u84 Z1036 84),Z4656,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1879,Z5693,Z1879,Z1879⟩,⟨(R u84 Z2664 84),(R Z6592 u94 94),(R u84 Z2664 84),(R u84 Z2664 84)⟩,⟨Z3495,(R Z7845 u64 64),Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3505,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1041 84),Z4676,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R Z1888 u104 104),Z5699,(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨(R u84 Z2669 84),Z6620,(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨(R u84 Z187 84),Z3763,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R Z1278 u26 26),Z5010,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2102,Z5783,Z2102,Z2102⟩,⟨Z2816,(R Z6892 u94 94),Z2816,Z2816⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z4100,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R u90 Z1451 90),(R Z5460 u22 22),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨Z2294,Z5992,Z2294,Z2294⟩,⟨(R u90 Z2987 90),Z7156,(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R (R u78 Z722 78) u94 94),Z4516,(R (R u78 Z722 78) u94 94),(R (R u78 Z722 78) u94 94)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5552 u87 87),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2512 113),Z6300,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R (R u63 (R Z3235 u47 47) 63) u64 64),(R Z7393 u16 16),(R (R u63 (R Z3235 u47 47) 63) u64 64),(R (R u63 (R Z3235 u47 47) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3575,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1125,Z4710,Z1125,Z1125⟩,⟨(R u40 Z1955 40),Z5720,(R u40 Z1955 40),(R u40 Z1955 40)⟩,⟨(R u113 Z2713 113),Z6719,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z3817,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R u90 Z1343 90),Z5029,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2203,Z5804,Z2203,Z2203⟩,⟨Z2853,(R Z6970 u64 64),Z2853,Z2853⟩⟩,⟨⟨(R u43 Z522 43),(R Z4325 u22 22),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1492,(R Z5479 u22 22),Z1492,Z1492⟩,⟨(R u109 Z2321 109),Z6064,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u107 Z3035 107),(R (R Z7298 u16 16) u94 94),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4546,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5570 u87 87),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2530 49),Z6402,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R Z3314 u127 127),Z7573,(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3616,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1152,(R Z4962 u22 22),Z1152,Z1152⟩,⟨(R Z1995 u104 104),Z5740,(R Z1995 u104 104),(R Z1995 u104 104)⟩,⟨Z2762,Z6745,Z2762,Z2762⟩⟩,⟨⟨(R u15 Z320 15),Z3864,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1385,Z5048,Z1385,Z1385⟩,⟨(R u107 Z2230 107),Z5828,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z2891 u104 104),(R Z7054 u16 16),(R Z2891 u104 104),(R Z2891 u104 104)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4357 u22 22),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1574,(R Z5501 u22 22),Z1574,Z1574⟩,⟨(R u109 Z2357 109),Z6128,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3099,(R Z7333 u16 16),Z3099,Z3099⟩⟩,⟨⟨(R Z958 u20 20),Z4597,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1775,Z5658,Z1775,Z1775⟩,⟨(R u49 Z2578 49),Z6442,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3359,Z7682,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3710,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1172,Z4993,Z1172,Z1172⟩,⟨(R u40 Z2054 40),Z5762,(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨Z2781,(R Z6828 u64 64),Z2781,Z2781⟩⟩,⟨⟨(R u40 (R u8 Z372 8) 40),(R Z4062 u22 22),(R u40 (R u8 Z372 8) 40),(R u40 (R u8 Z372 8) 40)⟩,⟨Z1423,(R Z5443 u22 22),Z1423,Z1423⟩,⟨(R u43 Z2247 43),Z5854,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2958,Z7103,Z2958,Z2958⟩⟩,⟨⟨(R u45 (R u15 Z631 15) 45),(R Z4412 u87 87),(R u45 (R u15 Z631 15) 45),(R u45 (R u15 Z631 15) 45)⟩,⟨(R u63 (R u15 Z1591 15) 63),(R Z5534 u87 87),(R u63 (R u15 Z1591 15) 63),(R u63 (R u15 Z1591 15) 63)⟩,⟨(R Z2483 u104 104),Z6216,(R Z2483 u104 104),(R Z2483 u104 104)⟩,⟨(R u109 Z3151 109),(R Z7360 u16 16),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u84 Z1025 84),Z4628,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1841,Z5678,Z1841,Z1841⟩,⟨Z2645,Z6502,Z2645,Z2645⟩,⟨Z3439,(R (R Z7790 u64 64) u94 94),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3521,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1064 u22 22),Z4684,(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨(R u45 Z1898 45),Z5705,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u84 Z2673 84),Z6648,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u1 Z200 1),Z3771,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u90 Z1284 90),Z5015,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5790,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2836 u87 87),Z6898,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u78 Z492 78),Z4104,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u90 Z1455 90),(R Z5465 u22 22),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u45 Z2308 45),Z6020,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u90 Z2991 90),Z7167,(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R (R (R u15 Z747 15) u16 16) u47 47),Z4523,(R (R (R u15 Z747 15) u16 16) u47 47),(R (R (R u15 Z747 15) u16 16) u47 47)⟩,⟨Z1660,(R Z5556 u87 87),Z1660,Z1660⟩,⟨(R u113 Z2517 113),(R Z6348 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3302,(R Z7457 u94 94),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3585,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1133,Z4716,Z1133,Z1133⟩,⟨Z1968,Z5726,Z1968,Z1968⟩,⟨(R u113 Z2720 113),Z6727,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u78 Z291 78),Z3825,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u90 Z1353 90),Z5033,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u43 Z2214 43),Z5809,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2868,Z6978,Z2868,Z2868⟩⟩,⟨⟨(R u107 Z542 107),(R Z4332 u22 22),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1510,(R Z5485 u22 22),Z1510,Z1510⟩,⟨(R u109 Z2325 109),Z6076,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3052,(R (R Z7306 u16 16) u64 64),Z3052,Z3052⟩⟩,⟨⟨Z883,Z4560,Z883,Z883⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5575 u87 87),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2550 113),Z6412,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3318,Z7623,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3632,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1156,(R Z4968 u87 87),Z1156,Z1156⟩,⟨Z2034,Z5745,Z2034,Z2034⟩,⟨Z2769,(R Z6775 u16 16),Z2769,Z2769⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u87 87),Z3874,(R (R (R Z350 u72 72) u79 79) u87 87),(R (R (R Z350 u72 72) u79 79) u87 87)⟩,⟨Z1392,Z5054,Z1392,Z1392⟩,⟨(R u107 Z2235 107),Z5833,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u49 Z2911 49),(R Z7061 u16 16),(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨Z603,(R Z4362 u22 22),Z603,Z603⟩,⟨(R u15 Z1578 15),(R Z5521 u87 87),(R u15 Z1578 15),(R u15 Z1578 15)⟩,⟨(R u109 Z2361 109),Z6140,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3103,(R Z7338 u16 16),Z3103,Z3103⟩⟩,⟨⟨(R u84 Z971 84),Z4601,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1781,Z5663,Z1781,Z1781⟩,⟨(R u49 Z2591 49),Z6452,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3392,(R (R Z7704 u64 64) u94 94),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z141,Z3718,Z141,Z141⟩,⟨Z1210,Z4997,Z1210,Z1210⟩,⟨(R u40 (R u8 Z2058 8) 40),Z5766,(R u40 (R u8 Z2058 8) 40),(R u40 (R u8 Z2058 8) 40)⟩,⟨Z2785,Z6858,Z2785,Z2785⟩⟩,⟨⟨(R u1 Z420 1),Z4076,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R (R Z1439 u20 20) u26 26),(R Z5447 u22 22),(R (R Z1439 u20 20) u26 26),(R (R Z1439 u20 20) u26 26)⟩,⟨(R u43 Z2251 43),Z5860,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R Z2971 u26 26),Z7110,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4485,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R (R Z1620 u87 87) u127 127),(R Z5538 u87 87),(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u49 Z2491 49),(R Z6242 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R Z3179 u64 64),(R (R Z7366 u16 16) u94 94),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u84 Z1029 84),Z4637,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u40 Z1850 40),Z5683,(R u40 Z1850 40),(R u40 Z1850 40)⟩,⟨(R Z2653 u20 20),Z6540,(R Z2653 u20 20),(R Z2653 u20 20)⟩,⟨Z3464,(R (R Z7795 u64 64) u94 94),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3546,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1077,Z4694,Z1077,Z1077⟩,⟨(R u109 Z1924 109),Z5711,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2682 49),Z6692,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3794,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1293,Z5019,Z1293,Z1293⟩,⟨Z2155,Z5794,Z2155,Z2155⟩,⟨Z2840,(R (R Z6931 u16 16) u64 64),Z2840,Z2840⟩⟩,⟨⟨(R u90 Z499 90),Z4114,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u84 Z1459 84),(R Z5469 u22 22),(R u84 Z1459 84),(R u84 Z1459 84)⟩,⟨(R (R u45 Z2312 45) u47 47),Z6036,(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,⟨(R u43 Z3002 43),(R (R Z7179 u16 16) u94 94),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u78 Z816 78),Z4533,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1670,(R Z5561 u87 87),Z1670,Z1670⟩,⟨Z2522,Z6360,Z2522,Z2522⟩,⟨Z3306,Z7489,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3595,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1142 u94 94),(R Z4954 u22 22),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1986,Z5730,Z1986,Z1986⟩,⟨Z2734,Z6733,Z2734,Z2734⟩⟩,⟨⟨(R u15 (R u8 Z302 8) 15),Z3847,(R u15 (R u8 Z302 8) 15),(R u15 (R u8 Z302 8) 15)⟩,⟨(R (R u90 Z1358 90) u94 94),Z5038,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u43 Z2222 43),Z5817,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2875,(R (R Z7008 u64 64) u94 94),Z2875,Z2875⟩⟩,⟨⟨(R u107 Z558 107),(R Z4346 u22 22),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1516 u94 94),(R Z5490 u22 22),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨Z2329,Z6096,Z2329,Z2329⟩,⟨(R Z3075 u64 64),(R Z7317 u16 16),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),Z4570,(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z1754,(R Z5581 u87 87),Z1754,Z1754⟩,⟨(R u113 Z2554 113),Z6422,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3324,(R Z7652 u94 94),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3639,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1160,(R Z4972 u87 87),Z1160,Z1160⟩,⟨(R Z2043 u104 104),Z5753,(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨Z2773,Z6793,Z2773,Z2773⟩⟩,⟨⟨(R u8 Z356 8),Z3879,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1407,(R (R Z5422 u22 22) u87 87),Z1407,Z1407⟩,⟨(R u107 Z2239 107),Z5841,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u113 Z2928 113),Z7077,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z608,(R Z4386 u87 87),Z608,Z608⟩,⟨(R u63 (R u15 Z1582 15) 63),(R Z5525 u87 87),(R u63 (R u15 Z1582 15) 63),(R u63 (R u15 Z1582 15) 63)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z6160,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨(R u45 Z3115 45),(R Z7343 u16 16),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u84 Z1016 84),Z4609,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u107 Z1815 107),Z5667,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2605 113),Z6464,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3415,(R Z7747 u64 64),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3733,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u84 Z1238 84),Z5002,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u40 (R u8 Z2062 8) 40),Z5771,(R u40 (R u8 Z2062 8) 40),(R u40 (R u8 Z2062 8) 40)⟩,⟨(R u63 Z2795 63),Z6878,(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨Z455,Z4082,Z455,Z455⟩,⟨(R u90 Z1443 90),(R Z5451 u22 22),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u107 Z2271 107),Z5869,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u90 Z2976 90),Z7115,(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u78 Z698 78),Z4492,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R (R (R Z1624 u79 79) u87 87) u127 127),(R Z5543 u87 87),(R (R (R Z1624 u79 79) u87 87) u127 127),(R (R (R Z1624 u79 79) u87 87) u127 127)⟩,⟨(R u49 Z2499 49),(R (R Z6257 u16 16) u94 94),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3205,(R Z7372 u16 16),Z3205,Z3205⟩⟩,⟨⟨(R u84 Z1033 84),Z4642,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1867,Z5688,Z1867,Z1867⟩,⟨(R u84 Z2661 84),(R Z6572 u94 94),(R u84 Z2661 84),(R u84 Z2661 84)⟩,⟨Z3489,(R Z7814 u64 64),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3557,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1091 u87 87),Z4700,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1939,Z5715,Z1939,Z1939⟩,⟨(R u49 Z2693 49),(R Z6715 u16 16),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3810,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u90 Z1336 90),Z5024,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2178,Z5799,Z2178,Z2178⟩,⟨(R u40 Z2846 40),Z6954,(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R (R Z4316 u22 22) u87 87),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1471,(R Z5475 u22 22),Z1471,Z1471⟩,⟨(R u109 Z2316 109),Z6050,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u63 (R u43 Z3016 43) 63),(R (R Z7264 u64 64) u94 94),(R u63 (R u43 Z3016 43) 63),(R u63 (R u43 Z3016 43) 63)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4539,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1674 u94 94),(R Z5566 u87 87),(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨(R u49 Z2526 49),Z6384,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3310,(R (R Z7538 u64 64) u94 94),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3601,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1146 u94 94),(R Z4958 u22 22),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R Z1991 u104 104),Z5735,(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨Z2751,(R Z6739 u94 94),Z2751,Z2751⟩⟩,⟨⟨(R u8 Z310 8),Z3859,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1362,Z5043,Z1362,Z1362⟩,⟨(R u107 Z2226 107),Z5823,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2884,(R Z7030 u64 64),Z2884,Z2884⟩⟩,⟨⟨(R Z586 u16 16),(R Z4351 u22 22),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),(R Z5496 u22 22),(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,⟨(R u45 Z2334 45),Z6116,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3089,(R (R Z7323 u16 16) u94 94),Z3089,Z3089⟩⟩,⟨⟨(R u90 Z926 90),Z4582,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1769,Z5654,Z1769,Z1769⟩,⟨(R u113 Z2558 113),Z6434,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3328,Z7670,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3672,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1164,(R Z4976 u87 87),Z1164,Z1164⟩,⟨Z2048,Z5757,Z2048,Z2048⟩,⟨Z2777,(R Z6817 u64 64),Z2777,Z2777⟩⟩,⟨⟨(R u40 (R u8 Z363 8) 40),Z3883,(R u40 (R u8 Z363 8) 40),(R u40 (R u8 Z363 8) 40)⟩,⟨Z1411,(R (R Z5426 u22 22) u87 87),Z1411,Z1411⟩,⟨(R u43 Z2243 43),Z5847,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2946,Z7091,Z2946,Z2946⟩⟩,⟨⟨Z615,(R Z4401 u87 87),Z615,Z615⟩,⟨(R u63 Z1587 63),(R Z5529 u87 87),(R u63 Z1587 63),(R u63 Z1587 63)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),Z6184,(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,⟨(R u109 Z3137 109),(R (R Z7353 u16 16) u94 94),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u84 Z1021 84),Z4614,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u107 Z1828 107),Z5673,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2617 113),Z6482,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3432,(R Z7778 u94 94),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3758,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R (R Z1251 u72 72) u87 87),Z5006,(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨(R u40 Z2066 40),Z5777,(R u40 Z2066 40),(R u40 Z2066 40)⟩,⟨(R u63 Z2802 63),Z6886,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z4092,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R u84 Z1447 84),(R Z5456 u22 22),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u107 Z2275 107),Z5976,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z2983,(R Z7142 u94 94),Z2983,Z2983⟩⟩,⟨⟨(R u78 Z712 78),Z4500,(R u78 Z712 78),(R u78 Z712 78)⟩,⟨Z1630,(R Z5547 u87 87),Z1630,Z1630⟩,⟨(R u113 Z2508 113),(R Z6284 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3209 u94 94),(R (R Z7382 u16 16) u64 64),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u84 Z1037 84),Z4660,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R Z1884 u104 104),Z5694,(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨Z2665,(R (R Z6597 u64 64) u94 94),Z2665,Z2665⟩,⟨Z3496,(R Z7847 u64 64),Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3506,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1042,Z4678,Z1042,Z1042⟩,⟨(R Z1889 u104 104),Z5700,(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨(R u84 Z2670 84),(R Z6626 u64 64),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R Z189 u72 72),Z3764,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R Z1279 u26 26),Z5012,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5784,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2819,Z6893,Z2819,Z2819⟩⟩,⟨⟨(R u78 Z486 78),Z4101,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u90 Z1452 90),(R Z5461 u22 22),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u45 Z2300 45),(R Z5996 u94 94),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u90 Z2988 90),(R Z7157 u64 64),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R (R u78 Z723 78) u94 94),Z4520,(R (R u78 Z723 78) u94 94),(R (R u78 Z723 78) u94 94)⟩,⟨Z1657,(R Z5553 u87 87),Z1657,Z1657⟩,⟨(R u113 Z2513 113),Z6304,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R (R u63 (R Z3236 u47 47) 63) u64 64),(R (R Z7394 u16 16) u64 64),(R (R u63 (R Z3236 u47 47) 63) u64 64),(R (R u63 (R Z3236 u47 47) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3578,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1127,Z4711,Z1127,Z1127⟩,⟨(R u40 Z1956 40),Z5721,(R u40 Z1956 40),(R u40 Z1956 40)⟩,⟨(R u113 Z2714 113),(R Z6722 u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u78 Z281 78),Z3818,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R u90 Z1347 90),Z5030,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2204,Z5805,Z2204,Z2204⟩,⟨(R u40 Z2856 40),(R Z6973 u94 94),(R u40 Z2856 40),(R u40 Z2856 40)⟩⟩,⟨⟨(R u43 (R u15 Z525 15) 43),(R Z4326 u22 22),(R u43 (R u15 Z525 15) 43),(R u43 (R u15 Z525 15) 43)⟩,⟨Z1503,(R Z5482 u22 22),Z1503,Z1503⟩,⟨(R u109 Z2322 109),(R Z6068 u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u107 Z3041 107),(R Z7299 u16 16),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4548,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5572 u87 87),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2531 49),Z6404,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R Z3315 u127 127),Z7575,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3618,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1153,(R Z4963 u22 22),Z1153,Z1153⟩,⟨(R u40 Z2006 40),Z5741,(R u40 Z2006 40),(R u40 Z2006 40)⟩,⟨Z2763,(R Z6747 u64 64),Z2763,Z2763⟩⟩,⟨⟨(R (R (R Z347 u72 72) u79 79) u87 87),Z3866,(R (R (R Z347 u72 72) u79 79) u87 87),(R (R (R Z347 u72 72) u79 79) u87 87)⟩,⟨Z1388,Z5049,Z1388,Z1388⟩,⟨(R u107 Z2232 107),Z5829,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z2892 u104 104),(R Z7055 u16 16),(R Z2892 u104 104),(R Z2892 u104 104)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4358 u22 22),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u15 Z1575 15),(R Z5503 u22 22),(R u15 Z1575 15),(R u15 Z1575 15)⟩,⟨(R u109 Z2358 109),Z6130,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3100,(R (R Z7334 u16 16) u94 94),Z3100,Z3100⟩⟩,⟨⟨(R Z959 u20 20),Z4598,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1778,Z5659,Z1778,Z1778⟩,⟨(R u49 Z2579 49),Z6444,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3372,(R Z7684 u64 64),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3713,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1173,Z4994,Z1173,Z1173⟩,⟨(R u40 Z2055 40),Z5763,(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨Z2782,(R Z6852 u94 94),Z2782,Z2782⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),(R Z4064 u22 22),(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨Z1432,(R Z5444 u22 22),Z1432,Z1432⟩,⟨(R u43 Z2248 43),Z5855,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2963,Z7104,Z2963,Z2963⟩⟩,⟨⟨(R u45 (R u15 Z633 15) 45),(R Z4416 u87 87),(R u45 (R u15 Z633 15) 45),(R u45 (R u15 Z633 15) 45)⟩,⟨(R u63 (R u15 Z1592 15) 63),(R Z5535 u87 87),(R u63 (R u15 Z1592 15) 63),(R u63 (R u15 Z1592 15) 63)⟩,⟨Z2484,Z6220,Z2484,Z2484⟩,⟨(R Z3153 u127 127),(R (R Z7361 u16 16) u64 64),(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩,⟨⟨(R u84 Z1026 84),Z4630,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u40 Z1843 40),Z5680,(R u40 Z1843 40),(R u40 Z1843 40)⟩,⟨(R Z2650 u20 20),Z6508,(R Z2650 u20 20),(R Z2650 u20 20)⟩,⟨Z3460,(R Z7791 u94 94),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3525,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1065 u22 22),Z4686,(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨(R u45 Z1899 45),Z5708,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u84 Z2674 84),Z6676,(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨(R u1 Z206 1),Z3773,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u90 Z1286 90),Z5016,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5791,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R (R Z2837 u87 87) u127 127),(R Z6900 u64 64),(R (R Z2837 u87 87) u127 127),(R (R Z2837 u87 87) u127 127)⟩⟩,⟨⟨(R u78 Z496 78),Z4106,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u84 Z1456 84),(R Z5466 u22 22),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u45 Z2309 45),Z6024,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u90 Z2992 90),Z7170,(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R (R (R u15 Z748 15) u16 16) u47 47),Z4525,(R (R (R u15 Z748 15) u16 16) u47 47),(R (R (R u15 Z748 15) u16 16) u47 47)⟩,⟨Z1661,(R Z5557 u87 87),Z1661,Z1661⟩,⟨(R u113 Z2518 113),Z6350,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3303,(R (R Z7460 u64 64) u94 94),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3586,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1134,Z4722,Z1134,Z1134⟩,⟨Z1975,Z5727,Z1975,Z1975⟩,⟨(R u113 Z2725 113),Z6728,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u78 Z293 78),Z3830,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R (R u90 Z1354 90) u94 94),Z5034,(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u43 Z2216 43),Z5811,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2870,Z6979,Z2870,Z2870⟩⟩,⟨⟨(R u107 Z547 107),(R Z4336 u22 22),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1513 u94 94),(R Z5486 u22 22),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2326 109),Z6084,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3067,(R Z7307 u16 16),Z3067,Z3067⟩⟩,⟨⟨(R (R (R Z904 u20 20) u22 22) u26 26),Z4564,(R (R (R Z904 u20 20) u22 22) u26 26),(R (R (R Z904 u20 20) u22 22) u26 26)⟩,⟨Z1731,(R Z5577 u87 87),Z1731,Z1731⟩,⟨(R u113 Z2551 113),(R Z6414 u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3319,Z7624,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3633,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1157,(R Z4969 u87 87),Z1157,Z1157⟩,⟨Z2035,Z5747,Z2035,Z2035⟩,⟨Z2770,(R (R Z6778 u16 16) u64 64),Z2770,Z2770⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u87 87),Z3875,(R (R (R Z351 u72 72) u79 79) u87 87),(R (R (R Z351 u72 72) u79 79) u87 87)⟩,⟨Z1393,(R (R Z5419 u22 22) u87 87),Z1393,Z1393⟩,⟨(R u107 Z2236 107),Z5835,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2916,(R Z7065 u16 16),Z2916,Z2916⟩⟩,⟨⟨Z604,(R Z4364 u22 22),Z604,Z604⟩,⟨(R u63 Z1579 63),(R Z5522 u87 87),(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6144,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3104,(R Z7339 u16 16),Z3104,Z3104⟩⟩,⟨⟨(R u84 Z972 84),Z4602,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1782,Z5664,Z1782,Z1782⟩,⟨(R u113 Z2602 113),Z6454,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3395,(R Z7733 u94 94),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3719,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨(R u8 Z1211 8),Z4998,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u40 (R u8 Z2059 8) 40),Z5768,(R u40 (R u8 Z2059 8) 40),(R u40 (R u8 Z2059 8) 40)⟩,⟨Z2786,(R Z6862 u64 64),Z2786,Z2786⟩⟩,⟨⟨Z429,Z4077,Z429,Z429⟩,⟨(R u90 Z1440 90),(R Z5448 u22 22),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u43 Z2252 43),Z5863,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R Z2972 u26 26),Z7111,(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4487,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R (R Z1621 u79 79) u127 127),(R Z5539 u87 87),(R (R Z1621 u79 79) u127 127),(R (R Z1621 u79 79) u127 127)⟩,⟨(R u49 Z2492 49),(R Z6246 u16 16),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R Z3181 u64 64),(R (R Z7368 u16 16) u94 94),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u84 Z1030 84),Z4638,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1853,Z5684,Z1853,Z1853⟩,⟨(R Z2654 u20 20),Z6560,(R Z2654 u20 20),(R Z2654 u20 20)⟩,⟨Z3465,(R (R Z7796 u64 64) u94 94),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3547,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1088,Z4695,Z1088,Z1088⟩,⟨(R u109 Z1925 109),Z5712,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2686 49),Z6696,(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3795,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1299,Z5021,Z1299,Z1299⟩,⟨Z2175,Z5796,Z2175,Z2175⟩,⟨Z2841,Z6934,Z2841,Z2841⟩⟩,⟨⟨Z500,Z4116,Z500,Z500⟩,⟨Z1466,(R Z5470 u22 22),Z1466,Z1466⟩,⟨(R u109 Z2313 109),(R Z6040 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u63 (R u43 Z3005 43) 63),(R Z7184 u16 16),(R u63 (R u43 Z3005 43) 63),(R u63 (R u43 Z3005 43) 63)⟩⟩,⟨⟨(R u78 Z819 78),Z4534,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1671,(R Z5562 u87 87),Z1671,Z1671⟩,⟨(R u49 Z2523 49),(R Z6368 u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3307,Z7508,Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3596,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1143 u94 94),(R Z4955 u22 22),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1988,Z5732,Z1988,Z1988⟩,⟨Z2742,Z6734,Z2742,Z2742⟩⟩,⟨⟨(R u15 (R u8 Z305 8) 15),Z3848,(R u15 (R u8 Z305 8) 15),(R u15 (R u8 Z305 8) 15)⟩,⟨(R (R u90 Z1359 90) u94 94),Z5039,(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u43 Z2223 43),Z5818,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2877,(R Z7015 u64 64),Z2877,Z2877⟩⟩,⟨⟨(R Z559 u79 79),(R Z4348 u22 22),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R Z1517 u94 94),(R Z5491 u22 22),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2330 45),(R Z6100 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3076,(R (R Z7319 u16 16) u64 64),Z3076,Z3076⟩⟩,⟨⟨(R u90 (R u84 Z920 84) 90),Z4572,(R u90 (R u84 Z920 84) 90),(R u90 (R u84 Z920 84) 90)⟩,⟨Z1755,(R Z5582 u87 87),Z1755,Z1755⟩,⟨(R u113 Z2555 113),Z6424,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3325,(R Z7656 u94 94),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3641,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1161,(R Z4973 u87 87),Z1161,Z1161⟩,⟨(R Z2044 u104 104),Z5754,(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨Z2774,Z6803,Z2774,Z2774⟩⟩,⟨⟨(R u40 (R u8 Z357 8) 40),Z3880,(R u40 (R u8 Z357 8) 40),(R u40 (R u8 Z357 8) 40)⟩,⟨Z1408,(R (R Z5423 u22 22) u87 87),Z1408,Z1408⟩,⟨(R u107 Z2240 107),Z5843,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u113 Z2934 113),Z7079,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z612,(R Z4392 u87 87),Z612,Z612⟩,⟨(R u15 Z1584 15),(R Z5526 u87 87),(R u15 Z1584 15),(R u15 Z1584 15)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6168 u64 64),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u63 (R u45 Z3117 45) 63),(R (R Z7344 u16 16) u94 94),(R u63 (R u45 Z3117 45) 63),(R u63 (R u45 Z3117 45) 63)⟩⟩,⟨⟨(R u84 Z1018 84),Z4610,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u107 Z1818 107),Z5668,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2613 113),Z6466,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3417,(R Z7765 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3735,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z1240 84),Z5003,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u40 Z2063 40),Z5774,(R u40 Z2063 40),(R u40 Z2063 40)⟩,⟨(R u63 Z2796 63),(R Z6880 u64 64),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z459,Z4084,Z459,Z459⟩,⟨(R u84 Z1444 84),(R Z5452 u22 22),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u107 Z2272 107),Z5956,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z2978,(R Z7117 u64 64),Z2978,Z2978⟩⟩,⟨⟨(R u78 Z699 78),Z4494,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1625,(R Z5544 u87 87),Z1625,Z1625⟩,⟨(R u49 Z2505 49),(R (R Z6260 u16 16) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3206 u94 94),(R Z7373 u16 16),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R u84 Z1034 84),Z4644,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1877,Z5689,Z1877,Z1877⟩,⟨Z2662,(R Z6576 u94 94),Z2662,Z2662⟩,⟨Z3491,(R Z7817 u64 64),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3559,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1094 u87 87),Z4702,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1943,Z5717,Z1943,Z1943⟩,⟨(R u49 Z2694 49),Z6716,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3813,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 Z1337 90),Z5025,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2179,Z5800,Z2179,Z2179⟩,⟨Z2847,Z6956,Z2847,Z2847⟩⟩,⟨⟨(R u90 Z505 90),(R Z4321 u22 22),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1477,(R Z5476 u22 22),Z1477,Z1477⟩,⟨(R u109 Z2317 109),Z6052,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u63 (R u43 Z3018 43) 63),(R Z7295 u16 16),(R u63 (R u43 Z3018 43) 63),(R u63 (R u43 Z3018 43) 63)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4540,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1675 u94 94),(R Z5567 u87 87),(R Z1675 u94 94),(R Z1675 u94 94)⟩,⟨(R u49 Z2527 49),Z6388,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R Z3311 u127 127),Z7557,(R Z3311 u127 127),(R Z3311 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3602,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1147 u94 94),(R Z4959 u22 22),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R Z1992 u104 104),Z5736,(R Z1992 u104 104),(R Z1992 u104 104)⟩,⟨(R Z2756 u22 22),Z6740,(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨(R u15 Z315 15),Z3860,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1365,Z5044,Z1365,Z1365⟩,⟨(R u107 Z2227 107),Z5824,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2888,Z7031,Z2888,Z2888⟩⟩,⟨⟨(R Z587 u16 16),(R Z4352 u22 22),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R Z1541 u22 22) u26 26),(R Z5497 u22 22),(R (R Z1541 u22 22) u26 26),(R (R Z1541 u22 22) u26 26)⟩,⟨(R u45 Z2335 45),Z6118,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3090,(R Z7324 u16 16),Z3090,Z3090⟩⟩,⟨⟨(R u90 Z927 90),Z4584,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1771,Z5655,Z1771,Z1771⟩,⟨Z2574,Z6436,Z2574,Z2574⟩,⟨Z3339,Z7678,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3684,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1166,(R Z4977 u87 87),Z1166,Z1166⟩,⟨(R u40 Z2050 40),Z5758,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z2778,(R Z6820 u94 94),Z2778,Z2778⟩⟩,⟨⟨(R u8 Z365 8),Z3884,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1413,(R (R Z5427 u22 22) u87 87),Z1413,Z1413⟩,⟨(R u43 Z2244 43),Z5848,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2947,Z7092,Z2947,Z2947⟩⟩,⟨⟨Z616,(R Z4403 u87 87),Z616,Z616⟩,⟨(R u63 (R u15 Z1588 15) 63),(R Z5530 u87 87),(R u63 (R u15 Z1588 15) 63),(R u63 (R u15 Z1588 15) 63)⟩,⟨Z2477,Z6188,Z2477,Z2477⟩,⟨(R u109 Z3139 109),(R Z7354 u16 16),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u84 Z1022 84),Z4616,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1837,Z5675,Z1837,Z1837⟩,⟨Z2626,Z6484,Z2626,Z2626⟩,⟨Z3433,(R (R Z7781 u64 64) u94 94),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3759,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1254,Z5007,Z1254,Z1254⟩,⟨(R u40 (R u8 Z2067 8) 40),Z5779,(R u40 (R u8 Z2067 8) 40),(R u40 (R u8 Z2067 8) 40)⟩,⟨(R u63 Z2804 63),Z6887,(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨(R (R Z482 u14 14) u26 26),Z4094,(R (R Z482 u14 14) u26 26),(R (R Z482 u14 14) u26 26)⟩,⟨(R u84 Z1448 84),(R Z5457 u22 22),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u107 Z2276 107),Z5978,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2984,(R (R Z7144 u64 64) u94 94),Z2984,Z2984⟩⟩,⟨⟨(R (R u78 Z718 78) u94 94),Z4502,(R (R u78 Z718 78) u94 94),(R (R u78 Z718 78) u94 94)⟩,⟨Z1636,(R Z5548 u87 87),Z1636,Z1636⟩,⟨(R u113 Z2509 113),(R (R Z6290 u16 16) u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3210 u94 94),(R Z7388 u16 16),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨(R u84 Z1038 84),Z4662,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R Z1885 u104 104),Z5695,(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨Z2666,(R (R Z6598 u64 64) u94 94),Z2666,Z2666⟩,⟨Z3498,(R Z7850 u64 64),Z3498,Z3498⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38764 ok38764)
