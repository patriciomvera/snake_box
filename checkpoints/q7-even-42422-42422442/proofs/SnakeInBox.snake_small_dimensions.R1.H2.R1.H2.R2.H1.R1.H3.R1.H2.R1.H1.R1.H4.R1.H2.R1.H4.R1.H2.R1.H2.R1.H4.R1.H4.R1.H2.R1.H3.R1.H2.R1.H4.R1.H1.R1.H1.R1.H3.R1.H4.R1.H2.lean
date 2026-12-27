import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s24975 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3087253520) (lf 57349) (lf 57349)) (node (lf 12416606373) (lf 927843783054671918) (lf 12416606373) (lf 12416606373)) (node (lf 761883) (lf 1071984269629177960) (lf 761883) (lf 761883)) (lf 1024113)) (node (node (lf 5033517067) (lf 1135043453861691408) (lf 5033517067) (lf 5033517067)) (node (lf 173731159187500) (lf 8855355999663247949896) (lf 173731159187500) (lf 173731159187500)) (node (lf 16040927463) (lf 8707800026287440527368) (lf 16040927463) (lf 16040927463)) (lf 3359031)) (node (node (lf 1368227) (lf 131948911853598) (lf 1368227) (lf 1368227)) (node (lf 119311039013001) (lf 1071979315988381704) (lf 119311039013001) (lf 119311039013001)) (node (lf 139104127393965) (lf 8707655926492527198244) (lf 139104127393965) (lf 139104127393965)) (lf 3187075)) (node (node (lf 59927477723179) (lf 927851479636181032) (lf 59927477723179) (lf 59927477723179)) (node (lf 62127843385361) (lf 116009885728810) (lf 62127843385361) (lf 62127843385361)) (node (lf 13724936103172250566740) (lf 8707691961886615994416) (lf 13724936103172250566740) (lf 13724936103172250566740)) (lf 107213927219244))) (node (node (node (lf 1335435) (lf 136347495235600) (lf 1335435) (lf 1335435)) (node (lf 105015777091751) (lf 1135020364117164078) (lf 105015777091751) (lf 105015777091751)) (node (lf 1827023) (lf 738665109706276872) (lf 1827023) (lf 1827023)) (lf 3318163)) (node (node (lf 43432789811215) (lf 138546786926616) (lf 43432789811215) (lf 43432789811215)) (node (lf 1564849) (lf 9298086866831360507980) (lf 1564849) (lf 1564849)) (node (lf 136905372803303) (lf 6789167509130851991566) (lf 136905372803303) (lf 136905372803303)) (lf 3227973)) (node (node (lf 88859811084653856798556166) (lf 138546786975774) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1679437) (lf 122606686879764) (lf 1679437) (lf 1679437)) (node (lf 131957436268750) (lf 8707908128071660404772) (lf 131957436268750) (lf 131957436268750)) (lf 107214866432016)) (node (node (lf 26941189349415) (lf 1117009263874179112) (lf 26941189349415) (lf 26941189349415)) (node (lf 1990867) (lf 950360688256548912) (lf 1990867) (lf 1990867)) (node (lf 8121147447) (lf 936849882932019256) (lf 8121147447) (lf 8121147447)) (lf 927848738104918074))) (node (node (node (lf 13221798021) (lf 100062001020944) (lf 13221798021) (lf 13221798021)) (node (lf 66524279136281) (lf 918834385984782390) (lf 66524279136281) (lf 66524279136281)) (node (lf 1990891) (lf 6789167505832317108232) (lf 1990891) (lf 1990891)) (lf 3375385)) (node (node (lf 1225023082331250702) (lf 927843783054671896) (lf 1225023082331250702) (lf 1225023082331250702)) (node (lf 125908377247941) (lf 9298239990318203011150) (lf 125908377247941) (lf 125908377247941)) (node (lf 7181262891) (lf 1062927584633257998) (lf 7181262891) (lf 7181262891)) (lf 3359067)) (node (node (lf 31338833174537) (lf 1135020364117164062) (lf 31338833174537) (lf 31338833174537)) (node (lf 12322920481182758551566) (lf 1004400584444756004) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7584194609) (lf 1062940778772791334) (lf 7584194609) (lf 7584194609)) (lf 113262784528408)) (node (node (lf 34637770711055) (lf 9150404810258172526636) (lf 34637770711055) (lf 34637770711055)) (node (lf 974871) (lf 116010825252920) (lf 974871) (lf 974871)) (node (lf 136904835801273) (lf 1071971067906097212) (lf 136904835801273) (lf 136904835801273)) (lf 112163273048140))) (node (node (node (lf 1122313) (lf 1080976068271767568) (lf 1122313) (lf 1122313)) (node (lf 34638576115755) (lf 918836585008037946) (lf 34638576115755) (lf 34638576115755)) (node (lf 7852564517) (lf 7674674271766769500168) (lf 7852564517) (lf 7852564517)) (lf 3162407)) (node (node (lf 12282159239) (lf 1135020364117164056) (lf 12282159239) (lf 12282159239)) (node (lf 44535120437257) (lf 1004393985495842824) (lf 44535120437257) (lf 44535120437257)) (node (lf 110016382146554406048989228) (lf 7010510435711887654948) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3178861)) (node (node (lf 90068884532267570048622626) (lf 102258474074152) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 62127843434573) (lf 1004399485067329574) (lf 62127843434573) (lf 62127843434573)) (node (lf 1085498367919587504) (lf 8781478934883053535274) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 138549404860446)) (node (node (lf 11216124826914795126800) (lf 9298086849239174463532) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 9076798002143725928598) (lf 129757338239036) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 2072701) (lf 138549404860512)))) (node (node (node (node (lf 155659) (lf 6442696720) (lf 155659) (lf 155659)) (node (lf 12349489316) (lf 918844280247222318) (lf 12349489316) (lf 12349489316)) (node (lf 12765696388744587329562) (lf 6051171642093026263048) (lf 12765696388744587329562) (lf 12765696388744587329562)) (lf 925793)) (node (node (lf 11476787339) (lf 113254932398104) (lf 11476787339) (lf 11476787339)) (node (lf 4228341815) (lf 8855365006862502707272) (lf 4228341815) (lf 4228341815)) (node (lf 16577847527) (lf 9003074032256896827400) (lf 16577847527) (lf 16577847527)) (lf 3211577)) (node (node (lf 10773096719422698307588) (lf 819749693805658142) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 7969930299079227113608) (lf 1004396184921784334) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9298226494919463764140) (lf 8560118002699601379364) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3383707)) (node (node (lf 59927477723173) (lf 1135017065582231592) (lf 59927477723173) (lf 59927477723173)) (node (lf 132505178595533) (lf 950367284923760682) (lf 132505178595533) (lf 132505178595533)) (node (lf 16443662549) (lf 1044931877553012784) (lf 16443662549) (lf 16443662549)) (lf 112163272884270))) (node (node (node (lf 1089541) (lf 1080958476085461008) (lf 1089541) (lf 1089541)) (node (lf 105015642841239) (lf 131948912312366) (lf 105015642841239) (lf 105015642841239)) (node (lf 876647) (lf 8707601867903835865096) (lf 876647) (lf 876647)) (lf 3227913)) (node (node (lf 9597698182) (lf 954857684640038936) (lf 9597698182) (lf 9597698182)) (node (lf 1614019) (lf 9298113888429124780108) (lf 1614019) (lf 1614019)) (node (lf 132506789388489) (lf 6789194530728616263694) (lf 132506789388489) (lf 132506789388489)) (lf 3424585)) (node (node (lf 100066766635142) (lf 1135007169977434142) (lf 100066766635142) (lf 100066766635142)) (node (lf 14027432139) (lf 14160461844) (lf 14027432139) (lf 14027432139)) (node (lf 62129856946281) (lf 6789194543922755797030) (lf 62129856946281) (lf 62129856946281)) (lf 116559171977232)) (node (node (lf 34637904994343) (lf 138546787385384) (lf 34637904994343) (lf 34637904994343)) (node (lf 64327135043605) (lf 950363986791481392) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130743) (lf 1098979471933276216) (lf 16712130743) (lf 16712130743)) (lf 1116994973108994106))) (node (node (node (lf 2617368583) (lf 102261024309264) (lf 2617368583) (lf 2617368583)) (node (lf 11511308765289750265880) (lf 9298113876334496874550) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1990819) (lf 8707628889501600137224) (lf 1990819) (lf 1990819)) (lf 3359007)) (node (node (lf 3422724115) (lf 1116994970222805016) (lf 3422724115) (lf 3422724115)) (node (lf 8412670170696942895236) (lf 1135023662652194900) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906726059) (lf 7674728318260832927758) (lf 15906726059) (lf 15906726059)) (lf 3408225)) (node (node (lf 26940786647049) (lf 136347495694366) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912858300559) (lf 122606552842276) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129454063665) (lf 6789194546121779052586) (lf 62129454063665) (lf 62129454063665)) (lf 136350381572120)) (node (node (lf 91277957943850287122169870) (lf 9150422824656682041388) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1777863) (lf 1044957721445335096) (lf 1777863) (lf 1777863)) (node (lf 9187586568371679461560) (lf 1071986461069115452) (lf 9187586568371679461560) (lf 9187586568371679461560)) (lf 1117005970372755534))) (node (node (node (lf 40134926082057) (lf 1080977167783411728) (lf 40134926082057) (lf 40134926082057)) (node (lf 138001528610995) (lf 954865382027067450) (lf 138001528610995) (lf 138001528610995)) (node (lf 15638241477) (lf 882780298319200264) (lf 15638241477) (lf 15638241477)) (lf 3326247)) (node (node (lf 10330573028832560988168) (lf 131948912312344) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 99135754527527676485877768) (lf 1004399483054063624) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 139104396091627) (lf 6494019616045590200356) (lf 139104396091627) (lf 139104396091627)) (lf 3342701)) (node (node (lf 129205167038635) (lf 116553870065704) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535523123217) (lf 1004407181648838694) (lf 44535523123217) (lf 44535523123217)) (node (lf 1990771) (lf 936842186350624810) (lf 1990771) (lf 1990771)) (lf 10939121704)) (node (node (lf 16107577516) (lf 9298113870836938735660) (lf 16107577516) (lf 16107577516)) (node (lf 8120901717) (lf 134155384815676) (lf 8120901717) (lf 8120901717)) (lf 8389500989) (lf 1135039060579942512)))) (node (node (node (node (lf 1204357) (lf 100059182333968) (lf 1204357) (lf 1204357)) (node (lf 16376070308) (lf 1135017065582231598) (lf 16376070308) (lf 16376070308)) (node (lf 2056403) (lf 7674485120582419595272) (lf 2056403) (lf 2056403)) (lf 8121098337)) (node (node (lf 1679499) (lf 3087335448) (lf 1679499) (lf 1679499)) (node (lf 34638307647519) (lf 9298113886230101524552) (lf 34638307647519) (lf 34638307647519)) (node (lf 9076870068535266164902) (lf 738668408241160206) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3178813)) (node (node (lf 10773348923200854310916) (lf 1116987273641295902) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8560262142083443753096) (lf 122605076447246) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7584210991) (lf 882795691481989156) (lf 7584210991) (lf 7584210991)) (lf 3211649)) (node (node (lf 11611234469) (lf 1117004865827602472) (lf 11611234469) (lf 11611234469)) (node (lf 114912791199944) (lf 1044951123436044330) (lf 114912791199944) (lf 114912791199944)) (node (lf 136905641205973) (lf 8707718983484380266544) (lf 136905641205973) (lf 136905641205973)) (lf 131954482479150))) (node (node (node (lf 2483200005) (lf 102258474074128) (lf 2483200005) (lf 2483200005)) (node (lf 135802505322663) (lf 1135039055815114798) (lf 135802505322663) (lf 135802505322663)) (node (lf 1925349) (lf 6789149491433807593480) (lf 1925349) (lf 1925349)) (lf 3375377)) (node (node (lf 13825597574) (lf 1135001672419213336) (lf 13825597574) (lf 13825597574)) (node (lf 46734412161093) (lf 9150666036628746534988) (lf 46734412161093) (lf 46734412161093)) (node (lf 1080992019110461640) (lf 9002803819577788989454) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3359055)) (node (node (lf 1035927981061849222) (lf 109957605818398) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15906513101) (lf 127558314950676) (lf 15906513101) (lf 15906513101)) (node (lf 7584211049) (lf 801731997163995174) (lf 7584211049) (lf 7584211049)) (lf 131954482479120)) (node (node (lf 61027123601455) (lf 819749693805674540) (lf 61027123601455) (lf 61027123601455)) (node (lf 118761551708356) (lf 1044957720908464176) (lf 118761551708356) (lf 118761551708356)) (node (lf 8121131113) (lf 1062953972912341052) (lf 8121131113) (lf 8121131113)) (lf 109964249792584))) (node (node (node (lf 11208302727) (lf 927851479636181008) (lf 11208302727) (lf 11208302727)) (node (lf 16711622839) (lf 9150666024534118629430) (lf 16711622839) (lf 16711622839)) (node (lf 7315726437) (lf 7231916385199915925512) (lf 7315726437) (lf 7315726437)) (lf 3490079)) (node (node (lf 10182981044251920580612) (lf 1117002666804314136) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 13893181639) (lf 1117024657037197408) (lf 13893181639) (lf 13893181639)) (node (lf 16846250155) (lf 96761050169364) (lf 16846250155) (lf 16846250155)) (lf 3514795)) (node (node (lf 57727112224777) (lf 1135043453861691422) (lf 57727112224777) (lf 57727112224777)) (node (lf 8781650092566125297862) (lf 1004417077119418404) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507192074449) (lf 8560081977201117233194) (lf 132507192074449) (lf 132507192074449)) (lf 107214866432030)) (node (node (lf 26941189365777) (lf 8855337969871575646252) (lf 26941189365777) (lf 26941189365777)) (node (lf 2023635) (lf 122608297689148) (lf 2023635) (lf 2023635)) (lf 1024123) (lf 1080980471888609364))) (node (node (node (lf 9195012228) (lf 1080980466318344208) (lf 9195012228) (lf 9195012228)) (node (lf 137451705688242) (lf 1080966172667281466) (lf 137451705688242) (lf 137451705688242)) (node (lf 15906676901) (lf 1071931485487333384) (lf 15906676901) (lf 15906676901)) (lf 3260715)) (node (node (lf 1288063580369010702) (lf 1135039055815114776) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 114912455614601) (lf 122604673794056) (lf 114912455614601) (lf 114912455614601)) (node (lf 139104127639725) (lf 7674611236765148987428) (lf 139104127639725) (lf 139104127639725)) (lf 3482023)) (node (node (lf 8633913990596238000266) (lf 138546786975784) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 53331750395977) (lf 1062972118746890278) (lf 53331750395977) (lf 53331750395977)) (node (lf 16443662515) (lf 1098971775351881770) (lf 16443662515) (lf 16443662515)) (lf 131952334995496)) (node (node (lf 11289920813158002606098) (lf 9150666019036560490540) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 6510288921) (lf 1062972120357503038) (lf 6510288921) (lf 6510288921)) (lf 16980590836) (lf 3087204368)))) (node (node (node (node (lf 1204359) (lf 113254932480016) (lf 1204359) (lf 1204359)) (node (lf 93696104730989123407855638) (lf 1135019264605519918) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510321741) (lf 6125057697579801018376) (lf 6510321741) (lf 6510321741)) (lf 3219847)) (node (node (lf 112161729888388) (lf 116553870016536) (lf 112161729888388) (lf 112161729888388)) (node (lf 12819325111) (lf 9298239987019668127816) (lf 12819325111) (lf 12819325111)) (node (lf 108807456308923179341512744) (lf 6272640660667535507470) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3326269)) (node (node (lf 1368103) (lf 113254932529182) (lf 1368103) (lf 1368103)) (node (lf 15772262603) (lf 1044957718626762766) (lf 15772262603) (lf 15772262603)) (node (lf 132507192058063) (lf 1071946878650122276) (lf 132507192058063) (lf 132507192058063)) (lf 94568939094032)) (node (node (lf 130304007577765) (lf 1080977167783411752) (lf 130304007577765) (lf 130304007577765)) (node (lf 131955422757064) (lf 1071972721200316458) (lf 131955422757064) (lf 131955422757064)) (node (lf 16980549845) (lf 9003074054247129382960) (lf 16980549845) (lf 16980549845)) (lf 100066497658934))) (node (node (node (lf 11074084997) (lf 6442827792) (lf 11074084997) (lf 11074084997)) (node (lf 9076626847213796245654) (lf 9297996782744185028662) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1925351) (lf 8560036922513145774088) (lf 1925351) (lf 1925351)) (lf 3227925)) (node (node (lf 44533509398543) (lf 138546786975768) (lf 44533509398543) (lf 44533509398543)) (node (lf 117111747322053) (lf 9298113889528636407886) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925227) (lf 855761998687207438) (lf 1925227) (lf 1925227)) (lf 3375445)) (node (node (lf 57727112241189) (lf 112156629106718) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535523139655) (lf 950352990869733412) (lf 44535523139655) (lf 44535523139655)) (node (lf 62129856716849) (lf 855775192826740774) (lf 62129856716849) (lf 62129856716849)) (lf 138551552344080)) (node (node (lf 61026049810471) (lf 1116987273641312300) (lf 61026049810471) (lf 61026049810471)) (node (lf 729111) (lf 1099000916437008432) (lf 729111) (lf 729111)) (node (lf 136905775554793) (lf 1062957271447273532) (lf 136905775554793) (lf 136905775554793)) (lf 927853686511222860))) (node (node (node (lf 13355835527) (lf 1117002666804314128) (lf 13355835527) (lf 13355835527)) (node (lf 34638710399019) (lf 8855337977568157040698) (lf 34638710399019) (lf 34638710399019)) (node (lf 7852630117) (lf 9002803816279254106120) (lf 7852630117) (lf 7852630117)) (lf 3227941)) (node (node (lf 2080579607) (lf 1080976068271767576) (lf 2080579607) (lf 2080579607)) (node (lf 13893165191) (lf 1004380791356112904) (lf 13893165191) (lf 13893165191)) (node (lf 62129722466349) (lf 6272640672762163413028) (lf 62129722466349) (lf 62129722466349)) (lf 3228009)) (node (node (lf 57728185999369) (lf 1080958476085461032) (lf 57728185999369) (lf 57728185999369)) (node (lf 8781650092016033906830) (lf 1071972720797663268) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507057856689) (lf 828755793951522858) (lf 132507057856689) (lf 132507057856689)) (lf 116561319460894)) (node (node (lf 62125695639569) (lf 9150503889449974857772) (lf 62125695639569) (lf 62125695639569)) (node (lf 1826967) (lf 122609505796156) (lf 1826967) (lf 1826967)) (lf 16980598971) (lf 1135023667417153620))) (node (node (node (lf 13422895236) (lf 136347495694352) (lf 13422895236) (lf 13422895236)) (node (lf 173726931304492) (lf 9298239979323086733370) (lf 173726931304492) (lf 173726931304492)) (node (lf 1892455) (lf 8707718961494147710984) (lf 1892455) (lf 1892455)) (lf 3211569)) (node (node (lf 319523) (lf 102258474024990) (lf 319523) (lf 319523)) (node (lf 128107668906181) (lf 1004417075240370184) (lf 128107668906181) (lf 128107668906181)) (node (lf 139104396091597) (lf 792723698397610020) (lf 139104396091597) (lf 139104396091597)) (lf 3277173)) (node (node (lf 33538393350187) (lf 927843783054671912) (lf 33538393350187) (lf 33538393350187)) (node (lf 53331750395921) (lf 1004399485335765034) (lf 53331750395921) (lf 53331750395921)) (node (lf 2007157) (lf 9003074050948594499626) (lf 2007157) (lf 2007157)) (lf 94568939110444)) (node (node (lf 16308953267) (lf 927841584031383598) (lf 16308953267) (lf 16308953267)) (node (lf 16711885001) (lf 1062965523690389572) (lf 16711885001) (lf 16711885001)) (lf 974959) (lf 131948911722512))))) (node (node (node (node (node (lf 90117) (lf 100059182252048) (lf 90117) (lf 90117)) (node (lf 16443187379) (lf 102261024309294) (lf 16443187379) (lf 16443187379)) (node (lf 680011) (lf 1071986468652433516) (lf 680011) (lf 680011)) (lf 1024097)) (node (node (lf 1171595) (lf 2684600344) (lf 1171595) (lf 1171595)) (node (lf 1564735) (lf 9150503904843137646664) (lf 1564735) (lf 1564735)) (node (lf 16577798375) (lf 8781587002582412951560) (lf 16577798375) (lf 16577798375)) (lf 3408183)) (node (node (lf 1400995) (lf 136347495235614) (lf 1400995) (lf 1400995)) (node (lf 128107132035209) (lf 1004392886386851854) (lf 128107132035209) (lf 128107132035209)) (node (lf 9298240007368016167084) (lf 8781442902787499622436) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3219847)) (node (node (lf 33538393350181) (lf 954873077803057192) (lf 33538393350181) (lf 33538393350181)) (node (lf 62128917192721) (lf 122606955495466) (lf 62128917192721) (lf 62128917192721)) (node (lf 139104933028083) (lf 855780690384879664) (lf 139104933028083) (lf 139104933028083)) (lf 1116987276527599660))) (node (node (node (lf 1597579) (lf 138546786926608) (lf 1597579) (lf 1597579)) (node (lf 101717107859607) (lf 116554675683374) (lf 101717107859607) (lf 101717107859607)) (node (lf 1585320401323098192) (lf 7010501413119470108680) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3350935)) (node (node (lf 43433863553039) (lf 94561087356952) (lf 43433863553039) (lf 43433863553039)) (node (lf 1515697) (lf 954875277631717452) (lf 1515697) (lf 1515697)) (node (lf 132506789404873) (lf 765690006005432334) (lf 132506789404873) (lf 132506789404873)) (lf 3260741)) (node (node (lf 88859811120682653817520134) (lf 837769590141796382) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 59928820162629) (lf 116009885581332) (lf 59928820162629) (lf 59928820162629)) (node (lf 131957436235982) (lf 8781695104366632828964) (lf 131957436235982) (lf 131957436235982)) (lf 109964249595920)) (node (node (lf 34637904994347) (lf 1135023662652096552) (lf 34637904994347) (lf 34637904994347)) (node (lf 1728659) (lf 1004403883784994864) (lf 1728659) (lf 1728659)) (node (lf 974903) (lf 1044936275599523896) (lf 974903) (lf 974903)) (lf 954870335869190202))) (node (node (node (lf 1105927) (lf 1080963973643681808) (lf 1105927) (lf 1105927)) (node (lf 66524279021593) (lf 8855355989767643299894) (lf 66524279021593) (lf 66524279021593)) (node (lf 1925315) (lf 765686707470549000) (lf 1925315) (lf 1925315)) (lf 3408153)) (node (node (lf 10035389090457605750792) (lf 954865381221548056) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 8412670172896167502018) (lf 9298276019115222040654) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040960235) (lf 1071934784022216718) (lf 16040960235) (lf 16040960235)) (lf 3391835)) (node (node (lf 57728185999399) (lf 116554675683358) (lf 57728185999399) (lf 57728185999399)) (node (lf 12322920481182758518798) (lf 950360687451242532) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 62129722499121) (lf 1071947978161750054) (lf 62129722499121) (lf 62129722499121)) (lf 10939531288)) (node (node (lf 61027123585063) (lf 9297978762848117375020) (lf 61027123585063) (lf 61027123585063)) (node (lf 12618104419557378146326) (lf 122607895019576) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 1121531563521933528) (lf 1062977062656868412) (lf 1121531563521933528) (lf 1121531563521933528)) (lf 1117004870861127756))) (node (node (node (lf 22541666230281) (lf 1117004865827602448) (lf 22541666230281) (lf 22541666230281)) (node (lf 94905178124558541550665754) (lf 8855364999165921312826) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6778560549) (lf 8560117987306438590472) (lf 6778560549) (lf 6778560549)) (lf 3211559)) (node (node (lf 100065692762246) (lf 116554675683352) (lf 100065692762246) (lf 100065692762246)) (node (lf 57729259970569) (lf 950352988990685192) (lf 57729259970569) (lf 57729259970569)) (node (lf 110016824881924623630434348) (lf 8560036937906308562980) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (lf 3195245)) (node (node (lf 90068884478223274941366282) (lf 109955994992680) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535523155985) (lf 1004403883113906214) (lf 44535523155985) (lf 44535523155985)) (node (lf 1085498367919390896) (lf 9002839863767970807850) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 138551552344094)) (node (node (lf 11216124826914795094032) (lf 954857685445673004) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1777753) (lf 130856044576828) (lf 1777753) (lf 1777753)) (lf 8389615677) (lf 138551552344160)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136347495153680) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 134152768077988) (lf 927851479636181038) (lf 134152768077988) (lf 134152768077988)) (node (lf 1827019) (lf 6272532570977943535624) (lf 1827019) (lf 1827019)) (lf 8389599345)) (node (node (lf 13624270987) (lf 6442696728) (lf 13624270987) (lf 13624270987)) (node (lf 34638576082975) (lf 9150512912042392404040) (lf 34638576082975) (lf 34638576082975)) (node (lf 16040911015) (lf 792711602964168718) (lf 16040911015) (lf 16040911015)) (lf 3227961)) (node (node (lf 10773348923201055662114) (lf 837764092583575582) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 8560226109437932765320) (lf 1004399483456716814) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9298240007367613317292) (lf 8707691955289546227748) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3473791)) (node (node (lf 97318390292645) (lf 954875276826345512) (lf 97318390292645) (lf 97318390292645)) (node (lf 132505178595529) (lf 1004410480452206634) (lf 132505178595529) (lf 132505178595529)) (node (lf 139104933028069) (lf 1062946276330930224) (lf 139104933028069) (lf 139104933028069)) (lf 116561319460910))) (node (node (node (lf 1409359877) (lf 1116987273641295888) (lf 1409359877) (lf 1409359877)) (node (lf 135802505322675) (lf 136347495694382) (lf 135802505322675) (lf 135802505322675)) (node (lf 942183) (lf 8781388844198808289288) (lf 942183) (lf 942183)) (lf 3293449)) (node (node (lf 113259295359110) (lf 94564442800152) (lf 113259295359110) (lf 113259295359110)) (node (lf 1630403) (lf 1080976068271931468) (lf 1630403) (lf 1630403)) (node (lf 136904835899593) (lf 792711603769704462) (lf 136904835899593) (lf 136904835899593)) (lf 3375437)) (node (node (lf 126456052375714) (lf 102261024309278) (lf 126456052375714) (lf 126456052375714)) (node (lf 13758980293) (lf 122608297689108) (lf 13758980293) (lf 13758980293)) (node (lf 7584211053) (lf 792724797909237798) (lf 7584211053) (lf 7584211053)) (lf 116561319460880)) (node (node (lf 26941189316623) (lf 1117024657037197352) (lf 26941189316623) (lf 26941189316623)) (node (lf 102762974726248130400632900) (lf 1004407182319927344) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577880247) (lf 8707908139066776682552) (lf 16577880247) (lf 16577880247)) (lf 1116999922454822970))) (node (node (node (lf 2617434119) (lf 1116994970222805008) (lf 2617434119) (lf 2617434119)) (node (lf 1405189058262794264) (lf 1080963973644025910) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 1597603) (lf 8781415865796572561416) (lf 1597603) (lf 1597603)) (lf 3408159)) (node (node (lf 12013723795) (lf 1135009369000722456) (lf 12013723795) (lf 12013723795)) (node (lf 8412670172895966150788) (lf 9150666041026793046100) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16846282987) (lf 8781587005880947834894) (lf 16846282987) (lf 16846282987)) (lf 3440993)) (node (node (lf 57727649128485) (lf 138546787385374) (lf 57727649128485) (lf 57727649128485)) (node (lf 131405666967695) (lf 950363985986175012) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507192107241) (lf 792726996932493354) (lf 132507192107241) (lf 132507192107241)) (lf 136352529055768)) (node (node (lf 91277957943850287122137102) (lf 9297996777246626889772) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 2023641) (lf 1062972119954849848) (lf 2023641) (lf 2023641)) (node (lf 1121531562716496056) (lf 1099008059235991612) (lf 1121531562716496056) (lf 1121531562716496056)) (lf 1135020366734786638))) (node (node (node (lf 79791760533807327459983364) (lf 1117005965339246608) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 138001528610987) (lf 8855392020763685584954) (lf 138001528610987) (lf 138001528610987)) (node (lf 15638241445) (lf 936823494652952584) (lf 15638241445) (lf 15638241445)) (lf 3162411)) (node (node (lf 3959676955) (lf 136347495694360) (lf 3959676955) (lf 3959676955)) (node (lf 128106595147973) (lf 1004400582565707784) (lf 128106595147973) (lf 128106595147973)) (node (lf 132507057873101) (lf 6789167521225479897124) (lf 132507057873101) (lf 132507057873101)) (lf 3162479)) (node (node (lf 837764100167843978) (lf 6442827816) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 62128917192783) (lf 1004410480183771174) (lf 62128917192783) (lf 62128917192783)) (node (lf 7852679219) (lf 1044928579018129450) (lf 7852679219) (lf 7852679219)) (lf 109964249595944)) (node (node (lf 1466419) (lf 1080958476085887020) (lf 1466419) (lf 1466419)) (node (lf 5973385241) (lf 950373883335802942) (lf 5973385241) (lf 5973385241)) (lf 68727329366077) (lf 1135043456478969976)))) (node (node (node (node (lf 1335429) (lf 102258474024976) (lf 1335429) (lf 1335429)) (node (lf 1499191) (lf 927853678659469358) (lf 1499191) (lf 1499191)) (node (lf 2056395) (lf 8781289765007005958152) (lf 2056395) (lf 2056395)) (lf 1729450434685173856)) (node (node (lf 1417349) (lf 100059182333976) (lf 1417349) (lf 1417349)) (node (lf 4228309039) (lf 1080973869248675912) (lf 4228309039) (lf 4228309039)) (node (lf 1908841) (lf 7010501416418004992014) (lf 1908841) (lf 1908841)) (lf 3195197)) (node (node (lf 11611185285) (lf 1135001672419213342) (lf 11611185285) (lf 11611185285)) (node (lf 1663051) (lf 1004407180038225934) (lf 1663051) (lf 1663051)) (node (lf 7449731119) (lf 936838887815741476) (lf 7449731119) (lf 7449731119)) (lf 3342721)) (node (node (lf 130303739125925) (lf 1135019264605519912) (lf 130303739125925) (lf 130303739125925)) (node (lf 1080978823360118984) (lf 1044957720505810986) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 16712114405) (lf 8707908134668730171440) (lf 16712114405) (lf 16712114405)) (lf 136352529055790))) (node (node (node (lf 4630683653) (lf 109955994992656) (lf 4630683653) (lf 4630683653)) (node (lf 7010591510958326464662) (lf 1135043453861691438) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1990885) (lf 747672308961034248) (lf 1990885) (lf 1990885)) (lf 3457297)) (node (node (lf 113259295359110) (lf 109955994992664) (lf 113259295359110) (lf 113259295359110)) (node (lf 97926681079912863791333380) (lf 9298239989218691383372) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1117020816129425608) (lf 801718803024461838) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3440975)) (node (node (lf 26940786663461) (lf 1080973869248479262) (lf 26940786663461) (lf 26940786663461)) (node (lf 15906480325) (lf 129756532932628) (lf 15906480325) (lf 15906480325)) (node (lf 62129856913457) (lf 828753594928267302) (lf 62129856913457) (lf 62129856913457)) (lf 136350381572112)) (node (node (lf 61026184060943) (lf 837764092583591980) (lf 61026184060943) (lf 61026184060943)) (node (lf 134154915848402) (lf 1062965522348212272) (lf 134154915848402) (lf 134154915848402)) (node (lf 8121131065) (lf 1071961172301299772) (lf 8121131065) (lf 8121131065)) (lf 1117002671837872200))) (node (node (node (lf 13355786375) (lf 954873077803057168) (lf 13355786375) (lf 13355786375)) (node (lf 2039993) (lf 9298239977124063477814) (lf 2039993) (lf 2039993)) (node (lf 7852597349) (lf 7674638242969750470664) (lf 7852597349) (lf 7852597349)) (lf 3522847)) (node (node (lf 1243039678052057092) (lf 1135017065582231576) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 15503794375) (lf 1135039055815114848) (lf 15503794375) (lf 15503794375)) (node (lf 15772246187) (lf 107756703416340) (lf 15772246187) (lf 15772246187)) (lf 3539297)) (node (node (lf 31339370061833) (lf 94561087356968) (lf 31339370061833) (lf 31339370061833)) (node (lf 8191291231262545068174) (lf 1044957720103157796) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507192074417) (lf 8707655929791062081578) (lf 132507192074417) (lf 132507192074417)) (lf 109964249595934)) (node (node (lf 26941189333009) (lf 9150485875051465343020) (lf 26941189333009) (lf 26941189333009)) (node (lf 1728663) (lf 116011630624828) (lf 1728663) (lf 1728663)) (lf 1007675) (lf 1117009266760155220))) (node (node (node (lf 109960357789828) (lf 1117009263874179088) (lf 109960357789828) (lf 109960357789828)) (node (lf 137451705688234) (lf 1116994970223116346) (lf 137451705688234) (lf 137451705688234)) (node (lf 16443547845) (lf 1098953083654209544) (lf 16443547845) (lf 16443547845)) (lf 3326251)) (node (node (lf 1288063580368977934) (lf 1135043453861691416) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 128106595147913) (lf 1004407179635572744) (lf 128106595147913) (lf 128106595147913)) (node (lf 139104396091621) (lf 8560054952304818077732) (lf 139104396091621) (lf 139104396091621)) (lf 3178869)) (node (node (lf 1053944578863022218) (lf 918834384642424872) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 62127843418185) (lf 1071979318001647654) (lf 62127843418185) (lf 62127843418185)) (node (lf 16577880243) (lf 8707718980185845383210) (lf 16577880243) (lf 16577880243)) (lf 131954482479144)) (node (node (lf 11289920815357025861650) (lf 9298239971626505338924) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 8120901657) (lf 1071979319612260414) (lf 8120901657) (lf 8120901657)) (lf 16980590828) (lf 112155286503440)))) (node (node (node (node (lf 1335431) (lf 116553870016528) (lf 1335431) (lf 1335431)) (node (lf 93696104730989123407757334) (lf 113256140750894) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8389402717) (lf 6272631650169745866760) (lf 8389402717) (lf 8389402717)) (lf 3227907)) (node (node (lf 1171471) (lf 6442778648) (lf 1171471) (lf 1171471)) (node (lf 12819316918) (lf 9298276015816687157320) (lf 12819316918) (lf 12819316918)) (node (lf 108807751456828358694338600) (lf 6789149494732342476814) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3350935)) (node (node (lf 30239724216359) (lf 6442827806) (lf 30239724216359) (lf 30239724216359)) (node (lf 15772278987) (lf 1062972117136277518) (lf 15772278987) (lf 15772278987)) (node (lf 1080995317913796814) (lf 8560145024297365651492) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 107213926793232)) (node (node (lf 15906250925) (lf 1117005965339246632) (lf 15906250925) (lf 15906250925)) (node (lf 696403) (lf 1071979318270083114) (lf 696403) (lf 696403)) (node (lf 9298276040563618513108) (lf 1062947375842558002) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 107214598307894))) (node (node (node (lf 13221568645) (lf 131948911902736) (lf 13221568645) (lf 13221568645)) (node (lf 9076653869361651826838) (lf 900819987475267638) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1990887) (lf 8707610875103090622472) (lf 1990887) (lf 1990887)) (lf 3277077)) (node (node (lf 44533509398537) (lf 100062001020952) (lf 44533509398537) (lf 44533509398537)) (node (lf 125907840344261) (lf 1080977167783559246) (lf 125907840344261) (lf 125907840344261)) (node (lf 7449976939) (lf 882783596854083598) (lf 7449976939) (lf 7449976939)) (lf 3391829)) (node (node (lf 31339370061863) (lf 1135019264605519902) (lf 31339370061863) (lf 31339370061863)) (node (lf 61028331806735) (lf 1004396186398179364) (lf 61028331806735) (lf 61028331806735)) (node (lf 7584194665) (lf 882796790993616934) (lf 7584194665) (lf 7584194665)) (lf 13086474264)) (node (node (lf 34637770743823) (lf 1135001672419229740) (lf 34637770743823) (lf 34637770743823)) (node (lf 680007) (lf 1004403883919212594) (lf 680007) (lf 680007)) (node (lf 136905775456441) (lf 1071964470836232252) (lf 136905775456441) (lf 136905775456441)) (lf 954875282128011340))) (node (node (node (lf 11208417415) (lf 1135017065582231568) (lf 11208417415) (lf 11208417415)) (node (lf 33539064487979) (lf 9150485882748046737466) (lf 33539064487979) (lf 33539064487979)) (node (lf 7315693637) (lf 801715504489578504) (lf 7315693637) (lf 7315693637)) (lf 3260709)) (node (node (lf 3691192343) (lf 1135019264605519896) (lf 3691192343) (lf 3691192343)) (node (lf 8486430125394151096454) (lf 122604673466376) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 68726792233005) (lf 6494001601647080685604) (lf 68726792233005) (lf 68726792233005)) (lf 3260777)) (node (node (lf 1400875) (lf 1116987273641295912) (lf 1400875) (lf 1400875)) (node (lf 1712209) (lf 1071979317867429924) (lf 1712209) (lf 1712209)) (node (lf 132507057660081) (lf 7010591503803715354666) (lf 132507057660081) (lf 132507057660081)) (lf 13087014942)) (node (node (lf 11215841098488869093392) (lf 927836087681400876) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 2023623) (lf 127557509644348) (lf 2023623) (lf 2023623)) (lf 16846315707) (lf 131952334995552))) (node (node (node (lf 1138699) (lf 138546787385360) (lf 1138699) (lf 1138699)) (node (lf 1423205656064114732) (lf 9298276008120105762874) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 7449944167) (lf 8781505937789120135176) (lf 7449944167) (lf 7449944167)) (lf 3244337)) (node (node (lf 352291) (lf 109955994943518) (lf 352291) (lf 352291)) (node (lf 119310502109321) (lf 1044957718224109576) (lf 119310502109321) (lf 119310502109321)) (node (lf 139104396091565) (lf 7010555471708161441828) (lf 139104396091565) (lf 139104396091565)) (lf 3309941)) (node (node (lf 59926672416811) (lf 102261024309288) (lf 59926672416811) (lf 59926672416811)) (node (lf 62127843418129) (lf 950357389318963242) (lf 62127843418129) (lf 62127843418129)) (node (lf 13724936103172250681444) (lf 801737494722134064) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 954857689941966892)) (node (node (lf 16308986035) (lf 100062001020974) (lf 16308986035) (lf 16308986035)) (node (lf 136354006204616) (lf 1062972121565462608) (lf 136354006204616) (lf 136354006204616)) (lf 909375) (lf 136347495104528))))) (node (node (node (node (node (lf 90119) (lf 102258473943056) (lf 90119) (lf 90119)) (node (lf 16443138213) (lf 1080966172666970158) (lf 16443138213) (lf 16443138213)) (node (lf 614427) (lf 1099008065611399276) (lf 614427) (lf 614427)) (lf 991345)) (node (node (lf 1400971) (lf 94560953024536) (lf 1400971) (lf 1400971)) (node (lf 34638576148527) (lf 9298077857433082495048) (lf 34638576148527) (lf 34638576148527)) (node (lf 15638257863) (lf 9002947931467330224136) (lf 15638257863) (lf 15638257863)) (lf 3424567)) (node (node (lf 1466531) (lf 138546786926622) (lf 1466531) (lf 1466531)) (node (lf 128107668906121) (lf 1004393985898496014) (lf 128107668906121) (lf 128107668906121)) (node (lf 8855504637150434525356) (lf 828752495416639524) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3416479)) (node (node (lf 59926672416805) (lf 109957605818408) (lf 59926672416805) (lf 59926672416805)) (node (lf 101553901283135817486237712) (lf 950363986388828202) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16712114419) (lf 882802288551755824) (lf 16712114419) (lf 16712114419)) (lf 1116999921515298860))) (node (node (node (lf 1597587) (lf 94561087356944) (lf 1597587) (lf 1597587)) (node (lf 135802102669479) (lf 1080980466318344238) (lf 135802102669479) (lf 135802102669479)) (node (lf 843877) (lf 7674584199774221926408) (lf 843877) (lf 843877)) (lf 3416479)) (node (node (lf 43433863667727) (lf 837764092583575576) (lf 43433863667727) (lf 43433863667727)) (node (lf 12752191664) (lf 8855392030659290234956) (lf 12752191664) (lf 12752191664)) (node (lf 136904835915977) (lf 8560054940210190172174) (lf 136904835915977) (lf 136904835915977)) (lf 3293509)) (node (node (lf 88859811120685952352403462) (lf 100062001020958) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12249124504285802504266) (lf 122606955347988) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 131407344877774) (lf 6494019617145101828134) (lf 131407344877774) (lf 131407344877774)) (lf 112163272884240)) (node (node (lf 26941189349391) (lf 131948912312360) (lf 26941189349391) (lf 26941189349391)) (node (lf 1744981) (lf 116010288382000) (lf 1744981) (lf 1744981)) (node (lf 16712130803) (lf 1062950674377441336) (lf 16712130803) (lf 16712130803)) (lf 102265520914490))) (node (node (node (lf 1006706695) (lf 1116992771199516688) (lf 1006706695) (lf 1006706695)) (node (lf 1405154423445192728) (lf 9298077847537477845046) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 1925283) (lf 7010528434717234380808) (lf 1925283) (lf 1925283)) (lf 3424537)) (node (node (lf 1225023082331250696) (lf 102261024309272) (lf 1225023082331250696) (lf 1225023082331250696)) (node (lf 7822338331541218279556) (lf 1080980466318442580) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16846266603) (lf 1098956382189092878) (lf 16846266603) (lf 16846266603)) (lf 3318163)) (node (node (lf 57727112241161) (lf 1135023662652096542) (lf 57727112241161) (lf 57727112241161)) (node (lf 12322920480632667160590) (lf 1004403882979688484) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7584161873) (lf 1098969576328626214) (lf 7584161873) (lf 7584161873)) (lf 13087014936)) (node (node (lf 61026049777679) (lf 837764095133827116) (lf 61026049777679) (lf 61026049777679)) (node (lf 1777875) (lf 950363987328352312) (lf 1777875) (lf 1777875)) (node (lf 1121531563521933496) (lf 1071984262045827132) (lf 1121531563521933496) (lf 1121531563521933496)) (lf 954876383787122766))) (node (node (node (lf 40133852274697) (lf 1135019264605519888) (lf 40133852274697) (lf 40133852274697)) (node (lf 94905178124557991190806554) (lf 9150512904345811009594) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 15906709733) (lf 8707691939896383438856) (lf 15906709733) (lf 15906709733)) (lf 3227943)) (node (node (lf 31337759285257) (lf 1117009263874179096) (lf 31337759285257) (lf 31337759285257)) (node (lf 57729796874249) (lf 1004396184519131144) (lf 57729796874249) (lf 57729796874249)) (node (lf 110016824868412175078228012) (lf 8707610890496253411364) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3244397)) (node (node (lf 90068884532266470469812234) (lf 112155286683688) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 53331750412361) (lf 116009617293350) (lf 53331750412361) (lf 53331750412361)) (node (lf 1085498367650955440) (lf 855777391849996330) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 94568939094056)) (node (node (lf 11216124826914660876304) (lf 8855392013067104190508) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 6510288981) (lf 130856849883196) (lf 6510288981) (lf 6510288981)) (lf 8389566573) (lf 1117024662070427760)))) (node (node (node (node (lf 1106053) (lf 138546786844688) (lf 1106053) (lf 1106053)) (node (lf 16376070322) (lf 109957605818414) (lf 16376070322) (lf 16376070322)) (node (lf 2056415) (lf 639585917903945736) (lf 2056415) (lf 2056415)) (lf 8389599329)) (node (node (lf 13624500363) (lf 136347495153688) (lf 13624500363) (lf 13624500363)) (node (lf 4228341807) (lf 9298086864632337252424) (lf 4228341807) (lf 4228341807)) (node (lf 16577781927) (lf 78069352267790) (lf 16577781927) (lf 16577781927)) (lf 3277113)) (node (node (lf 88255274378863047984037892) (lf 94564442800158) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8560262138234951729288) (lf 1004403881503293454) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1957999) (lf 8781478931584518651940) (lf 1957999) (lf 1957999)) (lf 3506559)) (node (node (lf 11879686315) (lf 112156629106728) (lf 11879686315) (lf 11879686315)) (node (lf 132505178579145) (lf 950373881993625642) (lf 132505178579145) (lf 132505178579145)) (node (lf 139104933028053) (lf 1071953475719888944) (lf 139104933028053) (lf 139104933028053)) (lf 10939531310))) (node (node (node (lf 2483101701) (lf 1135001672419213328) (lf 2483101701) (lf 2483101701)) (node (lf 100617327796375) (lf 138546787385390) (lf 100617327796375) (lf 100617327796375)) (node (lf 942187) (lf 6272640657369000624136) (lf 942187) (lf 942187)) (lf 3326217)) (node (node (lf 113259295359110) (lf 1080958476085461016) (lf 113259295359110) (lf 113259295359110)) (node (lf 1663171) (lf 1117004865827766348) (lf 1663171) (lf 1663171)) (node (lf 136905372803273) (lf 7231916388498450808846) (lf 136905372803273) (lf 136905372803273)) (lf 3391821)) (node (node (lf 126455045701766) (lf 1135009369000722462) (lf 126455045701766) (lf 126455045701766)) (node (lf 15906480331) (lf 122608700391444) (lf 15906480331) (lf 15906480331)) (node (lf 62129856946257) (lf 7010555472807673069606) (lf 62129856946257) (lf 62129856946257)) (lf 10939531280)) (node (node (lf 61026184060967) (lf 1135039055815114792) (lf 61026184060967) (lf 61026184060967)) (node (lf 102762974726248130400632852) (lf 950373882396278832) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577781943) (lf 9003074058645175894072) (lf 16577781943) (lf 16577781943)) (lf 918844288233209928))) (node (node (node (lf 9597689991) (lf 1135009369000722448) (lf 9597689991) (lf 9597689991)) (node (lf 1515703) (lf 1116992771199860790) (lf 1515703) (lf 1515703)) (node (lf 8929278100447367282850) (lf 6789194527430081380360) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3440927)) (node (node (lf 115460667523219) (lf 954873077803057176) (lf 115460667523219) (lf 115460667523219)) (node (lf 1630279) (lf 9298239993616737894484) (lf 1630279) (lf 1630279)) (node (lf 16040943819) (lf 90163980304404) (lf 16040943819) (lf 16040943819)) (lf 3473761)) (node (node (lf 31338833158153) (lf 1117024657037197342) (lf 31338833158153) (lf 31338833158153)) (node (lf 131405532717199) (lf 1004407181514620964) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507192107217) (lf 7010555475006696325162) (lf 132507192107217) (lf 132507192107217)) (lf 138549404860440)) (node (node (lf 1450033) (lf 7527172396562072010796) (lf 1450033) (lf 1450033)) (node (lf 1777815) (lf 1071979319209607224) (lf 1777815) (lf 1777815)) (node (lf 1121530463204868280) (lf 8707746012778725933118) (lf 1121530463204868280) (lf 1121530463204868280)) (lf 1135020368882270286))) (node (node (node (lf 79791760605864921497911300) (lf 1135020364117164048) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 138001260109995) (lf 9150539925943575281722) (lf 138001260109995) (lf 138001260109995)) (node (lf 16443613413) (lf 1044909887320457224) (lf 16443613413) (lf 16443613413)) (lf 3195179)) (node (node (lf 1288046537603203086) (lf 138546787385368) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 110514274869385) (lf 1004403881100640264) (lf 110514274869385) (lf 110514274869385)) (node (lf 132507057873069) (lf 765702100633337892) (lf 132507057873069) (lf 132507057873069)) (lf 3285391)) (node (node (lf 1053944578930204834) (lf 131948911902760) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 53331750412305) (lf 1004417077253636134) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577896691) (lf 1062942977796046890) (lf 16577896691) (lf 16577896691)) (lf 10939531304)) (node (node (lf 11289668611578869858322) (lf 1116987273641721900) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 6510288969) (lf 1044957721847988286) (lf 6510288969) (lf 6510288969)) (lf 139105067245805) (lf 1135043458626453624)))) (node (node (node (node (lf 1597573) (lf 109955994943504) (lf 1597573) (lf 1597573)) (node (lf 31339772796967) (lf 112156629106734) (lf 31339772796967) (lf 31339772796967)) (node (lf 137453853360330) (lf 74770817384456) (lf 137453853360330) (lf 137453853360330)) (lf 3162371)) (node (node (lf 1679493) (lf 109955994943512) (lf 1679493) (lf 1679493)) (node (lf 4228309023) (lf 1135017065582428232) (lf 4228309023) (lf 4228309023)) (node (lf 108807751488355205487820872) (lf 7674584203072756809742) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3244349)) (node (node (lf 15369347237) (lf 100059182383134) (lf 15369347237) (lf 15369347237)) (node (lf 5302231115) (lf 1004410478573158414) (lf 5302231115) (lf 5302231115)) (node (lf 110620845065368920025317422) (lf 1044925280483246116) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 13086425104)) (node (node (lf 15906218155) (lf 954876376337989672) (lf 15906218155) (lf 15906218155)) (node (lf 131955422773452) (lf 1062965521945559082) (lf 131955422773452) (lf 131955422773452)) (node (lf 16712114389) (lf 8781695110963702595632) (lf 16712114389) (lf 16712114389)) (lf 138549404860462))) (node (node (node (lf 4630814725) (lf 112155286683664) (lf 4630814725) (lf 4630814725)) (node (lf 9076653869361651925158) (lf 837769592691966006) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1876163) (lf 7010510420318724866056) (lf 1876163) (lf 1876163)) (lf 3522833)) (node (node (lf 26939175854089) (lf 6442827800) (lf 26939175854089) (lf 26939175854089)) (node (lf 97926681115941660810297348) (lf 9298276018015710412876) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1117024664621465800) (lf 828740400788733966) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3457359)) (node (node (lf 31338833174565) (lf 1135017065582231582) (lf 31338833174565) (lf 31338833174565)) (node (lf 1062963875027697860) (lf 129757338238996) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 7584211025) (lf 8560118003799113007142) (lf 7584211025) (lf 7584211025)) (lf 136352529055760)) (node (node (lf 34637770743847) (lf 927836086473179180) (lf 34637770743847) (lf 34637770743847)) (node (lf 134154714497220) (lf 1062972119417978928) (lf 134154714497220) (lf 134154714497220)) (node (lf 66528306077753) (lf 936856480001851452) (lf 66528306077753) (lf 66528306077753)) (lf 1135017068199903304))) (node (node (node (lf 10134610055) (lf 109957605818384) (lf 10134610055) (lf 10134610055)) (node (lf 1531963) (lf 9298276005921082507318) (lf 1531963) (lf 1531963)) (node (lf 7047258181) (lf 8560081958509419560968) (lf 7047258181) (lf 7047258181)) (lf 3178789)) (node (node (lf 1243039678253408260) (lf 954875276826345496) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 13490512007) (lf 1135043453861691488) (lf 13490512007) (lf 13490512007)) (node (lf 9224444023324234301610) (lf 114354578489364) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3178857)) (node (node (lf 57728186064937) (lf 837764092583575592) (lf 57728186064937) (lf 57728186064937)) (node (lf 8781650092566125297806) (lf 1062965521542905892) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507191877809) (lf 9002803834970951778346) (lf 132507191877809) (lf 132507191877809)) (lf 112163272884254)) (node (node (lf 62125695688721) (lf 9298059827641410191404) (lf 62125695688721) (lf 62125695688721)) (node (lf 1827015) (lf 122608700391484) (lf 1827015) (lf 1827015)) (lf 16980599027) (lf 1117009268907638868))) (node (node (node (lf 109960357789828) (lf 1135023662652096528) (lf 109960357789828) (lf 109960357789828)) (node (lf 137451504287914) (lf 1135009369001033786) (lf 137451504287914) (lf 137451504287914)) (node (lf 16443547813) (lf 7674701293364533772296) (lf 16443547813) (lf 16443547813)) (lf 3457327)) (node (node (lf 10551816850382935736334) (lf 3087335454) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 128107132035269) (lf 936823494854443016) (lf 128107132035269) (lf 128107132035269)) (node (lf 132507057823949) (lf 8707628904894762926116) (lf 132507057823949) (lf 132507057823949)) (lf 3195253)) (node (node (lf 1417261) (lf 100062001020968) (lf 1417261) (lf 1417261)) (node (lf 44535388905489) (lf 1099000915765919782) (lf 44535388905489) (lf 44535388905489)) (node (lf 16846315699) (lf 8707908131370195288106) (lf 16846315699) (lf 16846315699)) (lf 138549404860456)) (node (node (lf 12550856883) (lf 9298276000423524368428) (lf 12550856883) (lf 12550856883)) (node (lf 14564368585) (lf 1099000917376532542) (lf 14564368585) (lf 14564368585)) (lf 139105000128748) (lf 116553869885456)))) (node (node (node (node (lf 1597575) (lf 6442778640) (lf 1597575) (lf 1597575)) (node (lf 105015777091763) (lf 1080977167783411758) (lf 105015777091763) (lf 105015777091763)) (node (lf 6241820749) (lf 6493992579054663139336) (lf 6241820749) (lf 6241820749)) (lf 3252619)) (node (node (lf 43431850270727) (lf 131948911853592) (lf 43431850270727) (lf 43431850270727)) (node (lf 12819308721) (lf 927853679867445324) (lf 12819308721) (lf 12819308721)) (node (lf 108807751488355205487591464) (lf 747675607495917582) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3547567)) (node (node (lf 88858040197222780681601030) (lf 131948911902750) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13893197963) (lf 1071979316391034894) (lf 13893197963) (lf 13893197963)) (node (lf 131957436268774) (lf 8707718976887310499876) (lf 131957436268774) (lf 131957436268774)) (lf 10939121680)) (node (node (lf 15906218149) (lf 1135020364117164072) (lf 15906218149) (lf 15906218149)) (node (lf 1745107) (lf 1098994318964588586) (lf 1745107) (lf 1745107)) (node (lf 2023543) (lf 8707718984583891894322) (lf 2023543) (lf 2023543)) (lf 900827140340645946))) (node (node (node (lf 1351813) (lf 136347495284752) (lf 1351813) (lf 1351813)) (node (lf 1515577) (lf 9298059833138968330294) (lf 1515577) (lf 1515577)) (node (lf 1892547) (lf 8781397851398063046664) (lf 1892547) (lf 1892547)) (lf 3293461)) (node (node (lf 1225005488064806920) (lf 1080963973643681816) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 112713432342661) (lf 1135020364117311566) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315742763) (lf 936826793187835918) (lf 7315742763) (lf 7315742763)) (lf 3424599)) (node (node (lf 26940786663433) (lf 113256140750878) (lf 26940786663433) (lf 26940786663433)) (node (lf 61028197556295) (lf 950356289404665892) (lf 61028197556295) (lf 61028197556295)) (node (lf 62129722695729) (lf 936839987327369254) (lf 62129722695729) (lf 62129722695729)) (lf 102265520603160)) (node (node (lf 61027123585067) (lf 819749696624312364) (lf 61027123585067) (lf 61027123585067)) (node (lf 974919) (lf 1004407182454145074) (lf 974919) (lf 974919)) (node (lf 136905641238745) (lf 1044949469739221052) (lf 136905641238745) (lf 136905641238745)) (lf 954875284275494988))) (node (node (node (lf 13356032135) (lf 927853678659469328) (lf 13356032135) (lf 13356032135)) (node (lf 33539064422427) (lf 9298059835337991585850) (lf 33539064422427) (lf 33539064422427)) (node (lf 7315693605) (lf 7674647250169005228040) (lf 7315693605) (lf 7315693605)) (lf 3309861)) (node (node (lf 3691241495) (lf 113256140750872) (lf 3691241495) (lf 3691241495)) (node (lf 1646665) (lf 950349690455752712) (lf 1646665) (lf 1646665)) (node (lf 110016824881924623630630988) (lf 6789149506826970382372) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3309929)) (node (node (lf 32438747504683) (lf 1135001672419213352) (lf 32438747504683) (lf 32438747504683)) (node (lf 44535523156041) (lf 950352991003951142) (lf 44535523156041) (lf 44535523156041)) (node (lf 132506789224625) (lf 8560118005998136262698) (lf 132506789224625) (lf 132506789224625)) (lf 131954482479134)) (node (node (lf 11216124826914795126824) (lf 8855364991469339918380) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1630359) (lf 127558314950716) (lf 1630359) (lf 1630359)) (lf 16846250171) (lf 131954482479200))) (node (node (node (lf 2885804043) (lf 1117024657037197328) (lf 2885804043) (lf 2885804043)) (node (lf 173731159187514) (lf 7600977402648716738632) (lf 173731159187514) (lf 173731159187514)) (node (lf 7047274535) (lf 7674728314962298044424) (lf 7047274535) (lf 7047274535)) (lf 3162419)) (node (node (lf 417827) (lf 113254932480030) (lf 417827) (lf 417827)) (node (lf 128106595131529) (lf 1062965519663857672) (lf 128106595131529) (lf 128106595131529)) (node (lf 132507057627309) (lf 7674638258362913259556) (lf 132507057627309) (lf 132507057627309)) (lf 3252619)) (node (node (lf 33538124898341) (lf 1135009369000722472) (lf 33538124898341) (lf 33538124898341)) (node (lf 62128917192777) (lf 950360687853895722) (lf 62128917192777) (lf 62128917192777)) (node (lf 13724918087124272316500) (lf 828759092486406192) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 954870334929666092)) (node (node (lf 133603213631667) (lf 1080963973643681838) (lf 133603213631667) (lf 133603213631667)) (node (lf 761939) (lf 1071979320820219984) (lf 761939) (lf 761939)) (lf 1720442135784570942) (lf 138546786795536))))) (node (node (node (node (node (lf 155655) (lf 109955994861584) (lf 155655) (lf 155655)) (node (lf 16443187365) (lf 1135009369000722478) (lf 16443187365) (lf 16443187365)) (node (lf 1007643) (lf 1099008066416705644) (lf 1007643) (lf 1007643)) (lf 991329)) (node (node (lf 1663115) (lf 109955994861592) (lf 1663115) (lf 1663115)) (node (lf 34638576148511) (lf 927851480844189768) (lf 34638576148511) (lf 34638576148511)) (node (lf 15638257831) (lf 8781695088973470040072) (lf 15638257831) (lf 15638257831)) (lf 3506487)) (node (node (lf 1351717) (lf 94561087356958) (lf 1351717) (lf 1351717)) (node (lf 8560262142083443769540) (lf 950352989393338382) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9298240007368015970476) (lf 7010591500505180471332) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3359103)) (node (node (lf 59927477755949) (lf 1117002666804314152) (lf 59927477755949) (lf 59927477755949)) (node (lf 114912858317001) (lf 1004407181917274154) (lf 114912858317001) (lf 114912858317001)) (node (lf 16980549875) (lf 936845484885508144) (lf 16980549875) (lf 16980549875)) (lf 109964249595950))) (node (node (node (lf 7158066364012550996100) (lf 94564442800144) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 105015642841255) (lf 1135023662652096558) (lf 105015642841255) (lf 105015642841255)) (node (lf 876645) (lf 8560027915313891016712) (lf 876645) (lf 876645)) (lf 3383707)) (node (node (lf 81605370723237347941498886) (lf 900814488306286616) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 565315) (lf 9150539935839179931724) (lf 565315) (lf 565315)) (node (lf 136905372803301) (lf 8707628892800135020558) (lf 136905372803301) (lf 136905372803301)) (lf 3342661)) (node (node (lf 127005875298439) (lf 1080963973643681822) (lf 127005875298439) (lf 127005875298439)) (node (lf 12249124504285802504260) (lf 122607358050324) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 1974385) (lf 765703200144965670) (lf 1974385) (lf 1974385)) (lf 113262784528400)) (node (node (lf 61026184060971) (lf 136347495694376) (lf 61026184060971) (lf 61026184060971)) (node (lf 64327672045589) (lf 122607358148656) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130791) (lf 1071957873766400056) (lf 16712130791) (lf 16712130791)) (lf 107214866743354))) (node (node (node (lf 2617319431) (lf 1135007169977434128) (lf 2617319431) (lf 2617319431)) (node (lf 1405189058262908968) (lf 9298086854736732602422) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 1990851) (lf 7674611221371986198536) (lf 1990851) (lf 1990851)) (lf 3490073)) (node (node (lf 1204243) (lf 1080966172666970136) (lf 1204243) (lf 1204243)) (node (lf 8412634141899923931268) (lf 1117009263874277460) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906726091) (lf 8781505941087655018510) (lf 15906726091) (lf 15906726091)) (lf 3375457)) (node (node (lf 31339370061861) (lf 131948912312350) (lf 31339370061861) (lf 31339370061861)) (node (lf 131405666967755) (lf 116009483075620) (lf 131405666967755) (lf 131405666967755)) (node (lf 7584161841) (lf 8781695105466144456742) (lf 7584161841) (lf 7584161841)) (lf 131954482479128)) (node (node (lf 61027123585039) (lf 8855274919476792344620) (lf 61027123585039) (lf 61027123585039)) (node (lf 1827033) (lf 1004407182856798264) (lf 1827033) (lf 1827033)) (node (lf 1121531563521802424) (lf 1099005860212703292) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 113262784675918))) (node (node (node (lf 40134926016521) (lf 113256140750864) (lf 40134926016521) (lf 40134926016521)) (node (lf 105015911276715) (lf 9298086856935755857978) (lf 105015911276715) (lf 105015911276715)) (node (lf 16443580645) (lf 855758700152324104) (lf 16443580645) (lf 16443580645)) (lf 3309863)) (node (node (lf 10330573011789929414664) (lf 1135023662652096536) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 99135164195684672269221896) (lf 950356287525617672) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 110016824881924623227781164) (lf 8781397866791225835556) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (lf 3260781)) (node (node (lf 102815948431499) (lf 113254932529192) (lf 102815948431499) (lf 102815948431499)) (node (lf 62127843434569) (lf 122606687060006) (lf 62127843434569) (lf 62127843434569)) (node (lf 1085497268139327664) (lf 882798990016872490) (lf 1085497268139327664) (lf 1085497268139327664)) (lf 107213926793256)) (node (node (lf 16174686381) (lf 9150539918246993887276) (lf 16174686381) (lf 16174686381)) (node (lf 5973385289) (lf 134154579509308) (lf 5973385289) (lf 5973385289)) (lf 8389566525) (lf 1135039058432458864)))) (node (node (node (node (lf 1138821) (lf 3087335440) (lf 1138821) (lf 1138821)) (node (lf 16376021156) (lf 1080973869248479278) (lf 16376021156) (lf 16376021156)) (node (lf 1728715) (lf 7010402333927667777544) (lf 1728715) (lf 1728715)) (lf 8389533793)) (node (node (lf 1417355) (lf 138546786844696) (lf 1417355) (lf 1417355)) (node (lf 4228341791) (lf 9150539933640156676168) (lf 4228341791) (lf 4228341791)) (node (lf 15503777959) (lf 6272631653468280750094) (lf 15503777959) (lf 15503777959)) (lf 3391803)) (node (node (lf 10773348921001831055364) (lf 1080958476085461022) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8560262142083443769480) (lf 116008006680590) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7584211023) (lf 855774093315112996) (lf 7584211023) (lf 7584211023)) (lf 3539327)) (node (node (lf 130304007577771) (lf 1080976068271767592) (lf 130304007577771) (lf 130304007577771)) (node (lf 1080978823360118984) (lf 1004417077522071594) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 16980582645) (lf 1098975073886765104) (lf 16980582645) (lf 16980582645)) (lf 13087014958))) (node (node (node (lf 4630585349) (lf 100059182383120) (lf 4630585349) (lf 4630585349)) (node (lf 135801968418983) (lf 1117024657037197358) (lf 135801968418983) (lf 135801968418983)) (node (lf 1892581) (lf 6494001586253917896712) (lf 1892581) (lf 1892581)) (lf 3162383)) (node (node (lf 13825597578) (lf 1116987273641295896) (lf 13825597578) (lf 13825597578)) (node (lf 1613893) (lf 1135019264605683788) (lf 1613893) (lf 1613893)) (node (lf 1117024664621465828) (lf 8707655914397899292686) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3457357)) (node (node (lf 1035927981061849222) (lf 918844280247222302) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14027432133) (lf 122609505796116) (lf 14027432133) (lf 14027432133)) (node (lf 62129856946225) (lf 8560081975002093977638) (lf 62129856946225) (lf 62129856946225)) (lf 13087014928)) (node (node (lf 34637904994319) (lf 1135043453861691432) (lf 34637904994319) (lf 34637904994319)) (node (lf 1098997070630109380) (lf 1004417077924724784) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2039929) (lf 1044939574134423612) (lf 2039929) (lf 2039929)) (lf 927851487487967304))) (node (node (node (lf 10134560903) (lf 918844280247222288) (lf 10134560903) (lf 10134560903)) (node (lf 16711622839) (lf 1135007169977778230) (lf 16711622839) (lf 16711622839)) (node (lf 1876069) (lf 792708305234821128) (lf 1876069) (lf 1876069)) (lf 3473695)) (node (node (lf 1243006692703223812) (lf 109957605818392) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 5302198343) (lf 9298276022413756923988) (lf 5302198343) (lf 5302198343)) (node (lf 16040943787) (lf 91263491948564) (lf 16040943787) (lf 16040943787)) (lf 3490145)) (node (node (lf 57728185999397) (lf 1135039055815114782) (lf 57728185999397) (lf 57728185999397)) (node (lf 131405532684431) (lf 950373881590972452) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507192107185) (lf 7674638261661448142890) (lf 132507192107185) (lf 132507192107185)) (lf 138551552344088)) (node (node (lf 26941189365801) (lf 900814489917128748) (lf 26941189365801) (lf 26941189365801)) (node (lf 1728711) (lf 116011227922492) (lf 1728711) (lf 1728711)) (node (lf 2056315) (lf 9003074085033454960744) (lf 2056315) (lf 2056315)) (lf 116561319559252))) (node (node (node (lf 79791760605869319544422404) (lf 116554675683344) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 104466155454634) (lf 9298113878533520130106) (lf 104466155454634) (lf 104466155454634)) (node (lf 15906676933) (lf 1062924286098374664) (lf 15906676933) (lf 15906676933)) (lf 3244331)) (node (node (lf 1288063580369010710) (lf 1117024657037197336) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 128107132035271) (lf 116007604027400) (lf 128107132035271) (lf 128107132035271)) (node (lf 139104127639757) (lf 7010528450110397169700) (lf 139104127639757) (lf 139104127639757)) (lf 3342703)) (node (node (lf 1053936882281627786) (lf 136347495284776) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 62127843434513) (lf 1044957720237375526) (lf 62127843434513) (lf 62127843434513)) (node (lf 16846332147) (lf 1071950177185005610) (lf 16846332147) (lf 16846332147)) (lf 13087014952)) (node (node (lf 11289920815357227327522) (lf 1135001672419639340) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 8120967257) (lf 1062965523287736382) (lf 8120967257) (lf 8120967257)) (lf 139105000128748) (lf 94560952975376)))) (node (node (node (node (lf 1138823) (lf 112155286634512) (lf 1138823) (lf 1138823)) (node (lf 34638441930791) (lf 1080976068271767598) (lf 34638441930791) (lf 34638441930791)) (node (lf 6510321749) (lf 936823494652624904) (lf 6510321749) (lf 6510321749)) (lf 3187075)) (node (node (lf 1679533) (lf 112155286634520) (lf 1679533) (lf 1679533)) (node (lf 4228243487) (lf 9150666034429723279432) (lf 4228243487) (lf 4228243487)) (node (lf 108807751488355205487820840) (lf 8707601871202370748430) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3277117)) (node (node (lf 1026915284114751620) (lf 102258474074142) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13893214411) (lf 1004417075643023374) (lf 13893214411) (lf 13893214411)) (node (lf 132507192090831) (lf 1062939679261163556) (lf 132507192090831) (lf 132507192090831)) (lf 13086474256)) (node (node (lf 11879686309) (lf 113256140750888) (lf 11879686309) (lf 11879686309)) (node (lf 131955422773448) (lf 1062972119015325738) (lf 131955422773448) (lf 131955422773448)) (node (lf 16980549861) (lf 8781713125362212110384) (lf 16980549861) (lf 16980549861)) (lf 138551552344110))) (node (node (node (lf 1122437) (lf 113254932529168) (lf 1122437) (lf 1122437)) (node (lf 9076653869361651925142) (lf 8855274924974350483510) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1876131) (lf 7674593206973476683784) (lf 1876131) (lf 1876131)) (lf 3178773)) (node (node (lf 44531361898505) (lf 131948911902744) (lf 44531361898505) (lf 44531361898505)) (node (lf 97926681115943859833552900) (lf 9150539936938691559502) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1117024664621449416) (lf 7674674275065304383502) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3244369)) (node (node (lf 22542605918217) (lf 954875276826345502) (lf 22542605918217) (lf 22542605918217)) (node (lf 1695823) (lf 1004393987374891044) (lf 1695823) (lf 1695823)) (node (lf 7584210993) (lf 8707691956389057855526) (lf 7584210993) (lf 7584210993)) (lf 138549404860432)) (node (node (lf 25841409253391) (lf 94564442816556) (lf 25841409253391) (lf 25841409253391)) (node (lf 729159) (lf 1071979318672736304) (lf 729159) (lf 729159)) (node (lf 8121032761) (lf 1044942872669356092) (lf 8121032761) (lf 8121032761)) (lf 1135017070347386952))) (node (node (node (lf 11208351879) (lf 1080973869248479248) (lf 11208351879) (lf 11208351879)) (node (lf 34638710399027) (lf 900822186498523194) (lf 34638710399027) (lf 34638710399027)) (node (lf 7047258149) (lf 8707655911099364409352) (lf 7047258149) (lf 7047258149)) (lf 3195173)) (node (node (lf 1237015) (lf 112156629106712) (lf 1237015) (lf 1237015)) (node (lf 15503843527) (lf 9298276037806919712880) (lf 15503843527) (lf 15503843527)) (node (lf 1941613) (lf 129749620326420) (lf 1941613) (lf 1941613)) (lf 3211625)) (node (node (lf 57727649128457) (lf 94564442800168) (lf 57727649128457) (lf 57727649128457)) (node (lf 8781650092566125265038) (lf 1062972118612672548) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507057856721) (lf 8707664936990316838954) (lf 132507057856721) (lf 132507057856721)) (lf 113262784528414)) (node (node (lf 26941055115281) (lf 918828888426643500) (lf 26941055115281) (lf 26941055115281)) (node (lf 2023647) (lf 116012436029500) (lf 2023647) (lf 2023647)) (lf 16980599019) (lf 1135023665269669972))) (node (node (node (lf 13422895238) (lf 131948912312336) (lf 13422895238) (lf 13422895238)) (node (lf 68723570860077) (lf 9150666026733141884986) (lf 68723570860077) (lf 68723570860077)) (node (lf 15369543845) (lf 8560145008904202862600) (lf 15369543845) (lf 15369543845)) (lf 3178801)) (node (node (lf 303139) (lf 100059182333982) (lf 303139) (lf 303139)) (node (lf 114912455598217) (lf 950373879711924232) (lf 114912455598217) (lf 114912455598217)) (node (lf 132507057823917) (lf 6789194542823244169252) (lf 132507057823917) (lf 132507057823917)) (lf 3228021)) (node (node (lf 26941055131685) (lf 1135007169977434152) (lf 26941055131685) (lf 26941055131685)) (node (lf 62128917192781) (lf 950356289807319082) (lf 62128917192781) (lf 62128917192781)) (node (lf 9224480056519836713138) (lf 9003056036550084984874) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 138551552344104)) (node (node (lf 12282388627) (lf 837769590141796398) (lf 12282388627) (lf 12282388627)) (node (lf 16711885013) (lf 1004417079266902084) (lf 16711885013) (lf 16711885013)) (lf 16980541676) (lf 6442647568)))) (node (node (node (node (lf 1204363) (lf 131948911853584) (lf 1204363) (lf 1204363)) (node (lf 101717107957927) (lf 1117005965339246638) (lf 101717107957927) (lf 101717107957927)) (node (lf 8389369941) (lf 6789140484234552836104) (lf 8389369941) (lf 8389369941)) (lf 3285391)) (node (node (lf 25840603766799) (lf 136347495235608) (lf 25840603766799) (lf 25840603766799)) (node (lf 1564857) (lf 8855365009061525962828) (lf 1564857) (lf 1564857)) (node (lf 108807751488355205353373736) (lf 6494019603950962294798) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3195205)) (node (node (lf 88859811120685952419553314) (lf 136347495284766) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 8634004080183119200394) (lf 116009482878996) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1080995317913796814) (lf 8781505953182282924068) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 13086605328)) (node (node (lf 1062946280693907620) (lf 116554675683368) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1728707) (lf 1004400585250062384) (lf 1728707) (lf 1728707)) (node (lf 991351) (lf 855785088431390776) (lf 991351) (lf 991351)) (lf 918841538850160698))) (node (node (node (lf 1613957) (lf 138546786975760) (lf 1613957) (lf 1613957)) (node (lf 31339772715033) (lf 7822338321638029361206) (lf 31339772715033) (lf 31339772715033)) (node (lf 1892515) (lf 6494019600652427411464) (lf 1892515) (lf 1892515)) (lf 3326229)) (node (node (lf 1225023080250851336) (lf 1135007169977434136) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 117111478853765) (lf 9150666037728258162766) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449960491) (lf 1044913185855340558) (lf 7449960491) (lf 7449960491)) (lf 3539287)) (node (node (lf 57727649128487) (lf 1117005965339246622) (lf 57727649128487) (lf 57727649128487)) (node (lf 12322785372643846045710) (lf 1004399484933111844) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 7584194641) (lf 1044926379994873894) (lf 7584194641) (lf 7584194641)) (lf 107214866432024)) (node (node (lf 61026049810447) (lf 8855256905078282829868) (lf 61026049810447) (lf 61026049810447)) (node (lf 581655) (lf 1044957721042681906) (lf 581655) (lf 581655)) (node (lf 136905641238713) (lf 1062963868517138492) (lf 136905641238713) (lf 136905641238713)) (lf 112161125564492))) (node (node (node (lf 7305658333200028598407) (lf 112156629106704) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 67624059232299) (lf 7822338323837052616762) (lf 67624059232299) (lf 67624059232299)) (node (lf 7852564549) (lf 828737102253850632) (lf 7852564549) (lf 7852564549)) (lf 3326245)) (node (node (lf 12282159251) (lf 1117005965339246616) (lf 12282159251) (lf 12282159251)) (node (lf 57729796874309) (lf 1004392885984198664) (lf 57729796874309) (lf 57729796874309)) (node (lf 110016824881924623630630956) (lf 747687702123823140) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3342697)) (node (node (lf 90067113590792198824411146) (lf 100059182383144) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 53331750412365) (lf 1004396186532397094) (lf 53331750412365) (lf 53331750412365)) (node (lf 1085498367919587536) (lf 8707691958588081111082) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 136352529055774)) (node (node (lf 91882494582086001678942224) (lf 9150512896649229615148) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 2023575) (lf 129756532932668) (lf 2023575) (lf 2023575)) (lf 1135045111048913082) (lf 136352529055840))) (node (node (node (lf 2885902347) (lf 1135039055815114768) (lf 2885902347) (lf 2885902347)) (node (lf 1423205656064114732) (lf 918844281589432392) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 7449927719) (lf 8560226073697495678984) (lf 7449927719) (lf 7449927719)) (lf 3227955)) (node (node (lf 1351843) (lf 6442778654) (lf 1351843) (lf 1351843)) (node (lf 128107668971721) (lf 1062972116733624328) (lf 128107668971721) (lf 128107668971721)) (node (lf 139104127590573) (lf 8560081973902582349860) (lf 139104127590573) (lf 139104127590573)) (lf 3449251)) (node (node (lf 59926403964965) (lf 918844280247222312) (lf 59926403964965) (lf 59926403964965)) (node (lf 53331750363153) (lf 1004403883382341674) (lf 53331750363153) (lf 53331750363153)) (node (lf 13724936101522781798484) (lf 8560118009296671146032) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 94568939520044)) (node (node (lf 8929061901273685835922) (lf 1135007169977434158) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 761931) (lf 1062977070374420584) (lf 761931) (lf 761931)) (lf 1024121) (lf 2684600336))))))
set_option maxRecDepth 524288 in
private def p24975 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xccc16540d181fe03440ba8e0d01a207c462984711902061c63540d198d6386464280d1022e00a40208c7d182e179c0f946158e0219f20f9c3a908be318430a8621019207ca30ac56b03e7080462e411781a231846358e19190a07c462980ff182e185464085eb0bee15041008c5d01fa15ac06486e90c2e19f40f9825b188e1bcc0c881168de711ac08a856713e518862bf80d30c421bea374ce19190a31ac30a8c810bd6116460b86e10de615fc1d283a918fa0aa423b82cb0642386a30acc1701a231846358e19190a03fc23881170326080462386e918ba03ec12d856b019207cc30a867f0dfa19ba717c2a90595386e70c8c8518d632042f5845903e2314c27284e70972149c29e8dd718fe1bde240851c8d4712042584627890212ba312c6a30c3b1bb437c40d1982e31ac01e8e1b033a38646428c810bd6045422c8191188e12f407d86e915ea03441d283a9074e31f415482cb0642139437086170cd618540b1825904ba097c040807d08121b0436186270c4a18c432580bf01e22002068c1f118a631ac01e8e1b033a38646428c810bd6045422c8191188e12f407d86e91c5e055409d8c7f186e38c426f86e10dca185c30e866b0c721bdc0b185810006002412180d09c63121c70c8c8518d632042f58459097a03ec07f8527095e16bc2c086f30c2e19ac0b1807d1bfa3042717ce19190a31ac64085eb08b212f40f88c531c5e149c29e8dd718fe120425785af0b021bdc30e8695050138be26f81dd1c5a1b8a70dc1f118a603fc08b846b08e231fc640853d02aa159c4ac4e1998d638640c88e1a9c5b1c0c33c4e2b9906304404485229c5304ac713c48718fd386e70c847501fe045c1038205001e305c6308c5d01fa389c13c86910c2e389433e8c37042a386a713c0ff04aa05aa70cc47501fe38343748c4701f631ac70c86151c4719ac30b869104f13866623825b1c311ba662381f118a612dc0d286e900ae3042374cc4703e2314c07f84b7034e04b42458c828c47188c3744e218e021982332c61d0cc9387e26284c7082918560ba86148c6f198438086768c3311340138127089a009c2d680e1047518560b084bd033a32022bec7030cd907c60cb80ff1c1a305c23a8c85032e07c4701846b0616186431b8c6118fe16d4227842f1c0e311c7138c7d00660a9c07f812b025a010c02b8c1100fa387c7118c75044e3174064856b001615f471086149c0f03fc7128117085e10c47034e27832e03fc07d80fd188e31747128117085e10c409581f502d93896006800f025a10e40b74e2384b231aa70fc1971c0631f437a8c850c6e318407f803d022e11ac2388c7f190216d470f8c6a9c431c043794e1f982e0ea422f85eb0b021bdc30e869504f93876264816e9c3703240f64e19840a317270bc4750c3d383e70586909bbb03fc08b41f183e2321437ac4750c7b065c30fc0ff1c190ade07f84c91bb907c661b819701fe18f40f88e0f18fd07c663585e7032e18dc63085b508a6305c0a1847d03e2126c16e86190b021be430f86a3092e0adc37a4e158552010423b82c68deb065c37a853b19011bd629384710a0a130c2988c82856f305c19086f518fa0a9c01982b68deb14ec1998c808c330e941d48c7d09bb0aa40208477059107c60cb863718c216d4229821718ea07c462e8c1701fe1b5c30c86e30dea16042bd83a5075210b463e82a9008211dc165832118d60ccc64084e509ba06042948c471906021436dc2670a4518f661b81970c6e31847018c7d08be384c63f85b518c2050c23e81e90a4e125c36d861f0d1a091a310c6210c79384e0cb8e1181fe383e2358e0d807a045a705c7010cd507c607c8c17032e18dc63080c90ad608540f8867d0c2e1bcc7018c7d08be0ea42d9857c9c1303f4003804303e2084c0974e07825a005c0b74e0587ea0eca350c6fd0d4118de07f8e0318fa38140078029182e08041038c5d190a31ac07e80c90ad60ea406986370c2e19f40f9825504b605ac6234e059c0631f407f81170402081c218844f08e2305c62e8c8518d6320406483a901fa15ac2f5857f0de6185c33e81f304aa096c0b68c469c0703fc0208477022d38063728dff8dfa19626fec05702592a2622e8031022129f6269808d02e1142e267816e8a0f141c218850a86cf03ec02481b7024102c63848648815f02bc00b80b086bb29f46fe836706e60d744344a7d94fa0d9c42b836110a129f653e8a8106c62a2253ec37b06de29f26fec38106ea0da454f436790ba21841b3884e98f7011c23e812098970f1c1e2808d0829311622685190a09304e04484c902e5303e6078c45182606ec6254c45838e06f46054c0f988a303c0df8c7a9bf7122c2618524896f30dc62981a1188d12d625b842f096937b609f8133184d0be62108dec85d70be417583e09bf313440b743118bba176c226430b86220f241854df7899a132c20a4df58636105426583589be71b2424fc7050d75127624f8425093937c618e83589bdf10841688317070e0d4a6f6c2d106ad37ae18b83349bd330bc626814318a9148e26781728a43148c21c85209bcf03a46f2c6490e1219026f1c6510da21c326f0c16f09a2134c20a4ddf897a137a6eec117001e05ba6edc4f109fe11326ecc0dd01dd375e6418c810a5e314a6eac0870829374e07d81bd04b205826e8c0f70219) (q (ReplayFast.packedGroup 6 0x95463581831c66097233ec4871c61097600c8c6101a230940638c53028e097208fc48b0a39031e150811f01a23094635817d188e047c063810501a230940428c6b03121bca08fc11f03ea047c12a867d18d638cc12e467d8032318408280d1184a04d40a78e29186d1306262821e859713240b6411f98ea031c00c8c61020a034461282cb026a053c2608c3718fe311c32c8c11037631ac08f825913650b2e63a80c7020a0b2c6238c6b023e09644aa42cb818e041416544c1818e0064630810501a2309409a816d186e10e4260411f81a2047c612466d8ab2119424384ae898305ac00b812c82cb04141138487025504be25f8164822312fc0df807d02c5031e0638c370222015c0c68c4702ea31ac097825d0caa1c043358105025a04a42458227098119662438dfc825f0064630810501a230940a78e27025904460638c37031a311c6088111037606fc32c8c7482230634623807d018e30dc0ba80d1184a03dc6358111025e097432a87010cd6058c25f86599906122c60b425d81a2309407b825c825f05d40688c2501ee31d412c815f0cde1bf432c810b08ba066c6404111803231840688c2518d6031c61b8111031a311c0ba810501ee053c63f8487182e31d412c815f0cde19ac37e87010cb21a44097827b006a066c63e8c81055211a42f5867d0899031e0c68c470032318415080c6885301240db80f70cda04842128429021609b437c466d81ee198433187010e061954336810b084e1be2063c0d1184a04d40ba80f718ea085c63580c70e02195412ec25d02112bde054805507c11a5e37686968d13091c32b87030d1104460c68c4702ea006463080d1184a03dc25c819b190211740888c37026a042c32a870102ca320c57b8af91bed1be603e81b702c505960dc847f1c3104460688c2518d6066c640845d097210e40c68c4702ea03dc37c81110006305c63a82591c46059260bc105044e04aa37ccc6b097205d40688c2501ee1954380866b182e059412a86f8982f196437e869518d6066c640843902ea041403e8c1100ae04c41138c7504b22bd62f4827a8df312e40688c2501ee059412c8c75044e15fa097c175003231840688c2501ee04440848457026a31fc0978c3684ff02240b741f188da17c2063c6610cd607c200cc0d1184a006464080c7031231aa063c019190203446128203190a1184063825501ee31ac2f5825d04fd09b6705865480330064063825501a2309407b826d18d6311c101817d182e321401884611c660442352c6c50d49006600c819b020a1be4264808502dd1bee71086548df3031c00c829d04e5139607b811084ff044432c86fd0d2a09fa10fc32d082908761958414818f006408280d1184a31ac063811f82fa06246238c81010a132434140c781a230941018c8508c2305c0188c6b0032041407b81110caa1c04330866b023e031c0ff8213043a087c63a8c3703e2311c0c682cb810a05aa0f8c1b504b205840af8429000a0492063c0d1184a03dc23080310222196c376863b020a031c069801f15ee2be416581f1188d0b2e0c6868314fa07ca0f8c3a918fa034461280f708c200c408886590dfa1b940f8846908de31fc64085eb0a76377a0f8c3a918fa0e94012801101a2309423082cb03e20c8464085eb097a139236dc48308991a0e0c681708ad314a471d411f8032305c6358203190a15a40688c2501ee118401881110cb61bb437c86590dfa1b9408f85b118fd168616a80268ad315a40688c2501ee118401881110cb61bb437c85a0823f15a421d843301a23094230811f095e16bc2d0c5e70af5047e0688c2508c2149c2a98559190632042f58e3a80970a9c1d482b48033314c0688c25003204cc61b821f020a052c714401998a60064635811f0cb21bf434a80d1184a060c71a40198096087c0828019087604aa00cc105043e07fc00c81288aff041421c8441026200640ff44c1990631d425f8dd2885b195c71681dc874f041400b801f026210ec0ff404b98a6041461b804b035612dc0d681a91822320c63a80890db5012e629804b0e021954635811f81a230940c1811f0406321212ec0d1184a00c460b411f81ee1184085404b986e314c11e81eb020a034461280f70cc219ac1018c1718d6321401881830212196437e86e51c721bec6238e3704be096412e8e3d0bce034461280f70062042432d86ed0df2118457a8e3f02c610a421684c1023e04842bd857f009616841d3821908121a0c38286c29c7f0344612846101ee0014090842b08fa15fc63f83a908ca31f401f81f09c7b0344612846118a6060c64085eb0a82377a37dc0d1184a03dc6298c6b030600c408486590dfa1b942308e3f099e132437d8e3c9c7f02140b94e3d9902320c6eb8e3b8976137a71cc0d1184a03dc6298183182e00c408486590dfa1a5471a4e378cd619840b0815f085200140904e3584aa09e2719c6590dfa1a5413c42eb87ea0f82097c4870202034461280f715ee2be4088844f08ba11842318c81190a31f42b882a9089a13b425784b10b720bac116805b025d173602e812e8b8b17141e585cc8db31bf436c4e3180ae04c270dc4810986152c28e4e1981f619843358121000a058a62ec54119011bee2f58c808de7387464046e98362077233ec5711909185e299849683e7134420a41f1874a0ea463e81178552) (ReplayFast.packedGroup 6 0xa3c72546b3807e0b1a073c0d90142039c32286b29d03020c04c4e7f871639a273ec58f0b8939ee35a864e9cf3391c20a4e77988a0c3273ac4730bed39ce2d581f90aed39666ea80989c4b0c6c28b835081bf037c71246b38c9a1acc72c4e718b1a17da737c0370132005c0394e6d87ea3902735cdf7069a0c7a734c2d106a5399e0518cca9ccb3814731ce470be1398623685029cab0c6420a470181c21c02718c70d0ca203ca712c1f70199382623982c69beb0c5c1a84ded9ba225540f24019803203441054de188d20b1a63dc1f5046531161ed85ca951311a4161471385a20c1a384c23f1ca91c16070805307c11c0e16083ae8e03037c01346ff8986311237ec1011c111be60818de08de3168c71846ef884237d2086c463021915a622885688597040c165468382061a0a376c0f90df11bae09e8dec8dc7051463d46df820638920f7c0f71511047607c811c81fb03f40f741ed81fa07b2090c0f90241049607c812482c703ec0b1415f81f6057a0b0c0fb02c10ace15382b2856b0a9c15a410b81ee042a1d6c39b07590eae1cd83aa821f03dc087410981ee0422005c6fd001518e637e86388c531bf4314468b8dfa1a2a34fc7030d3d1a4e38186928caf1c0c32b46c58e061b8a357c6f10d5d18ce37886328c371bfc30d46bd8e0a1af2356c7050d59102638484088d371a6c38946c38d361bba360c69b0dbd1a9e34d86a68c571b14315468d8dda1a3231dc6ed0c751afe38086ea8c5f1c0431744098d82102235ec6c308110f0e35f83c28c371af41e1400b8c36002a72fc47d024703e409146f3873a1bca33ec1010cf9044607d811084ff040c13f4dfd820237f2285c1030a1537e60818df89be310846f845238206148a161c2a905850b2615482c88aef0e842bb40cd87460332098c101026105ae081816a825b0404096412b820204aa094c10102510ed61ce83b487630e741d8431f855a0c7a162c2a905890b1e15482c686a710841a942db85560b6a0b9c10302e505b6081816c82e3040c0b8416f820605ba1aac42106a90d46210835086af10841ab435988420d620ffc10503fd305e0818c168cb3040432c4a7d820629f2703c18b1c0d397601d80708bdf163c2f785c487670fdc1d94e5b87f2163c2e385c50be2169c2558e4687670e741d94e5981da395e202833e876716541d94e5581b6389e1f880e91c4e304a729c03700e1394624184b29c9f13cc2cb85f69c9b108416883e085e70bcc1f04e4b81b203ba724ce43137d391e2eb85d508991aa637f86a89c8b13cc274844c8cff1bf433f4e438b52163c12785c685d30b3c1744e418b321b3a71fc465089938f603180e89c770a446ec469d818a18d634e8634987b321c615813918791ac638486b09c73176471bc58f0be138d62ec8dd69c67018c03388a69c3b040c70e4e318526086a348c39d0d2138162d384a10b8537a669781591bd1086e08d821a990b0e2c17c46758de219d24abc317082908d6642820d08ea0822119c23307be08d23b2c76512ad30961a580ae92bb0e74702468f8e0a1a3a4adc39b05620eaa340c7090d011d963b2860712b51c2e38586b58de21ad24acc5990be11d9e1d084148ecb255c61282530b8a1d943b386030c1225744ac85ef894217bc2ea85f09c5b16a42e345ef894e113427485d70bdd38ae1f6837f084538a602680748ca71a7432946858dfe1a12713c6cb0c8b1bfc3224e238b4e16942264dd38bb217c2324cdd30c911b460df8d8c8d9f0e741d943af873a0eba03cc6d10d9d01de03b800d00f138662c28593089938360fa826e9baf07d41384dd38e121b1a642ce0d041132062d48c7f87f212b42e54c25984a255a383c7090e0d31f6256856698eb07d411b4c618bb2317627c85f298a707d41278236988f080c1384c3785a20c3a612c58f0c06257235dc6bb0e0a192a2c1c5830b161132328c6d10ca1304e1f88422821b00d408646f387ea0ec2348c2b90761142e042850a891b123c24683e08cd7133c28e466188a616c424b45cd8202123c2e64647888a10e4028812c896f1b44323425d88ca12ba097c5bf018f119c25740198cd630dc62e825d0caa1c0400c8c6101a230940638c53028e1a44623812f190612dc4a986570e0619e433080f703ba149c0cf84c30de6048423c851c8de71bcc6088083008602a2348c6f3182219ac61b8691018e314c08280890a46320c0d68c128de719ac61b869118ba097432a87010cc2006463080d1184a031c6298147020a03dc0d584290092311c090847f19060214291466b8d22317412e86550e0219ac08280d1184a03dc3798c75044e15fc1d38c7d02e6304462381111906122c0954c7d80ae04a262ec0c718a60344612818318d5305e2648085032a05c2379c01918c2031c62980d1184a051c3798c4702ee068c12e86570e0619e40ee8c170a6e320a60bc01918c2034461280c718a6051c3798c47034605dc12e86570e0619e40ee8c5d0916031c62986f3188e068c00c8c6101a230940bb814704ba195c381867903ba149c261851c8de71bcc0428691003231840688c25018e314c0a3810502d6148c0b981750992305a609c691003231840688c25018e314c0a381050112304c0b5852302ea305e6eb842d04b9255671686568de71a440638c53020a06c40d78e2a8d23034461280c718a6))) (q (ReplayFast.packedGroup 6 0x18ac36e49d186960e524e6c60511d1272e3028876938f13ec2f949c5888214124e0c6510d0d0cae19580f4937b17fc3038a74936f05dc0c281831ad9248e0be817f1b1524564db8915052e0a344914915922a0a3c4fb49b785260a2414a891687df181453843e987de0fa24d8c0651c4d0fa61f483f311c50bbe17f82ef07c1243e242848307c10eb620b83ac921b23941f88ac68d5b1ab419248af8c0a292a38cc4670e3122b627c84fb013122ae26d82b11b9922a6303887a914f09c46fc826e914b17642f982751147065470e457d8afa19e2442c2d107160c3a15fc2bf0de520ae27c8dea90530a5414b89b0904f094464047ef8c923aaa3c2c4f906691e0e1fc84ad060d1e0612985c48eff0944716477d80c6030a3bdc29905491c6623285f68e1b0d2c1cb46cb899e05ba195ce7b068507660ec832b1d461b2c38c870d1156209c48689ed01b238d43c0470d915e1c3441589cd1c6a105c727877b01621b1c75589d91c560d6c1b6860718ba274c4ef87850f06104c72382d10a320d423bdc6071d691c663bf86cb0b52094438c88a90fde22b4442841718fe243c45388a51c5603ac14786c7016203c404f88a28e331b2c38c877d0ef626e44f247198e3220a2487c5a904a2176414c85f304e60a94274855902de312c2e54829882e084c414890f1c72271c74180b10d8e38ac4e883f91c911b2e75186cb1156209c4de877f136e27b23c0c9c50f023a0a4dbc90d01b226dc75d87818c9a19144ee477f8efe27ac3c089b984a617ba365c6cb115a1c64457c607115d1b2e36589e50e321c3630389e68d97272c41589d513721c3436584171d5627641ad8c5d09f2104c2fb83350af20abc1d586b90162181c4e046cb81b21b1c36580b10c8a27044eec76513b7090c71e49b9937227563038910937317644e68c5d0be613a44ec86c70162275414189b893b33aac1bc860713b126e606c80f3013e181c4dc49d584e6273e042816e9057181c41549cd8c0e27c24e5c9cb0e32243a340c6810c81272e71c87190e1926fe1c483548e37014472947198b1e094c2e285f7095a155c27c876500ee1c64719801906f20dfc4e647198e321c6c2f7470d81b2105c1cd8829137e271c2d185d3052a3a0c075864b0c9a02c432886bd0c361b1c3868313059a3aac2fe835b06da14341a889dc8ef31de44e548b188ea166a195c32b1162272e4f789538bfe27b2458c32b0ef3180c30389f486570cac455860311610cae4e589531d460cac4ed87790efe209c4e78065046a2714741864f0c6626dc04f8765105b074c05e477984a2105c3bc882d13aa0dfc0328e2b0d8e1b4c05886351d7e3a0c15281cd1d7a030a3bcc25105320a940e68765105a018c4ea837f1c561b4c31a80c3013e1de411a49db9396254c76289db137a273c06c8065136e3b0c75d49db882e27541bf80651c563a9c36386d3016218d406c89db13c60a941418eb293c7073475880c293b7036475d860313750cae0ec832b04a216a463f89eb0b52094463f89f293af0a5c75c432b8656272e486860312250cae195895393d2180c4f1432b81b20fe475181d907363b144a989eb13de26f4256841f0ba2168c14a832b04a6271463f85c51d0603ac1ed85790c961934328849f0d7a186c38683ab0bfa0abc19e83070716276a195c0d906560d6c1c5838d13b6275c050831501e6193c35a83410a2626da4a9c3f903b2105c4f984ad12a60d6c195825318fe17141ed8579060e0abc1d586b901623a0c4e5432b895a0fe41298c7f0b8a0f441eb83db0b4e0c1c18782a908e600ec717832b082a0c444e1c01b00e1254e256841707f23a9c7558c7f0b8a1b1c36483db0af202c424f83ab055e0c3403089531385272e30189ca9387180c4e1495381b21c2475d895293e7180c4f94ec5904e20b6301882c9d6f164c2e24eab882e108a255c4171c55098e05886c71c55076675184ab1d5618244558827139e24347628eb7137a03641c080650bc216bc1288e35138a3a0c075828f0ba6192c326864f0d1e191431980e90b1e08340f5826303b20a02762c0651d6e243406c8e39138a3a0c761c64d0c8a03a411f87649d83075404f80c29d7f03641418e4b01e603ac75ec09f1365275630189d4846b09440fa823483b31a5434581d9048d3aee1488eb9813e03ca753c23d1d4e1d92255c4ab07f2182475bc60513d931d61e683cb053231d24e4c28b01e1270648889c1139203ac1438e4a89573a8c75586091156278c413890d0c0a27b42558e43137912ae30289ed01b20e6c29385a3052a38e44e28e830ba6193432786510c3618cc38682cd0bfa143429a85370a1e276c2c785f10bee104c2eb835906a2026c1c380c30a0a0184255846f061938d614c8e349d6b244474189c89d6703cc758c09f13613abe2368ead89861132755c6010c1227ba754ce0704dd07660ec806301893a260508e8906813a9e0318e270e1203644844ea5814202fa741c0eb1d05130618c84c106693a8e75188a907e2278a751c3eb07ca22aa750c0630e113a7e353865e9d3b11bc1634e9b88e60b0a74cc6c708453a5e1688350858b00fc1624e9588e60b22749c0a101e137ae1c48dea9d2319242114e8f83fa15da23bc4771c5d3a3604880a89d1714342af4dd9850e03ac6ec4e89880a03b2743c4c30a093a162ec85f29d07) (q (ReplayFast.packedGroup 6 0x2ce4bc862902ea1084779819f16f22c9c32a8e211c163bdc5db81111616020c059805700862d840dc8ea49def10846fd8b6108522662779c97902ea06547794ef580a2009a779cbb508ba042c32d8697010a2e9c4b08bb508ba042c32f8623174e38f429184b9176e3bc629585e909bd258612a8af492bf103414188f904e207d447bc95f052e0a4c47b495f92be0a5447a48f991f20a5c4b048f991f20a344b04b27821200c4593496192c20a3c47a4ee382ea0424085803108ba066c59a4ea780920482707c4210a9e14824bcc62912f2383c59d84211d4e079c057852116062d6c0df8ee29d4f2cec0ba8421167e067c70e8b5b097e069c0578b0300fa3a9c05c8b511ddf0cc42ab83949d4b11fc0904e1d8842152c2904e0f8c5225e45a48b3b02ea10840578b0300fa38741048eef167e3a940d2825502bf09e4707815e9ddf2d4c1eb83c70336079c5ab85cb1dde14ec4d54ea5884202bc5818b53167e06944188259169a0a6c11385471d4920c62108917140202844184e1d96922cec20682a3053e2cfc1398b4d034a38724bfc98513020d7c4bf49798c5225e2777cb57169210342f985e91dcf181c4d44edb8c0e2b4a4bcc18d167e06545ab817508423b6c5dc8b5b0a5e3b9c59b81ad08fe25e402481211ddb388433b81dc9dcf2ee45ad818d167e3b0c7738b029dd3181c41e4edb9db63b0c5818edd031a2cfc5ad8ee783663b8e76f880e9dbb10847654edb832a2d5c0c68b3f16a614f40ba842112f23a9659b8b53167e06ac76f8ea49d97133c76e4bb98842133c240852492f302bc5814819849a08ea314c1910c51204e210899706c62632408c42110322074765836b09fa207a314c19d032e20445da8ba70c5210842068edb102608142fa8bb90bd6241441180a11339204e5d3840d04ea2e7c12d897910253b6e0cb8811084226660578b0a932b0394450497d8d8e3aaa408c629033a3b6c4be89950ffe26644088ee30b3e3b9c4098ee5881a3b92771c9991022025c21083d710423b2c1278ee3072231fc1ca4ee388423b860578b1693331ffc21080dd052a03cc32780b10d6a1b1c04b8819102e3b2c20c831508460edc19f4995903a25f676d8629032e067407f8ee112fa03ac14780f10ca61c3c4ca899912ea3b8c2cf89a7049e3ba2775c3d7078e266e4cd85ca9dd3167c4d383bd078210844cb83d70bf20cac1b78369134a31fc4c24ee381d60a3c07886530e1e174c2fe81a712d5266621089970ba610342d185fd0a1a143c2f989a5135215842b185ff134e025c2568390932b03ac14780f10ca61c3c2e9840d08160f5c1e389951332168c30386030bfa182428685f3135a13543bb89af04a615844cdc5c7094238624ccc40d0c0617cc4bb499581d60a3c07880b10d8e193c35a842107ae3b9c2cf8ee31336093c4ca838306fe266463f8980932b10841eb83c71d5626542ca85c69dcf03ac14780f10ca61c3c2e9840d0bfa180c0d385f312e13aae1f28eaa92fb067420683d7078e25f44bd8275040a08042fa89a90bfe171c4d3497d833a10344be8283034609cc4b04ee583ea09d2771c3bd06da17e41a1497d9dc63b94301897c9dcb10342f94ee3884210341e3827503ea08142fa86cf0c0626744bb89a306da03741f28eab0c9203ca770c19d1dc53b6e314819d1db63b84771c8ff081a180c2f989049dc3108420680a1132e180c2f9899c9dbf108447a80a112cd25e621088f9014225e276ec48b0a493b6e0d2880e9db3207430188228c5318a47644ecf842a25da758c205046d18a60ce8b97022605d42108b25012e023c7678b8f072a0e4429382dd1d622b940158ed7161202d402281e500da18a433d4ed7884202ba758c42107220b741ca852700e23ac4181804300a201345c58b9316be2c2422d847d03563b560908ed389323b4636086689d9f108476580b901762c245728ecd809a02aa765c421103a20641af88169d9306440cb8b789d4f3a9c0ed4ec7891637f2761c4211d853b1621081a3035e2e6c58e8ec381123afe02b80b29d7b3af45e48ba302962d1275ecebd1762053c59f4ebd828e05545a94d1b9a36053c0a68c7692170a3414b890a9a37346c0ac8c229d7300b46e84eb580ba015c1a94eb39c021382758c2f71c293a9e2be81629d4b012423e86378356077c31b8120875f0fdc2c683ae9d47146416b835085830c5c1c484f505820cd274fc2fd08d200ec1644e7586c63a92724c3b7077e108c32480ee9c7b02140b94e33807611a417e82c6984f38cc6848ce30282309a719ce33026a053461c4e3398c604dc69a4c2f88de39d23fcc7f9029604fc0ab8c188ff31fe40a88139185d1fe63fc8c1c9c5b38b46b58d1502ee3622716ce2d02f2060c6794e2d99fe05f46a84e1d84b225826e6c139027e33e267dc54b04b9320619883949897353467d817d1b0527de2388ddc818b03144f9c6350da51fbe1f287ee93db1c6425748d9899e05b23fcc14519b51fce3f98379070623623f9c7f906ee1fca1a0c34107ff0ffc21149eb8722159c1a585608d5b1ab436444038c9e1ad432680a1059e186c201833e8d23376c2f9431d863a009a1fac3f50d2127a61fa830e819b033401349e782de133c264856293cb020c05649b186fe26c24f1c49913bb1b0432f49d99d3e0aca4eac60911dd274e24c806d0dbb) (ReplayFast.packedGroup 6 0x1440964b2d969217a45ab4b27825604a4243805115f52bfe028812892f3103457a8979049a080413a829a92f300244bc8bc305422e9c5928adb82762d9a4bcc19d15ea002420683d707b22a1c1028275053608e456d8aff054225e257ac0090326062c57a8961150e081c592897915b62bfe0a9815515fe014409684870bd22ffa57fc5e915fd2c965d38bc302a605545788bdd162b014457cc48702592a1e5438be90bca2f8257acaf5174e2f8409d85e51786081c5f44af592f204ec543820715b717a45e54a878bd2179c60349798bd22ed24b0cb670bd22dc24afc961033e2ee476e895e92c3108470e8dfb12bf257c4b08b3702962dba4b0c13f02662d4a4afcb3f176204e45b048fd881a271a408c8110c06204e2ff89a690233b9c4d745238a463b7a355cb37035a2d6a314c96b0c0625c229ec96b0a67181c4b7452388421022214c4291612071c5cd4429837a06ec58e43a5878e081436741f787ae0f6411b81f703f218620b0c6fb1dc502ce1d280b303620582059c0b317550e9658e8bf3035e2eda1c7c4610ad615ea192c12d003a11320cac0471d4905860e381c316163b0c5b040b3836606b45898ec316d101fe028807b891604b2004c62912f202cc004807b02ea00b408486551c42195c33c807f0cb61a5c2108195010a058405a80af16362c7458889610a4505860ba80b300f625e401681090cae19e421081610a42149c0f2426d808e048a0b0c1750166002403d8979005a042432a8e210cae19e4314807f032a300c2a081e480ff073407b8175033e09b40b083251c3a3b5c03f80b516321b8c582407f8986387421081df0a4e146c23c807f0dc615246408b6c864b10840ed81dd0176149c192416188422cbc0b08b1d016a076a0b0c4210986122c28d85270a9a077c05a80bb162d01ee00480b3039a25e4314807b033e0584136ced7084209b46fd838f16120684582438f834a06ac5af426d9736069458e416182ea05845cd8b0102ea3b5c58e842916e600dc210826d1802115c08586570cf207742938549064b32045fe426d80a201d41818bfd017220420b0c4211c3a05845c9826d015e2c62136ce1d084210a46fd8b6e82c310840b08325015e115c08586570cf209b40ee432588420cc42a6839484db15245c78b1708522db20b0c4211bf501ee0ca8009016625e40ba8421010a01ec32d865f0cae1a5c360867902c20c941d28b0118060e3c58e85330a4e09b2299c42103ca102604f80a311f90e9604284211dba0e9457081ab015e2b621d2c52304aa133c210852508f214842938edd17720e3c1d28af516e10e960d58b1b1632117424c82dd00ed0e3e2108ecc864b10845f28af11dba2d9c0d58ecd162105860ba842103ba149c0b08b01180609b629e854318022ff4181839682c3149c040c4210a4101fe5b78ea71631002621080af001101ee084810b0062117459a400982ea02cc4bc895f0012065403d808100fe2b6457f852f1dbe077a03fc17512f202cc4af8009032a02040ee84210a4e14bc299807f072e0c0c5ff40d384ce0822040c1b31dae2c6c588845d0976042c32f86231de101ee0ca8175084201ec0d980af005a042432f862316362c9c588407b832a257c0ba842100f601fc0ef80b501763b8203fc5390a5e2fea03dc17512be025c21083950a4e0772004c9790166257c0e6862902ea067c598826d0caa19747108e0b0d4a18ac00480d3006a01fc040816105c20e3c2108b8f097e04440b18b1700f600147528ebf16d905865988421071e058405a80bb162e020c055804300ae3a945b6416183be01b429c8005171e12fc0b1408180c210841ea83c706123bbc186407f82ea034c01a846309ae257c04082dd13c601fa040cb3102ea0c9415983a50a7205841988080874b05d41928b310842077c1c7808106d20dfc55d84fd15390e3e2108331072102062108080864b2cc4210832102c2077c1c880810842097e1bc836306ea2a1a0b0cb310842149c29c838f01032e3c57c84bf0222058c58b807b1d9901fe06982dd056a0acc1cd841d06422cc42108813097e04440b0816300f6020403f83a50a720c94355840904be2c447668af0874b077c1d283250d56174c204481395ca2e4c1818b8f0a72077c1d2c3791025034e58a84bf17150026136803f066611bc08b82c705ba00244f180d284db0424592810a81a72cc4237803f06660b1c06984bf0caa196c705863b02c6000c5968ada80132cc416e89e301a612fc016800904da0422069cb93074a034a4f1c4570a6611ec4f1810a80130b74598802d0212196c32e865f0c7618ac360800908ae3be62998ef388f61262598c421034e06b40d98b5f16122cbe02b89e4801300245c983a585ea2e3c29c80bb03bd002616e83a502c60024002806d01762cc417a8b2e962b10845c581a70222058c58a807b000a3a9475f8b6a965b00fc1998117058e0e9406981a70011034e57282fd172500260b1800901a52c9622b8463089e00a40168031165a0ccc1638adb95b60bf4598495f82ea19ec33b8dff1c16042408580030062109c22e8b35032a2c940d38162816702cc0c6895e9dc701240e28ea492bf25e40598ee30cbe188c32a8e0b12be05d421082a1170e2f440cd8bf108ba3bcc5f981111def02bc5894ef38842148429385e91bbd2c9e22e84bb1de1)))) (q (q (ReplayFast.packedGroup 6 0x257c05982e90d5607344cc8aff15b2057c089817515e62bac0a98b7f097e01f40b186710d2e09ec12c825b178e089c5dd4af380a201c2575cae5097e01f40b186710d2e09ec12c825b15e6089c57542e9849a073457f8ad9084210341eb85211dba37ec2458ee5025a01446eb85f31616288451689211172281c63f83f11d062844326806906ca1aa41744ad9836606943558edd09162dfc096815300a22b92355cbcd0d56054c56c495f849a057c05983d707b208e4102895f163310341eb83c70b8e2c362f88b0a92bf0024092824d02be0f641eb8239040a02cc47ec1d3081a0f5c1e385c70be222a645488808d5730040aa8bcc82bf04940e68009166a0934092800902be1aac09981cd17f62cd4059817511fa10345b4891504aa09c413d82030d2a2dd45908dff08c200c427246ab801204940af81cd12be2cd4059840d0d5623f45a6891502ca2bd613882030be123f60e6829f1669057e0af812b0252121c02888fd16a627e60ab8ade91fb052c0a48b2682bf07341268b34824b0494151815f024a094c12680b3001210845db852103ee2d8447e8af502362c2a0fbc48b0255057e0928253049a02cc004850d0546057c47e8af5161607dc08d8b7913f22d82585ca2d1603181c5194af594aa181c52749f9825604a4243805117621584574819302a22cfa0fbc1bf03722bfc5b0416592420a544ff415f824a094c1518421015e2c2c0af81c7053e2eaa0afc42113f2143c50d8607143d04962108ed7024a2c445d381e70a422f940c68b83037e3a9a092ced7016600240ba812502be2c2c59a8ba302ca2edc57a8bb102b22ba4028812903ee2de40c98bb50ad21b9c34b828095eb057c0b28bb700122cd476b8b0b024a02cc0ba848702563b240fbc1110ce21a5c13d825904b62eac1138b9e82cb057c76b8b0b024a02cc21085211dba122c5bc812b1dca23f41528227173e096c5338a07014a24b20afc1251dae10840f3852115ea057c0cb8b5a82bf3b5c0928af5001206340f38b01090e04ac77281f716761bb40df815f10622d3412d8165168107de243812d003a005c006812b08421484080840d081604540cc84af09aa38641928e1d03ed2c0676b812515ea00240c681e7032e2cec3768b0116a52bd6004818d0842079c29081070dda2b6c57a8b0d029e05345c98b27037e3b940af883117da096c5e58bbe961b2dfc5e48b01837e14c44fc4af5801210840f3852115b6121c095812d1dca014457a814d16fe06fc0af8831178e096c0b28bba95eb2b940df815f10622bcc12d816515d52b6e5e6814f029a300456ccb1516011bb65868b03029e053458c8b1515b1049676b8009084204940f38521164a1bb40c58adb1d622c3457a8b048ddb002421081e70a422c9405986ed1d622c345828135032e2c0a758c4211d4f27e4287860914351bb60ba8b1d16e62e6c56d8199180612f437686710d2e09ec12c82a117e52c960c68b09163a2dcc0db8b9a96132c940e281b916112c9658281bf16bd2bd609a8b0295b72dcc5e6813516b5049676b800916162e8c5b08143176204940e281b7176e2ee45bc4125974600245b08143176202cc2108125176e14842a888fd175e2884516836d107d049676b8b0b16c201245d18009166a02cc0ba847f024a04440c88b78824b19bc33886650d2e049413d8213042e095414d8baa90330f5c1ec881893332e9c5928adb1785246602b8128816724640598009081a2bfc4cc8ed7160a04ec0998b0d160609341008af5162609c448a4af584020934206829b15ea09d270ec40d07ae39cc2bb81fb0535266621089190166266257fc42113323b5c57f8b19090e04ac096824d00a22c340a98ad895ff05540ab8b0d15b2093457f4b2b95e6055c5f64ae195c22d845748137167d2b865708133027a2b7a570cae102922cda48cc0b3084202bc588819b0bd22c6a059c0b31232079c4bc49f9884220ec48e80a1143925e63018601145124664bc891917a202cc2108b2b170e06fc0db8bf316d237ec4fc4b2b96562f425fac4bb09c12cae0c789f98bd22fc248cc0b3084224640e381bb03ce14845f28b9b031e17a4601491992f22cac5fe842112320a544fc80a1105d2cae418828f1233180c48d415f8842079c4188521051e246448e850f17ca09645cd40b392f205d40598e1d16562eac5d38b7904b201f40af4b2b92f202cc2068273165624545dec24d05492cae4bc800917a22cac5b4813b02662f1c5a6820717792cae4bc80b3170e2f4400481751d4e2fcc088866f0cfe2cac5dec5e717e92cae7588b35169a080c0a5814916562ef459380c904b6084c0f64eb187ae0f641038205046e301a753cbd1001210841eb83d912be37ec2458bf1025617ac5fa82071d61387670e81af034a2e1a70ecbab03762de26ebc15502ae2bb2603cbab178e04ec0a98155164e2da2059c9790136002457a8b3512be02cc1298bff8c0617fc5154bfd881a375a5fdcb49174e04cc5b34be997d205640a68b5297d32bec0a78ade9797089c5934b8b890e0c9259acebd17162f2c5d18135029a2cd25c5cebd17d22cfa4bcc00912f20a7c5c581cd1d7a2f2c5f4cb450276054c59b8b1515bd2f2e099814702922d8c58a8aec97170a7c4bc8bcb17160a8459f4bcb85422e8a5c5c009026a05341508b359d7a2d8458a8ae89663) (q (ReplayFast.packedGroup 6 0x1e141af83710f5d1e163dc83650f591b3615482ad0f091ab620c835f062a1ab475546af8d5e1b32414c4fb0bed20963fc8c5519fe04dc697478385520aac3c146ed8c121bb23f7c3f707611d963f780ee8ddb1bb422647138bb21052376c6ed0c0a1f7c15483af0b1e374c2f885f70f4e173c129875b0e8a3a0c075828f0c961a3c38981d90f4e08340f5826502ba1e3a389c58f033a0842376c6010fc51a0e04286828c8f0c4413843d987161c4a13ac48109961132092c009024a1d940b284291682057e0af82751706060c59d427582f22c9a0afcba7167e05f45bc412582ca057c092824d15c209d401b8429081a0a7c1ec8071122a005c451827284eb00240b2815f024a094c20682750dda25640ec42758c06254a0afc1650c8e057c24382751033093409546ed93ea181c4f746ab8d562e9a323c0510c8e0934094464782ca2cd226ac00d002e0262214cb250852060c0c48bb488532cfc0c38b56822f00fc237811687b32d345e8818317550ba62108c8082cb0ba4206890b050609cc48a824d10323b5c08083d707b208dc0fc882911f20594376842916fe2cec0a68b37029e2b945c9864708ca2e2a214c40d050609cc47c81bb104a10a4028812d090e135412c883089ab2f0c5ee814f169110a64fc842902fa2bc40a68bc2885310845a48b5b030209645ab8a010ab2143c502416585d21034485828304e6002448a824d10323b5c1eb83d9046e244c1028429007a377423885f5150e0592174c2e90542108477b42e99216002420682e909aa0a741398b0d17a11356174890b0012135445489b5037e0a845c348a989aa0ba44858009084210341eb83c70a42383c2a98b370be6172c4dd8b83172e17a45af88a8937706dc4dd818116ce244c5a449bb9c1e2dc44898b56936b2e6c5f2817d03022d6c4fb8c0289ab0ba420684d5120e17c42c789b3933228ac3028a289333181c3048a2e920f25e44cc8a2c89ab242c412840d08160f5c1e389070b8e172c25084670b1e16142ac8b3709aa2584596860301fe1e3c22649618f2a1e5c22649078842241c303891b107224460508a1a920f108450f891f014220f2412c421081a0f5c1e385211c1e154c2f985cb07ab2ffc58542e9921600242108907053a209404d842107ae0f1c17483d5037e2c245bf89110b962e4c2db851313bd24462438911025a1d9459d8051029a2b921eacb9b036e2dcc1ea891116b62b6c3b24911890e11ac6ee800d02590f565e6842107ae0f1c60085cb0b6e277c052891085d310842908e0f0aaa154c3b283d505d206dc5bf814317250f56590807f13f10ba620685f307aa0f1c701830712262dc44b08b6d05d22daa489c4211365241e004890b08422e1c4838b4d122606fc0db8bf316d226ce245812d0a4a003457d491388422092483c0090842041c4898825936a241c05088249227002421081bf036e2fcc5b485210916154c29287650c8e07dc12689f89217002448584c9139d242e150840d07ae0f1c2f9890b1dae244c58889b302ca2ffc12985cb177217ec5f249b3838e07045f28edd16cd244e76b890b0542244c58d89b3038e07046018edd16e126ce20685f307ae0f1c0b28bff04a6172c5dc85fb1805244e76b82a1121620a420685f30012062448985e902c9244e4898b031c0e142c58281c31639244e0e381c10a162d6c7038b7282cb05944908bfd051e281a485c40d0be60a8400483d7078e2f445f885e912160624042850b1dae2d340b58bf31626381c1388b69040a08040e285c71615242e21089bb13c2244c28980a517e62c4c484c4cf04fd20a60048909120e20a41478bfd13652426004829712122ff44854909920e0a4c4844b5f88422d4e04f80a312812d16568860315ad2d0604288a2966f2cdc5c1817f17c12cde0be8189172d1b8e26a844c8c6f012431b40f981f21b8a338caf1169204dc5b3415f8ce2057a595c43902dd2c9e0bb8b48964b2f845d3818516912c865908b2516a604d45b74b258286053c59b4b2196c62f2409c8b44963311d46ee4b0d961a2fc460b8b8702fa2d344fbc03d13ed2c360c08189170e2d3457fc08502e200f457dc4311bb92bb6042816a95d70884574c48702552b7e0758e4a95b311ac550c0391bb927e65f48b4515da05445e4495f8872141247ec33b10d11aae5788149169119c63388afb02922d4a338c14b13f10ba6210840b06b60c8c19a8aa1155e0d94542427584ea0ba459f814d15d10ba60a9814715bd09d65d18b4502922bb20d1c30300e905a60b48a39052a24b20b4c28f051224a20afcb3f15d205445d84125824a2e8c59f813516c104960928b37028e2d8a092c13b02662d12059c4bd02c50026004812505d205a4059815f025604a413a848700a20a7c595415f82be02cc100816905d20494004829f081a09c448a8b69027e06b40d08bed17e62ee45c340b382d20ba409281cd001202cc60381b10352068c13a8b6316e62d7c0aa8bb916dd09d60d881f71d8902ce174829b001204940b4815f0166103447e8205032209d20b4c2e902be03fc059840d0ce21aac14d895f040a09d40c981690be62c2c51687971dd626663048a3092bf02cc0af867116311aae00480b3024a057c1748671039a1034603891502ca09c41398205032617d2338c207081a094c58642e982be06440048125049a) (ReplayFast.packedGroup 6 0x242c1c4824d01be2c240488095004e0b6471289838ade177c2ba820c92fb028404f8a1e914b0db4411c40112f918c6167833e89eb17ec1a1440186da395a1b2c50d1bc1039e27a8566817f0b3c1b283f101b201940508d230802039c31880be88030fc406c8065136202842008bf2903712842d385cb0546159a3cac7fd06fe234a1d6c81b00ca260a1a0c4a50b95086630383411d8a0d041d682188d0b37dc28e43ad9c723b0c06c86090c0628c44eb864d0c8a2c3452942198682181c75d8ebd0bb2354c6e985f31c6a15e428081d907e2036430489991596294404f829713ae07442d1864b0c9a193c24f86850c660eb404888a5017a07ac07282188683181c63083410bba094c1d986030ffa22e4473874d052e0f9420b8e2711c20db472b8e988bbb180c479434198c20d041298795053204340fa877f04e208cc2c285dd1d4d1e5663083410c06094c06c87950e6e20fc4238e27052e3a4c05280f30c9a1a1437888228f2b0ecc12983f101b23184513879513ae19344ce8b091c4d26763428a470de226723caca210f2a389a513c36d0142348c36384231d5610045248a271c76144c64b4d2386da02c43588e570bf6366a5d8c2af07550d063038eb10c060fc406c8a330fda1fac04f89d70c9e02c435a86c706822b0c5d88d23083638ac54d43418a260db41a046f1847e1bc2762c9d51c722a66304860311e112ae3048603159a12ac54c4a5387e2180c5298ea913592b06304860315813b0e304860310fd3af63018ad78c122b5a55fc609157d3aee304887c9587180c5614eb18c06220220dc41b082e2b3a754c0631d511c2603487089d5308fc0744e2788420c5c1c48ea31c4e3a2467d84a709ea171423983349d4f09342d4877f0b96164c4fa4e938c0621b2713c5dd0a2e389a744c01d00460aac05483529caf1ac405880a101e603c41df8e569cdb03640794e6b84a60a92713c421062e0e245e18df487bb0f7411d4dfb895237ea70ec03d177d383e0e980c29bf7128c22648b1916208226b8cdcb1ae205ec6c74de389f20e3419a4b09820a2c221d5c4170755378604d89bf862e26fa5d8c39d08420c5c1c48ea31761255e21089569baf108418b83891d4637ac27a84eb19f53756052886c9aa717642cc8e41078e354a6cec69f0dad366e1b68e889aaf02d465a4d53873a08741da461b81d6186a1c3c317070e3a5a1ffc4f9062e0e246f58ea318ba30bc723433f8c9e02c435a86c707fe0cfa6a3c4211d4633ea0e4c28b03912ec61608bb09a470e2418b8ea308420b447128cfb09ea0aec6f54cfb889a0c443b34ce78802108a0e4c1d102ba0722076c0ed1d12100435886c71825325e32780b10d6a1b1c1a049c991961ff447388e101d60db43b2461b813e272219cc3390c352d5e2cc8b570bed25ce121824112e503d66f180f49903243c2574c7588ba042a334c6c30cd130f62458324980f192456f4c038cae043a600c18313c5065609e819497ff026c6f7421b81ba0a4410d4bfd888a140a5f9c0d91bce03b25f8c04d004d2fb606c80dd117d2fa6016810e942328441588a26858b0cbc1624be1807a02140c88afb02dd2f3651080a1107d2f2e07587b89793375418f4bc780ae02a25e1c3cf08292e8e050831517452efe0c88b3e977705d472c42cd859a186a5dbc5970b0e11325d1c0f31cf62e8a5dac4d3063d2ec6188841497470d8c19f4b9f9afa06346ac45a1855616825cdc08f0e012e5e35e864a97270c545004b8b85de12ca15ac6a505692e1e24681309217111c22182ad121522a621e82ab08860ab44544b83886e10fc2574b7f801a02625bcc0830feb013405444779132019c3fa4041808211da57ac5d9053e2bd25bac30309692dce04180a8886710c421985de96af0ed44ae8b570d652dc6094812b00b61232175c08d02e50b5616a82ea938b10cc4e24b6f851e0a5451a4b6d85ea37822b7c56f0bbd2dae026807096d310c4220859a96c7063459f4b6188e600fc7174229845608a41f04b0b840e2c2a5adc3c708292d5e236846f07692d3613b88c4967f021404c4b3b851e0a5c5014b0b92ba2c2a59bc64d0c8a276a59ac19f0bae38f2596c7011c992c9e0f382a4964b13b42264b219cda045c1854b1b80a201d234ec6d306f21a72589c35506b20b441cc4b0d849a0a640fa82a504663aa41044b0b9c2a0ed2584c0ff0411215e1b88856817f039405f4b05801a003c05442619a02248c6a9425b9982325c0be8ca684b309646b98d9d04b636c212cc2591ada095c6ab425984c209646cd4b03886210e42594ae5820a040411c4ae1861e0c242348e2e95b7013401b807486c30dec1bb836110cd28061cd841d0d7927e610882090ae207fa3b0c7610ec6009a192c101064927d60808b8a93c7052c4f149db87e6276a491c177124524361f4890c93df037475d49e1890233ea0b5c08902d504361268c7481ef03dc08649df8bb2256218ec35706aa0b6418e42eb873a0baa4ddc39d136b1054045c08b1cd51abe10882090ae2166a193c379064e1abc75549538b1e17da489c3f107d61f3a3fcc7f9187a05140a88ce69217177c20a48a98a3a0d62412c6070e951fe66438d47026e348a375c7f9104a1bac67181491871228e0318e26906338f40cf4713855a0e7c38947b9851e3a4a3d6c3890d991e161ad87830d9a))) (q (q (ReplayFast.packedGroup 6 0x352a429ccf91a2e05ec676481b80c60fac6f38ade8c17182c51647e78b6e1f9a40cc14d0282337a3f5cd3d026a344a3f3c5b31b8d1dfe28b8e9686570b3c1b480a106550d3e1a780ae8e5706b428a464784a216a411b416782ce009a086c29904a631ec2d481f5021a1dfc2e58593090e191a394c86f0e561ca430186090c0e21d443889b910e51f5e27d89528fa7395422647cb8b52314a2f7c24f0bdd1ee62c984650b891b8e0ee867b0cca3b8a2c0c39f0742103c20886e288ef117c2c043ad88ee0eb4034806310a511de23b88cc8f6f11a416442c386460b8415942b585ea0b0a0f7c45d00620ad40f7462582ea14122c0c3a9009618942c047b580ba04b2310c4310a390e16296833b070915ae2b580c90c41088e1e682230b9b1734098805b07c11eb62438818856b19741d482b48f533804272479592de25ac306897082c30584087474981720cec41b473f929217fc4a5473d91da1c2e2ff88ea8bbb181c2ee47078c0e17fc43d400f802e003c03847038a5e2fd2367c52d17e915ce2b98031006a334a2b9cccd006634422b6c56d0ae6083a35cc457021d058e09a810e800b048400281628d63029406e80f28d5310641bc8c128d3f18044d54631809a2792067c0c9019d173e0118015013116760108013013111ce23986b28b230fe41cc458986360d622bfc9490c0a251a27ac4f50c2218344d644f59356183c4d744d38c062542255c8ff0c1a2412252c41b135618244d3441b8c0e18144d240c193e60302203c45501f20acc34f8662880b118c601440389a205c21ffc4c9098a09ca1fec049035604821e0ccf71a1204fc66e43bf89a205b21ddc3791d2227ba19ec3bb067a1af21a2c0f301e20efc1e08405080e0d1438585fc874f1b1c1d343f585c60aca1f6c4d302dd0f66458820c8773024404b88a687571eb41ff43a781e603c41dc8ce686cb193c64b86b5076e0d0a19fc01b004202a20e4c09f03910bae2c883f70e050b9e1f283aa85b316ac74742c189a60baa15ec22704ce0e9c2bf817285770da420142af8c1e28ca05fc28f01d602841b680be80330aec00c825314b902fe3dc8e49067d006615d8603017e0a3c2e9821900322a6415e88e7055e209c45f8bed1bb2168c4e48653070e1c3c28685fc855f105c14785d301d6234c3ca82af1c561d9447086c7078202c438385fd06ca03c215ec3b305750abe1f680eb07b21ee200cc2bb0c0602fc14785d30c1203ac1f88e830c9602c4329849f0d8e1c3c00c87e70fd20ecc2558acd07f20e6c20b8eab0d7a0d6c1b683131582094c1c3850d0bfa16742e385cb0af216142c984a50756113415784c30669006605f82bb076600641fc84ad057a0e343c18827095a3a0c329870f07e20364301828f0ba60b041b687cb148e168c2fe82530a1a31fc2e2855f0b4e13ac70c42c181621b1c3018eab144e2ae200cc0bf05760ecc74180b10d8e193432283f101b2180c16c831707123a8c16082e706fe019475580e90fb21f5c11e8e1900ee0062173c3f11d060b64160831707123a8c326864501b20b9c3da87b704a608342e284a71312113403181f901d208fc51e42e78f6a1edc70c42d981621b1c16c837f07b23aac55c42d9951a0b9c54842c18712145c71289bf05b23a3215dc609017e181c16082bb0e961d2447783ff133a237c058836d0d8e3aac47283f511a20ef61f683d885770b0405f86090c0e3a0c32780b10cea1b1c15d83bd1596105c7558e2b06da2a5c55f8def070e025c04d850d13e207244cc43bd8b3217dc19983b4857702fc741864b093e0fc406c82c1051e03ac3038c5d09f2104c2eb85d50bee15e404a8599077a0e346f186cd055e0aec1d587d307fe113455b84a301420db47458c96877b13e41de8deb185e0b221dec0b10d8e0ef41bf83d90eca2ada1deca8f15160b9e1b68eaa8583180c05f828f0ba6181c2ee8e830c9e02c433a86c705822a6c1fa8acf1d560db45618def070e28cc04d850d0392025c0ec42c18ca61c3c05886c70c9a1aa41f880d90c0e3af4301821906fe019471583fd08360f64561838905821b3c1da83c9055e37d4173850d059b0ef42fe42c185820c5c1c48ea30fda1fac2c484f5089a295471285a3059913d61ce890b12ad0f661bf80a10c6102fe10c86070c12180c05f88c90e7e1cf446388cb07fe287c46088c301420db475586c70d62348c20083bf09e902fe3018609043203641f880bf0d720fe41fa83d914f229ac40d86c71d5629441c3850d0f52194c3878e43146e0a542d185fd0b9e38da40dc60901621ea64eb8a0487b3086405f80d907e21ae41fa83f9071a12b43c183d918ba13e42eb85f71036157c2c180950a4a006c038888487b3209c25683f90c0629bc51c82950f521b1c755836d14ce0af66f783d9110a0af45b547a98c0602c469180f317fe299a35cc6030c12086430387ab14ee29ec62e84f90f52104c2fb8d2307ea378c2bc86b9176229b205fc0d90c06182410c80bf14a6296c52c8a7914d6105c4d8823d14bb025c2c782111c22171252dc60314b613e44a94a5b81b22974537837f1d561b1c05889d7140d294e1d980bf8c06182410c86070f5629dc53d8a5b017e1ea2524c3f7149129461c1836d14c529262c6877e94430f246224a1f89f239c23d4c7a907fe29924cecbcb1d06237a485c421073a) (ReplayFast.packedGroup 6 0x762166c2bb017e00941668c610c0e1f02166c015004605d419080988577009415d83f2817f009405f86070f4d0aee302802481db17fc3f140dd840a0ed2030c2bb00d21c8a012c0ed004a02fc3d380610ba21d6c39382cd05060a643c7879b014a03742d18e310bf90b3601280ed0eb61c9c2218023087a0074055872f01421e3c2928297198d03b601287270a261e3a030c0ed004a1f8c05f8e390f4d009616680ed0e4e0d94012836d0886111c21e84350c061d8c1a28960804b0d0c00e802301560d9405f872705520aac012839107f212b41868061078638e43a843c385520ebc71c836d0f3e1e8c75586d30c6a39d2012c2a9075e0db43c180250142332458b87130f3e1e8c158879c804b178415487550ea200943a982b117ee1c4a1a1c395003a008c055872706ca110c21e851b0686028435a434386da110c223844b087a10d466586ed06861d721d3c3f906190e5e0f38e6a86cb1c94393835f0e2e0d1438f407980f2304a1a2c0a50a260a5c1b28344859b110c223844b087a10d41e182cd0c061ce463087308687143c1b686030bf6208c3e242cd859a0f0c10c873a859b03b41a18015003a01cc1e1872706da08643a98065072e318430182cc872f1c9c221843d0a360e5c3ae850f19050d0e1e18443088e112c21e8435074e08641a143c3817e1c8400c8750874f0e343c140f1814a03c2076c75f0e4e02fc3d58023003a02ac39a874b0fbe03b428683a681db0364050836d06ca03b21d3c73501420e9c58e87130e290e9e2898792817f02fc1e183a7151e1f921d3c3c3017e1c9c3a3874f0e961f7c1f882a9055a0a3c74180b10d8e1ebc3e186cd1bc61cd41ad83a70f651d3e1e180bf0ebd1d1e1e180bf0fbe1c5630187ec8bf3036440d43c38c0e1d141e186070e4e167c74186530e1e231c3c743f38c0e1f721e1c6070eb50cf66b48d4f030633c2195c4fb03b10c561f98243143d0aee03280630ed502fe1e187270886111c225843d086a0aec19586ed017d0b3600c8762817f0b343a783f107661d8c3ec8417017d0b3615483af059a1d1c3e883f1082e0c52195c60305750c5605f875c859b005401188ad12a50aee39383c30e8a0aec3d087e312a61d6c2e98bcb062a0b343e084f90fb90aee38a87450766244c3a283c30e4e1d6c075828f01b22f2c19e879b059a1f7441387b1065617e415d42cd8142174c1664715883e1f1a166c36f05990f0e38a871e867b168c06c828f01d6174c741864b0ca61c3c2fe833d0766244c1e187ce8e2b1c5c3978715051a03ac30480d90eb11cc637687308eb31e1430187388d6b110c223844b087a10d41a1c6ed0eb900961548015004a008c00e8759075e1d8218ac31501d628043258e82859b194c387864f0d6a143c14782cd06851f1e1d987ce8f8b0aa43e883af0fd11e1615483af0e621ca43c287648f5f0d7c50247a185521f8c1d787ce8eaf0aa415683348e4f1f1c39386070f911d0600e812c8e4f111c012825315221f342c78e390e4e07fc106472795221f3471c87a10e4e1f1c54b87c51c861d5c3a083f901d60a3c06c8a5b0f5d2a5e15483af0f9a2a4630187c6951f111c2258435088610f43764a8d882210341f044238976117426f8e011d7103060608422951732dc64a814d182129be27b8b2494db181c5144a6b840e170a459c08316fe2792448c8b3112201944b148b380c6019c4594a3d947a0aa41d74a3d87ee28f2533c60316012996610813d19bd298e09a8d7e865310541948e5891c3161c47043c387360f0a200c71909610ef61818398874f02841de8401074d1de62d384a10b9515962d385a50ace3abc2b246f181b61bc20ecca630ef20ecc0ec4a6391be076252ece0101ed296e1bf8764877710641dd43f5805e0fd2073c4a901cd296669a814b1a51294e40c8c328d630a443584a519a5632ac0db8d4a949708840fb4a4787e2290e06d8ea8947b0ebc2c68c2f1cc9270606d86f11382275a10dc21b138227ba51cc38b1d2d28de233859b087612ca513c3791d41287e03180eb17e5281620c842293fb130c2a78e6093e7130c2a7850493e30cbc5b649c988d21aca4dfc47d028601240db887280570394015806e93730f841128b8686cf11f40a284991da20d9a10ec03f043a3962035c045005e116c17082c3016e01aa4cec25503fd101e0a2847d05c600bc22d840701f21364769404b8066012a437c1751c05013e02780708af704e423e80491da9126e17b807288c31184171815110de196c32f861d0d8215ec215849a92bb00fc163895d1c5d101620286d6933311f443949278dae195c35c49239b3a1272485c3a9006615aa472c3f91ced0b3e1678369068523862ea8e7291bf16641da8b57066617da468c5130bf9233604f80f1852e03c245ec61b06f23a42421c843124e292c00c8a4b124e22f406c8a430d521b1c05889d713f9231e14685130ba617f2187c3f9061d230e1a58520846711ac6404105820a040411948c18c1218044d443f588aa0fd2458c42b0245221609a814f029a32646528b151815001623f84bf0372001243acd6b1a7e06dc65f487382423b4424b46a789f63a1215cc2b9066918b61b88eaa815b180c43c402180360084056406b8d4e18b403548719792105216dc2f100a60b6a437c46117d10c7e6fb8347063d214e42989b71246)) (q (ReplayFast.packedGroup 6 0x139432f86230cba1a945bc835b171205d420783cf06a6066c5ca833506460acc36782dd1732154c39d412381f20e7474f8b8908ca119c5ca8b9d009605d403b8b2305ba07ba07cc0f9023a2dda07ccae3005a012c0ba800716fa052408486550cbe195c71086c10cf203e45c680bb02462e6429c816303be2d740d88b8515d62e4422b82e51df1048e57180f9171a02ec01681490212195c33c804b02ea048c5c8854903c9048e57180f9171a02ec016814902121974315839d0902048c11d810100262d74023806d05ba0b843db8b8882472b8c07c8b8d005a0524084865d0d4a012c1ce83cf078a2e541618b8908d200fc164809715c103e6571802d0292042432b8679032a03e458380b5024607b45ae4123809605d40d581da81f32b8c07c8123172206542a882dd0e19065657180f902462e4416e802d0292042432a8e211732058c5ae8487032a08542978b9481f32b8c0a4802d0212197431580fd160e03e45c88247042e08542a889d0842b2e4457182151731085e29389d1042d091e0258175048d03e60a4802d0212197431580fd160e197c36086551c42115c77c8b9906962d74023847d01f201b40ea8498848f0c8419784431711085601681490212195c33c86551c42012c0ba800716fa058c3748b5d15d62e120f6c04b02ea001c5be834b14962c1c5c281af03b5065623285570961058e0d681948213012c0ba810882470e740b1404b8096047600382a316f9012e5bb8b8103060762003c107000e2d740808b8102462ddc0c181470096121c08e86570cf208540ed8659160e06cc5cc81ed04770e841cf84651d5908565bb82150cb22c1a10bc5371731085605a80b915c62e340d1c03700a2068a08ec12316ee051c5c081830212042c08e845d1729012e0918b771702060c083804b03db067c0ec411d873a00d40f6404b873a045c08e8ae317222e240038b5d00a200dc591804b05ba01ca025c12316ee051c5c0818308ae042c32e86a5000e2d7408083a1073e30040258b99173a122c757411d9722048c5bb8b8103060e7408e82e303db045c5c441239702001c5ae810107420e7c0f68b99091601fc571812309861134232846d08de2e445ce8b890b6a179c2304123800e2d740f68b9900fe2b8c0a6802d17021c9c084865b0d1a048c10a8ae88247001c5ae81ed173201fc571802d029a2e0439381090cb6187434b868d172a085c1d083a31722048c5c4823b173a16d42f5838f048e2dea11dc39d078a2d8401f832f186e3a52091c00716ba07b45cc807f15c600b40a68b810e4e042432e862b0d4a2e5417182c3171a0d2c58380450245085e0038b5d03da2e642458b81042e1c9c0ec81e70a41085e2a784c30a3d0856109824501ca2c8a0f6c5fb05422e120b1c2dd05c60b945c482c517190476016814702121974315800716ba278c07e8b991d8e2c1a07ec045016a01b2003c0fd023a08545bd83a104260e8c0ff8b8104aa196c34b800716ee060c13c40078542001a08ec0fd0cb61a3432a8e21000e04d41228b230e6a03945718747160e012408e81ab05422dda091c447164503f607e839d0245001e1ce80070247118c22e8b89022e2e52003c0070cc6195c07ec16300622c8a003cb85042e04d41ce80070c2a195407e8e5f02462e442128163006a00b45c481199d3e2b8a07ec135073a000402381630d722b8c2318b911d3e2e22003cb81170a085c1e8823d07a6046411d813508220e841d1827303fe2dec12b81ed01fa001c4584747806e0e7c1d1808317e11cee1c9835d17191cd611e8b088e631c9c5aa818116711c9e0c4817d17291c9659480e515dd1c8e1e28b5a8e4304dc38f4385816e0c8c1c2471f88fe3b8c33485148c4310bc310471786fe0e0c5404715873a1052389c01d004602a2376c3e507750f9e1f3895a8db7275c327863301791ade35b837b06ee215235bc84f070629fa350c1f9047116ae07b83c31b7114c61358414870b0b0c17086a10d6e0e12176c5ab0db50b6e16982ed05b60cd21d7c3af1b2a14ec6cb43af8a5614c46c942e7979a027c6ea42a985521c543c942a98f1e0094376850f07121e2420c871f07161e1c15482ad0556008c00e8713075e1e2c1588e2b0d92127c173857901520d642a685f68e271c4c3cb47158c0e1e3a389c6030f1d1bb65478790848f091c13d821313390d2e041834b1d7d11de2aa89d087bf00cc23b422387be088a369c1b30e91110e01a84428d9b02243fa445f88be242a35ac419144d0b0e22d82c2816705ec059431b86361dfa025c45f0095143e156850e8c6b22a4012408b881e022a30cc19d13ed02360468bb487db02341f645fd9bfa10e413f451b820a1862193c419064d143e744802488970e3463e42d98bb60b62223c0e500dd110e23189d901ed10d61ba838109c1106e01f8117066627a474e43c388ba3742059c1a500fa02ca1e0cd09028a33721b2c8c113490d161a283651bd205540a98c3886cb0d146188d2902ae34d21a2c34506ca04f409f8c6286cb0d1462681451afd0d1609d8143028231521a1c34506860f0409d814319fd0d161a28a59028e053c697434599ba336c0aa8ce2868704cc09c8a62861f0d7c43442cd8fe61fdc474837b11ad0aee22e8eb881db106c4d540bf87b60c3a012c0250c0e02fc0768024817f02fc15d82cd0d4e) (ReplayFast.packedGroup 6 0x155c1de4455805e115407e86dd1df11e9e32f86c106f91e8e2ae83bc8e2f013c03a82f1060226e2221c32308850dde1bb867d86f21c5a334ce850b8d0c3e18788608bb727ac1cc405781fe015c33e80df004d14a60b186690bb5076e05a81da86fb14a4779437786fa0ddc42b437d90c20df442740d581ca03523d0c17501311e4603187908f3f285450682b114450dce1b9885e8f3b1644726406788de221c03388828f2f20cc034880e88df018c237479391361e4603289848f1f01a442a478b8fee019c46742c1926a0ac44a241f381d62e5a0cfc19f10620b040f9478983aa074c4d247878bfe25223c2cc4f1b0e0b846c242db85a20b6a395c4191179176e23f872a863f103c18f431d8c2a0c721c2c02f0709088e1e9822286a700b41a941fb8bb607ea161c02f05851e0e01f89f08117102c045440580621012371c1ab0dc515ee22b857a8e6b0cec0e2871e859f25f448f80a3127d0ab628982ce85570aac15687348e0b1c1403842eb873a0bac3bfc3110fa51c261b887088ed72864522811b13251d8e50a8a41023626323b0ce1f0a051d7e751844c86370e2c18d8ea3176d1d76711899a8b4b169c2d28a6e8eb708e43acc3e1091a1ed23aacb711a591b2636487ae8da332ac3688d4a8c1f067c30747539c7a08ea167c0a3059d1d460998d128e9f2c4c1ca474b882617c23a4ca430d021bc239dc389105630bc29c426384c6233239ac359004915962b285c481cf0e3407345ef8bde24da393c19b03d117be551872714be23543018aa91d0619343228607154e0fc43de87bb0e6a2a94394898b148617bc51f47358c122a8a393caa30c0e2a9c3018e39155102fe1c680be87fb0ff444a470d827230c2373ce15076118fe2c185f68c3b187465481b71a5118760d081a519350cf619e863f02fa187231fc63f1a251a7e016804708fa274a229cc4f02fa30fa12bc4530b62095a1e5c3c90796124234bcd6f0366328a065c0cb01c518fe19e817919f918766b481771b0d185615582ad06a20092307c1d904c3214c130860f02f2061c67a460f9a020604674426190a626dc0c4826084f72dbc492827b125517ae1298e7c8b9316fc259441d91ae233c1f3c41d07cd171e16583bf0be5058623181608b6b16d46828d5902ee35f22dac5b51a92060c67545b582fa05e467b457d8ac612042b3457799b2336c0bc8cde8a93152469381771a5515260c1817d1a4913962728b3b051a246a2a1c8250e8914e62098ea31c8d147e0d58d2689cb2cec49544939c46171a1a1c48d121e0d0a11bc3d307a208da237c06511f5118640f86091039116622c881f06ee205a22cc38306f2263a1f4c3e9135a18144d7444792da18144b744258c1e25c21b2c3650c0626b21fec897056222620fdc1fb0aed0fa62ff869e87bf188c31f40bf98fe12b405f43d99ac616c46ae439f976e398a1c7c3d11bee388a1a9c45702a237421a5c42f12bd0b261fb83e0858b015405442b582f602d40d280b30afa077a142c90d07d20f941f588ea84f70a1448d427998e617946374215842a30ca12bc04908fa06ac4394247890e08e210ac2151a7d09160db81bf1a8508ee0cf885303b1085e62781451b1108560a88cde83df11743d484e083db11a415a41db8366077a0d8cb33180a0ea45fc41958bca137a08cc10307420e7c08c411d968e052c5ed4119899238fa084c13f032903e611089188097367424c4007800e2ce430c8b23000e2ce40848205173a03e45be811d0362012c5c483a908220e742fa88e68097001c59c8205173a2e040258b7707420e741d18041022e0c841978b95171a061c22c854309ce1b94373868b0d2e09ec12a81ff042609140aa815302322e420d8cb9d16fa012c5bb8007167203fc208839d07a20f140728ae30e8e2c1c0d88b8909ba045c74f82f70bea2e442e48b8d0b6a02e444041b181ca2b8c5ce8007167200f40258b7708220e741d481b10bea01c44d1805102762d720d8c04b16ee001c59c80ff01ca2b8c3a38b07073a0ea439480b9171a06741988ad91cde2e4416e85b507bd04765ce85e7170104260848b81000e2ce430c85e9172904260038b39082218642f98b2301f22df40258b7707420e741e883c507b2172c0848b1515c6054c4ca410996f62df40258b7707a20f4c5ae823902763b3a07cc007167208041038b7b173a012c5bb8b81000e2ce430c8b95030e17ac0ec839d08be2e2404b80408097001c59c8197000e2ce437a8b9d000e2ce40258e111721012e59180071672380c5c483a9079e0f140258493061a2b8c1ce83ac8097001c59c81971646012c5be800716720e741e883c515422b64701842f08ea2e445c48b9d0b920ea42da89a102862cc45ae404b800e2ce41038b9d1646012c5508e0308e208045c48b9517022dec2f5845e8097001c0cb8b38800f2c8c0038b7d054603e408e8b070062012c5c88b77029600dc08486551c4206545798b5c832b11f41fe411d8062012c5c880f9023a2ddc0a581090cbe1b0401b87471c52040416e8b5d0a8e048e22b813908fa1262025cb2301f2012c5c68107860601da025c12301f20e7474f8b89000e2df40258107081e0e841e7835b032a2ddc0cf81b1160e0d4c05c872907522e742df89e10b362e6427d853911f906c65bc80f8832b012c0ba80f9073a3a7c5c4803508c6))))) (q (q (q (ReplayFast.packedGroup 6 0x33e46c68d8b08ba00b46c48b3f007e3614171892706f9011e0ec823b0492011c68a80bb192201bc0468d108177345c68a8451167e00fc68882e31df21b5471081630bfa0352023c1d9047606140238dc2811b00fc59f406f85c61152023c457030a2cfc01f8cd71b720b8c2028ef8808b00ac11d8175008e1a34022806f1b9237040978d1880df1a340ba81e3017602340ba806f1b7e370c172845706a6277477c406f82ea117415d865f0d8202ac69f8d3d05ca0df2022c02b02ea011c34685610476011440f80b501fa37245f28cc31a322f8c15d819f0cae36cc33c806e81fb1a34036c1ad12d9011e67c8d8b1b1a36241d7845d08460aec2f2865f1b1e1b041be82dd05c611cc6c2404582ea00ac2b08047017637146618d1906a6011405a802d0cba18ac03682dd073102ee34680bb1a2e33046e181db12aa0d4a05dc68d01763454648845108f6076c33d86790db21b1424b85ff0ad102ee346845d0576197c32b86c10cf2076c65f80fd06fa0b7417184731975011e11d8085008e2f1c6a140478d1a05d401580bb008e370c22b847b06a6197c3608ef90cc20b741718dcb08e636e205dc23b011b02145e38cde808f05d411d82bb0cae19e4374804316ca2d9c3e44043815608ea015c23b010a010c046802b03b210a40238ba50df1011e021808d00560764023868d0492058c333862b0176061425d82311a261cd419b88b3192102ee6df8d17017600b403682dd05c227246dc402b808e158c11d815b02ea0af46c38cf91b163634296802d05761174211865d0cbe1794352862b0c46363c16186cf1b0a272416e8cd100da00ac1bc8b9f0b7e17fc56842bd808e1a340f18dc91b82346405d802d05761974352862b058601b46dd82dd1391078e0b181ad0cc6388432b867703be02ec68982bb1b7d0236021823b03c6361c67c8ba71b1636346958487057a05d42fe8cab011a0e146c242ef8646361215ec02d1b0e0aec32e86a50c560b0c6c289c905ba19646558045016e01b20f1c04304760af40ec80d50bfa0b243468563103d023630a808508d200fc4e48e2f03c60be41ce808d08290af634680430ac60af440f82c9817602d465e42bd808608ec0ba868d0156337c6a08d3d025f00b422e80bb1bd902ae0428bc68087010c055812f02c32e945d3810f8a4608ea055c0430f06043c34680ab02c109266e481851a3102ae3468783021e08ec0428b3f001a092419b80aa83c7040c188840282c3078c6608dc91a2e36e4016816083c707640c28d191922058c0d680b51c4219dc0f1424983b208ec1188dc90a5212e40b74231830a346425d8528825f011c3c1823b02ea043c67c8ba7174a363401685ab0caa38847718ea51956070c0cf8d82821f05d4097854102ea04bc0878231198634640d58249005a25542d5423182c6198c71086570cee0aec0ed8c90825f372468b8163005a1bec2d5410f82ea043c68c8163035a3bb2087c175047600b42d586550cae388433c816317ca2f8c037819f1b6501be0d481dc808708ec021806f03b2043c6c58d8d0a56263c26d86691359043e346806f03b20354021823b131e043c3348d1709b626b206ac2ef19bd01be0218175057a03540ba87830476121c1188cf91b163634037852b084617940978d8e84631a3424381750476207c05a8c9101fa04bc11842bd8cb21f3469585411a8103566958d411a8614bc164406f8f0600b42d5865b0cbe18ec31182311b0a32ac6c58d8d08c614ac25d84e1008a35f43c18d85005a01bc15880d519a108c6346802d0b56196c31d87bd0f8e32d411882bd19663234067c0e5019d1a362a085371b91172638c84679c8e17ca021c23b008607642338cf91a2e346466f85fd192206cc4b284db0cd225c2233c04303b210a4293823b05de1724087c1d9047617f42338783021d17265d28523810a1be2087c02d03b202d40c28dc91b7206cc23181e30cf637fc08744679956061466042ef9a5606146a040438a4e1e0c0ba87cd0592010c40b82ef19f202d464842ef805a16ac32f862305de02d46c28d8b1b1a118c5fa42ef997632ac6618cc108c61c0a164cd2b19be35046a18c9d057625540ed4249816a077a118ccbb1956330c65c80f712aa1ba2021c04319f2346464880b50366203a021c1750a4e00b40218231089e119c75c80fd0cbe188c3d8819484632ba41128487025a016c02e81750a4e08c412482c904a212ca164c2ff1db22a342f94249816a148c5d282ef07c21704259423196222c3c07e82ef0b91010e3c187bd08c603dc32f86230086119c07e87c7032b362c6c68d8f0976065207eccc10f8a17946624043890e04b402187830f7a03dc32b867900b60174574823b046203dc32d868d042601bc16e82b1096616a407e87b50e522e9c5d282c881fb16bc05a8065049235f2037c0f70cba18ac01680fd0f7601ba118c487025a016c5748b11161e32ac6618cc10f8a1ba42f28cb9198a0af4118875b05de16f425947cd82ea08ec32c8d2b19be35045b28b671a860aec32b86790dd21f2669c819f815e0d24298819e8f8f02d43da47c59986108c66047bd805a36e46c28cbb08ba1ec23ddcd7d01ca33423dac463005a37b23d8c0b51bd91ebe26787aa8097012c1fa47ab831a273a3d4c2f51c291b7622b847d02461b5436b8e210cae04840008dd0877b) (q (ReplayFast.packedGroup 6 0x81462d80c90016027437e842b0a29029e0a98d56811b32e405a8c6680e700f45df868d013601cc10380f90bee19642b0820104a609bc5a285ff137a1c1c4788315129d01ce32c806d80da31b40a98da280db055c0aa8c5e806b000401e8bbf0d1a00d42b08057005a25b202bc083178d00d601e868d1c22023c01a86150ac6015c40f82c9181a014605c80d0806b384401e800908d62efc07f84870b0200d45748487044608941278b8a806b00f45df868d00a2196401a40519c2205d401e846b177e121c3468659005a077433d86770d16382c0378051103e12bc2d7806d049501460ba868d03ba19ec3458783054a0a0c02885af12a6092c0368ed880df310c63780b3181901b605a80e51919014624384b3190a1bcc021c8f5101e25ac4b388a512d100d662f8cb51b4a0ad46ac402d8d2e069c0d28cc2800308ec0218001174a2e9c04280970df10006021806d1b0e014401681751b16363429584bb19f200040378d2b1b9a36247198d85006a0c8c0f7406f8e360142036c051008600040368d2b1b9a041c6c4406d808601445d28ba719f2000458a806d1b12053c6be40518086363467c8001189e04dc69581511b1205346be8aeb0bf6360a021c001008605d4214807301aa04cc5a3810e8087076404b868d0002010c0288d1700e6337c6e68d151c6634445bc8c91020e158c0378d1280e71c6c02140518d1a00040a5813316f2014464e8d3f1a8238cc69d81070ac634f4037c0b906462182028c0010d1a2de40a3814b006e014458a85611b8a32fc08e8bdd1b4601b46de833b017201d417c886880db014401b8716808700040218d19029231c2026c04d1842055c68a404d829605246364043800200ac0218c2102ae054c0268d1480870004015814b0292051c0218c6c809b341457580478bf6343a021cc5f15d617ec633402b94ca05240998c32800308ec0428001174e2e94015803182ea1be2016c037167e08ea015c0010056313c0ec802d0ac6361c04b8d8b1b1a14ac67c80311b1238cc6c28323131d00c66c58d8d0a56117423d81091b0a00c436b866106fa363c16e84728063362c32b83c300623342016c02b0002313c01b8d8b1b1a14ac25d8cf9008600b465580470ac2362402680511a56071438f86dd066e0b741c9404d88ba126c0398d8505ba1e9c07b40478f06068c6c281611a55010e22e8321065e138452e8d84805b00ac0008c4f009a00dc6c58d8d19f2117424d8d8501ee197c3608e2905ba0c0c1be8d88800308ec0008043168e00b2021c047000100b6214800382ea148a000c045005608ec0008175025d000603685630d1a00ac11d80011a2e308401b8d190976344c04287f5192202e419d873510d2337c17c8b1a800301b42b1868d000603f40008dc1198602e440f400180da000c07e868d00de00046df8d41198211fc05c86368003067c25d808d005a38cc0ad842d07860004018816303be19ec33b86650d7e3a9428a833b193900b625d802d008634ec39a8cba811b067c046406f81fa158c346806f1b7e33040d980ba80df11740378e33014e06ac0d98cbf021612ec32f86570c461b0433c837d086a07920d5c0bb014d058e05c8c8c8177285c41d836306ea287417c8a0e814f32f40d9808d885a0f0c0188cd480df2c54037896d036632fc0848cba80df36d40378cbc808703dc191808d1a79000e036868d005631ac6378c71008630340d980b90676077c33d86771bfe18bc1e180010006029a021c02b0d1a31bc63880bb008630ca091c83b06f228a2084c2df088502ee22e81ad085a042a036c23b010a01b40ba8429008e2d1c37c4047885205d402340ab88c600d41598d9d024501b6022806c805b00b437086e51c4237fc07b83c31a7600040d68ea480db1a34015806d1b9234641248c7108ba00dc0558cc3017615846e281ab1a860424331865702c506ae028849b1b7603dc32f86c112da06bc6d9807305ba126424e84790b6e04c41108da681771e0c0d18dbb1a8603dc0d5842c815700ac0368c71047600dc1248d190d1a02ac6a18e2905ba0c0c17b8dc51b7602ec091406d805608ec036812f83b22cfc01b8c21030a31ba036c68d005605d4049806d184204bc6488af30dc6337a097c06d0056308407ec6cd047501b60ba868d005601b407e8561025e067c0ed8cc11a82370c77182570af6198c6e582dd0cae11cc2b985aa83b7067c2168162833f06b40d98c9c82c70f0c0188c150ae60bdc1cc415b88f611fc69f412f82ea03f4049812f15e631ba097c45d02ea04bc1e1803112da06cc646412f8976197c31186c109be25b40d98cbf08f617fc30b40fd8f0603f4097815b198236e40b0cee30df603da0adc1ad0f0610b42b983c2825f34ec0378c9c81fb1e0c0d18c69181a01be07b81b3085901b6015806f00d902ee4ee80f6811b06b4216406d84761a340558093011a01b469d8c3305ee38a2046c23b02ea021407b86570cf202ec3fa8c3280df1a34015856100de1e0c11d8085011a1fd4634408d82ea03dc32b8679011a02ee0d681dc811b30cc1818ada80df19642b04045812e0762015c02b008a0c8467c8d8b1b1a12ec295806f02ea0582037c45d1d660aea022c04500de2d1c0ec8429021d01be0ec8429008f08ec042818517be1be2022c097005500b622e8702805700ac022823b008e) (ReplayFast.packedGroup 6 0x142c13081479bba380c097c42f086237ac292408d907e180c41c406f8ffa180c3fb406b80de0004046812f0ace15f463e846b139239ac129800980ee00f46ee800901fe143c1c781470a2e37dc0578bdf17ae2c3c5e08bd315de1c94035414781fe0524226820d03f607e414d412f800201bc0468551028e04761c583f9004a04740978781029303fc70c412f807a10c46ee8009025d051e2a8808d0722146428b807701fe094c2e2806d1c321dbc3018776811b02342b384a718fa15f411d84cf010a040c71e89e71772024c287844d06220e8409d8ae900ee26d4017802b1db104ee14c870103fa191a046c23b011a0e2c1fc84cf0a4a094c3bc408d8aa208ec26783910bb610841a38e3d020e094403b804d1db223dc14f808c820f041c152412f87f203fc1c78a6b18fd04763bc82071c09043e0c8850a820f09ac298872307a2172a07cc01702dd02e605c8ca303423272062c0af0a2e020c2a88481054a0b142878d47089a0a6c17686a08173069428f40ad950e2d7c588406f806a0f540e98810805f0b2463580b91819001607b8c751b710006037802f000a000405689531b1a362c295825306ca35f407c80dd1b1102b6037802f000a000405685f708ea00f404b8ddc815b02b46c5406f80020014017806f1b16254c6c6852b018a094c6c480fd9afa0d9407cc1590286313c695803915e503161298d7d1b1a14ac5d28ba706ca042406285e51b1e16f42dc860311d208fc0318843189e00f438240c595662b4c47883790d52018c062406f805e0014000806f1b12362c6c6852b015a3a1404e80cf9afa0a942db887d05062ac45688a7706f223bc4a68419180e304a056cd8d0a5602d2037c005005e00042358d8d095e121c6958e110322352c0dc806e806700cc103895d1b0901be6c58d8d0a56035202ac701047101465588607155500be000856101ba158401780010ac600146c580510ac212b42b187a91b0a12840568077189e0eb46be8ba5174e03fc01e8e11011e334407283a907fa363c0a085bd0b7208146958bc70b9a0aac380875a80a31e0c028402f8002158406e80010ac2158c0028d8b005e03e470a80519b0a00ce0378cd0805f00040028d8d0ac615846c5852b1afa00bc2f085f7040a00f4708878319a235ec5df810702ea36140198d4b189e116c06783df1bbd00be00285610ac600046c68d7d00a20c0c62782f51b0a00bc6c5845b05fe0a94235852b007a38445df83b102ea01546688d4b1956044433786730c72188c0678195040a35ea028c56108d612cc03b8487189e34ac01a814100a103e666882f51b0a01be22d8033040e08046c7806f1af5001607c80fd0009042e084836503a6035a07ec68d01fa025c4a9810b03b103f604b81d90176074453680fc821704240e880d6821321fc301887681fb2b4400c894c81f70ecc26e40f9800a00042b080dd812e384206bc979146102b61fb86e6806b1c1c0568880801700d4479400580160014000803d177e158434680dd12a62dac06b40dd816a094c01e80ff0b8a11d41d9807116d601dc020801d00a60fe418385cb072a162471140d7805a03565368a2e8193160c71185cb07921242005c00500022b640048191007a1a3408385630016254c2f984b508220c140278232801702d412983b3054a0a0c5b58077005a0be441d8a1d144a24744528a28800b002c00080050192032c636813f1865032e0ab813d1a7d0326000800b000a00f434680c900822db446f83b30ac602d2064c0c9186631a409d8c5f040e080413c8c73182a117c62d40c9827a054c6a08d3b1a6600bc22d8207040235146678d3100df0ea42f2856a800b00f45df868d00de00b44b6880f0ac238440ba896b000a1f5c299400592e225b44b5860d000a25bc2568890813b081c2fb406f8d1a01bc04e8561040e17dc1b240bb90ee181c43e40b5968a17fc76d409d80de1a342358207161617dc4ae80b504a6027427a89a4813b158c2fb80af07163b64028c09d00a226ba05acc1504f231cc63483a9134501be04d868d00de15844c7881f054a0a0c05a406f807a020c04c817501362efc34682a505060014037898f103e02d648089a5113a39b4059c6490d5101be01e808301320024152828308d6026c07f856306b61e0c03785f712a617cc2ea85990bae104405a80b300f902d61c580251bf502ce25983fb075a019c48780d701e602c43638eab0f2501be03784ad1db2029e04e898900ca228204ec09d0c061e4204ec603113501be235805500de01f640e8607104101560048055071602ba02ac4b31ca20fec1c88a37075a12141a4820d00aa1054039cbe717a60ea4594405588222a341148055019501be23580dd0de60ec47288067079a0f8c11c889100de1e440328607130d01be44b88930776226a002cc4318e230cc0d081dd0cf619dc3328e0b0009014602880650c0e2a52028c60711d900d630188ea801700d4000803d177e1a34039802d0016081c2fb80510ac201bc41d802d0d1a02d413c8a3080df30340ab8cbe80a3000401a87ad001700f45df8073005a1a340368e1102ea01bc705867703c2029c0058c0d16da0142037c06f02a6369c6ac81111969002e0368e1102ea121c016868d014e310c6378c71182a30340378c6901f612f403e866f0ce60a9c22d80330cfe188c36184df04f2))) (q (q (ReplayFast.packedGroup 6 0x77429381df020e027415185c511ca0ecc5b0409d8546171423987ef03c2370c68b8c6f1a8202746dc41df89aa07640ed859d025204b41288827085e1de435983f7041208d411381df034e033c0f2c06f1db201a40f1c85b0c0621520efc1df03c2370c68b815118dd078609d879f0c06284450c41df92d223e44b289711156258a0eec0c50abe076408e81db09aa00d41ea8107025a123c04f80a303ba0e2c49f85ff128107761c88df1013200dc03381a683b733040e2cc9102fe328a0d9c1e7000106be62181111819069e6218c71037e30320d2c1b91865067e68a8c6d026e34fa0b8cdb718d2051469d415582e205546a181b51add05c66b28db3037234e20b1cd3f19be053c6994155838606f469340a98976137c2b4845d1a29022600080c50abe02140c68b63006e00fc1f68aed011213545b9815507920f6c05485cb053a229a0aac359074e0e42054c3c907b6172c10185c2811300040c687ab010a37e41f680c50abe04740008b63086202241c882bf05461aba044c42117860d6202cc3ed011202a402c8351015d03162ae8527018a37246df8d1702aa35b425f81e709aa2be46a081b902c6330419d87211ca631ba0b1c1e7023905560628d170aba36fc6e48527010a06345b184d5006e31bc36f87ab1a8212e405481370e6a3302062c55d018a079c0ec810f09aa07640aa84ad09460f540968b73020d05564e4813b06460554250812d16e6041c5048a1506fe20d20aac03503460dfc0d28aac818b03142ae8527010a06345b184d5006e00fc36f87ab07da12e40548155095a00d41ea815701fa05c466180b718e1055e69e8c33016e32720aac35502aa055c0b18323029205c468c8cc318e204dc05b8ed882e3070c0e282a11971058e6888dbb18d232ec09b873482af2f645eb841482ab34f46198d3b02e20b8453f86031509031606284ad0952128c0aa4107820e350c69381bf193905560ab81e703b2135408e83d5025a055407d415788261034268818d02c5054e6e08d69037e06e465e86591a79041e0a982450372330a062c55d018a2724209810703ce076408e8355021e04ec191814902ab054c0dc817f1a31054e6b781c519450526509883506da285209dcd1102fe359a087cd6902fe344a083c0c5020e12840f381d909aa04b407d41078826157401a81e703b20f5408784d5025a03ec08e835501fa097c083411d89aa2dca087c1d91d46121c45980fb01fa041c1bc84db06ea2a52083c1a306fe0da454e40fd9b82071465e40fb99be05fc69340c589a21eaa04ec2e30af501ae6fb8870801316c42f28a9a80030274004800100d6031407d8d891b1614ec4a9825301f903ee0358ba5174e055c0004009813a00240358001018a00f407d8097032903ee2b3811d021e352c6c58d8908a2159c29385af0722176c28c8517195603ec6be85c5137e05243a08d2a81f716bc12881f700ee34ac0d78cab1a562944019c04913310026000806b013a031425680fb00021544253848100d6362c01980091cd50316062823b02a63a146c5866b0902122c6c48d2b0a7637341b240c58476142c04b809302a63a1404284cf1b162e9c0aa80c51b12159c18f810704a207dc6958dcd11ee0a7c6c140c58902129c2a880c50a1e113409d81f71a561dac3018762819f027c03340c5894e15442568d87058e0bba04ec06b000202740628ba51b162e9c0cf85f71d0a11d46fb851d0902362429d803d019d067e0cf8d8a819f081c6ee8097019d067e31080b50a76189c6c440dd826e313a062c23b1b16054c742866b016a120429d8d88813b000403580c51b16362422881a70a4e2e945d380dd1a96067c65581b30bee17cc2ea809d08ea37dc6be85b7137e30f469541b39956352c1ea803514a206ec04f848b1662360c6278a4b1afa16dc0ac8902833f30942b340dd821e069a062c00100d6069c0aa846b018a17cc2ea819e818b01ac00085511b0e069c2358d8b02aa0f5401a810f01ba00cc0628cab14a202dc58a8c4e818b3b1c04580c4806703742358032834f362c0aa823b02a633e4267850b1d0a05d4049809707aa00d40d98d890ace3094655809f034e363c0ed838b1d9610246e68d2a83b738246c281db00ee313a0edc15105c623ea0d9c5510a1e361c2408cf9174a2e9c2928035036632ac05b8c4f009e01dc6fd82d1060a15b41f041b3890211745d38ec716f20d346958c4f026e3ae432e86a5058633ec2348d84835f051462741ab816e32aa0d3c5b10bca25420d2c5ff155d068e53f8a830c1a2a120aac0ff020608ea0a9c23b099e1d4a035c00100d617dc2c785f7034a11d407f81a31d0a02740aa803d040a054c6ee808f054a069c233848b0912015414d41a787e61f920d2c5f309963a143a941a38bee068c04b80950cd22c6411d414b829604cc09f8d148297337c0a58d3e834717cc2658e850ea6387401e85f708ea03fc2f985d509963a1404e8ddd040a0a94047829b033e159c61281a3087a122c2448054834717cc2ea8467064a02e4154419f8aa2143c13a41959c2237741298eb682e334f41918d3a82db05d40b6415b81160d3c61289bb0e462b82035c06b02b600020b1c085020605c42e78cfa82c329ac2e5415b8102042c2a0815317be055e240868482ab11ac31341538a82151c6e1406b800201ac04b809503b2) (ReplayFast.packedGroup 6 0x474285f30bae1a0c00480d5019e03ee0f48093054212940da8b6b0139033e38c8627036502b669e8d690372370203dc3810d6d016602c8a531a65016602c81371032341202ccc21026a317a023c0470a56012668b8d41026e31ba023cd431a3204dc6384033806636fc29d8dbc806714fc2a28dc2804300846e0852b1b7d008629a853f1b910026019809700120e340108049008e3844701855f00fe0c2a024c021006600241c68091012e142c334816f07da2bb409585fd0862110415c8299104e166c1ea8035015a1be45f18b0f038e2f3a023c021020200cc004838d0eae025c0ec8091021e01242af848b00fe07dc76381a30276209c02381da809300cc004838d012e0764087802102021d5c04884a9094612b432c84671662076c09d8047816e00d2010c03300120e3404b8095004238447018ddd025e157a010c03300120e3404b81d901220084365866902de0fb402c855f0862110415c8335095a166c17e83d5006a02b409d80fd016e2c3c37c4021800200cc04a809703b200241c68021008e2dac2af807b05ba149c0ed80cf0152051407d847d046a16bc24a86d51c420124090814784a6058a067c3d501530a840da407b871a1d5c62e84131bc60b6c17d804b1386068a025c489009e2a32023c033012e076407d8021028a11f411a800905ba0244293813b013a126436a8e2104da084c019809703b2000415088f703f100860198009071a025c0ec8001012212b42a98387004204ec17e8631066a041c20985f307a9008601980090002154c1c384ad09460e3404b81d9021e1d5c01085c903b9008601081db020e02dc38e4009800200cc0488095012e012c58d80471c22381c0ca86f51c0637746f5842f08622f1c29285f7006a0f540d380cf197632fc66280091981011e01980010096025c054804715da04ac14c81f50771011e04b809103b2025458d813b028a011c2aa848b1d8e043c09681db05ca02dc03d883310a20294403407b862e3ad2023c1450abe0e241978b2f00f6076c171814703fa054414e80471a31051e4b1898101462052054c033012e02440ec80950002012c58d813b020215742a984870cb22ba43ab85c9028e05bc1f68aed08822c0c19a82990f6e0bac0548be51622071c5e84147821e076c05b81e4809700cc04a80970096051c000804b0f5e15542a98033012e0764048810f028a069403b81d9013a04ec17281af930a180c4c441a598c20a8415181f902c623e2025c0010066025404b81af009606547018ddd07aa37ac21887ab015e041a025c0010066025c0ec80910a4e06942af832f00ee0c8409d804b03761be45b38b4917aa06dc5ee41bb96ca2d1c5e98bdb036f0b8c05541a58a4e157403b809703b2024404a813b034a05bc1f68df900b212e419a87b70e2a2d9c3388be517b21cd4588404b86420274025813a835f17dc37a80970cd207640488077027606960d980a8834731742eb873b0a49067e0f0823082e3310c0d28c708097051407d807b046a11f4171804a82c7058c0f78da3026a345209dcaf115de1be411941119a2604dc69e40fd81fa34f207bc19f1b8a32fc0e38dae815322443cb87f0811302a410a80891b92370c68b8d6d19820b8c0a881bf12c5022622d808881531b843728e0b1bfe02a40888ced1ad6054407b411182760d4c68c8111192104ee6e28111197d02a60d78c70811302a46ef8d6e80f704ec6dc40338a4e000404485550aa606ec01981e700f503460f0823880f7380c0ec87af007a135404c81951bba020c217844f025a01c403d8dbd01a236fc69e8d69197a36d40db840680f70c2c03d8d671a7605c465d81b70f2901ee0f081a300f60c8c6b68cc11a820d9c63742399b6e08c61728c68836b06d4118422392fe078616f82e118d90026171800880f7370c1918db68067000404481bb03ce135403d81e70aaa1ebc2a985270472076408782231db200cc0f0422389aa394a019c5af03b2043c26a8b7301f6051411a81db044600ca0f0c1e106f208ee40989a8847307643d78145054607ba11ac45108ae345a0a2c1451b85088e07d81db10ea088c0db8457188602dc172869e838336f4689815118d506ee2fb86f5046906d60dd8c9d036a328a0ddc1c10376349a11ace850bee079c26a807b03ce076446c8555021e154c2c781d9023a076c26a8e53013a01f405b8233984231bc0bf8c42846332e469c81b71ac9088e6768cdf036e32420f7c1ef02c5022600080890bee1bd404485f31d0a00040f381d9077e1354111823102520a840fc88f9049a1c6c0fe423183ce17cc74283bf03ce135415081f911f2394c04e422383ce07642f98e85077e167426a85cf0e32157457c85390366043c0a482a103f213941af8379106d043e0878dbe842b31bc638856918d907f60fe8d151842056468241fd83fa05340a78c6c83fb368c0a88c5e83f737146b581bf197d07e66b28d0f02fe36c20f7c143027234120f0c9930bfe26420efc27f160a2bea0eec3d503670a840aa4089811200040cb803d16c6135404c80831bba0654217812d020e0f520cfc19f02a231c460681c718cd067e68c8c91038e343a04ec09d042904ae094812b002e2caa07dc0fb1a81051668a817f1ad502760cf8139028a3082044c089000206cc26a8e53013903161738920813b031408e81d903b6)) (q (ReplayFast.packedGroup 6 0x3b40008333064200842a5854f010215342938ed9005e055c67c8d890f0a02ac6c240ed921238b419e819f035d032e01080cb0001035e00084f90042032e2a5854f010207642a6811d168202a419e896b12ca0de440740c988e22a8205dc1771acd02b62f58046814f064c23882b68113264c301898c804300045a080208107182408840818102020c69540878c320002041c081019630ca03fc9cd11d500860008619004101d605489b2809f02ec043402b8e9e00ac20981f080571414263874e8043013c015800100ea0084054810b01060b14044807f008e11840e8878903aa07643b987710a0213c427f84591c4602b41ca879d07310226010846103aa03b203fcb65035a2f8a03ac04f005601fc00084fb00ea18a476c80a902aa0a7c3898b79067e05c42d28c7f014d01fe015804f00ea000426b807f12d61da44078629147a13e44b48965064e1ab408e82b112ce32144b1407f83b202a408581d11db213e408e4075800201d40ec84fb102101d629e807d03a2042a027c02b009e051409d404f805600042ad81b30c2a079c2ac804f054618a42e2846d09f213a42ce80c8809f013c0d98794809f079c27c811d020e14f2015c12f005600dc0248bfb00ea000402780d701fa01fc0448b6502662d1a07ec04900562fec5c1825d16ea04f424280fd0e8e2c3c5d28be306ae1b4a06bc12f0056012401b804f17f601d4000813f028e04f403f853716f202a441d80d703ae076428083bd024203f209ec25d096a0c14487412f827a094c0a382a10bf604ba0a3cd431a3204d46d3413f96ca2d1c09a8bc0827b01d40d989b2825f367c69c81351a1d048e30389d48177182405d411190ee180443d4087939621e203ac087009200ac03a84ad00ed01d6043800100ea00d41ea81d30215021e088800080eb13e427484fb09e604445fd802b009216742e784d5006e01d445684a31bf6021c723876682231564087407f809200ac5fd8ba51a5633e4044807e821734ac6a581b91b1903f66c387511a7901260a58d2b1b9a3622015c049005634aa07cc48713d900b601686d081af042c36880d680db01b46c48d7d02b2313a026c04d19f2313c0a88d8881ef134c4a440b9805e02e462740dd83fa088407b40d5885e10c407c812c819f138c21384e6818f20f43038838817306ac6c340b585c6248c1fa40a981722942044c5bb0b82013c17980768103085c09f813d18d901fe09a81331af9012601580dd19f1011e4608364806706d4010c0a912d9001600280b480132a6430088ec800b181475e860115a900060008005012e00240f4400580120004002819703d1001600480470066122c000807f00420e54210839903d207dc09681750426016c02485af0b2209442d4875905aa172c5a38aef178207b40a68689000901262458009022201fc24581f70c420fa4257824d03f900ce0198001004200241ca84210732011c08081e9011e024c5e3874f0556103c20985f30e3601242c88b710e0216a43ac404981fa0fa4040848715f22ba417f80c700b61d64112822f041500ce00480470066122c088807f00420e541cc81f7025a016c067859104a216a47268365168e2bbc0a68bc0806700040108009072a10841cc8047020207a40478093178e1d3c155840f01aa16445b885a91659008600480470092008401986590349012600480470092122c03f811101123b1c0fb81a504a207f41b240898012011c024848b022202d2024c1230002002402381e9011e024c0c68bc70e36000400481e902ea012404480d701020d92044c0d706ca04240d3815300c60b32024c6150bc217dc2f9858d0b1601242098e2f06aa0c2c1ae80891b69048e30a804701ab002400081e9011e2f1c38d8009016a002400080d5009203b4040c0f7053a07f2024c101090e1722023c0090002011c0978093031a012409180810b220e641ca830305e20a8412981630b960f442d38b6b0c6a394c37781b5003618fc0db4081800206340498009004200cc240825301020a845b58111036a06da040c0810a7e345c6a081351b49048e0248001025e063404980470012056c09183990606051a0adc96d0542056a091c049000204bc0c6809300120a84091815b96d606d2091c12105460202090c123142d02063f58da080930004097818d008e012404081210542051423b81b5015105160d980a98c1225aa040c0010012051423b8081015225b2040c059013a0a742df81b50bee05ba024c001025e0634049800903460084019848100920a8408881b7036a1204040851d0c42132c0ad86a2836f10944b541118be6132c28e4049822214fc02441a58902148428e8621099a39a435141a38002002409089a50546116444e8cd518d603946d04121824200020b7ca31107622dc0318278828b0004004813b00b2027414e85bf02aa17dc06b413b836625b2097c00903d2000207dcd591b4a05fc68240478012000402380fb025e03f40f4818d036611dc054412f81f6008401980090c42189a090c2a300b104460888c6a81fb03f41578a2a81fb184430540fb808e033e00480b4808f000400485f30bae033c07e85f71d0a1a0c209840d082203ec2238047021f0a8c0b14047801200043d187190c4e011a07ec0210dee00ca07dc39507320b440f480fb011e0bfc38c80c70c4e120c57b874e819f) (ReplayFast.packedGroup 6 0x2704408416f8102032c00c81070776299a0a5cadf029603ca08ac1f315bd03de07b8801052604520b1c84d051620fa0adc1d318a10446088815781d21dea0aac5a707f20d020a5ca031092027c49541458c02051209ec601128d03de14a811481d303a407b89c709f617dc2eb81e700ea081c41841238832105c2f740e984a603a206bc0d70afd03a6074857f01ae03a6252804f00ea04f409180f7047a052c475828f01b23a0c03185f90c9a2b1c32280e907c639020a5c04f00ea04f409180eb029601fa091c097047a129408cc1230c1223bc08c8ab082471844091811900a104f6043813d14e103de12980f71021047e060811e81ef094c07b414981b20d8c72b8ba30c820edc07440f7847a03dc0a48951110223cc56a80d90032045c55a414981ee01d40a481538196252a0a4c60714ea21ec09d88ec825f1c44349828081ef17fc07b800b006a0524126812f07a9052600c824d0291052e1268b6f028d05262ee80810d6a041a0a3c0d913b6379407741458c0629c209fc87911d62b1c4d38a7312920a1c2fc413d8c0a29ca09dce8301b22cda099c5e91911047e4de8a7280eb0a7c08f80750bb2311a08fcdd300e901fe091807e82130fac3a44009801223a203ac29f049a0424129823b04a60a8c08f810900ea0f54090812f806a17fc4e08a4c80eb246c40489250e92074c08d829307c62eac03a4121945a293c4e0887a823f0424129873c802f211c432801710b5046606c81168213042412880cb0c0604640848251047a086406c80351022045c3038ab48233042412885dc821308f43018109023224a44bb80d90432291442381178832045a08cc1090c06046449089050de21a1c25b8a4710190466129803507aa043c40841098c0622fc301888f0c0608f445c88a102121ff208bc379114504564178297100504460f3800481fb03f4526410f87e2042e4f78de5148504262d1821a820f180c55a40fd8bfe293a078c7130c6903b64b9899081bb0e2c06640d78c0e18244a640d18c0618244a740cd98fe12b42b240cb8c0e134a064c62d1be60f9a063c607108903064de860314f5020630180808177182442140878c12021a05cc38b061502de2d1829311a102d6218811509ee20c2036c37900d900262938008815b00f40ca40a987461052053c3a5024902762a48576810f181c53b40838c1229e2040c60714a901d65d4875480db1064060405d8736107c35e40558d760f9a026ce9b1512171201dc5250abd00be11f80690de21a04074402d855a39ec078402b95ca3bd402a4021911a0a3c46440018042015c000401788321c22006c08f01990006010871b004200040068017005619b44088619016900ae000800d005e005c01583d4802f00bc00680210002005c01685590ab6149c2d7804d00762d0430c819b016a18a40d3808309aa04b402dc42f0139013676c808d0ab2079c02681a703f6054430c8086809b029c06e812a805b005c3938000802f00bc00680210002017400b80b91682155c01680ad0c51005e15581011db2023401684c9014e1aac026848708ca2be457489f502320bb400b805b0eb205cc2de82d880bb00bc00680010056241a017c00d00420004245805d005e153c393405d8042122c00084c300ba00840fb800d000201d42a5854d017209440368ed880bb153c28e403b997e31b405b8dbc805f130c28e80350a9a02e2006c0210002003401784f909f600ec2ac854f0ab62d0430c84d5025a04a4247835708360c2c02e80a901ba02042048223197902a62ac855b061614f40e080d10152052202ec07d01ba031a01dc001005e13ec27c800d00422d0430c84d515f204b4026848b005a14f2017c0010e4e0004006802101f202b4252400d80420404000800d09e613e427d84e9147a07645a0861909aa173c08b8af9025a04a4711848b091e00bc2ad825106ae17142e585ed078a0f1c438402f807600b4026882712c500ae5a0802c801b008400085eb090e119457c8ae90962003400e805d149209441fc802f1c3613bc278802b15c102d615181fc80931ee47118c7e8077012471682e3007502b630c804c81570c3c43b40498092313a054ca0d06be282a04ec4390a11021e0438d18805f040424384b107f200ba043cc91037e33b2041c321066602d4040cdbb197606fc6b3407580420004261811e8093310c0bb8c208077344405d8d84807313e472c403381060422017c583092500860178021007201d4056402180ea00840438048804300840178001098600cc28e852105ae230c03a8039010200ec04e80ac807701dc5b583f900760c1a019c0010042130c017803900ea020408780a9031e0a8401940a9805e07a2040c471033217ac28140758002386c0104039800200844f0802f094a02a40248471010200e46ee819316d600bc03a40a9894a27840f48199021d022e0d081a91ac900be000802f09f600842a5854f0c32012405584fd102202a404584f70a9a130c12985c5015e1614751850f089902a6000802f033a000401784fb0042152c2a780490c522d0405440ab8eea014e301876c805f000401780c900020084261854f0a96153401780490156032c199881100ee394c1fc8053060d032e284846d0f022042055c02f006e000400788ac805f021c06b80210002152c2a7808103b2153406583330616)))) (q (q (ReplayFast.packedGroup 6 0x10a40af8267182d005e0c08c8e801b2bb4130400981d20024006858f002e0842005c00b06ee21541b98876802f06742fb400d8012007441485870b3215e407480b51c9e13ec0f385270002005c2f0817516120a0434c80970d36184c017807b040a003405b80890f661f0c06487d4805f00740748b27008e0a6a00ec047001203a400e804b01e226cc470821300fe035c02781750bc2000414086950cca005c58480510bee17cc2cb8e4708f2025c01740518a02376c23c802e809726cc06b84e50516021a017c09f1cda193c319867500a22b44556851103aa0dec0e580c300c609b200ec00911be005c023804d00fe035c02784a5047e017409f401780f20024414809701d2079c58480b50b0e393c27d801700f6081400e800d016e0224303876e801b023c06f80931052161c72785a1001a00ae73f8713063500360478025015e00bc066800d0b5a00ac093805e803b002403c84fb03ce01ec414819101d2005c04b8b090b0e393c0258077016e022400e843d0552150c0308713025a090c30e8c40811303a458480cd011102de27d8025072215f4017404b801202d402580250e2639fa025c00909f620a40f3807b040a024c0748b090b0e393c017804b019a049c006404b801220a42c38e4f09f6079c07489c700f600bc089857d09460b4c2b083450602012a05ac413138d02c604f89108113002441485871c9e13ec0f380e9005e01ec28c85ad040a091c2b0407981ae011c303807f009e2cec03c84a480f7011c0048b350be5011e00486a7008e00244ef8e3500fe0a1402789b3009a1d24252404780121a9c03f804f1366011c06b4079828e03ac1f74051810e0fc4304872b00a1017600c8118809b02ec526404781b212944ed86410162275a017ce470d21005e0748b270d4e0a6a005c67d00f5002600b80e9005e00240058951101a248444783b3008e079c413809712760134482807708de0b040ad40478012002c068894a80170024017801701d2002c0f386031292202441389311116019448d809712720ecc4a1804d11fe01dc158815a80170024301813c801300bc00b817500020024023852703ce055c0058827012e0174097861280bb017403c808901621b1c1d986a9024638ac542408981b2275c7418a0680f30fc40b1885b10ca02c41b884191d31017603788cb1172234c05b80eb04c5002e56a88811466002c060801907e21cac55a404780120174044887b145a2b4c476807914ea186c3278633012e011c557806306f63b02044c05d00122a641f880790066241c00c81730c121cac53c405d801200bc56b8ad4805b006455a400981d2005c00085e90bc6179c06786030012036406e81e7104e2c9c0ab82830296192c327849f0c66038404b83b3016a04240758791005a285450683e7144500b604f802d093e01741f383751c1e267a02ec82d130900b604f87c10f7e17bc53f805d00ca00b41898a9d00ee02240e980c318ae31641ad84ed0b0a1d7a084ca6114ae0f9c53440e190aa0ecc39483e7012e217a06ec00901b2180c0678033120e027c03c8b3b0296193c31980470f12018c05e405595be015442a40098c06033c00085e7002e00240f3882702ae01bc46288b5119e186c1d9864b11c6127c04b83e711ad00263018008819f00bc3018879002e28ac0888a730c36193c319809f11d62044031882c80f701ec5498375155503360498b9a816f106446d4079802e03a414c8105002e037c0748299164e1f2c70680f101c2024c0b3402f8b5e00bc0a980170b5e00bc088860710f623b453a8a2d013e0c544d4402f8b5e18343c3860d002e16bc0888035137a0f5404f870b062a204200bc017005e293c42389290032291445f8bed0d521b1c05889d713fd00be00b816f0c06210449280e913f60a5c04f88bb1cda193c31986011086079c04b8a41005e25d40e9877c805f1e6c3cc835b06ea033451d4017802e00bc4a588ed024226a2017c079002e05bc08780e9164e0a0c0f383b3012e00bc05b891b1286042447f40b7816e288c4e0899e816f1744067898d12d61db43b789ef0c96194c00085e7093e1c3c1f380b7130a03744cb40cf87d608fc03189c1148600043c682a9142a190c0a4849f1436179c1f380dd141900be4048729103a0fac41c872d0e5e036c378802f0d0e215432880dd019d043e00b813d00f200cc48389c1008d033e41c86b110cd01e600b816f00f21fdc44583b311c622d42e880e90e8a1d0c0f389ef0002179c3258653093e1c3c05b88dd012e037420e40798012005e03c8603002e05bc0ba880d01a2000414086990c46033c49d86b51209033e1d98945082e079c293880d01d205d419084fd019e112c08b8904802f05bc00b807907e2180c087829b072e0632087c60300f2005c10c810f14321ad4314410f87e2043c1dd808880f305bc1d9860302e1005e0b783b301d21ca420b818f0c0620fc01981e7072e0a6c10c8ed90e721cdc00b86f1019a1a1c1ad8078831f180c3fe418d8032241c1dd81738c122aca08bc0db047e045c0318077136224bc63284fd126505c604b817082c720340b18adf109905c647388db111e1ff437688b882df05cc0b78a4d129223ac0b8887882df05cc01a800b07e205ba0b9c607006a1cf407e818d0c9a05cc39f418d81b619144ed881082e727bc1ea417187aa) (q (ReplayFast.packedGroup 6 0x163c12685870b32030c071808905ae00942ab80cd06ad0096086815f01720fec246809d0dd6022a005c00b0c32084200fc5b31aed002e004801f16820094023800b001211b408b85ed029a01ac2c380888017045c004846d0bda007c5a0800b09d205340618117003e0a945a08009029a11b42f6800b004a011c5dd803d0b6a0004014801109d221c40c885e105ae02d412a829916e6038c0948c8506ae163c4ac809d07f6155c13e8285068638b434a853d017603f403e8dff0cca074403686b91dc6340a05ac43b0b1e256410489f90456089c1148491016a0fea023c61902bd009630c810c801706440b886250352002c4f28195084200f40868414801706a43a7800b0002009470f8baf02f22e3a012c00702f22eb200fc1170bda11b4004816f0542053400f8625035203bc1ff8025007a08140b28141177608dc48a40258352009420a8001000e05f401fcb590bf62d2a00fc009029a0644236816f022e17b427485590ab61eac7298001007e1e8400f8b21008d00fe3d58011007e0c2c023c2a102ea03c400480cf0b1e2564092820913f216b41fd8047045a1d64003817d163e2d0c5a58add01ca0082023c5ad07ba1242012c421081600941748bd9008e05f45c7411788da0024089811716d213142638619073a049420a4117898a131c2648009022e060c20a83c707ae04940a285ca83070f141e88001000e172c0bc817d0ab2186459e408b91ee14f4625808b030606820cfc92104ee245a051c0b11236028c49e408791c2021a02fc05f05ce20320a0c1951776002c3a78bea80170d6c01282f90015009e1e983cf0746009a03fc19f03f1005e12d81c50312005a02cc0fb00b201ec0d6807f0282060467241ad983606046144017802e096a0d5c433177506a608b84c70e9611b431241a582a614c40d241a78fce368c2d88da8834b054c0ad84148347007c00887a0834333bc68f81bf0372324c48c8ce0833f067c0c0817d1a39067e67781891ae5008e01185f2832732844428c8e812710e422080928243064472940978862025a08ec1930241033608e8008815b02b4004403980720caa049c0cd012617ca0cec2cf10d6202c052883c82f7001c0bd817903022eca0bdcba502f62f7a09cc7f9033a308c63b8139186906760e181bd185903164448369110d017e5a980c4804f017c01340fb81f6067467581891abd06760be81811a1506160c28b3d16aa061c5a34185830a060c0c48bb2830b2f7c0c28ba482ff1cc40038bdf02fe2d1a099c2790bce04ca0cdc1ff041d06662ba85de832f0f945c986c882eb176413940e982ea03a46c881791ae503a60c380e882eb36c46b2817b1b05025e21c8319012d03be0ba80ee801f05d4007402382ea008a040c1750101002600481d880b705d402d419582ea3a0206ac17501a9064e0ba81de832305d426a403982ea00e20c7c1750c3d04ae0ba812a823b05d408e40ad82ea02b20c6c1750ec1062e0ba85c682ef05d4576417382ea0ca20b8c1751d0d05be0ba89f282d705d4550416782ea27f20b1c1750439056e0ba83be82af05d40b5415382ea0fb20a6c1750b39052e0ba82ca829305d459f414782ea2b620a2c1751c2104fe0ba8afe827b05d446c413b82ea242209bc17504fd04d60ba850a825f05d453e408982ea0222096c1751bf1049e0ce81d88247065c0ec41218316076208cc1751bb9045e0ba8506822705d4284410f82ea140a079c1811b0102be14c8e0c811f023c00280af1086023c569800903b21f6c0008277016e29c2057c94714520a4443b809f11d2036c079864f0c6600240ec81d1017a018c4d2408f811e2b440578a7111d2251c43b813b134902be00480af1d0a374c23685051d0e131c08e8b13021d023e3ed80af0012254c2f58253011e0d2c20040ef8b8e3a146e9834b138a13242368082815f251c0898a7111d2237c56280af047a09344d28843050e17e443b40af91d2251c06c811314e203ac088800903b20a94141887701de193c33a8a290b8e05740e8809f0392327c2868b05015e0e1c5498e2900ca30fa089c8e9022200240ec85d91c7238d45688947108621dc57a82411452074404f8ba11952255c0574111801207a2087ca2915761484289887715760e540128e66821b001c086817902ee2d1a086cba502fa2cf2084c8c904ee23ca076cad504ee29ca05dc0ed112d013602680bb115d03f644d89750482269a078c0091c2e03c2010c0210c0e1392078c6190bed03a60c08d4c813303a404c8d9281d305e40c38d74813306046a8400f801e0262024c5dd0e79005600a804881c300543ae40dd802a1dfa067c015073d033600a8e44818700545db40b7802a043205ac0151bf502ae00a8dd6812f005473c4093802a391a047c0151cb5022600a86fe810f005428d4083802a1132013c015004d020621b8bfc80ff306c66c814119d501ee0c4807b18ca04d461d407b829a04dc69b407980f234840be8d7480f306240c08cf280c300244e7405d810203f2006c009001a0762025c04b0c06020a028cb4d11d9012e0a28a74808f2d3c5a88414804b011c012804b06c60db4555404b8156011e1b0804706d60dbc42f404786c221741c18a9c804b2aec1878379153d008e2ec83be802b002400a8023004a0262017cd9f1a0e05f46ad4025804a03c41c4850e803b) (ReplayFast.packedGroup 6 0x1e1518003001601140048125042208242b88061019603440c1821e8007002400380210006009c150800d00fe0004301801f006624b200fc009054201fc1478297008d003600180270042001c0008e130546073400486f5015a007c0368109001a09dc060400d91022544031804f0059000e004817700060a9401080070c1e02b4141802480070934010800d040e000a006c253024a00343074003853e0024001813f009a022400085e702d1013e34e86a8808f180c5034033851a0a3c0cf40258196047c01a85dd0c0e006456f80b3020d0086010803300b500864a9804f008a03c4150804f001201fc010800900fe0094023800f00c623e2027c023001100ce0c58008800f001c013c1770011001e0048007004e021c0198055054202b403f8001009609dc027408780aa009c003808f001217dc4a9804514e62ab426c82a104b22524102828f00fd0156307800700aa016e078860e80ab02b4002403381da0002013c0070c0a023a003c001000e002402d8027027e384c37a82a3003d001e013805b001204fc02a8007000200ec076802904a602342c98033047e014202dc007004e0a6c13d804d801204fc074400d8012008c0068002804f001c0048177004d00ee52782771469009e3078009054209ec03f400d825e056c013816c800f001c01d82a1001900ee004803b028a093400485610ace04f4612800102f6026402d80ad0099016e01e80ff0842146428b81731306030c2fb403b8542001e5de8165010e0024437800700aa00f40c78145085e10c402d84331bd605cc01d4087801205dc272807e809f0a3c4a5404d809a05e40c38d5f194e16dc0ce404d809a06742db80f31a9101366578181193d01160788011824a01140488095002208445848209009a183c0bf8e850542025c043807f01be2452026c0110412084404a8091024a0114277832d0bda087c054810d01260a840434011813a094c022804d05460294008808f009e006406b409d89f20a8c307404d84a6093402280f905460274252804d023626ca049c5d901250296198860e81270a8413940878ae207fc2cb8203010d009e38a8b68803f007c01385b703020f62036c96f039a20844d380371206227c4c8809f07e201b2001c093030a10a4001860f01270a8c108408d8b8a0514108402b8056309c046870d183d02360a883c08117032c39f4031885206140184089811635c40448d98811735c40c381791af102260c08d5480fb32c465683a9191501ce3c580630f1d019e0338219130901be40e82190ffd01a6037806300d2215410c880680df003c3c58019018900ae613814f005501ae27c800a80c313142ef405b831e00f40d540558dea17da023c233008306b40c4817d189100ce0c780fa8057050c0ac8c18803f069c0138181003e0f62013c0271b5a16c46d540278b6e16cc6e7400f804e094c007802701e2163c108400f804e094c023802b001e0a8400680d30c1d003e013803300de023476c8047000200ac0048055047e003c413810500ee078c020806918f206246114055824a002407d8103010a01045e28030808f02b4013404181ee0a3414b80b7100900ae01380ad004e02340048ed9039e01bc0198125005608fc007882700ee078c0348041183a0a842ac854f1a3617ec6154041829e010415085590a9e346c2fd8c8680830024152845315ce0692015c0270002002c01984eb001201040be802b00c216d2015c03309d602342ac855b0a9e28846fa802b0a261eac6b0404199ee0a842a78d070bf63432015c86d0c06219a013c035009e00ac404802b0fee011c420802710920a2402a886701b621e42cf80411071015601388491c9e1cb404980cf11be1ca41d5851910be002c2fb85f30af2104c4048a3900a9011e00480270056212439688790b3e1fdc1268809031620e427280d90082219c1d5800b00fa03c412180fa808303ac46380a501e900ae01380090c0e1fec42585d30056031c126880b1dd20a3c0758e4b02ba192c347826503d603c4104402b8c0e009c42588df0e52174c3fd87330b46036c144802b075621ac20b839b07e2202c0758e4b0eca045419c864c8057009c42588df0e521ccc00588630bee17cc2bc84130192202c42c80eb0056065c43540279d0a3184005400f9082180c423400788220a84000805b01fe00f400382731c0e021408e8026800f016c1ce80470012003c0208007030218641d68afc80b7003c03b4047808e11c431e4047873a003c26e8047040a01cc02d81230302001c0c780851c0e048c01e800f01fe10c409b8077004d016e023839d001e137410281b0808f0a8c37a820c8083048c01e80ff1c0e02143418157086205ac013400f873a003c020804510de003a01cc475031e0022007c047007a00e41e783c51c26048c007830c808f011c01c8009001605ea023ce1d007301140a28039066201141c6804717c205ea023c41107a20f1437a85f502c2001201cc40f079e0f1419a8309060e051c09340379042269c00c890280230cf42a28e2c8017002c1518b41002100a64d4827712f500460088025806e003c00440118c3200240d181910016057c0868e1f0022009402d811308ca093412981310dd62042012cdd30be21754126819a80230024086815f1c3e05340c8800b053e11b408986250bda00e40b188710022))) (q (q (ReplayFast.packedGroup 4 0x494010817f015e009c01288f7054201fa013c0770242394c0aa801b01b9009607d805900822ba40ac80788043000c00281250012040c0a987ab026a02dc268812b000a0024150841507a231fc03b803f031201ec47b8bee803f01940334005815a03c400280390006002443780f101fe0ed4010801f054608041378619007a063c0a281490ac202ac073813b00ee0094003806f006e12ac10c89a90f2204ca012c08b043201cc099887b15922af40eb80a100f9007e0048003004200e401e8119004a21bc1da828501e2007a012c009015e035463d4021801221bc01c83b5050a000c0788299003f204401a83d500ba022c08580488033017c30180a2801f183c008800a800f226c00780191105000e0018619000604940038027003e0024005832d066604340528011098210540cc820e803f0024005832d021a00442368415031a13ac2b74007800600240a580068027002400d8437087e04040098445089202043a687750a9e1564038873712c200ac031829d0271001e0008003001601140e6800905420a8c00380510052007c13b87e110f6252c031828f1d0600bc327823f06620254319803b042202f406f816701360c74058401f801600243d280010052012c08f84eb0ab200542728077001b346c01740078006002c0038019001d) (ReplayFast.packedGroup 3 0x14004800d0002003c5a0802280030034000800500120a9400381850852069430740078012002c5a083310666001c086815f098100360008110800f1ee408740018002000c152800501a60a940028009021a183c0af800b043e09a410440018042002c275855b0ab2005405f8009011a16540018013016e1ee4070854f0b0a020c1e58919025600045108df500d6001c001800500120a8400680f70032064c545817d00d23022003c00311ee010c150806f000e007c60740138042002c275855b0ab2005403580050202040c009802b00a50056510807707f20054183801b1cb900860008003001202342c28593000a)) (q (ReplayFast.packedGroup 2 0x214096800c800f001400582a1000d003e0018e8500172d04002800b0022000c0078001000a082413482a5039a2044045803507aa012404f806301b21b6a007c003000a0034150800904120074133810d043e183a006c00304e209cc00282a50002002410887ab02a62da40538714800f021401880088003) (ReplayFast.packedGroup 1 0x201d400140018016000c742800b000a001c0048001006a022c1ea8811013e005c5bc805700b1001e004800f000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24975 : (runProg 6 (evenMask 217) (s24975,get4 s24975 0) p24975).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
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
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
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
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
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
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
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
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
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
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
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
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h16 h63 h64 h70 h72 h78 h80 h84 h87 h90 h94 h96 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u77 := (R u80 (R u78 (R u70 Z699 70) 78) 80)
  have u74 := (R u80 (R u78 (R u70 Z708 70) 78) 80)
  have u110 := (R u80 (R u78 (R u70 Z712 70) 78) 80)
  have u79 := (R u96 (R u80 (R u78 Z806 78) 80) 96)
  have u76 := (R u96 (R u80 (R u78 Z815 78) 80) 96)
  have u112 := (R u96 (R u80 (R u78 Z819 78) 80) 96)
  have u26 := (R u90 Z1307 90)
  have u32 := (R u96 Z1625 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s24975 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4770 u72 72) u79 79) u87 87),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u90 Z1335 90),(R Z5535 u87 87),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u45 Z2301 45),Z6680,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u64 (R u63 Z3266 63) 64)⟩,⟨⟨(R u1 Z213 1),(R Z4901 u72 72),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R (R Z1545 u14 14) u26 26) u32 32),Z5792,(R (R (R Z1545 u14 14) u26 26) u32 32),(R (R (R Z1545 u14 14) u26 26) u32 32)⟩,⟨(R u113 Z2602 113),Z6870,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3572⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5204 u79 79) u84 84),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1881,Z6020,Z1881,Z1881⟩,⟨Z2780,Z7430,Z2780,Z2780⟩,Z3866⟩,⟨⟨Z1104,(R Z5383 u84 84),Z1104,Z1104⟩,⟨Z2068,(R Z6414 u94 94),Z2068,Z2068⟩,⟨(R Z2972 u26 26),Z7648,(R Z2972 u26 26),(R Z2972 u26 26)⟩,(R Z4352 u112 112)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4796 u72 72) u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1391,(R Z5570 u87 87),Z1391,Z1391⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6784 u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3326⟩,⟨⟨Z309,(R (R Z4950 u76 76) u84 84),Z309,Z309⟩,⟨(R u96 (R u80 Z1659 80) 96),Z5821,(R u96 (R u80 Z1659 80) 96),(R u96 (R u80 Z1659 80) 96)⟩,⟨Z2659,Z7097,Z2659,Z2659⟩,Z3635⟩,⟨⟨Z959,(R (R Z5233 u79 79) u87 87),Z959,Z959⟩,⟨Z1943,(R Z6180 u74 74),Z1943,Z1943⟩,⟨(R (R Z2837 u87 87) u127 127),Z7479,(R (R Z2837 u87 87) u127 127),(R (R Z2837 u87 87) u127 127)⟩,(R Z4008 u72 72)⟩,⟨⟨Z1149,(R Z5405 u84 84),Z1149,Z1149⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6454,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u43 Z3009 43),(R Z7735 u94 94),(R u43 Z3009 43),(R u43 Z3009 43)⟩,Z4528⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4844 u72 72) u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1423,(R Z5682 u112 112),Z1423,Z1423⟩,⟨(R u113 Z2515 113),Z6808,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3432⟩,⟨⟨(R (R Z377 u6 6) u16 16),(R Z5005 u76 76),(R (R Z377 u6 6) u16 16),(R (R Z377 u6 6) u16 16)⟩,⟨Z1774,Z5848,Z1774,Z1774⟩,⟨(R u49 Z2700 49),(R Z7141 u94 94),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3733⟩,⟨⟨Z997,(R Z5296 u79 79),Z997,Z997⟩,⟨(R Z2020 u47 47),Z6308,(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨(R u64 Z2855 64),(R Z7535 u94 94),(R u64 Z2855 64),(R u64 Z2855 64)⟩,(R Z4096 u76 76)⟩,⟨⟨Z1165,Z5451,Z1165,Z1165⟩,⟨(R u43 Z2224 43),(R Z6534 u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3098,(R Z7784 u94 94),Z3098,Z3098⟩,(R Z4632 u112 112)⟩⟩,⟨⟨⟨Z141,(R Z4879 u72 72),Z141,Z141⟩,⟨Z1477,(R Z5727 u112 112),Z1477,Z1477⟩,⟨(R u49 Z2531 49),Z6842,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3498⟩,⟨⟨(R u107 Z558 107),(R Z5040 u76 76),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1850,Z5976,Z1850,Z1850⟩,⟨Z2757,Z7403,Z2757,Z2757⟩,Z3810⟩,⟨⟨Z1064,(R (R Z5329 u84 84) u87 87),Z1064,Z1064⟩,⟨Z2052,Z6356,Z2052,Z2052⟩,⟨(R Z2888 u128 128),Z7594,(R Z2888 u128 128),(R Z2888 u128 128)⟩,(R Z4246 u79 79)⟩,⟨⟨(R Z1225 u32 32),Z5492,(R Z1225 u32 32),(R Z1225 u32 32)⟩,⟨(R u107 Z2241 107),(R Z6588 u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3158,(R Z4702 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4779 u72 72) u79 79) u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R u90 (R Z1354 u74 74) 90) u94 94),(R Z5551 u87 87),(R (R u90 (R Z1354 u74 74) 90) u94 94),(R (R u90 (R Z1354 u74 74) 90) u94 94)⟩,⟨(R (R u45 Z2312 45) u47 47),Z6733,(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,(R u64 (R u63 Z3272 63) 64)⟩,⟨⟨(R u65 Z232 65),(R (R Z4930 u76 76) u79 79),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u63 Z1585 63),Z5798,(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨(R u113 Z2612 113),Z6879,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3582⟩,⟨⟨(R Z904 u26 26),(R Z5210 u79 79),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1885,Z6120,Z1885,Z1885⟩,⟨Z2785,Z7448,Z2785,Z2785⟩,Z3881⟩,⟨⟨Z1113,(R Z5388 u84 84),Z1113,Z1113⟩,⟨Z2078,Z6422,Z2078,Z2078⟩,⟨(R u90 Z2982 90),(R Z7655 u94 94),(R u90 Z2982 90),(R u90 Z2982 90)⟩,(R Z4392 u87 87)⟩⟩,⟨⟨⟨Z35,(R Z4809 u72 72),Z35,Z35⟩,⟨Z1398,(R (R Z5577 u87 87) u112 112),Z1398,Z1398⟩,⟨(R u49 Z2495 49),Z6789,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3353⟩,⟨⟨(R (R (R Z347 u72 72) u79 79) u87 87),(R Z4960 u76 76),(R (R (R Z347 u72 72) u79 79) u87 87),(R (R (R Z347 u72 72) u79 79) u87 87)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5826,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2666,Z7108,Z2666,Z2666⟩,Z3654⟩,⟨⟨(R (R Z983 u84 84) u87 87),(R Z5256 u79 79),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨(R u70 Z1973 70),(R (R Z6198 u74 74) u94 94),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨Z2841,Z7502,Z2841,Z2841⟩,(R Z4026 u72 72)⟩,⟨⟨Z1153,(R (R Z5410 u84 84) u112 112),Z1153,Z1153⟩,⟨Z2175,Z6462,Z2175,Z2175⟩,⟨(R u107 Z3035 107),(R Z7739 u94 94),(R u107 Z3035 107),(R u107 Z3035 107)⟩,Z4542⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4854 u72 72) u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1437 u26 26),Z5696,(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u113 Z2519 113),Z6814,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3460⟩,⟨⟨(R u1 Z414 1),(R Z5009 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1781,(R Z5855 u112 112),Z1781,Z1781⟩,⟨(R u113 Z2714 113),Z7152,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3759⟩,⟨⟨Z1001,(R (R Z5304 u79 79) u112 112),Z1001,Z1001⟩,⟨Z2026,(R Z6316 u94 94),Z2026,Z2026⟩,⟨Z2859,Z7568,Z2859,Z2859⟩,(R Z4110 u76 76)⟩,⟨⟨Z1172,Z5461,Z1172,Z1172⟩,⟨(R u107 Z2228 107),Z6552,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3102,(R Z7791 u94 94),Z3102,Z3102⟩,Z4664⟩⟩,⟨⟨⟨Z161,(R Z4885 u72 72),Z161,Z161⟩,⟨Z1505,(R Z5738 u112 112),Z1505,Z1505⟩,⟨(R u113 Z2551 113),(R Z6849 u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3506⟩,⟨⟨(R Z590 u16 16),(R (R Z5047 u76 76) u112 112),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1862,Z5984,Z1862,Z1862⟩,⟨Z2762,Z7411,Z2762,Z2762⟩,Z3817⟩,⟨⟨Z1077,(R (R Z5334 u84 84) u87 87),Z1077,Z1077⟩,⟨Z2056,Z6372,Z2056,Z2056⟩,⟨Z2893,(R Z7599 u94 94),Z2893,Z2893⟩,(R (R Z4258 u84 84) u87 87)⟩,⟨⟨(R (R (R Z1250 u72 72) u84 84) u87 87),Z5497,(R (R (R Z1250 u72 72) u84 84) u87 87),(R (R (R Z1250 u72 72) u84 84) u87 87)⟩,⟨(R u43 Z2245 43),(R Z6596 u94 94),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u64 Z3173 64),Z4716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4787 u72 72) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u90 (R Z1359 u74 74) 90) u94 94),(R Z5557 u87 87),(R (R u90 (R Z1359 u74 74) 90) u94 94),(R (R u90 (R Z1359 u74 74) 90) u94 94)⟩,⟨(R u109 Z2323 109),Z6742,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u64 Z3281 64)⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(R (R (R Z4938 u76 76) u84 84) u87 87),(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1589,Z5805,Z1589,Z1589⟩,⟨Z2626,(R Z7073 u94 94),Z2626,Z2626⟩,Z3598⟩,⟨⟨(R Z908 u26 26),(R Z5219 u79 79),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1889,(R Z6136 u94 94),Z1889,Z1889⟩,⟨(R u63 Z2796 63),(R Z7454 u94 94),(R u63 Z2796 63),(R u63 Z2796 63)⟩,Z3888⟩,⟨⟨(R u70 Z1127 70),(R Z5394 u84 84),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨(R (R Z2097 u72 72) u112 112),Z6430,(R (R Z2097 u72 72) u112 112),(R (R Z2097 u72 72) u112 112)⟩,⟨Z2986,Z7663,Z2986,Z2986⟩,(R Z4408 u87 87)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4815 u72 72) u87 87),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1404,(R Z5582 u87 87),Z1404,Z1404⟩,⟨(R u113 Z2507 113),Z6796,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3392⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u87 87),(R Z4964 u76 76),(R (R (R Z351 u72 72) u79 79) u87 87),(R (R (R Z351 u72 72) u79 79) u87 87)⟩,⟨Z1742,Z5832,Z1742,Z1742⟩,⟨(R Z2677 u84 84),Z7116,(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3680⟩,⟨⟨(R Z988 u87 87),(R (R Z5280 u79 79) u112 112),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u70 Z1985 70),(R Z6216 u74 74),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R u64 Z2845 64),(R Z7513 u94 94),(R u64 Z2845 64),(R u64 Z2845 64)⟩,(R Z4036 u72 72)⟩,⟨⟨Z1157,(R Z5419 u87 87),Z1157,Z1157⟩,⟨(R (R Z2203 u74 74) u110 110),Z6476,(R (R Z2203 u74 74) u110 110),(R (R Z2203 u74 74) u110 110)⟩,⟨(R u64 Z3063 64),(R Z7772 u94 94),(R u64 Z3063 64),(R u64 Z3063 64)⟩,(R Z4604 u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4869 u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u96 Z1446 96),Z5702,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u49 Z2523 49),Z6822,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3465⟩,⟨⟨(R Z483 u26 26),(R Z5026 u76 76),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u107 Z1815 107),(R Z5863 u112 112),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2725 113),(R (R Z7229 u74 74) u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3763⟩,⟨⟨Z1005,(R Z5310 u79 79),Z1005,Z1005⟩,⟨Z2043,Z6328,Z2043,Z2043⟩,⟨Z2872,Z7573,Z2872,Z2872⟩,(R Z4212 u79 79)⟩,⟨⟨Z1204,Z5477,Z1204,Z1204⟩,⟨(R u107 Z2233 107),(R Z6572 u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u63 (R u45 Z3108 45) 63),Z4680⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R Z4890 u72 72),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R (R Z1515 u77 77) u94 94),(R Z5743 u112 112),(R (R Z1515 u77 77) u94 94),(R (R Z1515 u77 77) u94 94)⟩,⟨(R u113 Z2555 113),(R Z6853 u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3522⟩,⟨⟨(R (R Z748 u16 16) u47 47),(R Z5052 u76 76),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨Z1870,(R Z5996 u94 94),Z1870,Z1870⟩,⟨Z2769,Z7417,Z2769,Z2769⟩,Z3830⟩,⟨⟨Z1093,(R (R Z5338 u84 84) u87 87),Z1093,Z1093⟩,⟨Z2060,Z6388,Z2060,Z2060⟩,⟨(R u113 Z2928 113),(R Z7603 u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩,(R Z4298 u84 84)⟩,⟨⟨(R Z1278 u26 26),Z5503,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u43 Z2249 43),Z6616,(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R (R (R Z3207 u94 94) u110 110) u128 128),(R (R (R Z4737 u72 72) u76 76) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4792 u72 72) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1383,(R Z5564 u87 87),Z1383,Z1383⟩,⟨(R u45 Z2331 45),Z6779,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3320⟩,⟨⟨(R (R u70 Z296 70) u72 72),(R (R Z4946 u76 76) u84 84),(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,⟨(R u96 Z1599 96),Z5812,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2651,Z7082,Z2651,Z2651⟩,Z3604⟩,⟨⟨Z936,(R (R Z5228 u79 79) u87 87),Z936,Z936⟩,⟨(R u109 Z1924 109),Z6152,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2819,(R Z7458 u94 94),Z2819,Z2819⟩,(R Z3990 u72 72)⟩,⟨⟨Z1134,(R Z5399 u84 84),Z1134,Z1134⟩,⟨(R (R Z2101 u72 72) u112 112),Z6438,(R (R Z2101 u72 72) u112 112),(R (R Z2101 u72 72) u112 112)⟩,⟨(R u90 Z2991 90),Z7683,(R u90 Z2991 90),(R u90 Z2991 90)⟩,(R Z4494 u112 112)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4821 u72 72) u87 87) u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1410,Z5661,Z1410,Z1410⟩,⟨(R u113 Z2511 113),Z6801,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3415⟩,⟨⟨Z363,(R (R Z4977 u76 76) u87 87),Z363,Z363⟩,⟨Z1768,Z5841,Z1768,Z1768⟩,⟨Z2681,(R Z7137 u94 94),Z2681,Z2681⟩,Z3707⟩,⟨⟨Z993,(R (R Z5287 u79 79) u112 112),Z993,Z993⟩,⟨Z1997,Z6298,Z1997,Z1997⟩,⟨Z2850,(R Z7531 u94 94),Z2850,Z2850⟩,(R Z4044 u72 72)⟩,⟨⟨Z1161,(R Z5428 u87 87),Z1161,Z1161⟩,⟨(R u43 Z2214 43),Z6488,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3080,(R Z7778 u94 94),Z3080,Z3080⟩,Z4624⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4873 u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1468,Z5721,Z1468,Z1468⟩,⟨(R u49 Z2527 49),Z6827,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3491⟩,⟨⟨(R u43 Z519 43),(R Z5032 u76 76),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u107 Z1828 107),Z5960,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2750,Z7398,Z2750,Z2750⟩,Z3795⟩,⟨⟨Z1009,(R Z5323 u84 84),Z1009,Z1009⟩,⟨Z2048,Z6338,Z2048,Z2048⟩,⟨Z2879,(R Z7588 u94 94),Z2879,Z2879⟩,(R Z4232 u79 79)⟩,⟨⟨Z1220,Z5485,Z1220,Z1220⟩,⟨(R u107 Z2237 107),(R Z6580 u94 94),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u109 Z3141 109),Z4688⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R (R Z4895 u72 72) u112 112),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R (R (R Z1540 u14 14) u26 26) u32 32),Z5748,(R (R (R Z1540 u14 14) u26 26) u32 32),(R (R (R Z1540 u14 14) u26 26) u32 32)⟩,⟨Z2575,Z6859,Z2575,Z2575⟩,Z3546⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5197 u79 79) u84 84),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1877,Z6008,Z1877,Z1877⟩,⟨Z2774,(R Z7425 u94 94),Z2774,Z2774⟩,Z3847⟩,⟨⟨Z1097,(R Z5366 u84 84),Z1097,Z1097⟩,⟨Z2064,Z6404,Z2064,Z2064⟩,⟨Z2946,Z7628,Z2946,Z2946⟩,(R Z4314 u87 87)⟩,⟨⟨(R u90 Z1284 90),(R Z5525 u87 87),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u107 Z2276 107),Z6638,(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R u64 (R u63 Z3216 63) 64),(R (R Z4747 u72 72) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4772 u72 72) u79 79),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u90 Z1337 90),(R (R Z5537 u87 87) u112 112),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u45 Z2306 45),Z6692,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u64 (R u63 Z3267 63) 64)⟩,⟨⟨(R u70 (R u65 Z221 65) 70),(R (R (R Z4921 u76 76) u79 79) u84 84),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1572,Z5793,Z1572,Z1572⟩,⟨(R u113 Z2603 113),Z6871,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3574⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5205 u79 79) u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1882,Z6112,Z1882,Z1882⟩,⟨Z2782,Z7431,Z2782,Z2782⟩,Z3868⟩,⟨⟨Z1106,(R Z5384 u84 84),Z1106,Z1106⟩,⟨Z2069,(R Z6416 u94 94),Z2069,Z2069⟩,⟨Z2973,(R Z7652 u94 94),Z2973,Z2973⟩,Z4358⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4797 u72 72) u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1394,(R (R Z5572 u87 87) u112 112),Z1394,Z1394⟩,⟨(R (R Z2457 u16 16) u47 47),Z6785,(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,Z3328⟩,⟨⟨Z310,(R (R Z4952 u76 76) u87 87),Z310,Z310⟩,⟨(R u96 (R u80 Z1668 80) 96),(R Z5823 u112 112),(R u96 (R u80 Z1668 80) 96),(R u96 (R u80 Z1668 80) 96)⟩,⟨Z2660,(R Z7098 u94 94),Z2660,Z2660⟩,Z3637⟩,⟨⟨Z960,(R Z5247 u79 79),Z960,Z960⟩,⟨Z1955,(R Z6182 u74 74),Z1955,Z1955⟩,⟨(R (R Z2838 u87 87) u127 127),Z7480,(R (R Z2838 u87 87) u127 127),(R (R Z2838 u87 87) u127 127)⟩,(R Z4016 u72 72)⟩,⟨⟨Z1150,(R Z5406 u84 84),Z1150,Z1150⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6456,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u63 (R u43 Z3018 43) 63),(R Z7736 u94 94),(R u63 (R u43 Z3018 43) 63),(R u63 (R u43 Z3018 43) 63)⟩,Z4532⟩⟩,⟨⟨⟨Z88,(R Z4845 u72 72),Z88,Z88⟩,⟨Z1433,Z5683,Z1433,Z1433⟩,⟨(R u113 Z2516 113),(R Z6809 u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3433⟩,⟨⟨(R Z378 u16 16),(R Z5006 u76 76),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1778,Z5850,Z1778,Z1778⟩,⟨(R u113 Z2708 113),(R Z7142 u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3735⟩,⟨⟨Z998,(R (R Z5298 u79 79) u112 112),Z998,Z998⟩,⟨(R Z2021 u47 47),Z6310,(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨Z2856,(R Z7536 u94 94),Z2856,Z2856⟩,(R (R Z4102 u76 76) u112 112)⟩,⟨⟨Z1166,Z5452,Z1166,Z1166⟩,⟨(R (R u43 Z2225 43) u47 47),(R Z6536 u94 94),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨(R Z3099 u128 128),(R Z7787 u94 94),(R Z3099 u128 128),(R Z3099 u128 128)⟩,Z4640⟩⟩,⟨⟨⟨Z158,(R Z4880 u72 72),Z158,Z158⟩,⟨Z1489,Z5734,Z1489,Z1489⟩,⟨(R u49 Z2532 49),Z6843,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3500⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R (R Z5042 u76 76) u112 112),(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨Z1853,Z5978,Z1853,Z1853⟩,⟨Z2758,Z7406,Z2758,Z2758⟩,Z3811⟩,⟨⟨Z1065,(R (R Z5331 u84 84) u87 87),Z1065,Z1065⟩,⟨Z2053,Z6364,Z2053,Z2053⟩,⟨(R Z2890 u128 128),Z7595,(R Z2890 u128 128),(R Z2890 u128 128)⟩,(R Z4248 u79 79)⟩,⟨⟨(R Z1226 u32 32),(R Z5494 u112 112),(R Z1226 u32 32),(R Z1226 u32 32)⟩,⟨Z2242,(R Z6590 u94 94),Z2242,Z2242⟩,(R u64 Z3162 64),(R Z4704 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4781 u72 72) u79 79),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R u90 Z1355 90) u94 94),(R Z5552 u87 87),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u109 Z2319 109),Z6735,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u64 Z3275 64)⟩,⟨⟨(R u65 Z233 65),(R (R (R Z4932 u76 76) u79 79) u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1586,Z5799,Z1586,Z1586⟩,⟨(R u113 Z2614 113),(R Z7041 u74 74),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3583⟩,⟨⟨(R Z905 u26 26),(R Z5211 u79 79),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1886,Z6124,Z1886,Z1886⟩,⟨Z2786,Z7449,Z2786,Z2786⟩,Z3884⟩,⟨⟨Z1122,(R Z5391 u84 84),Z1122,Z1122⟩,⟨Z2081,Z6424,Z2081,Z2081⟩,⟨Z2983,(R Z7656 u94 94),Z2983,Z2983⟩,(R Z4400 u87 87)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4810 u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1399,(R (R Z5578 u87 87) u112 112),Z1399,Z1399⟩,⟨(R u49 Z2496 49),Z6790,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3357⟩,⟨⟨(R (R Z348 u72 72) u79 79),(R (R Z4961 u76 76) u112 112),(R (R Z348 u72 72) u79 79),(R (R Z348 u72 72) u79 79)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5828 u112 112),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2668,(R Z7109 u94 94),Z2668,Z2668⟩,Z3671⟩,⟨⟨(R (R Z984 u84 84) u87 87),(R (R Z5263 u79 79) u112 112),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨(R u70 Z1976 70),(R Z6204 u74 74),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨(R u64 Z2842 64),(R Z7503 u94 94),(R u64 Z2842 64),(R u64 Z2842 64)⟩,(R Z4028 u72 72)⟩,⟨⟨Z1154,(R Z5412 u84 84),Z1154,Z1154⟩,⟨Z2176,Z6464,Z2176,Z2176⟩,⟨(R u107 Z3041 107),Z7759,(R u107 Z3041 107),(R u107 Z3041 107)⟩,Z4544⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4856 u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R Z1439 u26 26) u32 32),(R Z5698 u112 112),(R (R Z1439 u26 26) u32 32),(R (R Z1439 u26 26) u32 32)⟩,⟨(R u113 Z2520 113),Z6815,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3462⟩,⟨⟨(R u65 Z446 65),(R Z5010 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1782,Z5857,Z1782,Z1782⟩,⟨(R u113 Z2718 113),Z7160,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3760⟩,⟨⟨Z1002,(R (R Z5305 u79 79) u112 112),Z1002,Z1002⟩,⟨Z2032,Z6318,Z2032,Z2032⟩,⟨Z2867,(R Z7569 u94 94),Z2867,Z2867⟩,(R Z4112 u76 76)⟩,⟨⟨Z1173,Z5462,Z1173,Z1173⟩,⟨(R u107 Z2229 107),Z6556,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z3103 u128 128),(R Z7792 u94 94),(R Z3103 u128 128),(R Z3103 u128 128)⟩,Z4666⟩⟩,⟨⟨⟨Z163,(R Z4886 u72 72),Z163,Z163⟩,⟨Z1507,Z5739,Z1507,Z1507⟩,⟨(R u113 Z2552 113),(R Z6850 u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3517⟩,⟨⟨(R u45 Z634 45),(R (R Z5048 u76 76) u112 112),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1866,Z5988,Z1866,Z1866⟩,⟨Z2763,Z7413,Z2763,Z2763⟩,Z3818⟩,⟨⟨(R Z1089 u87 87),(R (R (R Z5335 u84 84) u87 87) u112 112),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z2057,Z6376,Z2057,Z2057⟩,⟨(R u49 Z2902 49),(R Z7600 u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩,(R Z4280 u84 84)⟩,⟨⟨Z1254,(R Z5499 u112 112),Z1254,Z1254⟩,⟨(R u43 Z2246 43),Z6606,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3176,Z4722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4788 u72 72) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1360,(R Z5559 u87 87),Z1360,Z1360⟩,⟨(R u109 Z2325 109),Z6745,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u64 (R Z3290 u32 32) 64)⟩,⟨⟨(R u78 (R u70 Z290 70) 78),(R (R Z4940 u76 76) u84 84),(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨(R u63 Z1590 63),(R Z5807 u112 112),(R u63 Z1590 63),(R u63 Z1590 63)⟩,⟨Z2628,Z7074,Z2628,Z2628⟩,Z3599⟩,⟨⟨(R u90 Z926 90),(R Z5220 u79 79),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1890,Z6140,Z1890,Z1890⟩,⟨(R u63 Z2807 63),(R Z7455 u94 94),(R u63 Z2807 63),(R u63 Z2807 63)⟩,Z3892⟩,⟨⟨Z1128,(R Z5395 u84 84),Z1128,Z1128⟩,⟨(R Z2098 u72 72),Z6432,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨(R u90 Z2987 90),Z7678,(R u90 Z2987 90),(R u90 Z2987 90)⟩,(R Z4412 u87 87)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4817 u72 72) u87 87),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1407,(R Z5584 u87 87),Z1407,Z1407⟩,⟨(R u113 Z2508 113),(R Z6797 u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3395⟩,⟨⟨(R (R Z352 u79 79) u87 87),(R (R Z4970 u76 76) u87 87),(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,⟨Z1754,Z5833,Z1754,Z1754⟩,⟨(R Z2678 u84 84),(R Z7119 u94 94),(R Z2678 u84 84),(R Z2678 u84 84)⟩,Z3683⟩,⟨⟨Z990,(R Z5281 u79 79),Z990,Z990⟩,⟨(R u70 Z1988 70),(R Z6218 u74 74),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2847,(R Z7522 u94 94),Z2847,Z2847⟩,(R Z4038 u72 72)⟩,⟨⟨Z1158,(R Z5420 u87 87),Z1158,Z1158⟩,⟨(R (R Z2204 u74 74) u110 110),Z6478,(R (R Z2204 u74 74) u110 110),(R (R Z2204 u74 74) u110 110)⟩,⟨(R u64 Z3065 64),(R Z7773 u94 94),(R u64 Z3065 64),(R u64 Z3065 64)⟩,Z4612⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4870 u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u96 (R u90 Z1452 90) 96),Z5703,(R u96 (R u90 Z1452 90) 96),(R u96 (R u90 Z1452 90) 96)⟩,⟨(R u49 Z2524 49),Z6823,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3467⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R Z5027 u76 76),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u107 Z1818 107),(R Z5864 u112 112),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2726 113),(R (R Z7258 u74 74) u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3764⟩,⟨⟨Z1006,(R (R Z5313 u84 84) u87 87),Z1006,Z1006⟩,⟨Z2044,Z6332,Z2044,Z2044⟩,⟨Z2873,Z7574,Z2873,Z2873⟩,(R Z4220 u79 79)⟩,⟨⟨Z1207,Z5478,Z1207,Z1207⟩,⟨(R u107 Z2234 107),(R Z6574 u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u63 (R u45 Z3121 45) 63),Z4682⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R Z4891 u72 72),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R (R Z1516 u77 77) u94 94),(R Z5744 u112 112),(R (R Z1516 u77 77) u94 94),(R (R Z1516 u77 77) u94 94)⟩,⟨(R u113 Z2556 113),(R Z6854 u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3525⟩,⟨⟨(R (R Z749 u16 16) u47 47),(R Z5054 u76 76),(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨Z1873,Z6000,Z1873,Z1873⟩,⟨Z2771,Z7418,Z2771,Z2771⟩,Z3842⟩,⟨⟨(R Z1094 u87 87),(R Z5355 u84 84),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2061,Z6392,Z2061,Z2061⟩,⟨(R u113 Z2934 113),Z7608,(R u113 Z2934 113),(R u113 Z2934 113)⟩,(R Z4300 u84 84)⟩,⟨⟨(R Z1279 u26 26),Z5504,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u43 Z2252 43),Z6620,(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R (R (R Z3208 u94 94) u110 110) u128 128),(R (R Z4743 u72 72) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4793 u72 72) u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1385,(R (R Z5567 u87 87) u112 112),Z1385,Z1385⟩,⟨(R u45 Z2332 45),Z6780,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3321⟩,⟨⟨Z300,(R (R (R Z4947 u76 76) u84 84) u112 112),Z300,Z300⟩,⟨(R (R (R Z1624 u79 79) u87 87) u127 127),Z5814,(R (R (R Z1624 u79 79) u87 87) u127 127),(R (R (R Z1624 u79 79) u87 87) u127 127)⟩,⟨Z2652,Z7085,Z2652,Z2652⟩,Z3613⟩,⟨⟨Z941,(R (R (R Z5230 u79 79) u87 87) u112 112),Z941,Z941⟩,⟨(R u109 Z1930 109),Z6156,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2834 u127 127),Z7463,(R Z2834 u127 127),(R Z2834 u127 127)⟩,(R Z3992 u72 72)⟩,⟨⟨(R u70 Z1137 70),(R Z5400 u84 84),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6440,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2993,(R Z7701 u94 94),Z2993,Z2993⟩,(R Z4496 u112 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4822 u72 72) u87 87),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1411,(R Z5675 u112 112),Z1411,Z1411⟩,⟨(R u113 Z2512 113),Z6802,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3417⟩,⟨⟨Z372,(R (R Z4997 u76 76) u112 112),Z372,Z372⟩,⟨Z1769,(R Z5843 u112 112),Z1769,Z1769⟩,⟨(R u49 Z2682 49),(R Z7138 u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3708⟩,⟨⟨Z994,(R Z5290 u79 79),Z994,Z994⟩,⟨Z2006,Z6300,Z2006,Z2006⟩,⟨(R u64 Z2851 64),(R Z7532 u94 94),(R u64 Z2851 64),(R u64 Z2851 64)⟩,(R (R Z4056 u76 76) u79 79)⟩,⟨⟨Z1162,(R Z5429 u87 87),Z1162,Z1162⟩,⟨(R u43 Z2216 43),Z6496,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z3087,(R Z7779 u94 94),Z3087,Z3087⟩,Z4626⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4874 u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1471,Z5722,Z1471,Z1471⟩,⟨(R u49 Z2528 49),(R Z6830 u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3493⟩,⟨⟨(R u43 Z522 43),(R Z5034 u76 76),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1833,(R Z5964 u74 74),Z1833,Z1833⟩,⟨Z2754,Z7399,Z2754,Z2754⟩,Z3797⟩,⟨⟨Z1042,(R Z5324 u84 84),Z1042,Z1042⟩,⟨Z2049,Z6340,Z2049,Z2049⟩,⟨Z2882,Z7589,Z2882,Z2882⟩,(R (R Z4236 u79 79) u112 112)⟩,⟨⟨(R Z1222 u32 32),(R Z5489 u112 112),(R Z1222 u32 32),(R Z1222 u32 32)⟩,⟨(R u107 Z2238 107),(R Z6582 u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u109 Z3150 109),(R Z4694 u112 112)⟩⟩,⟨⟨⟨Z194,(R (R Z4896 u72 72) u112 112),Z194,Z194⟩,⟨(R (R Z1541 u26 26) u32 32),Z5750,(R (R Z1541 u26 26) u32 32),(R (R Z1541 u26 26) u32 32)⟩,⟨(R u49 Z2576 49),Z6860,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3547⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5199 u79 79) u84 84),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1878,Z6012,Z1878,Z1878⟩,⟨Z2775,Z7426,Z2775,Z2775⟩,Z3848⟩,⟨⟨Z1099,(R (R Z5368 u84 84) u112 112),Z1099,Z1099⟩,⟨Z2065,Z6406,Z2065,Z2065⟩,⟨(R Z2968 u26 26),(R Z7634 u94 94),(R Z2968 u26 26),(R Z2968 u26 26)⟩,Z4346⟩,⟨⟨(R u90 Z1287 90),(R (R Z5527 u87 87) u112 112),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R (R Z2294 u76 76) u112 112),Z6660,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,(R u64 (R u63 Z3220 63) 64),(R (R Z4748 u72 72) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4773 u72 72) u79 79),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u90 Z1342 90),(R Z5538 u87 87),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u45 Z2310 45),Z6694,(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u64 (R u63 Z3269 63) 64)⟩,⟨⟨(R u70 (R u65 Z226 65) 70),(R (R Z4922 u76 76) u79 79),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1583,Z5794,Z1583,Z1583⟩,⟨(R u113 Z2604 113),Z6872,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3575⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5206 u79 79) u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1883,Z6116,Z1883,Z1883⟩,⟨Z2783,(R Z7444 u94 94),Z2783,Z2783⟩,Z3875⟩,⟨⟨Z1108,(R (R Z5385 u84 84) u112 112),Z1108,Z1108⟩,⟨Z2072,Z6418,Z2072,Z2072⟩,⟨(R u90 Z2976 90),(R Z7653 u94 94),(R u90 Z2976 90),(R u90 Z2976 90)⟩,Z4360⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4799 u72 72) u87 87),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1395,(R Z5573 u87 87),Z1395,Z1395⟩,⟨(R u49 Z2490 49),Z6787,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3331⟩,⟨⟨Z320,(R Z4955 u76 76),Z320,Z320⟩,⟨(R (R u96 (R Z1673 u94 94) 96) u128 128),Z5824,(R (R u96 (R Z1673 u94 94) 96) u128 128),(R (R u96 (R Z1673 u94 94) 96) u128 128)⟩,⟨Z2662,Z7102,Z2662,Z2662⟩,Z3639⟩,⟨⟨Z962,(R (R Z5253 u79 79) u112 112),Z962,Z962⟩,⟨(R Z1967 u6 6),(R Z6184 u74 74),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R (R Z2839 u87 87) u127 127),Z7489,(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩,(R Z4020 u72 72)⟩,⟨⟨Z1151,(R (R Z5408 u84 84) u112 112),Z1151,Z1151⟩,⟨Z2155,(R Z6458 u94 94),Z2155,Z2155⟩,⟨(R u107 Z3028 107),(R Z7737 u94 94),(R u107 Z3028 107),(R u107 Z3028 107)⟩,(R Z4534 u112 112)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4846 u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1434 u26 26) u32 32),Z5685,(R (R Z1434 u26 26) u32 32),(R (R Z1434 u26 26) u32 32)⟩,⟨(R u113 Z2517 113),Z6810,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3434⟩,⟨⟨(R (R Z379 u6 6) u16 16),(R (R Z5007 u76 76) u112 112),(R (R Z379 u6 6) u16 16),(R (R Z379 u6 6) u16 16)⟩,⟨Z1779,(R Z5853 u112 112),Z1779,Z1779⟩,⟨(R u113 Z2712 113),(R Z7143 u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3756⟩,⟨⟨Z999,(R Z5301 u79 79),Z999,Z999⟩,⟨(R Z2022 u47 47),Z6312,(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨(R u64 Z2857 64),(R Z7537 u94 94),(R u64 Z2857 64),(R u64 Z2857 64)⟩,(R (R Z4104 u76 76) u112 112)⟩,⟨⟨Z1167,(R Z5459 u112 112),Z1167,Z1167⟩,⟨(R u107 Z2226 107),Z6538,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z3100 u128 128),(R Z7788 u94 94),(R Z3100 u128 128),(R Z3100 u128 128)⟩,Z4652⟩⟩,⟨⟨⟨Z159,(R Z4881 u72 72),Z159,Z159⟩,⟨Z1492,Z5735,Z1492,Z1492⟩,⟨(R u113 Z2549 113),Z6844,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3501⟩,⟨⟨Z579,(R Z5044 u76 76),Z579,Z579⟩,⟨Z1856,Z5980,Z1856,Z1856⟩,⟨Z2759,Z7407,Z2759,Z2759⟩,Z3813⟩,⟨⟨Z1067,(R (R Z5332 u84 84) u87 87),Z1067,Z1067⟩,⟨Z2054,(R Z6366 u94 94),Z2054,Z2054⟩,⟨(R Z2891 u128 128),(R Z7597 u94 94),(R Z2891 u128 128),(R Z2891 u128 128)⟩,(R Z4254 u84 84)⟩,⟨⟨(R Z1227 u32 32),Z5495,(R Z1227 u32 32),(R Z1227 u32 32)⟩,⟨(R u43 Z2243 43),(R Z6592 u94 94),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u64 Z3169 64),Z4712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4782 u72 72) u79 79),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R u90 (R Z1356 u74 74) 90) u94 94),(R (R Z5554 u87 87) u112 112),(R (R u90 (R Z1356 u74 74) 90) u94 94),(R (R u90 (R Z1356 u74 74) 90) u94 94)⟩,⟨(R u109 Z2320 109),(R Z6739 u94 94),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u64 Z3276 64)⟩,⟨⟨(R u65 Z239 65),(R (R Z4934 u76 76) u79 79),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u63 Z1587 63),Z5800,(R u63 Z1587 63),(R u63 Z1587 63)⟩,⟨(R u113 Z2616 113),(R (R Z7044 u74 74) u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3585⟩,⟨⟨Z906,(R (R Z5217 u79 79) u112 112),Z906,Z906⟩,⟨Z1887,Z6132,Z1887,Z1887⟩,⟨Z2787,Z7450,Z2787,Z2787⟩,Z3885⟩,⟨⟨(R u70 Z1124 70),(R (R Z5392 u84 84) u112 112),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z2087,Z6426,Z2087,Z2087⟩,⟨Z2984,(R Z7657 u94 94),Z2984,Z2984⟩,(R (R Z4402 u87 87) u112 112)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4811 u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1400,(R (R Z5579 u87 87) u112 112),Z1400,Z1400⟩,⟨(R u49 Z2499 49),Z6793,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3359⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4962 u76 76),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5829 u112 112),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2671,Z7111,Z2671,Z2671⟩,Z3672⟩,⟨⟨(R (R Z985 u84 84) u87 87),(R Z5266 u79 79),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨(R u70 Z1979 70),(R Z6208 u74 74),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2843,Z7504,Z2843,Z2843⟩,(R (R Z4030 u72 72) u112 112)⟩,⟨⟨Z1155,(R Z5413 u84 84),Z1155,Z1155⟩,⟨Z2178,Z6470,Z2178,Z2178⟩,⟨(R u107 Z3045 107),Z7764,(R u107 Z3045 107),(R u107 Z3045 107)⟩,Z4592⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4857 u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u96 (R u90 Z1440 90) 96),(R Z5699 u112 112),(R u96 (R u90 Z1440 90) 96),(R u96 (R u90 Z1440 90) 96)⟩,⟨(R u113 Z2521 113),Z6819,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3463⟩,⟨⟨(R (R Z455 u74 74) u77 77),(R Z5023 u76 76),(R (R Z455 u74 74) u77 77),(R (R Z455 u74 74) u77 77)⟩,⟨Z1784,Z5858,Z1784,Z1784⟩,⟨(R u113 Z2719 113),(R (R Z7193 u74 74) u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3761⟩,⟨⟨Z1003,(R Z5307 u79 79),Z1003,Z1003⟩,⟨Z2038,Z6320,Z2038,Z2038⟩,⟨Z2869,Z7570,Z2869,Z2869⟩,(R Z4114 u76 76)⟩,⟨⟨Z1201,Z5473,Z1201,Z1201⟩,⟨(R u107 Z2230 107),Z6560,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z3104 u128 128),Z7799,(R Z3104 u128 128),(R Z3104 u128 128)⟩,Z4668⟩⟩,⟨⟨⟨Z164,(R Z4887 u72 72),Z164,Z164⟩,⟨Z1510,Z5740,Z1510,Z1510⟩,⟨(R u113 Z2553 113),(R Z6851 u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3519⟩,⟨⟨(R (R Z746 u16 16) u47 47),(R (R Z5049 u76 76) u112 112),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨Z1867,Z5992,Z1867,Z1867⟩,⟨Z2764,(R Z7414 u94 94),Z2764,Z2764⟩,Z3823⟩,⟨⟨(R Z1090 u87 87),(R (R Z5336 u84 84) u87 87),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z2058,Z6380,Z2058,Z2058⟩,⟨(R u113 Z2921 113),(R Z7601 u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R (R Z4294 u84 84) u112 112)⟩,⟨⟨(R Z1275 u26 26),(R Z5500 u112 112),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u43 Z2247 43),Z6612,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3189,Z4724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4790 u72 72) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1362,(R (R Z5561 u87 87) u112 112),Z1362,Z1362⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R Z6755 u74 74) u94 94),(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R u109 (R Z2328 u77 77) 109) u110 110)⟩,Z3317⟩,⟨⟨(R u78 (R u70 Z291 70) 78),(R (R Z4943 u76 76) u84 84),(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨(R u63 Z1591 63),(R Z5809 u112 112),(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨Z2649,Z7076,Z2649,Z2649⟩,Z3601⟩,⟨⟨(R u90 Z927 90),(R (R Z5223 u79 79) u87 87),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R u45 Z1892 45),Z6144,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2810,(R Z7456 u94 94),Z2810,Z2810⟩,(R (R Z3976 u72 72) u76 76)⟩,⟨⟨(R u70 Z1131 70),(R Z5397 u84 84),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R (R Z2099 u72 72) u112 112),Z6434,(R (R Z2099 u72 72) u112 112),(R (R Z2099 u72 72) u112 112)⟩,⟨(R u90 Z2988 90),Z7679,(R u90 Z2988 90),(R u90 Z2988 90)⟩,(R Z4414 u87 87)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4818 u72 72) u87 87),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1408,(R Z5658 u112 112),Z1408,Z1408⟩,⟨(R u113 Z2509 113),Z6798,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3399⟩,⟨⟨Z359,(R (R (R Z4974 u76 76) u87 87) u112 112),Z359,Z359⟩,⟨Z1755,Z5835,Z1755,Z1755⟩,⟨(R Z2679 u84 84),(R Z7128 u94 94),(R Z2679 u84 84),(R Z2679 u84 84)⟩,Z3684⟩,⟨⟨Z991,(R Z5283 u79 79),Z991,Z991⟩,⟨(R Z1990 u110 110),(R Z6220 u74 74),(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨(R u64 Z2848 64),Z7526,(R u64 Z2848 64),(R u64 Z2848 64)⟩,(R Z4040 u72 72)⟩,⟨⟨Z1159,(R Z5424 u87 87),Z1159,Z1159⟩,⟨(R (R Z2206 u74 74) u110 110),Z6480,(R (R Z2206 u74 74) u110 110),(R (R Z2206 u74 74) u110 110)⟩,⟨Z3067,(R Z7776 u94 94),Z3067,Z3067⟩,Z4614⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4871 u72 72) u112 112),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1466,Z5705,Z1466,Z1466⟩,⟨(R u49 Z2525 49),Z6824,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3488⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R Z5030 u76 76),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R u107 Z1819 107),(R Z5866 u112 112),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2731,(R (R Z7259 u74 74) u94 94),Z2731,Z2731⟩,Z3793⟩,⟨⟨Z1007,(R Z5316 u84 84),Z1007,Z1007⟩,⟨Z2046,Z6334,Z2046,Z2046⟩,⟨Z2876,Z7576,Z2876,Z2876⟩,(R Z4224 u79 79)⟩,⟨⟨Z1211,Z5479,Z1211,Z1211⟩,⟨(R u107 Z2235 107),(R Z6576 u94 94),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u109 Z3137 109),Z4684⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R Z4892 u72 72),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R (R Z1517 u77 77) u94 94),(R Z5745 u112 112),(R (R Z1517 u77 77) u94 94),(R (R Z1517 u77 77) u94 94)⟩,⟨(R u113 Z2557 113),Z6857,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3540⟩,⟨⟨(R Z750 u47 47),(R (R (R Z5194 u79 79) u84 84) u87 87),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1875,Z6005,Z1875,Z1875⟩,⟨Z2772,Z7419,Z2772,Z2772⟩,Z3843⟩,⟨⟨Z1095,(R (R Z5358 u84 84) u112 112),Z1095,Z1095⟩,⟨Z2062,Z6396,Z2062,Z2062⟩,⟨(R u113 Z2937 113),Z7623,(R u113 Z2937 113),(R u113 Z2937 113)⟩,(R Z4306 u84 84)⟩,⟨⟨(R u90 Z1281 90),Z5506,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u107 Z2270 107),Z6624,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R (R Z3209 u94 94) u110 110),(R (R Z4745 u72 72) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4794 u72 72) u84 84) u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1387,(R Z5568 u87 87),Z1387,Z1387⟩,⟨(R u45 Z2334 45),Z6781,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3322⟩,⟨⟨Z307,(R (R Z4948 u76 76) u84 84),Z307,Z307⟩,⟨(R u96 Z1656 96),(R Z5818 u112 112),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2653,(R Z7086 u94 94),Z2653,Z2653⟩,Z3620⟩,⟨⟨Z957,(R (R Z5231 u79 79) u87 87),Z957,Z957⟩,⟨(R u109 Z1931 109),Z6160,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R (R Z2835 u87 87) u127 127),Z7464,(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩,(R (R Z3994 u72 72) u87 87)⟩,⟨⟨(R u70 Z1140 70),(R Z5401 u84 84),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6442,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2999,Z7708,Z2999,Z2999⟩,Z4520⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z4823 u72 72) u87 87),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1413,Z5678,Z1413,Z1413⟩,⟨(R u113 Z2513 113),Z6803,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3418⟩,⟨⟨(R (R Z374 u6 6) u16 16),(R Z4998 u76 76),(R (R Z374 u6 6) u16 16),(R (R Z374 u6 6) u16 16)⟩,⟨Z1770,(R Z5845 u112 112),Z1770,Z1770⟩,⟨(R u49 Z2688 49),(R Z7139 u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3719⟩,⟨⟨Z995,(R (R Z5293 u79 79) u112 112),Z995,Z995⟩,⟨Z2008,Z6302,Z2008,Z2008⟩,⟨Z2853,(R Z7533 u94 94),Z2853,Z2853⟩,(R Z4078 u76 76)⟩,⟨⟨Z1163,(R Z5449 u112 112),Z1163,Z1163⟩,⟨(R u43 Z2222 43),Z6504,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3092,(R Z7782 u94 94),Z3092,Z3092⟩,Z4628⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4876 u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1474,Z5723,Z1474,Z1474⟩,⟨(R u49 Z2529 49),Z6833,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3495⟩,⟨⟨(R u43 Z531 43),(R (R Z5037 u76 76) u112 112),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1837,Z5970,Z1837,Z1837⟩,⟨Z2755,Z7401,Z2755,Z2755⟩,Z3799⟩,⟨⟨Z1044,(R Z5325 u84 84),Z1044,Z1044⟩,⟨Z2050,Z6350,Z2050,Z2050⟩,⟨Z2885,Z7592,Z2885,Z2885⟩,(R Z4240 u79 79)⟩,⟨⟨(R Z1223 u32 32),Z5490,(R Z1223 u32 32),(R Z1223 u32 32)⟩,⟨(R u107 Z2239 107),(R Z6584 u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u109 Z3151 109),(R Z4696 u112 112)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4898 u72 72),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R (R Z1542 u14 14) u26 26) u32 32),Z5789,(R (R (R Z1542 u14 14) u26 26) u32 32),(R (R (R Z1542 u14 14) u26 26) u32 32)⟩,⟨(R u49 Z2579 49),Z6863,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3553⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5201 u79 79) u84 84),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1879,Z6014,Z1879,Z1879⟩,⟨Z2776,Z7428,Z2776,Z2776⟩,Z3854⟩,⟨⟨Z1100,(R Z5371 u84 84),Z1100,Z1100⟩,⟨Z2066,Z6410,Z2066,Z2066⟩,⟨(R Z2970 u26 26),(R Z7643 u94 94),(R Z2970 u26 26),(R Z2970 u26 26)⟩,Z4348⟩,⟨⟨Z1293,(R Z5528 u87 87),Z1293,Z1293⟩,⟨(R u45 Z2298 45),Z6664,(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u63 (R Z3237 u47 47) 63),(R (R Z4749 u72 72) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4775 u72 72) u79 79),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u90 Z1348 90),(R Z5540 u87 87),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u45 Z2311 45),Z6696,(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u64 (R u63 Z3270 63) 64)⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R (R Z4928 u76 76) u79 79),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1584,(R Z5797 u112 112),Z1584,Z1584⟩,⟨(R u113 Z2605 113),Z6875,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3578⟩,⟨⟨Z883,(R (R Z5208 u79 79) u87 87),Z883,Z883⟩,⟨Z1884,Z6118,Z1884,Z1884⟩,⟨Z2784,Z7445,Z2784,Z2784⟩,Z3880⟩,⟨⟨Z1110,(R Z5387 u84 84),Z1110,Z1110⟩,⟨Z2076,Z6420,Z2076,Z2076⟩,⟨(R u90 Z2979 90),(R Z7654 u94 94),(R u90 Z2979 90),(R u90 Z2979 90)⟩,(R Z4388 u87 87)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4808 u72 72) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1397,(R Z5575 u87 87),Z1397,Z1397⟩,⟨(R u49 Z2491 49),Z6788,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3341⟩,⟨⟨Z323,(R Z4957 u76 76),Z323,Z323⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5825,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2665,Z7103,Z2665,Z2665⟩,Z3641⟩,⟨⟨Z982,(R Z5254 u79 79),Z982,Z982⟩,⟨(R Z1969 u6 6),(R Z6188 u74 74),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2840,(R Z7492 u94 94),Z2840,Z2840⟩,(R Z4024 u72 72)⟩,⟨⟨Z1152,(R (R Z5409 u84 84) u112 112),Z1152,Z1152⟩,⟨Z2174,(R Z6460 u94 94),Z2174,Z2174⟩,⟨(R u107 Z3033 107),(R Z7738 u94 94),(R u107 Z3033 107),(R u107 Z3033 107)⟩,(R Z4536 u112 112)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4847 u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1435 u26 26) u32 32),Z5691,(R (R Z1435 u26 26) u32 32),(R (R Z1435 u26 26) u32 32)⟩,⟨(R u113 Z2518 113),Z6812,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3437⟩,⟨⟨Z406,(R Z5008 u76 76),Z406,Z406⟩,⟨Z1780,(R Z5854 u112 112),Z1780,Z1780⟩,⟨(R u113 Z2713 113),Z7149,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3758⟩,⟨⟨Z1000,(R (R Z5303 u79 79) u112 112),Z1000,Z1000⟩,⟨Z2025,(R Z6314 u94 94),Z2025,Z2025⟩,⟨(R u64 Z2858 64),Z7558,(R u64 Z2858 64),(R u64 Z2858 64)⟩,(R Z4108 u76 76)⟩,⟨⟨Z1168,Z5460,Z1168,Z1168⟩,⟨(R u107 Z2227 107),Z6540,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z3101 u128 128),(R Z7789 u94 94),(R Z3101 u128 128),(R Z3101 u128 128)⟩,(R Z4656 u112 112)⟩⟩,⟨⟨⟨Z160,(R (R Z4884 u72 72) u112 112),Z160,Z160⟩,⟨Z1503,Z5736,Z1503,Z1503⟩,⟨(R u113 Z2550 113),(R Z6848 u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3505⟩,⟨⟨(R Z587 u16 16),(R Z5045 u76 76),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1859,Z5982,Z1859,Z1859⟩,⟨Z2760,Z7408,Z2760,Z2760⟩,Z3814⟩,⟨⟨Z1076,(R (R Z5333 u84 84) u87 87),Z1076,Z1076⟩,⟨Z2055,(R Z6368 u94 94),Z2055,Z2055⟩,⟨(R Z2892 u128 128),(R Z7598 u94 94),(R Z2892 u128 128),(R Z2892 u128 128)⟩,(R Z4256 u84 84)⟩,⟨⟨(R u96 Z1242 96),Z5496,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u43 Z2244 43),(R Z6594 u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u64 Z3171 64),Z4714⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4785 u72 72) u84 84) u87 87),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R u90 (R Z1358 u74 74) 90) u94 94),(R Z5555 u87 87),(R (R u90 (R Z1358 u74 74) 90) u94 94),(R (R u90 (R Z1358 u74 74) 90) u94 94)⟩,⟨(R u109 Z2322 109),Z6740,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u64 Z3278 64)⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(R (R Z4935 u76 76) u79 79),(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨(R u63 Z1588 63),Z5804,(R u63 Z1588 63),(R u63 Z1588 63)⟩,⟨(R u113 Z2617 113),Z7069,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3591⟩,⟨⟨(R Z907 u26 26),(R Z5218 u79 79),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1888,(R Z6134 u94 94),Z1888,Z1888⟩,⟨(R u63 Z2795 63),(R Z7453 u94 94),(R u63 Z2795 63),(R u63 Z2795 63)⟩,Z3886⟩,⟨⟨Z1125,(R Z5393 u84 84),Z1125,Z1125⟩,⟨(R Z2096 u112 112),Z6428,(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨(R u90 Z2985 90),(R Z7658 u94 94),(R u90 Z2985 90),(R u90 Z2985 90)⟩,(R (R Z4404 u87 87) u112 112)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4814 u72 72) u87 87),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1401,(R Z5581 u87 87),Z1401,Z1401⟩,⟨(R u113 Z2506 113),Z6794,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3382⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u87 87),(R Z4963 u76 76),(R (R (R Z350 u72 72) u79 79) u87 87),(R (R (R Z350 u72 72) u79 79) u87 87)⟩,⟨Z1731,(R Z5830 u112 112),Z1731,Z1731⟩,⟨(R Z2676 u84 84),Z7114,(R Z2676 u84 84),(R Z2676 u84 84)⟩,Z3675⟩,⟨⟨(R Z986 u84 84),(R Z5277 u79 79),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u70 Z1982 70),(R Z6212 u74 74),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2844,Z7507,Z2844,Z2844⟩,(R (R Z4032 u72 72) u112 112)⟩,⟨⟨Z1156,(R Z5415 u84 84),Z1156,Z1156⟩,⟨(R Z2202 u110 110),Z6472,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z3052,(R Z7771 u94 94),Z3052,Z3052⟩,Z4596⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4868 u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u90 Z1443 90),(R Z5700 u112 112),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨Z2522,(R Z6820 u94 94),Z2522,Z2522⟩,Z3464⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R (R Z5024 u76 76) u112 112),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R u43 Z1789 43),Z5860,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2720 113),(R (R Z7206 u74 74) u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3762⟩,⟨⟨Z1004,(R Z5308 u79 79),Z1004,Z1004⟩,⟨Z2041,Z6326,Z2041,Z2041⟩,⟨Z2870,Z7572,Z2870,Z2870⟩,(R Z4116 u76 76)⟩,⟨⟨Z1202,(R Z5476 u112 112),Z1202,Z1202⟩,⟨(R u107 Z2232 107),(R Z6570 u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3105,Z7844,Z3105,Z3105⟩,(R Z4676 u112 112)⟩⟩,⟨⟨⟨Z165,(R (R Z4889 u72 72) u112 112),Z165,Z165⟩,⟨(R (R Z1513 u77 77) u94 94),Z5741,(R (R Z1513 u77 77) u94 94),(R (R Z1513 u77 77) u94 94)⟩,⟨(R u113 Z2554 113),(R Z6852 u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3521⟩,⟨⟨(R (R Z747 u16 16) u47 47),(R Z5051 u76 76),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨Z1869,(R Z5994 u94 94),Z1869,Z1869⟩,⟨Z2768,Z7415,Z2768,Z2768⟩,Z3825⟩,⟨⟨(R Z1091 u87 87),(R (R Z5337 u84 84) u87 87),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2059,Z6384,Z2059,Z2059⟩,⟨(R u113 Z2924 113),(R Z7602 u94 94),(R u113 Z2924 113),(R u113 Z2924 113)⟩,(R (R Z4296 u84 84) u112 112)⟩,⟨⟨(R Z1276 u26 26),(R Z5501 u112 112),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u43 Z2248 43),Z6614,(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R (R Z3205 u110 110) u128 128),(R (R Z4736 u72 72) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4791 u72 72) u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1365,(R Z5562 u87 87),Z1365,Z1365⟩,⟨(R u45 Z2330 45),(R Z6758 u74 74),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3318⟩,⟨⟨(R u78 (R u70 Z293 70) 78),(R (R Z4944 u76 76) u84 84),(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨(R u63 Z1592 63),Z5811,(R u63 Z1592 63),(R u63 Z1592 63)⟩,⟨Z2650,Z7078,Z2650,Z2650⟩,Z3602⟩,⟨⟨(R Z932 u84 84),(R (R Z5224 u79 79) u87 87),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u109 Z1918 109),Z6148,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2816,(R Z7457 u94 94),Z2816,Z2816⟩,(R (R Z3984 u72 72) u79 79)⟩,⟨⟨(R u70 Z1133 70),(R (R Z5398 u84 84) u112 112),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨(R (R Z2100 u72 72) u112 112),Z6436,(R (R Z2100 u72 72) u112 112),(R (R Z2100 u72 72) u112 112)⟩,⟨(R u90 Z2990 90),Z7682,(R u90 Z2990 90),(R u90 Z2990 90)⟩,(R Z4416 u87 87)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z4819 u72 72) u87 87),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1409,Z5659,Z1409,Z1409⟩,⟨(R u113 Z2510 113),Z6800,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3412⟩,⟨⟨Z360,(R (R Z4975 u76 76) u87 87),Z360,Z360⟩,⟨Z1756,Z5840,Z1756,Z1756⟩,⟨(R Z2680 u84 84),Z7131,(R Z2680 u84 84),(R Z2680 u84 84)⟩,Z3691⟩,⟨⟨Z992,(R Z5286 u79 79),Z992,Z992⟩,⟨Z1996,Z6296,Z1996,Z1996⟩,⟨(R u64 Z2849 64),Z7527,(R u64 Z2849 64),(R u64 Z2849 64)⟩,(R Z4042 u72 72)⟩,⟨⟨Z1160,(R (R Z5426 u87 87) u112 112),Z1160,Z1160⟩,⟨(R u43 Z2212 43),Z6484,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u64 Z3070 64),(R Z7777 u94 94),(R u64 Z3070 64),(R u64 Z3070 64)⟩,Z4616⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4872 u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1467,(R Z5720 u112 112),Z1467,Z1467⟩,⟨(R u49 Z2526 49),Z6825,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3489⟩,⟨⟨Z512,(R (R Z5031 u76 76) u112 112),Z512,Z512⟩,⟨(R u107 Z1827 107),Z5869,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2734,(R (R Z7261 u74 74) u94 94),Z2734,Z2734⟩,Z3794⟩,⟨⟨Z1008,(R (R Z5322 u84 84) u112 112),Z1008,Z1008⟩,⟨Z2047,Z6336,Z2047,Z2047⟩,⟨Z2878,Z7584,Z2878,Z2878⟩,(R Z4228 u79 79)⟩,⟨⟨Z1213,(R Z5483 u112 112),Z1213,Z1213⟩,⟨(R u107 Z2236 107),(R Z6578 u94 94),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u109 Z3139 109),Z4686⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R (R Z4894 u72 72) u112 112),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1528,Z5747,Z1528,Z1528⟩,⟨(R u113 Z2558 113),Z6858,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3545⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5196 u79 79) u84 84),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1876,Z6006,Z1876,Z1876⟩,⟨Z2773,Z7424,Z2773,Z2773⟩,Z3845⟩,⟨⟨Z1096,(R Z5361 u84 84),Z1096,Z1096⟩,⟨Z2063,Z6402,Z2063,Z2063⟩,⟨Z2942,Z7625,Z2942,Z2942⟩,(R Z4308 u84 84)⟩,⟨⟨(R u90 Z1283 90),(R Z5521 u87 87),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u107 Z2271 107),Z6632,(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R (R (R Z3210 u94 94) u110 110) u128 128),(R (R (R Z4746 u72 72) u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4795 u72 72) u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1388,(R Z5569 u87 87),Z1388,Z1388⟩,⟨(R u45 Z2335 45),Z6783,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3324⟩,⟨⟨Z308,(R (R Z4949 u76 76) u84 84),Z308,Z308⟩,⟨(R u96 (R u80 Z1657 80) 96),Z5819,(R u96 (R u80 Z1657 80) 96),(R u96 (R u80 Z1657 80) 96)⟩,⟨Z2654,Z7095,Z2654,Z2654⟩,Z3633⟩,⟨⟨Z958,(R (R Z5232 u79 79) u87 87),Z958,Z958⟩,⟨Z1939,(R Z6174 u74 74),Z1939,Z1939⟩,⟨(R Z2836 u87 87),Z7465,(R Z2836 u87 87),(R Z2836 u87 87)⟩,(R (R Z3996 u72 72) u87 87)⟩,⟨⟨(R Z1143 u94 94),(R (R Z5403 u84 84) u112 112),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6452,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u63 (R u43 Z3005 43) 63),(R Z7733 u94 94),(R u63 (R u43 Z3005 43) 63),(R u63 (R u43 Z3005 43) 63)⟩,Z4524⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z4824 u72 72) u87 87),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1421,Z5681,Z1421,Z1421⟩,⟨(R u113 Z2514 113),Z6806,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3420⟩,⟨⟨(R (R Z375 u6 6) u16 16),(R Z5000 u76 76),(R (R Z375 u6 6) u16 16),(R (R Z375 u6 6) u16 16)⟩,⟨Z1772,Z5847,Z1772,Z1772⟩,⟨(R u49 Z2694 49),(R Z7140 u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3724⟩,⟨⟨Z996,(R Z5295 u79 79),Z996,Z996⟩,⟨(R Z2018 u47 47),Z6304,(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨(R u64 Z2854 64),(R Z7534 u94 94),(R u64 Z2854 64),(R u64 Z2854 64)⟩,(R Z4080 u76 76)⟩,⟨⟨Z1164,Z5450,Z1164,Z1164⟩,⟨(R u43 Z2223 43),Z6516,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3093,(R Z7783 u94 94),Z3093,Z3093⟩,(R Z4630 u112 112)⟩⟩,⟨⟨⟨Z139,(R (R Z4878 u72 72) u112 112),Z139,Z139⟩,⟨Z1475,Z5726,Z1475,Z1475⟩,⟨(R u49 Z2530 49),(R Z6839 u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3496⟩,⟨⟨(R u107 Z554 107),(R Z5039 u76 76),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1849,Z5972,Z1849,Z1849⟩,⟨Z2756,(R Z7402 u94 94),Z2756,Z2756⟩,Z3800⟩,⟨⟨Z1063,(R (R Z5328 u84 84) u87 87),Z1063,Z1063⟩,⟨Z2051,Z6352,Z2051,Z2051⟩,⟨(R Z2887 u128 128),Z7593,(R Z2887 u128 128),(R Z2887 u128 128)⟩,(R Z4244 u79 79)⟩,⟨⟨Z1224,Z5491,Z1224,Z1224⟩,⟨(R u107 Z2240 107),(R Z6586 u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R Z3153 u127 127),(R Z4700 u112 112)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4899 u72 72),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R (R Z1544 u14 14) u26 26),(R Z5791 u112 112),(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨(R u49 Z2588 49),Z6869,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3557⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5203 u79 79) u84 84) u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1880,Z6016,Z1880,Z1880⟩,⟨Z2778,Z7429,Z2778,Z2778⟩,Z3861⟩,⟨⟨Z1102,(R Z5382 u84 84),Z1102,Z1102⟩,⟨Z2067,Z6412,Z2067,Z2067⟩,⟨(R Z2971 u26 26),Z7647,(R Z2971 u26 26),(R Z2971 u26 26)⟩,(R Z4350 u112 112)⟩,⟨⟨Z1306,(R Z5530 u87 87),Z1306,Z1306⟩,⟨(R u45 Z2299 45),Z6676,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u64 (R u63 Z3265 63) 64),(R (R (R Z4768 u72 72) u79 79) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24975 ok24975)
