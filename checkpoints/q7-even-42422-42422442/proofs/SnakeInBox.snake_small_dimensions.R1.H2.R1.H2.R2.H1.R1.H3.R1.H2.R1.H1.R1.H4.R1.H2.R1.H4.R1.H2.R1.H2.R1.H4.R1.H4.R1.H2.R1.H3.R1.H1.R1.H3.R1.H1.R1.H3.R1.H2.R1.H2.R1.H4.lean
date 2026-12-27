import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s20442 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008889885857513496) (lf 57349) (lf 57349)) (node (lf 125905424130181) (lf 1062937482117349384) (lf 125905424130181) (lf 125905424130181)) (node (lf 132506252353741) (lf 6494019616045590200356) (lf 132506252353741) (lf 132506252353741)) (lf 141303419347153)) (node (node (lf 92919001325703) (lf 113260301500446) (lf 92919001325703) (lf 92919001325703)) (node (lf 59926672416805) (lf 1098966279404814348) (lf 59926672416805) (lf 59926672416805)) (node (lf 14564270233) (lf 8707908131370195288106) (lf 14564270233) (lf 14564270233)) (lf 3547567)) (node (node (lf 26939175854089) (lf 8855446073854818779212) (lf 26939175854089) (lf 26939175854089)) (node (lf 1450145) (lf 7674638246268285353998) (lf 1450145) (lf 1450145)) (node (lf 1876163) (lf 1153051260938453072) (lf 1876163) (lf 1876163)) (lf 3539285)) (node (node (lf 84628054252196339615170568) (lf 1004400584444756004) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 100344237589254090412032012) (lf 765703206855852070) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16846266603) (lf 13826023502))) (node (node (node (lf 1335443) (lf 10201563160) (lf 1335443) (lf 1335443)) (node (lf 26940786663433) (lf 8707628889501600137224) (lf 26940786663433) (lf 26940786663433)) (node (lf 1990867) (lf 9002812838871671652388) (lf 1990867) (lf 1990867)) (lf 2007157)) (node (node (lf 2885787659) (lf 112161460944936) (lf 2885787659) (lf 2885787659)) (node (lf 130853696258190) (lf 6567806579146423091212) (lf 130853696258190) (lf 130853696258190)) (node (lf 1827019) (lf 9002839867066505691184) (lf 1827019) (lf 1827019)) (lf 3391773)) (node (node (lf 97317584773261) (lf 8855446078252865290324) (lf 97317584773261) (lf 97317584773261)) (node (lf 97926681079912863791333380) (lf 6493992585651732906004) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7047258149) (lf 3178857)) (node (node (lf 7969822190145161576596) (lf 950367284923760682) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 130306960629901) (lf 140748898172970) (lf 130306960629901) (lf 130306960629901)) (lf 132507057873101) (lf 9371630615761105649680))) (node (node (node (lf 13221568645) (lf 13422362652) (lf 13221568645) (lf 13221568645)) (node (lf 101716168335525) (lf 8707800026287440527368) (lf 101716168335525) (lf 101716168335525)) (node (lf 729171) (lf 8707628905994274553894) (lf 729171) (lf 729171)) (lf 8523849851)) (node (node (lf 42334217805837) (lf 13690830892) (lf 42334217805837) (lf 42334217805837)) (node (lf 16308920467) (lf 6789203536828359393292) (lf 16308920467) (lf 16308920467)) (node (lf 8389369933) (lf 1153055656837546032) (lf 8389369933) (lf 8389369933)) (lf 3309863)) (node (node (lf 7748434236364146507923) (lf 17046683772) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 13490512007) (lf 8781442893991406600212) (lf 13490512007) (lf 13490512007)) (lf 7047274535) (lf 3441021)) (node (node (lf 10478164980977407000588) (lf 1044957721445335096) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8781650092016033906830) (lf 1098976176351641650) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16175194347) (lf 1080943082922672144))) (node (node (node (lf 13355835527) (lf 92369580261406) (lf 13355835527) (lf 13355835527)) (node (lf 8560118009301034107016) (lf 6789068428839538032652) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 2023623) (lf 7231916403891613597738) (lf 2023623) (lf 2023623)) (lf 9445881521099734106334)) (node (node (lf 87420906365067) (lf 7822338331533634011208) (lf 87420906365067) (lf 87420906365067)) (node (lf 1515577) (lf 8707745985290935238668) (lf 1515577) (lf 1515577)) (node (lf 12986944728738600517712) (lf 8560226100085774745656) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3162443)) (node (node (lf 116558434312324) (lf 950356288330924052) (lf 116558434312324) (lf 116558434312324)) (node (lf 8560226109437932765320) (lf 9003074038853966594068) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 13282128667113555558440) (lf 109964249595932)) (node (node (lf 123705863905425) (lf 6493893499862860808200) (lf 123705863905425) (lf 123705863905425)) (node (lf 62127843418129) (lf 1062963872007028816) (lf 62127843418129) (lf 62127843418129)) (lf 62129856716849) (lf 1080943083728535568)))) (node (node (node (node (lf 1106053) (lf 8855355973274968883224) (lf 1106053) (lf 1106053)) (node (lf 125355399856260) (lf 6493992579054663139336) (lf 125355399856260) (lf 125355399856260)) (node (lf 123709085524113) (lf 8707628904894762926116) (lf 123709085524113) (lf 123709085524113)) (lf 8892402629997261095088)) (node (node (lf 92919001391241) (lf 954849990743326750) (lf 92919001391241) (lf 92919001391241)) (node (lf 11879669903) (lf 6493992581253686394892) (lf 11879669903) (lf 11879669903)) (node (lf 680011) (lf 6789203556619568693296) (lf 680011) (lf 680011)) (lf 3326217)) (node (node (lf 44531361882121) (lf 9372026965513663807564) (lf 44531361882121) (lf 44531361882121)) (node (lf 17248493745) (lf 765699907515662356) (lf 17248493745) (lf 17248493745)) (node (lf 1892547) (lf 1153051262549065832) (lf 1892547) (lf 1892547)) (lf 3539287)) (node (node (lf 84122774184073) (lf 1098994318561935396) (lf 84122774184073) (lf 84122774184073)) (node (lf 114912724082829) (lf 882796797167697958) (lf 114912724082829) (lf 114912724082829)) (lf 16040943819) (lf 16107724912))) (node (node (node (lf 872488965) (lf 1080950779503951900) (lf 872488965) (lf 872488965)) (node (lf 57727112241161) (lf 1153018270757289992) (lf 57727112241161) (lf 57727112241161)) (node (lf 102762974726248130400632900) (lf 8707691955289546227748) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 8389566549)) (node (node (lf 11476770955) (lf 954855488301465640) (lf 11476770955) (lf 11476770955)) (node (lf 62125695672337) (lf 8560054939110678544396) (lf 62125695672337) (lf 62125695672337)) (node (lf 2056395) (lf 8707746005082144538672) (lf 2056395) (lf 2056395)) (lf 3522845)) (node (node (lf 114910844690577) (lf 131955623329876) (lf 114910844690577) (lf 114910844690577)) (node (lf 125908377215173) (lf 9002749779680795328532) (lf 125908377215173) (lf 125908377215173)) (lf 7852564517) (lf 3178861)) (node (node (lf 2080612379) (lf 1071972721200316458) (lf 2080612379) (lf 2080612379)) (node (lf 8707854107422429315212) (lf 882802294725836848) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 131957302051020) (lf 9663905808))) (node (node (node (lf 11074183301) (lf 112158508154908) (lf 11074183301) (lf 11074183301)) (node (lf 128105521160359) (lf 9003074032256896827400) (lf 128105521160359) (lf 128105521160359)) (node (lf 581655) (lf 1153018272770555942) (lf 581655) (lf 581655)) (lf 2056435)) (node (node (lf 112709673787525) (lf 113258019799084) (lf 112709673787525) (lf 112709673787525)) (node (lf 7852204083) (lf 9002812825677532119052) (lf 7852204083) (lf 7852204083)) (node (lf 15101305037) (lf 1153022671622438962) (lf 15101305037) (lf 15101305037)) (lf 3244331)) (node (node (lf 1946361877) (lf 1004399483054063624) (lf 1946361877) (lf 1946361877)) (node (lf 1646665) (lf 8707664924895688933396) (lf 1646665) (lf 1646665)) (lf 16577798375) (lf 3359103)) (node (node (lf 10551960982613777399830) (lf 936856480203276356) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 62127843434573) (lf 936849888300892216) (lf 62127843434573) (lf 62127843434573)) (lf 17114734831) (lf 7527172381168909221904))) (node (node (node (lf 13745036271623) (lf 1008893184392396830) (lf 13745036271623) (lf 13745036271623)) (node (lf 10994736873683535806474) (lf 1153002877862707212) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1777753) (lf 8707664936990316838954) (lf 1777753) (lf 1777753)) (lf 1148555360443678942)) (node (node (lf 9731956871) (lf 8855365006862502707272) (lf 9731956871) (lf 9731956871)) (node (lf 12416524441) (lf 1153049057351761932) (lf 12416524441) (lf 12416524441)) (node (lf 141302345375905) (lf 9003056044246666379320) (lf 141302345375905) (lf 141302345375905)) (lf 3490125)) (node (node (lf 188423) (lf 122606956314666) (lf 188423) (lf 188423)) (node (lf 5302231115) (lf 765702107344224292) (lf 5302231115) (lf 5302231115)) (lf 132506789388457) (lf 1597468)) (node (node (lf 303139) (lf 7674512142180183867400) (lf 303139) (lf 303139)) (node (lf 62128917192721) (lf 1099005863165591656) (lf 62128917192721) (lf 62128917192721)) (lf 62129454063665) (lf 1143993478646038544)))) (node (node (node (node (lf 1597573) (lf 113259898847256) (lf 1597573) (lf 1597573)) (node (lf 15503515783) (lf 1153011673687425032) (lf 15503515783) (lf 15503515783)) (node (lf 8855378520966094717072) (lf 6789194542823244169252) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 1990771)) (node (node (lf 6198790635083801870468) (lf 131951999451166) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 16040468623) (lf 8707601870102859120652) (lf 16040468623) (lf 16040468623)) (node (lf 614427) (lf 8781451916583824146480) (lf 614427) (lf 614427)) (lf 3375377)) (node (node (lf 79724190736521) (lf 116562057658446) (lf 79724190736521) (lf 79724190736521)) (node (lf 614467) (lf 882793497827508244) (lf 614467) (lf 614467)) (node (lf 1925283) (lf 1153055660998295662) (lf 1925283) (lf 1925283)) (lf 3408225)) (node (node (lf 101715631349909) (lf 1004399485067329574) (lf 101715631349909) (lf 101715631349909)) (node (lf 130306155323589) (lf 140748629737510) (lf 130306155323589) (lf 130306155323589)) (lf 68726792478765) (lf 684626310076760080))) (node (node (node (lf 2483134469) (lf 1008898681950502940) (lf 2483134469) (lf 2483134469)) (node (lf 31338833158153) (lf 8560117987306438590472) (lf 31338833158153) (lf 31338833158153)) (node (lf 121510330671253) (lf 140748494716964) (lf 121510330671253) (lf 121510330671253)) (lf 134706416615636)) (node (node (lf 7453250302387237781643) (lf 131952670539816) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11879653521) (lf 6567833600744187363340) (lf 11879653521) (lf 11879653521)) (node (lf 1810525) (lf 8781587024572645507120) (lf 1810525) (lf 1810525)) (lf 3473695)) (node (node (lf 7674638256168252850312) (lf 1144030862041382996) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 125908377182341) (lf 6789167512429386874900) (lf 125908377182341) (lf 125908377182341)) (lf 15638241445) (lf 3482023)) (node (node (lf 10671579275) (lf 950367285326413872) (lf 10671579275) (lf 10671579275)) (node (lf 61028331806735) (lf 1071953479075741744) (lf 61028331806735) (lf 61028331806735)) (lf 69826572574827) (lf 8855148803294062952464))) (node (node (node (lf 1006706695) (lf 123153624596508) (lf 1006706695) (lf 1006706695)) (node (lf 101716168319113) (lf 6493893502061884063756) (lf 101716168319113) (lf 101716168319113)) (node (lf 1777863) (lf 9002839861568947552294) (lf 1777863) (lf 1777863)) (lf 1711436586065756252)) (node (node (lf 112159850864778) (lf 1080987063388209196) (lf 112159850864778) (lf 112159850864778)) (node (lf 3825508373) (lf 7674674273965792755724) (lf 3825508373) (lf 3825508373)) (node (lf 778319) (lf 8781695112063214223410) (lf 778319) (lf 778319)) (lf 3547567)) (node (node (lf 5704491029) (lf 1044957718224109576) (lf 5704491029) (lf 5704491029)) (node (lf 57729796874249) (lf 9002839851673342902292) (lf 57729796874249) (lf 57729796874249)) (lf 16577781927) (lf 3506559)) (node (node (lf 999886538786652302) (lf 6051162634893771505672) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 62128917192783) (lf 1098979474886524984) (lf 62128917192783) (lf 62128917192783)) (lf 17114718415) (lf 109960827043856))) (node (node (node (lf 40134926016521) (lf 1144001175226777630) (lf 40134926016521) (lf 40134926016521)) (node (lf 1925291) (lf 792721504743063564) (lf 1925291) (lf 1925291)) (node (lf 6510288969) (lf 8560118005998136262698) (lf 6510288969) (lf 6510288969)) (lf 17248952545)) (node (node (lf 13892706443) (lf 9371900862525073948744) (lf 13892706443) (lf 13892706443)) (node (lf 2056371) (lf 738678309348737038) (lf 2056371) (lf 2056371)) (node (lf 9445746397716005126304) (lf 1153055657374416952) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3457359)) (node (node (lf 10671546515) (lf 122608701145156) (lf 10671546515) (lf 10671546515)) (node (lf 13758980235) (lf 90170691403812) (lf 13758980235) (lf 13758980235)) (lf 1049465172316979368) (lf 548908)) (node (node (lf 1351843) (lf 747685508200841224) (lf 1351843) (lf 1351843)) (node (lf 132505178595533) (lf 140753327358060) (lf 132505178595533) (lf 132505178595533)) (lf 141303419363565) (lf 10200776728)))) (node (node (node (node (lf 1597575) (lf 123155503644696) (lf 1597575) (lf 1597575)) (node (lf 31338833174565) (lf 8560036922513145774088) (lf 31338833174565) (lf 31338833174565)) (node (lf 942163) (lf 9002803831672416895012) (lf 942163) (lf 942163)) (lf 16443662515)) (node (node (lf 7379454317793767399558) (lf 139648580960286) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 16040386703) (lf 6789149493632830849036) (lf 16040386703) (lf 16040386703)) (node (lf 1810643) (lf 7674674293757002055728) (lf 1810643) (lf 1810643)) (lf 3408153)) (node (node (lf 88520417992841) (lf 9372026966613175435342) (lf 88520417992841) (lf 88520417992841)) (node (lf 1613893) (lf 1071944682177413140) (lf 1613893) (lf 1613893)) (lf 1876069) (lf 3514795)) (node (node (lf 119309428007061) (lf 1004399485335765034) (lf 119309428007061) (lf 119309428007061)) (node (lf 130306155323533) (lf 882798996190953514) (lf 130306155323533) (lf 130306155323533)) (lf 62129722466349) (lf 7600743184681767469072))) (node (node (node (lf 4630814725) (lf 1144006672784883740) (lf 4630814725) (lf 4630814725)) (node (lf 57728186064937) (lf 936823494652968968) (lf 57728186064937) (lf 57728186064937)) (node (lf 8117540287063797563540) (lf 1153051257985663012) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 17114783987)) (node (node (lf 15944059559941) (lf 1144006672785571880) (lf 15944059559941) (lf 15944059559941)) (node (lf 11879653521) (lf 7674638245168773726220) (lf 11879653521) (lf 11879653521)) (node (lf 6510321693) (lf 1153049059767681072) (lf 6510321693) (lf 6510321693)) (lf 3227941)) (node (node (lf 10403094675) (lf 139653010145376) (lf 10403094675) (lf 10403094675)) (node (lf 8412670172895966150788) (lf 6567833605142233874452) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16443547845) (lf 3219847)) (node (node (lf 1279038238836817932) (lf 1004403883919212594) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 100949364644900102929432590) (lf 97867272798258) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 69826438324303) (lf 7822176171160722800656))) (node (node (node (lf 10134560903) (lf 17046683676) (lf 10134560903) (lf 10134560903)) (node (lf 128105521160329) (lf 6051198665889813790732) (lf 128105521160329) (lf 128105521160329)) (node (lf 2023635) (lf 1153055656166457382) (lf 2023635) (lf 2023635)) (lf 2089087)) (node (node (lf 43432789811215) (lf 1144046255204073516) (lf 43432789811215) (lf 43432789811215)) (node (lf 4228325427) (lf 9002839847275296391180) (lf 4228325427) (lf 4228325427)) (node (lf 1827023) (lf 1153055656971763762) (lf 1827023) (lf 1827023)) (lf 3293509)) (node (node (lf 954846693886673028) (lf 1004399483322499084) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 128106595147913) (lf 8707745989688981749780) (lf 128106595147913) (lf 128106595147913)) (lf 62129453998121) (lf 13087408144)) (node (node (lf 10805829777) (lf 7674476113383164837896) (lf 10805829777) (lf 10805829777)) (node (lf 62127843418185) (lf 1044942876427747396) (lf 62127843418185) (lf 62127843418185)) (lf 62129856946257) (lf 116557896908816))) (node (node (node (lf 79791760605869319544422404) (lf 8855355976573503766558) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 24741897609229) (lf 882793497290637324) (lf 24741897609229) (lf 24741897609229)) (node (lf 14564368585) (lf 1062942977796063274) (lf 14564368585) (lf 14564368585)) (lf 3195139)) (node (node (lf 1187857) (lf 13422788680) (lf 1187857) (lf 1187857)) (node (lf 8523341855) (lf 936836692953399310) (lf 8523341855) (lf 8523341855)) (node (lf 106994141370981130044981282) (lf 1153051260133146692) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3391829)) (node (node (lf 31337759285257) (lf 950352990869733412) (lf 31337759285257) (lf 31337759285257)) (node (lf 59928820162629) (lf 1062939682751217700) (lf 59928820162629) (lf 59928820162629)) (lf 7449976939) (lf 954873085252239432)) (node (node (lf 3020234789) (lf 87970057535496) (lf 3020234789) (lf 3020234789)) (node (lf 123709085573265) (lf 6494001601647080685604) (lf 123709085573265) (lf 123709085573265)) (lf 141303419363537) (lf 711652312329994264))))) (node (node (node (node (node (lf 90119) (lf 10200907800) (lf 90119) (lf 90119)) (node (lf 92370051022980) (lf 1098966279136378888) (lf 92370051022980) (lf 92370051022980)) (node (lf 123709085556881) (lf 6567806592340562624548) (lf 123709085556881) (lf 123709085556881)) (lf 141303419347121)) (node (node (lf 110511187370119) (lf 8265096195010743402526) (lf 110511187370119) (lf 110511187370119)) (node (lf 59926672416781) (lf 140748226920460) (lf 59926672416781) (lf 59926672416781)) (node (lf 761931) (lf 9003074050948594499626) (lf 761931) (lf 761931)) (lf 3178761)) (node (node (lf 44531361898505) (lf 123158993305676) (lf 44531361898505) (lf 44531361898505)) (node (lf 2105521) (lf 8781587005880947834894) (lf 2105521) (lf 2105521)) (node (lf 1876131) (lf 1153052360450097232) (lf 1876131) (lf 1876131)) (lf 3359063)) (node (node (lf 10330573028832560988168) (lf 1004403882979688484) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 100344827939109294114947084) (lf 792724804620124198) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 15906726091) (lf 14228676692))) (node (node (node (lf 1597587) (lf 139648178307096) (lf 1597587) (lf 1597587)) (node (lf 57727649128487) (lf 6789194527430081380360) (lf 57727649128487) (lf 57727649128487)) (node (lf 1728659) (lf 1153019372147982372) (lf 1728659) (lf 1728659)) (lf 8389566579)) (node (node (lf 2885804043) (lf 918826691282436136) (lf 2885804043) (lf 2885804043)) (node (lf 130853696225422) (lf 6789167508031340363788) (lf 130853696225422) (lf 130853696225422)) (node (lf 1826971) (lf 1153022671488221232) (lf 1826971) (lf 1826971)) (lf 3440925)) (node (node (lf 114909770817677) (lf 123159530176596) (lf 114909770817677) (lf 114909770817677)) (node (lf 97926681115941660810297348) (lf 6567779561946705330196) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7852630117) (lf 3211625)) (node (node (lf 7969822186296669536392) (lf 950373881993625642) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 8707854109071898132676) (lf 801737501433020464) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 132507057823949) (lf 918813493921284112))) (node (node (node (lf 10000375941) (lf 1008918473160097820) (lf 10000375941) (lf 10000375941)) (node (lf 92919941079177) (lf 8781587002582412951560) (lf 92919941079177) (lf 92919941079177)) (node (lf 974937) (lf 6789194543922755797030) (lf 974937) (lf 974937)) (lf 17114816755)) (node (node (lf 81000833945388945089052676) (lf 112158508154924) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 133052920774802) (lf 801717703647051788) (lf 133052920774802) (lf 133052920774802)) (node (lf 6241755165) (lf 828760192132251698) (lf 6241755165) (lf 6241755165)) (lf 3326247)) (node (node (lf 1220629) (lf 1004392885984198664) (lf 1220629) (lf 1220629)) (node (lf 15503843527) (lf 9002803822876323872788) (lf 15503843527) (lf 15503843527)) (lf 7449927751) (lf 3473789)) (node (node (lf 1279072873654419468) (lf 1099000916973879352) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1712209) (lf 140749435043890) (lf 1712209) (lf 1712209)) (lf 140203907735783) (lf 9664036880))) (node (node (node (lf 11208417415) (lf 756691607138664478) (lf 11208417415) (lf 11208417415)) (node (lf 1400875) (lf 7674512144379207122956) (lf 1400875) (lf 1400875)) (node (lf 1630359) (lf 8707655929791062081578) (lf 1630359) (lf 1630359)) (lf 1153061709118619870)) (node (node (lf 9731956875) (lf 8265060189303468556360) (lf 9731956875) (lf 9731956875)) (node (lf 466985) (lf 1153029266142167052) (lf 466985) (lf 466985)) (node (lf 1585320401457348696) (lf 8707800052675719594040) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3375437)) (node (node (lf 2080579607) (lf 116009483894820) (lf 2080579607) (lf 2080579607)) (node (lf 8560262138234951729288) (lf 1153051256911921172) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 13282160193960348811304) (lf 116559171977244)) (node (node (lf 15100813465) (lf 7674485120582419595272) (lf 15100813465) (lf 15100813465)) (node (lf 62128917192777) (lf 140751448309840) (lf 62128917192777) (lf 62128917192777)) (lf 62129722695761) (lf 9372026932528314974224)))) (node (node (node (node (lf 1138821) (lf 112160387203096) (lf 1138821) (lf 1138821)) (node (lf 1368103) (lf 6789140484234552836104) (lf 1368103) (lf 1368103)) (node (lf 132505178546321) (lf 9002776810074652622884) (lf 132505178546321) (lf 132505178546321)) (lf 9445818464107209818288)) (node (node (lf 110511187435657) (lf 9371900839435329765406) (lf 110511187435657) (lf 110511187435657)) (node (lf 16040468651) (lf 6567779557548658819084) (lf 16040468651) (lf 16040468651)) (node (lf 1007699) (lf 7674647272159237783600) (lf 1007699) (lf 1007699)) (lf 3178765)) (node (node (lf 44533509398541) (lf 13691224140) (lf 44533509398541) (lf 44533509398541)) (node (lf 140749837828256) (lf 792721505279934484) (lf 140749837828256) (lf 140749837828256)) (node (lf 1892515) (lf 1153055660595642472) (lf 1892515) (lf 1892515)) (lf 3359067)) (node (node (lf 101715094462613) (lf 1099000915631702052) (lf 101715094462613) (lf 101715094462613)) (node (lf 130305886871749) (lf 1044926383753330726) (lf 130305886871749) (lf 130305886871749)) (lf 15772246187) (lf 1335420))) (node (node (node (lf 1409359877) (lf 10603446300) (lf 1409359877) (lf 1409359877)) (node (lf 31339370061861) (lf 7674647250169005228040) (lf 31339370061861) (lf 31339370061861)) (node (lf 102762089264516544363790356) (lf 9002839860469435924516) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16443654372)) (node (node (lf 13624254603) (lf 123156577386536) (lf 13624254603) (lf 13624254603)) (node (lf 11216124826914660876304) (lf 8707628891700623392780) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1663131) (lf 1153029268558086192) (lf 1663131) (lf 1663131)) (lf 3359007)) (node (node (lf 6493974569610265067656) (lf 1080980467123880020) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 117111478853765) (lf 1153011674492731412) (lf 117111478853765) (lf 117111478853765)) (lf 15906709733) (lf 3342703)) (node (node (lf 1946378259) (lf 1098994318964588586) (lf 1946378259) (lf 1946378259)) (node (lf 8707854109071898083468) (lf 936845490254381104) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 130307833233612) (lf 79173158928400))) (node (node (node (lf 13221666949) (lf 13825064988) (lf 13221666949) (lf 13221666949)) (node (lf 101716705222821) (lf 1153051256106614792) (lf 101716705222821) (lf 101716705222821)) (node (lf 103367511432038938879508502) (lf 8707664934791293583398) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 2056427)) (node (node (lf 79174300680324) (lf 1008922871206674476) (lf 79174300680324) (lf 79174300680324)) (node (lf 3422855189) (lf 1153019370537369612) (lf 3422855189) (lf 3422855189)) (node (lf 14832804045) (lf 140749434241074) (lf 14832804045) (lf 14832804045)) (lf 3178801)) (node (node (lf 46731190542357) (lf 828737103797354504) (lf 46731190542357) (lf 46731190542357)) (node (lf 57729796874309) (lf 9002812830075578630164) (lf 57729796874309) (lf 57729796874309)) (lf 15638257863) (lf 3383707)) (node (node (lf 999887088878043286) (lf 5239505895649074839560) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 44535523155985) (lf 1044936279357980728) (lf 44535523155985) (lf 44535523155985)) (lf 16175194319) (lf 7822320286348798918672))) (node (node (node (lf 13745036271621) (lf 1080950779504066590) (lf 13745036271621) (lf 13745036271621)) (node (lf 10994736873683535806474) (lf 738678309214519308) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 6510288981) (lf 9002812842170206535722) (lf 6510288981) (lf 6510288981)) (lf 141304358904033)) (node (node (lf 113809185431687) (lf 113263120072776) (lf 113809185431687) (lf 113809185431687)) (node (lf 12416516248) (lf 9003074034455920082956) (lf 12416516248) (lf 12416516248)) (node (lf 9445746397716005191888) (lf 8781713129760258621496) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3359055)) (node (node (lf 10268893331) (lf 122607358967856) (lf 10268893331) (lf 10268893331)) (node (lf 99740291179273090748661770) (lf 792723705108496420) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 132506789159081) (lf 13087522846)) (node (node (lf 319523) (lf 8707529810309797806088) (lf 319523) (lf 319523)) (node (lf 101553901283135817486237712) (lf 140753058922600) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 13577312605488510992464) (lf 756688302966538264)))) (node (node (node (node (lf 1138823) (lf 8855392002071987912728) (lf 1138823) (lf 1138823)) (node (lf 1035920284480454790) (lf 6494001586253917896712) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8855446076609906933904) (lf 792723698531827748) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 7852679219)) (node (node (lf 7379382255801213173892) (lf 1080950780309930014) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11476983951) (lf 9002749775282748817420) (lf 11476983951) (lf 11476983951)) (node (lf 1007643) (lf 9002812845468741419056) (lf 1007643) (lf 1007643)) (lf 3408145)) (node (node (lf 88520417992845) (lf 954876379022393422) (lf 88520417992845) (lf 88520417992845)) (node (lf 1614019) (lf 936836693356052500) (lf 1614019) (lf 1614019)) (lf 1990851) (lf 3440993)) (node (node (lf 119307817394325) (lf 1004403883113906214) (lf 119307817394325) (lf 119307817394325)) (node (lf 114912724033677) (lf 792727003643379754) (lf 114912724033677) (lf 114912724033677)) (lf 62129722662989) (lf 5829855753602429288464))) (node (node (node (lf 4630618117) (lf 1080956277062172700) (lf 4630618117) (lf 4630618117)) (node (lf 57728185999397) (lf 8707691939896383438856) (lf 57728185999397) (lf 57728185999397)) (node (lf 134705007206549) (lf 1153029267752779812) (lf 134705007206549) (lf 134705007206549)) (lf 16443539668)) (node (node (lf 1155085) (lf 1080956277868068904) (lf 1155085) (lf 1155085)) (node (lf 1450129) (lf 6789194529629104635916) (lf 1450129) (lf 1450129)) (node (lf 6510321749) (lf 9002947953457562779696) (lf 6510321749) (lf 6510321749)) (lf 3490079)) (node (node (lf 7674638256168252833928) (lf 131956428636256) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 7822338331541218279556) (lf 8707628896098669903892) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16443613413) (lf 3252619)) (node (node (lf 1302683) (lf 1044957720908464176) (lf 1302683) (lf 1302683)) (node (lf 100949364644900102929465414) (lf 1098975076840013872) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 62129856929871) (lf 86871082516496))) (node (node (node (lf 2617319431) (lf 16107044892) (lf 2617319431) (lf 2617319431)) (node (lf 128105521160357) (lf 6789041407241773760524) (lf 128105521160357) (lf 128105521160357)) (node (lf 2023641) (lf 1153022670817132582) (lf 2023641) (lf 2023641)) (lf 1711436586065690716)) (node (node (lf 112159649513604) (lf 15033172012) (lf 112159649513604) (lf 112159649513604)) (node (lf 7852204069) (lf 8560117989505461846028) (lf 7852204069) (lf 7852204069)) (node (lf 1040479) (lf 8781713126461723738162) (lf 1040479) (lf 1040479)) (lf 3178821)) (node (node (lf 117108257235091) (lf 1004392886252634124) (lf 117108257235091) (lf 117108257235091)) (node (lf 99135754527527676485877828) (lf 1153022669609173012) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 15503777959) (lf 1597475)) (node (node (lf 88521357598865) (lf 6272523563778688778248) (lf 88521357598865) (lf 88521357598865)) (node (lf 53331750412305) (lf 140749837697080) (lf 53331750412305) (lf 53331750412305)) (lf 9372026984762366017742) (lf 8265060158517142978576))) (node (node (node (lf 40134926082057) (lf 7822320294045380313118) (lf 40134926082057) (lf 40134926082057)) (node (lf 26941055131685) (lf 801728703997820940) (lf 26941055131685) (lf 26941055131685)) (node (lf 6510288921) (lf 8707691958588081111082) (lf 6510288921) (lf 6510288921)) (lf 141304291786976)) (node (node (lf 13892706439) (lf 8855446071655795523656) (lf 13892706439) (lf 13892706439)) (node (lf 1400987) (lf 747685508603494414) (lf 1400987) (lf 1400987)) (node (lf 9445746397715736690848) (lf 140753326932030) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3539279)) (node (node (lf 10671546503) (lf 129757338665068) (lf 10671546503) (lf 10671546503)) (node (lf 13893197963) (lf 882795697656070180) (lf 13893197963) (lf 13893197963)) (lf 1080992019110232232) (lf 1597484)) (node (node (lf 1368227) (lf 765699906710355976) (lf 1368227) (lf 1368227)) (node (lf 114912858316945) (lf 140753461575790) (lf 114912858316945) (lf 114912858316945)) (lf 132507192107217) (lf 7526983234382605828120)))) (node (node (node (node (lf 1204363) (lf 131951596797976) (lf 1204363) (lf 1204363)) (node (lf 22542605918217) (lf 1153012773199069192) (lf 22542605918217) (lf 22542605918217)) (node (lf 679955) (lf 1153018272636338212) (lf 679955) (lf 679955)) (lf 16577880243)) (node (node (lf 7379454317793767399556) (lf 11274649640) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 96768433111182) (lf 8707610877302113878028) (lf 96768433111182) (lf 96768433111182)) (node (lf 1810635) (lf 8560118009296671146032) (lf 1810635) (lf 1810635)) (lf 3424537)) (node (node (lf 88520417976457) (lf 13825441870) (lf 88520417976457) (lf 88520417976457)) (node (lf 46734412161093) (lf 1098966279941685268) (lf 46734412161093) (lf 46734412161093)) (lf 7315726437) (lf 3539297)) (node (node (lf 119309428007049) (lf 950357389318963242) (lf 119309428007049) (lf 119309428007049)) (node (lf 130306960629957) (lf 1044928582776586282) (lf 130306960629957) (lf 130306960629957)) (lf 68726792429613) (lf 7822104113566684741648))) (node (node (node (lf 9463472261) (lf 112155286667292) (lf 9463472261) (lf 9463472261)) (node (lf 57727649128457) (lf 7674728314962298044424) (lf 57727649128457) (lf 57727649128457)) (node (lf 9003002018649834406036) (lf 1153055656032239652) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 17114783975)) (node (node (lf 24740957921293) (lf 918844280247222316) (lf 24740957921293) (lf 24740957921293)) (node (lf 16174686377) (lf 8707655913298387664908) (lf 16174686377) (lf 16174686377)) (node (lf 6241820749) (lf 8781713125362212110384) (lf 6241820749) (lf 6241820749)) (lf 3162407)) (node (node (lf 12013707411) (lf 16107143280) (lf 12013707411) (lf 12013707411)) (node (lf 5302198343) (lf 6789194534027151147028) (lf 5302198343) (lf 5302198343)) (lf 16443547813) (lf 3375485)) (node (node (lf 10478164980977407000588) (lf 1098994319501459506) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8781650092566125297862) (lf 936846589766008882) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 69826438291535) (lf 92368640737296))) (node (node (node (lf 11208302727) (lf 7527028273677414498334) (lf 11208302727) (lf 11208302727)) (node (lf 6789194545579406164104) (lf 6272559594774731063308) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1728663) (lf 6567833617236861780010) (lf 1728663) (lf 1728663)) (lf 14093884496544902529118)) (node (node (lf 43432789794827) (lf 1015852) (lf 43432789794827) (lf 43432789794827)) (node (lf 3825623079) (lf 1153022669072302092) (lf 3825623079) (lf 3825623079)) (node (lf 2089183) (lf 1098979471933292600) (lf 2089183) (lf 2089183)) (lf 3342661)) (node (node (lf 116558434312338) (lf 140752454778892) (lf 116558434312338) (lf 116558434312338)) (node (lf 128107132035269) (lf 8707908119275567382548) (lf 128107132035269) (lf 128107132035269)) (lf 13282160193960349040712) (lf 10200834072)) (node (node (lf 123705863954577) (lf 8707493781512778776584) (lf 123705863954577) (lf 123705863954577)) (node (lf 44535388905489) (lf 1062957274937262148) (lf 44535388905489) (lf 44535388905489)) (lf 62129856946225) (lf 8855446040869469945872))) (node (node (node (lf 79791760605869320014209030) (lf 112160789856286) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 59926403964965) (lf 936836692819181580) (lf 59926403964965) (lf 59926403964965)) (node (lf 14564368537) (lf 140748897370154) (lf 14564368537) (lf 14564368537)) (lf 3252619)) (node (node (lf 9346855575561) (lf 139651399532616) (lf 9346855575561) (lf 9346855575561)) (node (lf 1515697) (lf 1071944681774759950) (lf 1515697) (lf 1515697)) (node (lf 1892581) (lf 8707908152260916215888) (lf 1892581) (lf 1892581)) (lf 3424597)) (node (node (lf 10330428896601853558792) (lf 1004396186398179364) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 44535388872717) (lf 1071946882005975076) (lf 44535388872717) (lf 44535388872717)) (lf 7315742763) (lf 13423370312)) (node (node (lf 3020201989) (lf 882793497022201864) (lf 3020201989) (lf 3020201989)) (node (lf 123709085556937) (lf 6789149506826970382372) (lf 123709085556937) (lf 123709085556937)) (lf 141303419347177) (lf 7822176175558769311768))))) (node (node (node (node (node (lf 548875) (lf 7822320290746845429784) (lf 548875) (lf 548875)) (node (lf 125355601207458) (lf 140748226887688) (lf 125355601207458) (lf 125355601207458)) (node (lf 132505178579089) (lf 6789167521225479897124) (lf 132505178579089) (lf 132505178579089)) (lf 141303419314385)) (node (node (lf 84122371432581) (lf 8855392005370522796062) (lf 84122371432581) (lf 84122371432581)) (node (lf 59926403915789) (lf 6125057699778824273932) (lf 59926403915789) (lf 59926403915789)) (node (lf 1007709) (lf 1153051258388316202) (lf 1007709) (lf 1007709)) (lf 3211529)) (node (node (lf 44533509398543) (lf 1008918475039309900) (lf 44533509398543) (lf 44533509398543)) (node (lf 2105505) (lf 738678309751390228) (lf 2105505) (lf 2105505)) (node (lf 1925351) (lf 8781713156148537688168) (lf 1925351) (lf 1925351)) (lf 3424599)) (node (node (lf 10330573028832560971784) (lf 950367284521107492) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 100344827939107644646129676) (lf 801732003874881574) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 15906726059) (lf 15033720928))) (node (node (node (lf 7158066364012550996100) (lf 756691601501437980) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31338833174537) (lf 7674638242969750470664) (lf 31338833174537) (lf 31338833174537)) (node (lf 1744981) (lf 828752495550857252) (lf 1744981) (lf 1744981)) (lf 68727329300565)) (node (node (lf 9597722763) (lf 9371864816135868874792) (lf 9597722763) (lf 9597722763)) (node (lf 1450033) (lf 765688906628022284) (lf 1450033) (lf 1450033)) (node (lf 1728715) (lf 1062946276330946608) (lf 1728715) (lf 1728715)) (lf 3473693)) (node (node (lf 114910844559501) (lf 1008922873085821012) (lf 114910844559501) (lf 114910844559501)) (node (lf 97926681115943859833552900) (lf 6789140490831622602772) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 7315693637) (lf 3309929)) (node (node (lf 7969822190145161576584) (lf 1044951123436044330) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8117504253868195217548) (lf 828759099197292592) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1080994218402152652) (lf 1008885487810871312))) (node (node (node (lf 11074117765) (lf 1080976068271767580) (lf 11074117765) (lf 11074117765)) (node (lf 128104447402149) (lf 9002947931467330224136) (lf 128104447402149) (lf 128104447402149)) (node (lf 729111) (lf 8560081975002093977638) (lf 729111) (lf 729111)) (lf 17114816747)) (node (node (lf 81000834017453136196747268) (lf 1144026463994478636) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 3825623077) (lf 7674647252368028483596) (lf 3825623077) (lf 3825623077)) (node (lf 8389369885) (lf 8707691962986127622194) (lf 8389369885) (lf 8389369885)) (lf 3162411)) (node (node (lf 1946329107) (lf 1004393985495842824) (lf 1946329107) (lf 1946329107)) (node (lf 13893165191) (lf 1153018271562596372) (lf 13893165191) (lf 13893165191)) (lf 7449927719) (lf 3506557)) (node (node (lf 1302559) (lf 140752455139384) (lf 1302559) (lf 1302559)) (node (lf 44535523156041) (lf 101165807681592) (lf 44535523156041) (lf 44535523156041)) (lf 132507192058063) (lf 79173159059472))) (node (node (node (lf 13356032135) (lf 918821190502809630) (lf 13356032135) (lf 13356032135)) (node (lf 1342096881098178570) (lf 8707529812508821061644) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 2023575) (lf 9002803834970951778346) (lf 2023575) (lf 2023575)) (lf 1153061709118554334)) (node (node (lf 113809185431691) (lf 8855355999663247949896) (lf 113809185431691) (lf 113809185431691)) (node (lf 466969) (lf 1153035863212032012) (lf 466969) (lf 466969)) (node (lf 1585320401457348688) (lf 8707908139066776682552) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3391821)) (node (node (lf 204823) (lf 122606553661476) (lf 204823) (lf 204823)) (node (lf 8560262142083443769480) (lf 1153055654958497812) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 13282160193960214593576) (lf 116561319460892)) (node (node (lf 15100813457) (lf 720657313366704136) (lf 15100813457) (lf 15100813457)) (node (lf 53331750363153) (lf 1062977066146562152) (lf 53331750363153) (lf 53331750363153)) (lf 62129722695729) (lf 9664692240)))) (node (node (node (node (lf 1204357) (lf 918817895189413912) (lf 1204357) (lf 1204357)) (node (lf 10847144904496058220550) (lf 7674584199774221926408) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 132506252353681) (lf 1153014974101405732) (lf 132506252353681) (lf 132506252353681)) (lf 9445818464106941382832)) (node (node (lf 110512261177481) (lf 123155906297886) (lf 110512261177481) (lf 110512261177481)) (node (lf 11879637135) (lf 6789140486433576091660) (lf 11879637135) (lf 11879637135)) (node (lf 679963) (lf 8560090987698906873904) (lf 679963) (lf 679963)) (lf 3244301)) (node (node (lf 44533509398537) (lf 139651667968076) (lf 44533509398537) (lf 44533509398537)) (node (lf 1597507) (lf 801728704534691860) (lf 1597507) (lf 1597507)) (node (lf 1990891) (lf 1153052362329145452) (lf 1990891) (lf 1990891)) (lf 3318163)) (node (node (lf 101715094462601) (lf 140752454975524) (lf 101715094462601) (lf 101715094462601)) (node (lf 112713566560397) (lf 1062940782262845478) (lf 112713566560397) (lf 112713566560397)) (lf 9224444023324234301610) (lf 1597564))) (node (node (node (lf 4630585349) (lf 86869740339228) (lf 4630585349) (lf 4630585349)) (node (lf 26940786647049) (lf 8707664918298619166728) (lf 26940786647049) (lf 26940786647049)) (node (lf 102762974726248130400632852) (lf 1153022670682914852) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16443654356)) (node (node (lf 10403045515) (lf 1008898683830009896) (lf 10403045515) (lf 10403045515)) (node (lf 1369155862660448272) (lf 9002776796880513089548) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 2056347) (lf 8560226095687728234544) (lf 2056347) (lf 2056347)) (lf 3408159)) (node (node (lf 7674638247921714299016) (lf 14228095060) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 125908377247941) (lf 8707610881700160389140) (lf 125908377247941) (lf 125908377247941)) (lf 16443580645) (lf 3375473)) (node (node (lf 1946378251) (lf 140752455024682) (lf 1946378251) (lf 1946378251)) (node (lf 1695823) (lf 1044931881311469616) (lf 1695823) (lf 1695823)) (lf 131957302001868) (lf 1143993478645252112))) (node (node (node (lf 13221798021) (lf 14227767324) (lf 13221798021) (lf 13221798021)) (node (lf 97318121808009) (lf 1153055654153191432) (lf 97318121808009) (lf 97318121808009)) (node (lf 1777875) (lf 8560118003799113007142) (lf 1777875) (lf 1777875)) (lf 14020088513050675347548)) (node (node (lf 918813498284261508) (lf 1080980466318344236) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 7852154917) (lf 828739301411323916) (lf 7852154917) (lf 7852154917)) (node (lf 123160135106764) (lf 8707746006181656166450) (lf 123160135106764) (lf 123160135106764)) (lf 3211569)) (node (node (lf 5704458261) (lf 950373879711924232) (lf 5704458261) (lf 5704458261)) (node (lf 44535120437257) (lf 1153019371074240532) (lf 44535120437257) (lf 44535120437257)) (lf 15638257831) (lf 3408255)) (node (node (lf 999887088878043278) (lf 5460866824533992112136) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 53331750412361) (lf 1062950677867495480) (lf 53331750412361) (lf 53331750412361)) (lf 17114718443) (lf 8265042144118633463824))) (node (node (node (lf 22541666230281) (lf 10603560990) (lf 22541666230281) (lf 22541666230281)) (node (lf 1342130965958639626) (lf 747685508469276684) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 5973385289) (lf 1153019372550635562) (lf 5973385289) (lf 5973385289)) (lf 17249067249)) (node (node (lf 10671497359) (lf 116561655005256) (lf 10671497359) (lf 10671497359)) (node (lf 1466539) (lf 1153051256375050252) (lf 1466539) (lf 1466539)) (node (lf 8302034753247350751392) (lf 9003074058645175894072) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3408207)) (node (node (lf 10671562903) (lf 122607493185586) (lf 10671562903) (lf 10671562903)) (node (lf 13893214411) (lf 801730904363253796) (lf 13893214411) (lf 13893214411)) (lf 1080992019110461640) (lf 11275624488)) (node (node (lf 352291) (lf 1153002877594271752) (lf 352291) (lf 352291)) (node (lf 114912858317001) (lf 1071986464424575084) (lf 114912858317001) (lf 114912858317001)) (lf 13577312605488510795824) (lf 918817891967795224)))) (node (node (node (node (lf 1204359) (lf 116558433779736) (lf 1204359) (lf 1204359)) (node (lf 1384489) (lf 6789149491433807593480) (lf 1384489) (lf 1384489)) (node (lf 8855446076609772716176) (lf 8560081973902582349860) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 16577896691)) (node (node (lf 7379454313395251101828) (lf 9372026940224896368670) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 16040419495) (lf 1153011673955860492) (lf 16040419495) (lf 16040419495)) (node (lf 104576584825608356753915930) (lf 1153019372953288752) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3457297)) (node (node (lf 97316511015053) (lf 9371900865823608832078) (lf 97316511015053) (lf 97316511015053)) (node (lf 1630403) (lf 1044923084413141012) (lf 1630403) (lf 1630403)) (lf 1990819) (lf 3473761)) (node (node (lf 101715094446217) (lf 1044957720237375526) (lf 101715094446217) (lf 101715094446217)) (node (lf 130306960662733) (lf 801734202898137130) (lf 130306960662733) (lf 130306960662733)) (lf 68727060930637) (lf 7379382255796850196496))) (node (node (node (lf 2483200005) (lf 11274616860) (lf 2483200005) (lf 2483200005)) (node (lf 57727112224777) (lf 9002839845076273135624) (lf 57727112224777) (lf 57727112224777)) (node (lf 134704470204565) (lf 1153049058962374692) (lf 134704470204565) (lf 134704470204565)) (lf 2023543)) (node (node (lf 42332338626571) (lf 11275305000) (lf 42332338626571) (lf 42332338626571)) (node (lf 1974449) (lf 792710504392294412) (lf 1974449) (lf 1974449)) (node (lf 6510321741) (lf 8707908134668730171440) (lf 6510321741) (lf 6510321741)) (lf 3522847)) (node (node (lf 3422724115) (lf 1080987064193646688) (lf 3422724115) (lf 3422724115)) (node (lf 8412634141899923931268) (lf 9002776801278559600660) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15906676933) (lf 3449251)) (node (node (lf 1269907) (lf 1098994319367241776) (lf 1269907) (lf 1269907)) (node (lf 100948774286038799349235726) (lf 140749300826160) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 62129856897103) (lf 711647914283483152))) (node (node (node (lf 2617368583) (lf 131949717749788) (lf 2617368583) (lf 2617368583)) (node (lf 128104447385737) (lf 7674485122781442850828) (lf 128104447385737) (lf 128104447385737)) (node (lf 1777815) (lf 9003074048749571244070) (lf 1777815) (lf 1777815)) (lf 14020088513050675347548)) (node (node (lf 112159850864772) (lf 16107044908) (lf 112159850864772) (lf 112159850864772)) (node (lf 7852204053) (lf 8707691942095406694412) (lf 7852204053) (lf 7852204053)) (node (lf 778271) (lf 9003074055346641010738) (lf 778271) (lf 778271)) (lf 3195205)) (node (node (lf 117108257235077) (lf 950352989259120652) (lf 117108257235077) (lf 117108257235077)) (node (lf 99135164195684672269221896) (lf 140747420975124) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 9076870068535266164902) (lf 107212047613968)) (node (node (lf 10805829785) (lf 6493884492663606050824) (lf 10805829785) (lf 10805829785)) (node (lf 62127843434513) (lf 114359947362366) (lf 62127843434513) (lf 62127843434513)) (lf 1974385) (lf 8855355968876922372112))) (node (node (node (lf 79791760533807327459983364) (lf 8855337962174994251806) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26941055131661) (lf 828750301762093068) (lf 26941055131661) (lf 26941055131661)) (node (lf 5973286937) (lf 9002839863767970807850) (lf 5973286937) (lf 5973286937)) (lf 3162371)) (node (node (lf 13892837519) (lf 131954818023496) (lf 13892837519) (lf 13892837519)) (node (lf 2056363) (lf 765699907113009166) (lf 2056363) (lf 2056363)) (node (lf 843877) (lf 9003056050843736145988) (lf 843877) (lf 843877)) (lf 3178833)) (node (node (lf 711652314142883974) (lf 17181696160) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 8634004080183119200394) (lf 936838893184614436) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1080992018976014504) (lf 918844288233209928)) (node (node (lf 1400995) (lf 792721504474628104) (lf 1400995) (lf 1400995)) (node (lf 123709085573321) (lf 140753864228980) (lf 123709085573321) (lf 123709085573321)) (lf 132507192074449) (lf 8855148807692109463576)))) (node (node (node (node (lf 1335435) (lf 1080947481775046680) (lf 1335435) (lf 1335435)) (node (lf 57727112241189) (lf 6789167505832317108232) (lf 57727112241189) (lf 57727112241189)) (node (lf 1745107) (lf 6789203550022498926628) (lf 1745107) (lf 1745107)) (lf 16846315699)) (node (node (lf 1138699) (lf 7822320299542938452008) (lf 1138699) (lf 1138699)) (node (lf 130853696258214) (lf 1153012773467504652) (lf 130853696258214) (lf 130853696258214)) (node (lf 2056413) (lf 8707691961886615994416) (lf 2056413) (lf 2056413)) (lf 3522841)) (node (node (lf 97316510998665) (lf 139651802185806) (lf 97316510998665) (lf 97316510998665)) (node (lf 55530505183301) (lf 140748226986004) (lf 55530505183301) (lf 55530505183301)) (lf 7852597349) (lf 3162467)) (node (node (lf 6789122479188201341064) (lf 950360687853895722) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 121509793800333) (lf 1062942981286101034) (lf 121509793800333) (lf 121509793800333)) (lf 68726792233005) (lf 83572547584016))) (node (node (node (lf 10000343173) (lf 131948911886364) (lf 10000343173) (lf 10000343173)) (node (lf 57728185999369) (lf 1153029265873731592) (lf 57728185999369) (lf 57728185999369)) (node (lf 9002984002601856041108) (lf 6494019617145101828134) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 139654554599654)) (node (node (lf 42333143965709) (lf 13422362668) (lf 42333143965709) (lf 42333143965709)) (node (lf 16174686353) (lf 9002803818478277361676) (lf 16174686353) (lf 16174686353)) (node (lf 8389369941) (lf 9003074054247129382960) (lf 8389369941) (lf 8389369941)) (lf 3211559)) (node (node (lf 12013723795) (lf 139654083887216) (lf 12013723795) (lf 12013723795)) (node (lf 4899528711) (lf 8560081965106489327636) (lf 4899528711) (lf 4899528711)) (lf 15369543845) (lf 3391869)) (node (node (lf 1279072873654468628) (lf 1099000916571226162) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 8191291231262545068174) (lf 1044932980823097394) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 13503521126143666995278) (lf 9371702673355143708688))) (node (node (node (lf 10134610055) (lf 7600815249972386922526) (lf 10134610055) (lf 10134610055)) (node (lf 8560118009301034123428) (lf 6493920523659648335884) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 2023647) (lf 6789194546121779052586) (lf 2023647) (lf 2023647)) (lf 14093884496544902398014)) (node (node (lf 43432789794823) (lf 17046683692) (lf 43432789794823) (lf 43432789794823)) (node (lf 4228325415) (lf 936825693676224524) (lf 4228325415) (lf 4228325415)) (node (lf 1826975) (lf 140749836894264) (lf 1826975) (lf 1826975)) (lf 3408201)) (node (node (lf 954846693886673028) (lf 950349691261059092) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 8560262142083443769540) (lf 8781695095570539806740) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 13282160193960349040680) (lf 10201096216)) (node (node (lf 15100813471) (lf 1152998479547695112) (lf 15100813471) (lf 15100813471)) (node (lf 62128917192781) (lf 1098986071956291652) (lf 62128917192781) (lf 62128917192781)) (lf 62129856913489) (lf 123154966773776))) (node (node (node (lf 79791760605869320014209028) (lf 918821193724297246) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 59926403964941) (lf 1044923083876270092) (lf 59926403964941) (lf 59926403964941)) (node (lf 15101272265) (lf 8707746001783609655338) (lf 15101272265) (lf 15101272265)) (lf 3293443)) (node (node (lf 26939175854093) (lf 113263388508236) (lf 26939175854093) (lf 26939175854093)) (node (lf 1515681) (lf 140748226936846) (lf 1515681) (lf 1515681)) (node (lf 1925349) (lf 8781695128555888640080) (lf 1925349) (lf 1925349)) (lf 3473749)) (node (node (lf 10330573011789929414664) (lf 1004399484933111844) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 59928551661581) (lf 1098968479770247204) (lf 59928551661581) (lf 59928551661581)) (lf 7449960491) (lf 927853686511222860)) (node (node (lf 6778363941) (lf 936836692550746120) (lf 6778363941) (lf 6778363941)) (node (lf 132505178579145) (lf 8560036937906308562980) (lf 132505178579145) (lf 132505178579145)) (lf 132507057856721) (lf 92369177608216))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 109961363914776) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1026913085091496068) (lf 6125057697579801018376) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 132506252353737) (lf 765702100767555620) (lf 132506252353737) (lf 132506252353737)) (lf 9445818464107210014896)) (node (node (lf 92919001325701) (lf 116558836432926) (lf 92919001325701) (lf 92919001325701)) (node (lf 11879669927) (lf 6272631652368769122316) (lf 11879669927) (lf 11879669927)) (node (lf 761883) (lf 1153055656434892842) (lf 761883) (lf 761883)) (lf 3293449)) (node (node (lf 26939175837705) (lf 131955086458956) (lf 26939175837705) (lf 26939175837705)) (node (lf 12416589985) (lf 747685509006147604) (lf 12416589985) (lf 12416589985)) (node (lf 1990887) (lf 9003074085033454960744) (lf 1990887) (lf 1990887)) (lf 3490135)) (node (node (lf 88520954929301) (lf 1044957720103157796) (lf 88520954929301) (lf 88520954929301)) (node (lf 130306155323595) (lf 828753601639153702) (lf 130306155323595) (lf 130306155323595)) (lf 16846282987) (lf 15033983072))) (node (node (node (lf 1089541) (lf 1008893184392282140) (lf 1089541) (lf 1089541)) (node (lf 57728185999399) (lf 8560081958509419560968) (lf 57728185999399) (lf 57728185999399)) (node (lf 64327135043605) (lf 8560118002699601379364) (lf 64327135043605) (lf 64327135043605)) (lf 8389566565)) (node (node (lf 10403029131) (lf 116559507521576) (lf 10403029131) (lf 10403029131)) (node (lf 62125695672361) (lf 7231889365801174908940) (lf 62125695672361) (lf 62125695672361)) (node (lf 2056403) (lf 140749300023344) (lf 2056403) (lf 2056403)) (lf 3490077)) (node (node (lf 114909770817673) (lf 9371954912317672259668) (lf 114909770817673) (lf 114909770817673)) (node (lf 117111747322053) (lf 8707601874500905631764) (lf 117111747322053) (lf 117111747322053)) (lf 7852564549) (lf 3342697)) (node (node (lf 7969822190145161560200) (lf 1062965521945559082) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 8707800064226900869260) (lf 96767761170480) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 131957302051044) (lf 1080943082922541072))) (node (node (node (lf 13221601413) (lf 13690830876) (lf 13221601413) (lf 13221601413)) (node (lf 97318121824393) (lf 1153035862943596552) (lf 97318121824393) (lf 97318121824393)) (node (lf 974919) (lf 9002803832771928522790) (lf 974919) (lf 974919)) (lf 2089211)) (node (node (lf 112709673787531) (lf 13825065004) (lf 112709673787531) (lf 112709673787531)) (node (lf 3825623061) (lf 8707664920497642422284) (lf 3825623061) (lf 3825623061)) (node (lf 15101305045) (lf 9002839868166017318962) (lf 15101305045) (lf 15101305045)) (lf 3195179)) (node (node (lf 5704425491) (lf 950352988990685192) (lf 5704425491) (lf 5704425491)) (node (lf 8486430125394151096454) (lf 6789203541226405904404) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16040927463) (lf 3539325)) (node (node (lf 10551960965571011592206) (lf 17181696062) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 53331750412365) (lf 882806692772347960) (lf 53331750412365) (lf 53331750412365)) (lf 16175194343) (lf 1143993478645383184))) (node (node (node (lf 1122313) (lf 954849988058644510) (lf 1122313) (lf 1122313)) (node (lf 1342130966025822242) (lf 9002677717688710758412) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 9076798002143725928598) (lf 1153018273038991402) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 1153061708850118878)) (node (node (lf 87420906365063) (lf 112163608428616) (lf 87420906365063) (lf 87420906365063)) (node (lf 3825541145) (lf 8707908114877520871436) (lf 3825541145) (lf 3825541145)) (node (lf 1585320401457315920) (lf 8781695115361749106744) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3457357)) (node (node (lf 253975) (lf 116009886548010) (lf 253975) (lf 253975)) (node (lf 8560262142083443753096) (lf 747687708834709540) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 132506789404841) (lf 1335324)) (node (node (lf 1008894837821472912) (lf 6272559592575707807752) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 62127843385361) (lf 1071984265401319528) (lf 62127843385361) (lf 62127843385361)) (lf 62129722499121) (lf 139647641436176)))) (node (node (node (node (lf 1335429) (lf 7822347312344609701912) (lf 1335429) (lf 1335429)) (node (lf 15503532199) (lf 8560027915313891016712) (lf 15503532199) (lf 15503532199)) (node (lf 8855446076609906966728) (lf 6567833613938326896676) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 9445818463007429755056)) (node (node (lf 110512261243017) (lf 1008893186271871006) (lf 110512261243017) (lf 110512261243017)) (node (lf 16040468647) (lf 738667308863750156) (lf 16040468647) (lf 16040468647)) (node (lf 1007691) (lf 8707664940288851722288) (lf 1007691) (lf 1007691)) (lf 3326223)) (node (node (lf 10035389090457605750796) (lf 1144026463994871884) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 565315) (lf 828750302298963988) (lf 565315) (lf 565315)) (node (lf 1925315) (lf 1153055660864077932) (lf 1925315) (lf 1925315)) (lf 3375457)) (node (node (lf 88520954912905) (lf 950352991003951142) (lf 88520954912905) (lf 88520954912905)) (node (lf 130305886871693) (lf 1098969579281874982) (lf 130305886871693) (lf 130305886871693)) (lf 1941613) (lf 17047249022))) (node (node (node (lf 1409392645) (lf 1144001175226662940) (lf 1409392645) (lf 1409392645)) (node (lf 57727649128485) (lf 7674674271766769500168) (lf 57727649128485) (lf 57727649128485)) (node (lf 134704738771093) (lf 1062939679261179940) (lf 134704738771093) (lf 134704738771093)) (lf 134706416615636)) (node (node (lf 11476787339) (lf 9371954888128416448552) (lf 11476787339) (lf 11476787339)) (node (lf 1450153) (lf 1153014972490792972) (lf 1450153) (lf 1450153)) (node (lf 9224371956932425629850) (lf 8707800048277673082928) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3440927)) (node (node (lf 7674638256168252850316) (lf 139652204838996) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 117111747289221) (lf 6494019607249497178132) (lf 117111747289221) (lf 117111747289221)) (lf 15638241477) (lf 3457393)) (node (node (lf 10671579283) (lf 1004403883784994864) (lf 10671579283) (lf 10671579283)) (node (lf 61028331806795) (lf 1062946279820984368) (lf 61028331806795) (lf 61028331806795)) (lf 1957999) (lf 711647908914774032))) (node (node (node (lf 7231862348606289805445) (lf 15033171996) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 128104984289445) (lf 720654015100207116) (lf 128104984289445) (lf 128104984289445)) (node (lf 1827033) (lf 8707691956389057855526) (lf 1827033) (lf 1827033)) (lf 1711436586065756268)) (node (node (lf 918813498284261508) (lf 14227767340) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 7852154901) (lf 7231952416195958210572) (lf 7852154901) (lf 7852154901)) (node (lf 794719) (lf 8707908135768241799218) (lf 794719) (lf 794719)) (lf 3350935)) (node (node (lf 1946329093) (lf 1004417075240370184) (lf 1946329093) (lf 1946329093)) (node (lf 57729259970569) (lf 8707691946493453205524) (lf 57729259970569) (lf 57729259970569)) (lf 16040911015) (lf 3473791)) (node (node (lf 999887088878010510) (lf 720652915320127496) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 44535523123217) (lf 1071957877122252856) (lf 44535523123217) (lf 44535523123217)) (lf 17114718439) (lf 8855337954478412857360))) (node (node (node (lf 40133852274697) (lf 86869740453918) (lf 40133852274697) (lf 40133852274697)) (node (lf 1400971) (lf 765699906978791436) (lf 1400971) (lf 1400971)) (node (lf 5973385241) (lf 7231952432688632627242) (lf 5973385241) (lf 5973385241)) (lf 17249067233)) (node (node (lf 13892722831) (lf 954873080487510088) (lf 13892722831) (lf 13892722831)) (node (lf 1466523) (lf 1153055654421626892) (lf 1466523) (lf 1466523)) (node (lf 9445746397716005191840) (lf 1153051259327840312) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3440975)) (node (node (lf 10268893319) (lf 122607895838776) (lf 10268893319) (lf 10268893319)) (node (lf 15772262603) (lf 828752502127525924) (lf 15772262603) (lf 15772262603)) (lf 1080992019110461608) (lf 360483)) (node (node (lf 417827) (lf 738678308946083848) (lf 417827) (lf 417827)) (node (lf 123709085573325) (lf 1099008062188847212) (lf 123709085573325) (lf 123709085573325)) (lf 132507192107241) (lf 1008889885857382424)))) (node (node (node (node (lf 1335431) (lf 9371900836136794882072) (lf 1335431) (lf 1335431)) (node (lf 26940786663461) (lf 7674593206973476683784) (lf 26940786663461) (lf 26940786663461)) (node (lf 696403) (lf 8707655926492527198244) (lf 696403) (lf 696403)) (lf 16846332147)) (node (node (lf 7379454317793297612932) (lf 10604216350) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 16040419471) (lf 6272640659568023879692) (lf 16040419471) (lf 16040419471)) (node (lf 1827037) (lf 828759092620623920) (lf 1827037) (lf 1827037)) (lf 3375385)) (node (node (lf 114908697059469) (lf 131955220676686) (lf 114908697059469) (lf 114908697059469)) (node (lf 1663171) (lf 1062937482922655764) (lf 1663171) (lf 1663171)) (lf 8929278100447367282850) (lf 3490145)) (node (node (lf 119307280490633) (lf 950356289807319082) (lf 119307280490633) (lf 119307280490633)) (node (lf 121510062301325) (lf 828755800662409258) (lf 121510062301325) (lf 121510062301325)) (lf 68727060930605) (lf 7526956208386795044880))) (node (node (node (lf 4630683653) (lf 92367298560028) (lf 4630683653) (lf 4630683653)) (node (lf 31339370061833) (lf 1153022668803866632) (lf 31339370061833) (lf 31339370061833)) (node (lf 9003002018649834406084) (lf 9003074047650059616292) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1040503)) (node (node (lf 24740957888523) (lf 139649252048936) (lf 24740957888523) (lf 24740957888523)) (node (lf 16174686353) (lf 7231916387398939181068) (lf 16174686353) (lf 16174686353)) (node (lf 8389402717) (lf 8781695110963702595632) (lf 8389402717) (lf 8389402717)) (lf 3178789)) (node (node (lf 10134659219) (lf 15033401440) (lf 10134659219) (lf 10134659219)) (node (lf 8412670170696942895236) (lf 1153014973027663892) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15906676901) (lf 3187075)) (node (node (lf 1269899) (lf 140752455073840) (lf 1269899) (lf 1269899)) (node (lf 100949364644900102929465358) (lf 828760198708920370) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 69826572574799) (lf 9371657637358869921808))) (node (node (node (lf 9597689991) (lf 1015836) (lf 9597689991) (lf 9597689991)) (node (lf 101716705222793) (lf 720657313635139596) (lf 101716705222793) (lf 101716705222793)) (node (lf 1728711) (lf 1153051258119880742) (lf 1728711) (lf 1728711)) (lf 1711436585663037532)) (node (node (lf 1171471) (lf 131949717749804) (lf 1171471) (lf 1171471)) (node (lf 7852040213) (lf 8781478918390379118604) (lf 7852040213) (lf 7852040213)) (node (lf 1843423) (lf 1153051258925187122) (lf 1843423) (lf 1843423)) (lf 3227973)) (node (node (lf 83572884127876) (lf 1004396184787566604) (lf 83572884127876) (lf 83572884127876)) (node (lf 99135754527527676485877768) (lf 7674728321559367811092) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 1908841) (lf 900827137522073616)) (node (node (lf 123705863954585) (lf 6789032397843495747592) (lf 123705863954585) (lf 123705863954585)) (node (lf 53331750395977) (lf 936856485370658884) (lf 53331750395977) (lf 53331750395977)) (lf 62129856946281) (lf 112159850332176))) (node (node (node (lf 79791760605864921497911300) (lf 109961766567966) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 59926672416811) (lf 87970325970956) (lf 59926672416811) (lf 59926672416811)) (node (lf 15101272277) (lf 1153022671085568042) (lf 15101272277) (lf 15101272277)) (lf 3187075)) (node (node (lf 7600770206283894702214) (lf 9372026963314640552008) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 137450900242586) (lf 792721504877281294) (lf 137450900242586) (lf 137450900242586)) (node (lf 876647) (lf 9003074065242245660740) (lf 876647) (lf 876647)) (lf 3375445)) (node (node (lf 1253401) (lf 1004393987374891044) (lf 1253401) (lf 1253401)) (node (lf 1679437) (lf 1044925284241702948) (lf 1679437) (lf 1679437)) (lf 1925227) (lf 927851487487967304)) (node (node (lf 1466531) (lf 828750301493657608) (lf 1466531) (lf 1466531)) (node (lf 132506252353743) (lf 6272640672762163413028) (lf 132506252353743) (lf 132506252353743)) (lf 132507192074417) (lf 86871619387416)))) (node (node (node (node (lf 1597579) (lf 9372026936926361485336) (lf 1597579) (lf 1597579)) (node (lf 31339370061863) (lf 7674611221371986198536) (lf 31339370061863) (lf 31339370061863)) (node (lf 1728707) (lf 8707664933691781955620) (lf 1728707) (lf 1728707)) (lf 9224480056519836713138)) (node (node (lf 1006739467) (lf 109962437656616) (lf 1006739467) (lf 1006739467)) (node (lf 1071953479747289230) (lf 6494019602851450667020) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 1810587) (lf 8781478938181588418608) (lf 1810587) (lf 1810587)) (lf 3375389)) (node (node (lf 114908697043081) (lf 1144027563506499662) (lf 114908697043081) (lf 114908697043081)) (node (lf 42336097181701) (lf 6272631656766815633428) (lf 42336097181701) (lf 42336097181701)) (lf 7047258181) (lf 3309923)) (node (node (lf 7969714099905612644488) (lf 116009885745194) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 130305886822541) (lf 1098971778305130538) (lf 130305886822541) (lf 130305886822541)) (lf 110016382146554406048989228) (lf 684626316519211024))) (node (node (node (lf 11074084997) (lf 360476) (lf 11074084997) (lf 11074084997)) (node (lf 97318121824421) (lf 8560226073697495678984) (lf 97318121824421) (lf 97318121824421)) (node (lf 9003002017000365523092) (lf 6789167522324991524902) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2056315)) (node (node (lf 42334217707533) (lf 1008918473160097836) (lf 42334217707533) (lf 42334217707533)) (node (lf 1466419) (lf 1153018271025725452) (lf 1466419) (lf 1466419)) (node (lf 6241820701) (lf 1153051258790969392) (lf 6241820701) (lf 6241820701)) (lf 3227943)) (node (node (lf 12013756563) (lf 1144046255204171888) (lf 12013756563) (lf 12013756563)) (node (lf 13893181639) (lf 8707655917696434176020) (lf 13893181639) (lf 13893181639)) (lf 7449944167) (lf 3416479)) (node (node (lf 1279072873654468620) (lf 140752455090226) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 8781650092566125297806) (lf 1062947379332612146) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 140203907735787) (lf 918813493921415184))) (node (node (node (lf 11208351879) (lf 8264898036627138740254) (lf 11208351879) (lf 11208351879)) (node (lf 8560118009301034123400) (lf 6567707499954620760076) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1826967) (lf 792726997066711082) (lf 1826967) (lf 1826967)) (lf 14093884494345342271550)) (node (node (lf 9961593089371192508422) (lf 139646433460268) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 4228276263) (lf 140746884104204) (lf 4228276263) (lf 4228276263)) (node (lf 1843297) (lf 8707746009480191049784) (lf 1843297) (lf 1843297)) (lf 3424585)) (node (node (lf 116558232961156) (lf 950352989795991572) (lf 116558232961156) (lf 116558232961156)) (node (lf 7969930299079227113608) (lf 8781713109969049321492) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 108807456308923179341512744) (lf 13087473688)) (node (node (lf 10805780625) (lf 720654014831771656) (lf 10805780625) (lf 10805780625)) (node (lf 53331750395921) (lf 140750643003460) (lf 53331750395921) (lf 53331750395921)) (lf 62129856913457) (lf 131951059927056))) (node (node (node (lf 84122371432583) (lf 7822347315643144585246) (lf 84122371432583) (lf 84122371432583)) (node (lf 26941055082509) (lf 1062937482385784844) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101272217) (lf 1153029268155433002) (lf 15101272217) (lf 15101272217)) (lf 3326211)) (node (node (lf 44531361898509) (lf 116561923440716) (lf 44531361898509) (lf 44531361898509)) (node (lf 2105529) (lf 6789167509130851991566) (lf 2105529) (lf 2105529)) (node (lf 1990885) (lf 8781713142954398154832) (lf 1990885) (lf 1990885)) (lf 3490133)) (node (node (lf 10330573028832560988180) (lf 950357388916310052) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 100344827939109294114947140) (lf 140748495519780) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16040960235) (lf 13691805772)) (node (node (lf 88255274378863047984037892) (lf 1044923083607834632) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 114912724066449) (lf 1153012775078117412) (lf 114912724066449) (lf 114912724066449)) (lf 132507057856689) (lf 954846689523761176))))))
set_option maxRecDepth 524288 in
private def p20442 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x190c28b4a1f8086055c00d80d288771074265843a942f107421d4437864e10da506c52b0b4d27a620e84368e2f1c6438b409b82fe06f4350869881330264004809a93c717342e785168d6f052c2e1c4170d6d16fe2df85c30a2d1aee23784170d751d263a5874893b3134c31b82f90cb9253e23984e2929b1cfc39e47338e821bec216471d8dfe1c643a286508df302f403789ce8dbb1be439f86dc8df71cd437d4565882e11ac21685651a391b6626986410d161974362c73d0e7e1d3235dc42d02fe1ae637c873f0d311ade21686fb0e6a1a8c0de46ab8ca2138c69a873c8d431cfc350468b8c82194230dc1bd0c231aac3a5869e8b5b05b468f455389ae16b22a8c4cb064e10e21b9c3731a59148603b86bb0e6e1a0a27bc5530aa2119a218c1f30aa634521c6c3a101a5031602180d28007291c0628a0d000628ac16282ff145d0b0629c84350c6509a6296856e84cf045406540d58a6616aa068c0d100160352132c5390c55000e0018a2f018a283416882d313d2291430c85288403131c21d41ff83ee186416141e98e1a1b620ccc0d300cb0e3c1d084ae80070bec0014039827600d6021815680630d040124005861e109c1914003944a03145068003042e285c10a81f7045e28fc2a6821300c6019400a894d129e0b0c27f861b08ce0bac2408570800728940fb80c5141a07a400182ed143e09cc0cc82010426092427b82f1147e00d428986110582186452280310d6e1cdc362871d04ca00140518269148500c60628a0d03d225344a781ff05ae009c01c803113d2009451d89d91a2e10c40af4035818a283413981f703d2344c13389e9148600d414c81ff13c61adc051868a8403031450685070a9e15345218a3f0a42099a0ccc94d129e002400a806500c6080430d861908ce0664522426783ee031450681e904e615f413386c90e661ae40ff80351a2627a2100c1f7002a0b0a0ccc0c5141a0b5c4f4819902ad00162be853f0009000e51281f7018a28340f4894d129e000c39b86b7040213dc0ff8027007200d40188a3b13d22764189813b02ae057c0cc818b086214a427f861d0c36345c233802506820cd41c682ef095d14a60fb8d1289ef03145068529148a186427b4201818a080450644f78a3218aa001c6c5144a000c0628a0d09ee0806139820089ef031450681e904ce0802001c0c5141a1b1435d8a17144a07a427b820d00060804132c1e904e609926abc47908cd3556295856e9aa7012c21a815e9a2b019410942698532278a002c269000a13e2520c1b7036a009233ac675000d19e633c80068d3b14dc2d3459f8b3e0ab21cdc1f11a290e2e1cd838b095d1a06340869c8d7f0184233433986260ce2101c06508cd07be0f88045040503160f780c48af31cdc35d41ef83de28ac0f68200818b15e451281f1018a1afc10282030a6e0114520828313b11afe06281f10d7e14dc10246bf818a29040f88729040628ec02286bf13b128e60f8853b04091b2e2a3856e818b03145158a390d9628ba35fc3a706fa230233dc67b0d7d28e61208a17018a28ac16f8a388d9707c416382c913d22914024853b0411031606289e903e2012410484ff1a2519de2c08583095d167e35d87370d950316062820185da287a062c579144a07c4062827504ee276452080450a6e0822062c6c7148a0b545178253147e15e410a8a2503e2031427f85370a7a08042cf82c3148228ec1bb801b0af617941be826713b21b14067867701f21b2c15540c58d8e291428e81f1041200340138045009a0b0c4ec8a3b0a1a0c3c062837706fa16ac5204d518c3218aa363c1f10c3214ec104800d0585184e39c86c68af3184c11f8729147607c410285790405184e50b8613145e0b7451c4d4f8626013429e83349a9b0c4c026853d066d0eae39b86c4874f0eac24d83a68d1b1a3436bc7330dad184e12581f10e5228ec6a682050af301244f4804513b2009c006830f03e213fc28c85310a6e14ec51f8a41148a0df421383250da619dc362871d0af2287c0f6857b014209f4135457985160a1c5218a170af214fc0f584f90c260b0c5154d4d8496352e0f882028e5307c4026853d040d031605080c50d1719dc3628264818b1a2c36980c502a20c922cfc5190a6e29042bd85e504ce167c36287370e5116b6263847709d916a62d484fd0b5935260f680550419351e3a586aa9a8b1f6431487e49a2334446854d4380a615041064d419136156445e4d119a1e175c688456d84be096c298856c8aeb15d443b4d3f89ae11f420484ec8aeb21842ac88908ae715d427d8572941f088c10b8a0e8c9319242f485e719c9192664d85e31939161e2c385d286cf192c3248516836306c4012436186ce11441b045878b12161c2574d3d8c2a18aa69dc4810349159638885638e7e1be227ac56509ea158a69cc4bf085606ec37d87350d4534de3508d358e7e1c42699cb7304962ea2698ca6b049629c2697c4d9067e0db41f683bc9a5b0cfc26b83f5077934ae32386649a53135c1fd84c909d5349e1b683a29a4b0ba44304d239426288c1138a268d6719742c5c6b30e321d420d3c58b095d06760d38455033916f629f857d0b7906be0b881af03a13486296856c9a3f06cc0e54d1d899e11ac25984e29a37059c0e44d19896a0f7c1c04d17814e02ac2574d1580920822689c13b0585) (ReplayFast.packedGroup 6 0x39c70ac7110d42253a6d7cdaf0771384e2e486648d770b9435d4e11893613aa707c69b02f905fe172817e9c1b1bfc3874d8d80b63632705c5c90ccd3826336865f8b9234aa259c4b309c1162e2c5865e9c0f17443334e05808a08226e6c0d91b9a0eda701c0d9038d20ee2ca883a919708b465147ff9c061ffc23988ca9c0711bc2358800995732ac2138b44866b14d419a4e018636054438c4dff82a20d4a6fecdcb01ae073a6fdc34708cd369e06c8da69bf31a7c6a381851b9f373c0e34d799af2176c1c14d218a5a34846fbc5070c5537d60b381c69be70dc41d44df1929e37be69b84e29bdb185c3154deb814a032a6f4c6470cd10cfe19f83ba9bcf1c446cbc6a1129a365a6f2c48f0705378e2298465033d3786202860e9bbf011c1994ddd88ca06826edc33b148536861f8836d1b41349e1f88d269bb302240ce4dd781120692398c5b70e61375623281a49ba71bc438a4dd182da06926e7c4490769373624881c69b971d240c286410b6e196c22383b89b9318a46874dc780b609726e2c46107811d3e378874f0cbd1d4602383348cff134c0b286370cfe1d4432d43b38766359432d4dc382c603640be8dc18d361caa6dfc46503951ae60a686b91b7b12f40a68629085936ee25483a89b730e0c37386a49b6316546d84db7812636d600a81569b67191c3314db1817a2bb26d7c6f10d6136b6320865a9ad3010c06546ff9a8e1d246b486fe8e6b11dc39a41d1836607426d5c01b02ad1cae35786ef0e5536a61b883a49b4f0cec1da4da58a66169a1b9c0a501a5039607283729b47058c0d481c69b43172c1df4d9f8e1e351c0e34d9d8c22071a6cdc31b08560dfc37386fc86a712ec18d8353085536660b880249b2f35ec3284d8f86362f6a5abc539066918ce18d8b568c5b18cc27f862c9b1719f427c4d438a5e0cd269cc5d707651ae635c817c9a5b02a406945eb8b2a17aa689c04d0a7a0822521c3690765283e350870c8e9712e46c9473f80960cd239cc387095d1cde2db83b2808300f402084388e6b131c27547318c6e196a395c4d11b1d1c9e23d8d8a8e3f133c52146b7897e1ada38cc4171a71159625985648e1b1314696470b899e344a384c221141d1c1e1148d4289cf133c273420d83d60832135c1ed04d509b60f6826c86430c3c1904323861e0c8a192c30f06490ed626883b4885b105c21644e5899e139232ec4d30cb9071e26a81c68cb7134c32d43b989a20ee21d9c4d107650ede26883b68cff1c6433f46a78e321a9a33cc7390cf11b5639c86d48dcf1cc437346958e621a52370c7350dc11b9639f86e4892b1d2c24a46cf8d9e1caa382c6cf0e4d1b6e36786da8d0f1c34343436b8e6e0daa33ac7370ce913e638f84f8892b1c2c24a444b8e12112a370c705089519fe383844a86d71b841b540078cfe001a6cac52d0c55072626a81c89b2711cc270c4cf09c104f630c813d058510de23c84cb086d197e269865e948b135c5224d5b83ca356a695c4db1a5508260f88208866f0c4c19b461f8842187a0a0c423028108160f88204840f07c4103421383e6084a278c4d709e113be26b84ee89db135c27644eb89ae13aa21fc41d087d10e620e8438887b107421e4375862e0dd2199c31306650cd61898334877b13641de44f389ae13ca1a3c315068d0efe26c83be877713641dd43c189b20f02334c4db0cd1198626d86608ccb136c33242c383ee0b0a0e7c4dd039d072e26e81ca839b13740e6466389b6198a333c4db0ccd362623e8d889a5311f469441af89ba06ba6c8c16b033d074626e81d09b1f071c24883b49b1b00ec0484d8b834206940a98d6e936b109c4da46dd8c521b726c4c4d709920fec27645c38c52170a6c3c1a914751ba63a287190dd11b7620b84c50db9111622287449a6b135c69a494f835206f2399c641098a1942355c4cf0d551b7632881510e650d4e36e835281cf133c4a740e181c2039c01245c3898a170a271c4cf09c50d5e1e683569a2b07c468a4d8587e60e8a36fc7350dbd1b4651f817a8d531b443544d8383521bfa6c0c0bd14f535fe06480248857105c2154d77897e35da1abc33b06ad35f60a881bc8b8705442e1467d800e1c3433e471b89aa1c6a68dc16302fd0ade15b840b02611bfe26a82f91a351bae240808b026604c405280d3008e010c1af8463033d111638c86fe830b1d2c375417b830a11140bd45ad89ae075c2d64d7b892612140de4437883a10da6bcc0bd0796043a2a8c41d0aa11cbe398872e9a47311411e8d229aef052c0de409b898a052404d46b389a61aca6bac36d095d35ce35387190e891ace35981c89ae3022c69d4d5b89ae19c46ad4d6f810a01fc0124429882e0c6c21445cd8b9a35aa6b6c33b0e071d2c381844a9ad718e431d85169ad3124c4ec4d6789ae101c23e84ea9acb1d3c378c7310de1358e2ca80bd0705346668c8491037d358603781829abf01bc5114a3b89aa0be451d4d5d817a29fa6adc40d09e1356621084ae9a6b132420084ea9a5b05240de4d1f80de05f268ac531040928ee3208a3b1a35344e23883e509c1253e25c894e84031074100471b929e058c38d81c90d6b1b4435a4a458992100c2764a43897211cc4a7817f147f1c4c34dc7350d3528ee2c589d88e7b1cfc39e8652945f137468f4a2b89ba16b2256c4db039612b43314a258c8a)) (q (ReplayFast.packedGroup 6 0x33f2503cb2316a20b14594477d88163a3a384ca071a721c245fe822d14310d161a28d3a8eef1dd4639828118b91dd6139827b19390f361e683c707ae1dda1e6c77d079a1dd2747c313062a022c240835e9d1b2acc56a8277154534e65038a27182a086c62249af849e26ba215cb0d059a2c121a9c33b098611d418d814b08560d4c37b81851a7137d626384389b1b02ec05e88648d6f05d409b800902ad195e23786b68bdb0aa42f6464f8c9e121432b45ed8b2e17b24d9c70f1a8e37d238dc48509261c6a383c5c70b82145a2c6c58d0a2d07ae0f58706929304746c64943928625224b4c96512d609cc4b449af8a620114103497392ca25cc140896a930f26b413c895a92a308bc13f889a84ab14c412a803f040d09ae13a826a91770df445d4943928625441168986928708bc4a1454f8536153c2e949938a9e084a108c509042200924a4c97d129208d44d949918a9a084a4bbc977135e25f410c899092ef3a344bb822b13253a3610f821713053a2e02d8212928708ec4a14945928a26444a4821b12f925164a282170442250a4a2c945045a25da4cace8b1d1a25dc11789949d1b088c10b89869d1725f44d9821d13213a2602880768a8b014c2a24e8780aa08322a2c54504193a1602a854104193a0e0d484b9037512ce23584b29d03157c4e0c7050d851a3634689c1135e08bc4c14db188fe13ba346c68d136608cc4be468d845608e44c342ab985633a41178ca0818700cc190868d018509ae050857d055636c41354e7f8db61a2273ec47f03c229121dac33b079a0ed271ec1d91c7939ee16882c7181d39b673682d1058e307a736cc29059633122e2cb1d16fe0b445e943bb80b2062473c43438b8a0d0c1dd4ce189960db41f885a3065a0e8a056c139015a0092273c47109cd1d3e2db87370c6e1d3a5f6c47b010a05540cf4be799c632642f28ce094272fb45d885e517cd282602280d28e2b1cbc38a4a07941208bc111823b140d28265048235043a284a504ce6d141135066a088d49cf300f404b4d558bde355273bc18f012139d60ea81ca89d70fbc27542eb9b360baa739cd171ad1325664a8ca305920b1c1628cc1168a38ac60d4c378d321a840dc4c0b981630dc13b8c1895272a4c61b8283183139c660d8a95050630e2737c2c516fd31ee63d8ca704e609dc13a8c3119e6393c56f4c5385be314a043c08701020092736c22917f139ae5e282c516e1331e1268d4a98433254611828119ad2d2e5a58c21191e09cc60f4c2184ee09ec6074c038036057a5a5cc6918b60a046014b479a2e06c40654b23968e2d2c61082d516452d2e16982d116952d1e6638b4705ae3072734ce69151609cc5584e6984f209d46074e679542316c13f8c029ccb14dc1024e638086057a730c4c3018207020e1c4c708ee13ba0dcc1b9090e070a2a4c5490c79138625a83dd09c1397e0688a829a331c4437286a10972346272ec049087d396e024804d0871394e19383609c1b38342714e239c461c42357c6b10de21abc26a80d906761b8424483b48a7311dc2638e530c3214a429c4e598c32395e299862a8b1727a42c58a169c2f0bf470b4e558366079a29cc62b0a7210e2729ca1713d204ec2c5c04b02ad159e17c858b1b0515562b3820f0aa9154623c85508363010c023843881c305c4070817382e2073c0e681730361199e6b586669ca3038c07480249c9f01147104e4d944a173633185cd0cc9392e23984e29c93191c33686629b7f07646df4e478ad61832722c1b303990d1622a846306c503ae1a280eb0779390e1408c0686c302341b0417182e228ba718c16302fd366e17f82fd05d2366c7184e41904218a45b24e3f8d0e1c926cdcd9b109a05343f84d9b8292054440a4d9982e6366239bc3d906d20cec39b4d3987b20da469c8d9a9c7b03b40e64e39899238e2256c66f095936fe07681ce895b36fc277845308aa12b26dfc49f093a36fc3314e319c622c72330c5af0cc135b62688d6c9c2b132470a4e3b88fa10242794e39880613c271bc0bd098606fa71ac47d080e13ca35dc14d0d7538ce1ba84ae9c630ba40ad4dc38676370a38ec71d085938be2ce865286c315ac20583609c5b09cc13f8aac82eb04dc0ba4e2b809238a629d82089b8701bc6e14e27902a11cc4914e258a7618ba711c6e50705388629b82089c3f222417c89309c3b0c6c2154e1b897a130447f46bb897a1aea70bc2ff09dd385620084f09b63184c366494f949e277c0838af68fff0fa4272471f8972253a003c007119d158e172809a82ff052438f4161829205fa003c56303ba20fc00388d51ac619c432f88dc82b70584006815a8d77059431486ba8ac7200c3ff88d311b6347438885631b7919f625f8e151a3904b6202812c800f233c003883f1006077433e8d6391b6361c436467d88de052c0ee81e50baa236c3e1886d11ba19bc323866308a619f42d480d11b62230233ec4c91a5213ac45e83c307de01bc463833b1b851896172871e89f319f427c406b808a032a034c0af0049001e3ff883f1c2e233c46988db10063474389869b0e22158c37286a1097e052c216842b10da1dbc3b8862503b205943e1817d07d201ac0378069037a12440d581ad000e1b6c6b183208b63190436e44f98b6213e270bc83f119e200c70b88d28d3b161434e4e199a6e039a70bc14b097e) (q (ReplayFast.packedGroup 6 0x26cc2724e7f83e207cc174825a9b3b059c0d48d9d1d05388e350871109c934fe1b483c70b2a388c27241db83b634fa0d0cf231e4902b628f834f000239fc1904057834a068402b803d01593cce6ec80890736096a798c423083a057a797cdd901120e6c1304f2d82da36fa795c51b0a820d442f1855e9e53147c0f583210daa1af2474c3d311d13c9e33781c2984f3044613822317f53c965b58b6f04722dda592cb25059e30aa791cf23045e08ac5e54f23975a08cc5d24f2189ee37ea6e7c1851a8e373a6bcc4b507be1392356cb6519e20b4461d46958272055a318c41d084218c233cc52b0ae10ede1b483cb01b2130c05e81a9038e0edc35686b10dca1a546bc41cf82da075c0e740b5861e1af436086d50cf21a1c19080b500ed3c7e014851b06fa3c761a783209e372f4c1818ba49e3311b436e46d988861b6278bc0d11ab911260c28d4708913c3e25b84e497cf11b45f3407d822201f270ec4811c392d1e20e8b468d5f0f3c357456382ca158a6ffc46d1bfd38062368e0086a70f241a948e987d20f9447446b582ce3c3a1dbc0d90d6a0eda78ac3e509cd0e9e30285fb074d1936314864c8f731ee4037889c947f14c41cd417d947e05f2789c5330c613b7e7148edf04112c06320865294ab29540838b009e23121c4a04e138846108416144d98ba21362058c26f01611c6e17c88b68d6719b4709448788e6058c17c86371c1a1c6c24386b29e1f18dc3594d1b88e6346a786c18f04bd35d61d483a706da104a693cc0d187209f454a456b896e1a2a26cc0ef07e60db41df43f18b2e194a1aec56b06b90d0e26c8d74865f0cbc21c40f389b20db41f883431a4e168c2d08d5881e303c40794f0b8abe0c846e6c6d50e45112606c8dcd08920ee21f6c5d106da0fb419f4e478576391a784c4d90686356628b83671ab1373e06c8dce9e0f048c090860e9dd30ac47744def897237bc741433988c60ce4025835e9be312e46f84dd588a63752782c14b08591bbe007802102ad122e1ec87370b6e0da419d86ef0766122c3704f03942e10fc23c8d4e9e0301240af4eff850a2eba77ec25f04b615a410443378a7a0cda5abc43916ae285a77dc0491a953be60718d170255013e2408155009d3bde0d481be99c313641b68ce106860d9c25780eb81d6290277ac0e302613bce02f82128de714d429989e88d6b1bcc35a81c6863f0c7c6c54ef1898a16747708eef9ae6194a776c62108793bae28285a68e3b12f438e4ee99ca204aa773c58f1d1a09f41418c5c9d8f12f47634d1b896e346a772c4050265377e1c98dde9dc7100c2a94ee1898603040df4ea9880a0e9a0c1c18301ae3aa276fc32d087d3b2e765871091b3165446c4edd899210042764ec9817606fa326c5970c9d0cae1bf8ec90c99013e19580410362396c0274edb8b2a131405e83e1037e379635286a90dce1d1c6f24ddb878a376a76cc3ef09d93b5e20485529dab09440f744a98c5a12a424e8ded065a14cc1d14ed3896e138a6fcc26f05ed099621c8265142d36e66b981be8e5f1cbc3a146fd81b20da46fc81be8cd7103433584f28cbb02f46dc8e36868305bc1a043818dee1bf43a486e707021972665c4c11c5d2d566658b55059630c2768c59914fd0e1637483849d9f3b241c24da787b60da46d34ecd8b2a16643e2465f8cd6197a100c477040100c618a80309d9725343274ec9863218847494ec7829a1c72290c1eb00a61482762c5030a2a18aa6fbc4fb1bed3b0e28085130c551e6e27b82128703123c1c040718ff601c43cd42078092081a760c0491c413afe22789e89d7b353c7494ebb8c2a18ac27d863c9d3b11dc1008b571be9355e2cc82a9017e2aea1a0c3411aad350e3378e9d09dd0d6e1ad8d429d73090414e4eb78a6e081a46cc59d11b13ad627e850d0c553aae7558e569d672f3458b8179140133ae64e8ce50bbe33aa758c2c516913abe22784ae9d5b14cc29a843e9d5713fc28685a49d53019c0984ea7857a3a96336830a9d4714ec1034ea199e20bf45fa40f381e6009274fc53d1c09371e6e3826096a318b45a845bf8b7e382a6e3cdc701253a762298db29d3714ec3154e778b3a193a3e7c3d70f9d346e68d8a3f1c95198631a866089d313a45d24de59bca194a671cce3179937962428de489d332642748ca299c733bc2748ce29b2311ec0a98d909bbb0a3c3344c0b9816377414082731905377665e827b18c932a655e842714b93186630828304ea31f2630cca904fa31823b2c16b02811d8e2298ddc8b27084410943658bf6393c130433986ca0d7c297833880fb015c01d809480f71d8c3b28024800301ec000807c863b0f642c9831d06fd38760b78083033d21ae2ca859d10d52f9e25d8e1c8a17142c0f981f50a22174c14e46498c922f9a35cc46f0d7105860b28160842307cc108436b807a39da188c31106d5252612389489aab151c6aa44eb899213aa73ac16d1ce928260548a08998f00fc6634dbd88de36f274bc16d1d2d37d623b8df4895b0774256467d82a219f274cc1e303853a5e0ea8a2e8b7f18ec31c8a250b7e19926abc41d1aad3a5615981328e3b18a438e4e9388ee131c4f44e91862e0c541fc80ef077934e618983150a12140423e840906ba0d7c046856e99fb0ffc7474cfb8626144c280847b0c5627a20c4c18908cd2ca667d8cad0bb6) (ReplayFast.packedGroup 6 0x8fc4f74247848e09345b344f58a4a1af479b86c2873b0854046800104fa09dc13380a103d209345358af1066f00ec08e8dea83d32dac5388af7007e1a12050c9ef13ea273c4ef8045014102362a0834f005a149479481eb0b323a02000c08d172e0e745cc852504ce2da42c7804d03d20944125825313e63d745c98b9b00023d6c19b8a0083d32e7c6a58205001a012427f8675161102361338b690b1e02340268b9f1a96012416a8b08811b08541ce8b990a4a07a41a4826716d2163c046804d1e76331c11f8b9f173627cc5c085410d92158479c8a6f066f1c8c5848045172902361338b69073a2e6429281e9069208542c78f5d17263d6c0228e29173e38142988b9b0bca13d439186d5000a2c2419b89f3011a023c7af843702b5001601b8004873b099c6898b6883d3099c5b481e91a262e620f4c1e904ce2da45c6824f173608fc5c085410aba146c12582150b1e27cc1a78319009a2e7c1ce80490dae15845378bdb8e462e5636a8336971b099c5b48efb04ce2da45848d4b001a28e41028b9f09fe19d616782c31729148e2658e5c873b2c2416a8b9683d3099c5b4858f1eba3d6c0228d4b04ce2da42c78f5d1eb601145c98e29173e148c2ae89f3042a07a41cd85310a7a2e6c5cc834f0bca3d9419bc02d069e0c8c69d842506ee057c00d80c483d3099c5b4858f1eba3d6c022855d13e62c240008b991a9e0cdc1ce8ede800300ac10a826716d2163c7ae8f5b008a2e4c7148b9f0a4619d40f486db0e4a1a245008b9702f200041a78b9b15eb14c47024a01842a09041298b81173615041a785e50abd19d6015826716d2163c7ae8f5b008a38a45cf8523000a0d3c5cd8531041115761338b690b1e00fc12a8b9b0a3619d47ae8b931eb61794341821504862e042a0855d0e4215e47438af50d0b04446f54683807e352a33ac267198e2da22a2c0950195016602c818d01210c3e1bb832084cf09ec140813597260c0c5d040a1814a099a000c0790002014407c8deb15e9013651c8e2b0a7638a47028215004e013401f86851eba280479d823f04963c7c5ce8b1717b615147598b8d03da0284187805300f21a0c33a81350d8e2efa78fc27d16122e645cd8b9717020d3c78f817900a61b6c34480788d0b085452b8f5b14fe29e44e78f3b047e092c2928a7d14da29d41a7854100a605e403c86850d123cde36a8705064216642af4a01940209f44f94e3f8ac238fc03c46d78736146429b86d6976327042b047ed8af207aa3c8c7ed017e03043c847ed8f2e02ec3f646d79e7600a40248d4b042a08fc364827d17ca2f6c2a28b8d0a82014c2b087230e4a1b543438321017e01da364cb9d17362e645c08f1f069e150479b467b8cf602ec05f88468a8b2f941a78bda857f034429385770a8a00fc15f827513e6041c33dc7d701821ea215fc0d10a4e15dc7af8537057e3d8c54042bf81a2149c2bb85451ebe14dc1cd8a571cca0afc6cd82d514e90afe3108537001a397424e849f0b56143415f82c314e50afe15f82f68aef15dc537827314d515de13f827516d115167108f5e8a4f03447af8b9314e209e45b58527009a3882293c27916d614dc2d58eb50afe2ec42bb8bb3175209e45b5853707362c2c01780a11c4200fc4fa85270a6e0e6c5858e65042a09b4364867b0dae15140028b83069e09145d64f659b9a13d27b1c62b1ec314342d54f5f9eba03447ad4f5d9eba0a0c13e8b929ebb2e7413a8bae9eb729c453f827714dd3846394843c867f11f41fa8e11067d086e5c18b6b043627d2782cf0517cd39760268e5c9eb30c0c5d34f578572022409543b986760f3c1dc4e2f898a38ba7aac1d91e393c1637b8ecf830a376a020c0ed01c206c4020812a8dd31ba432946a58d4a1aa437387470ca6193c2478ece99973b842498cca986f12fc782417b829230dc0bd4f538076024c00980cc837712fc0a581ba9ea335cc3994db99b721a2a37ec2b306150f2e0d480bd07961bf22c4c5d10cc90dd62c483749e3b03b4722405782da015a103c53b040d34ee28f8f1c8c3b384c294861d095d1b460478d3a89c71b442714f4f88e63d36073871302c31a6c0b04f4b858a33527a4c28b05ed3d1e31488fe9e8b225c31488869e8729c407d89f481870d3c0614f419e822daa600c27d18013bae27d8eea9e832e4c13c8a709e7f24ec31489289e7b0e642d44f3b849e34526bec4bf1af9092612489909e7300ac28e834f084e0c8c79bcdcd0ac13b661258204948707740e64447830a1d2452184470cb523362ce8595119938562648ed8992f13141f8480587ba13923e5c6711c69075e3388e14839f073c66e82fb194d073e17f8303192d015e0eb847f039e015c0e547b988e605822c6c04116ad107e26380411d3901ce756843f142e0e7c23c875080e3107c21084a5094e1632036c0710f7201cc03687ca80e301c44024f3588fe13ca218c2cb059e2df2031c4310426018c23340958026002c04a4d6181fe29c23a7c2bd03be1baa39ec4751ac1020e2408031004a020c1af473785f21d3a376c595098a190439b873d0dd936a60f18db0809f022c24084cb064e15441ff804f06be054c01880c71b512d365a682d1059633225a6cb53058a2d32792c21b045a3122791cb1d05962f0a741c5df0bca343270ec009002a057c70e4d9f8352367c27249b38352)))) (q (q (ReplayFast.packedGroup 6 0xc4c0088317003e10023a8c27515051d3e2658cfa812302441af473d9bea38ac74944018992100406583a486bb0c4c18a847d080e0d72342c68516460b241668b248caf195c6098c0704ea2a3a390c21305351b5e15e830a8d9f0b445db435b81b20d6a364c46f1d8d1a3e2638cfa8d0b2c8c50382c7059630aa30dc1430c3519d623685c2879b0f0c74783cc86af11c41ab46578cae09fc13c8c5e8caf2ad41398aa48c272a34551827b15a918460d88dea800b14741a780048b7b039c0a48de68af703f44e7457995662a341398aa28abb0b940a48b0e8ab739b45a745458ae635045f540f581ea36821e5c33b1bfd086610c8c9a84af095c6bc41db817a35e469b81b881bf037c45e883f1b120c2406887cb0b52076c1e588c1017a2a0c53f866f11b2237a1e5c5a90f7e1f1c3e0866f0ab5076e18481db0f8a3a5c6c387ae83b736240ed8e970a89076e6c4830901a21f2c6c48d871186235c0ed8167076e0f2a0edc8d70f8a076c46143399cd62ee2184ced71b1211fc2048e3b0dd6022c18481a506720672293c0f51c89076e1f08d8081bf22f406f88d511b615e441f80df0aba16546c485a90af6149c0ed457b81a235743e145799b12230206fc67101bd157641f88031b12358c2bc88710a8a19bc2ae45798af2157433788dc8af3058c2bc8d890af619c433785a9118a2364136457b9b1203e40688a83017a23022bcc47d1b12237c461866f09e6037c2ae83f511ae0edc464455d9b12037c71d85a90f821efc2adcecd17e1151607c80d110de36344328a830ce216a44358a7e8a4f127c71e44f5867616dc06c8daf1c050f2e1fa88c8876311d468f439d81b20f3c19d81631b821cf21c9c4c91b510d6e05e8a4e866f0fe404d42919cb638a2101c2031e4109b607c8f1684cf06a432b41c983521c7c30881c884af34dc71b41a7834e0bda126ca23142a085c5054247807a36da106c2b51d4907a60168d3a82bb077c6eb4125989a08bc621411d83be3a9a08ac03d02b9037e71a8d67098e001a067c40b0e9d028e0d485c28143141c2b8409b83c23cd204ac4c30795016e0d481630135013629585ef0b4d0006133800104ee0134067405987260d6a02ac52f0ea1013602a804d000209f413b8d13175229e402c8bd7178e01147148bdd024a016c16a8b1080b70114714839c80b309f453c81ef04fa29e413b8ba9135e2f6410a824d047e27ec5c481151e550156026800104fa09dc133805500b229e4698872880b338140f7853d1a65015602a8b6b14d62dcc06f805916ea0e4c068405981be011c4b28963012a27bc12b805901422d9c02d894903361e6a050c257066e011c2f1851b0af6028439080a306921512051c5410ab502562f1851b06a2025457880a3051a2d9c08e829116f5047629f855f022b1fb439040a38452149a04ac06701ae028c02881030129037e28d80f9023a045409289ef15e22dd405180510bc6025604a8b7b076216f40f480de812b27bc5788351012a0a3c5b340958a8208a42af89c11a91015604a805483d31b3c347409583d22ea474f8a70809b000413e827704ce013404a805503d229c457a8bac83d3092c79d81ef14f90256000827704ce025406740a187562bc404ec0a304d90256026800104fa09dc04a8bad14fa2f2c04e839b09fe07bc11f8b8b0a520b6c5de409d808a38a45f48bcb05aa2c5204ac00104fa163c57a8f3b1eb5015617d8b6a809b0c64000827d0af609dc13380a106920d3c1a58055009a025404e81ef1a9600fc4e7409d849609444fa409596d629ac4f781e904ae00ec2a2405589ea2dac53589ef03d2010c0658deb013a02545788215048e01542a0820d0d7a184c13644f5809238ac27a8a7113ea2eac08f80d101960e5c009801b0126057c0cb89e889eb38ac0248cc7139e27f40f4839d81a2032c1cb801b02be055c187c47b13d10136050834f000209dc133804d160a27946638b0a809b0134133800104ee033e0678b6a84870b545be404d81420d3c00082770b1e0134121830f05aa2e92187c243198e0b544fb42439766331c50141e9823a04944fe40a1800209f413b8267014207a45b581ef14e107a605081e903de000405081e90a4a09f42c7804d1a96331c1028a81001201244e784fb14ae0014369857903d6084c53641e984ce033e1818b7e811b08a404640a18a4a000413e8267042a033c013802d03d2091c2a080a114d627bc08e8deb061e2bc2050c1e9048e150410a852504fa09dc126830f014107a610a852504fa09dc5b589f5048607a45c18541061f2ec46a440cf800209f413b8267019e15041878b6b14e22e0c02282411c522e945d982d505923814585839d17450c3e0678541000209f4187824b047e2e1c53680451c522e3c16a82c91c0a2c1c5c2839d89fe14a2187c267019e150429f855c819f0854292800104fa09dc13384f5019e2dac53881e9008a02847148bb31e7215845ed8b0a819f13d41ce82150a4a000413e8675047e29b45798561008a029408a8723019e1b54187467584ce13d41ce8af10a4f0a345b344f5842a13d4292800104fa099c6a486750e461c9436a868706420ddc293824700a201dc07c8685047e0344535468581a229b2293c215000209dc1338b6b1706149c12180f91d1227d233ac2150a4a15822aecb67051e2dea123c24713e2) (q (ReplayFast.packedGroup 6 0x1c44af807912aa011471482d5135501e632989791a2600ac4cb8947020e01e44d2865312f201c44af8179046e2684056837d134e0b542d289aa80f3194c4bc8079048a194c68a897880f319744c74071883a108c780402b8ca625e40158a390ca625e4015823f0496263c4ce82db0d8e266a015c5ff0ca625e44d5802b00e2085411f824b049e263c4ce89a50a3a01e429e839a80f326942a0894700a62684016834f0ac21c9434382e500f101c63298efb12f100ae32989790056267403889a50a623b62038c95f0ca625e4015899d04961ca44d084270bfe116c2268071060e067a038c457089a17fc2ab8363128e26841a784a5083a12640368967024204a44aa89a3074a0dec470402b8bfe251c4af802b0ca625e420e845b089a0b840bc81a300e2085411f824f131e269402985410a3a3ce44d08d4d069238fa038c5ff128e05e4329897903e2129c252841d08ae116439489a1084e1fec112823d131e2694298828d0a9a0a3c6ee807113520f0440b88130b6e203a2ffc653198e25e22fbc2c3133501c62ff85f700e10d7e297835e86a310741a84115883a108c0ca8114891f0d3c24745098842107428446b18fda263a329c41d0ca618b44d54653859a194a1a8c349069e0d444d08ddf134519ae0218f308cbb0b744cf46539c26266a319c44d1d5d18c613b839b14b518be7738e8d04ea31ca301cee7193916f62de827f050609d460445bd8b6a2a441398aaa8b6b09dc1408a86840f353c10389e88b670b4c7a545a58a6618c21f2c3e507d223922bccc591a1608a4526442988da10a22bbc57707c20f743e645778f920fa447145098a5a18ba27acca9156d13862bc84e1182209d460244e184fe09e462e44b58aee3d02087c2a9021d0c8e1a78322891f00b479440ad805a02b2245c4b91b3d056623a8158883f077c7ab441b88ee107a026c57f009910662378c36880718546ca44019d2200621fdc4d309150d96301836487ab132c76f43cd8092055a1dcc65b1aca0ee21e3c4c3078e12442478eef1c6d0f1e26180bd0706197437384930e86194a1dbc1a91d910ed60b68bed01c10d6e0b381c8849b094c75142279472384210fc281050629aa10dc21b043e089c5b3421f8442087c126432f85960b3c61d423989960cba119ccab1981089e1158b86843b30a41418a8c8433086410e8d23047208dc50c421d84322854621823b1899086610c821d0442088c518421d8432288c1148c9a8433087c1138225144d04960928219184e087c1138c14824b0874092822b0466311210ecbfb17f208e45fe4219842e087410c435385be307206ac58501a905ce0fa800b003e02bc0b9434d94c2299c1648a5e863f284c18f85db0bbe2f9218fcbaf0bae2eb218ec2cb0d9d0c365f98be30bb22fc20f0c1e108fe19aa0ddc15f004a05bc39341858c823bc20aec4b90b7905661e78dc2821f02ec08740dd85d20572066c1e51c7501ee04583628033006403d876b03b201ec3b58f1d003101ee3b48185019a1d7c0b1807b00320c4c0088317004606a406e8787080629142648ee31b1211a41d2878302b21dec059814b0e3206ec58986a3069a383a06ec0cd0ebe137c06e4185819a1d7c00c876903ca03760d4878d0e1a38643c340db941e1c42066c01900f639f43c38cfd0ef611c43b481a90f1a1d3c2e1878280f700643c0877f00f60334796876b01b61dec3be87890f0e12d43c687731a7e03043b440db819a1dfc1a986470d661e0400c877f00f603341a986470f0e11c419d8349096a0f341b4875309a20c4c1868789081e13843e0870f0e221c4c2d785b50b6606143728669076a0c7431a80dd01b6059c370841908360c7c4e443538f0e1e3c23884b51c19033603d801903c228ac3b580cd06a61e3a066c1e1019a1dec3bf83130a1e140432f87890f1a1a3c2d285951b1e1e0a1a9c78d1b0e1da2066c77d1a710246338840d1e6901ee3af8781003201ec3c387690efe0f1c37c874a80f71da43af877f00f61e2469c877b06a61efc3c1407b83ca19c420687cb03861dec1e2875f06260044011878302b2052c319401986b61d7c3aa8011003e00641db80f703ba0f54200867101221dfc066807a87ab1d5400c801f076e03dc256878f0f1a19043c087590ec21da43c483d51b961cec64b8772876f1e043ac87550ec20d6c3af87690eae1dac0b181a9038e1ac437884f50f120fec1db878f0efe19bc6948d2b0ef616bc1dc44f58eb21004048877f1b4e1dea1fdc6590ed206a41ad875f02c61d643aa87810a1e14243c485d307aa0edc2db84f516060fec3bf476181ae03643b587578366290a3aac35b0f021e343ac87690f0e0f4c3af84b71b261be6389869b0f710d6e3c08e9706b61dac3c3876909721d641e980d913650d6e3c087591d2e1dac06c8019003e03dc287850908fe078c1ad86f909923b7457d8d430ba51be623f835b09923b743c485b71a861e3a1adc7690eb2004400f835b0efd0fee1fd877a8dbb0b0c17b435b819a0d6a362c46b0db911f6362865280f7004400c80930626008c00f81c302b211f43b0807b0eaa0c6c03789fa88fb11f43ec86f90ef111f6189814b1622295c18d80bd0ead0d763388db081230c4c0088315003211f41ae840701211f062708dd31bb51efe18980110046055c6fa47af98722bb413c8c848803) (ReplayFast.packedGroup 6 0x12241308067083602240a1882308ea0b940b2818119d61a5c2d78ece8913079417f81c288fb24342ca88fb116e156417182ff19c9111e26384771a42089432243b387f6079476b870b136610042a983f9088e0ed41d988fd110213042ca83f18c8211f44ec43b383ca154c76b870b07f619041e185b70656239c19d86370e620ecc3a68483129a0fc4460444787f61c2c0f28ed70aa60fe41e18447102223ac23a82e51e3a220402d884a888f19042db832b11ce202c31b833b08ea0ecc244867e865716dc32084c10b2a0da422386e30e760caa1fdc1e50aa60fe42638d5b1e4e1c2c76b88f9128224ec485891b0e6e208423a863707f51cde0f284c71ab624ec79389410e16242c2a983f912363b5c47c89b308020ed439b889687f705941fd47798aa60fe426384771dae107426b8d4f1cb60dec6fa8e930a1a185c3bc42079cb6081c7518f0293930374174899f02d627060aa81ba9367140c7628644935f11dc75586f30c8926ae0928219007e3ada4d4c131007604ba4d3c27d14651ac659d8ca1059e3222271c47309c5184e3588c730c2609e461449a5933a398a4d1ccc1187608b452649a1973e2df41398bb2913f0ba444f8d251142229c41a81a91c0116ce4d189a1050216ca4d1c2c505922a4a372c6e51992308c1698cd893432a2c6078283183d028627f80a0933f077c1748dd892cf2fd416b8b1c8dcb1b9461682cd19e1232e7348e668b3f2bac1678ac6846f088c11b45218012004c06942378b3e3a12118c34f0a4108ae1158c2d183608dc508422b846228dc1158a28846308c446544bb8152259a214c4bb0851151e30585470c1d1c1e2e580190e0d267600d800d01a5236646c8b20933707bc6a5803f02551dd6633828119091bae60688e31835102e20586ea833306643ba419782d6057a0c4c1971e6206224cbc6f10152087a4c7c0490b7925fe6448c1d050233124bcc00117991dd63ba8c1090df010c02286848f831f0443749639a963bec3aa46f18002258c3788bae92cf00ec069496380022e72378c27316f1087e378821f16f209fc53f46f196d63bfc53845bd8b7a1bc24afc28318b52556164894692932cbc1418a5a928f31945568283190518be317827504fa2cfa317ca5d04ee2992301c62f0c05239614889e891c709cc13b8c3891c309cc13f8aae913b227460d46f18de223841428c0091c32a2413d8a9e91bf306c633827b0d9521be4378c1283331ddc46f413f801a04fc0cc48df980a09dc61448d98f0209dc593455b850239b4758855a889b2d342268b2a91af0a0456382c515a9232605d87e6918b0a045b148c39186231459d82cb1911231616882c51671230e6088e7b164122ee00d800d019522766338279157d21c665f8285157d21be652827b18bd21ae0058c0290cb02a40624817859225fa409ca95183609d4606480f831e1fee01e81568fdb046c065421d843a30423e3c28318511f1616b8b3b04e62cc2356c6ad0f8a0b4c16a8b2a8f8b2d4c16b8c2c8f831f04617827318f11f0613b8e428f7f14ec70247b9992a31dc139827704ea30b46778e4f15b51e261228d148f0709ec59f47758eea31723c0cb33165e0a0458f477f96762d3c13b8b308efb0a94086810114a91dee1528e71050209fc576477988421a5471946cb8d960c141818bae8d972fc41808cbe8c7715bc365863a8b9f173c31dc63b1bd1190e32186150cd11dce29683628ec32dd45e482c517751d663148bf48eab077c042819c8ea7132c6f9474b83be022415c8f3304b614c412f474387c216541c1473f857a3b9238cc36d1b0917ae1ee85ea810f0ba4043819c8e1b1c446bc470b83ca3b8a37cc64705ed1bc62de8c1718c609e455d46e9898a0f8405e8595070638da373cacb184609e463646e5858a0b2461d407b88c2114c03d46e19eba3d6a367cb6716e20b7c5b646b18c2609f41428c048ccf199c3588c93058a3062358c2d30592303a357cab105922af2333cca118220b34644465d991632641648cb28ca713146cb46459d261cfc100452585fe0bf45da43218a4a00cc1904521845200a42904625800229fc5ce827916f117fe26583428bef006472685d28a9b12e471181b88707124424986e9070514f6448805b103514be713846b08de206228ec2eb06151466321864513c6199a253ccdd060a2f12252c4770b150d7e1af8572893307cc0fa829c88b71abc7014457801236d2226cc2d058e308a210c00b1b550dee74d8ebc86a3131471b8595017a3792183c62904cd0ac60b2862484cb366c185424f85fa337211ec6f30c0e0896297852d13d1068e17e8cc8833f11ac496416182c21a8a0bcc4b90e1504a623b8264824311ec132411581120ac413040798afe3692015c65312f200ac210842300f226ac090811512be0b3c2fb41218ca625e403c89ab133a384c164899a80f3108420e8e248057194c4bc8079133a00ac056c2531a2900ae4d280ad0ca625e44a38457089a344c4d08363069e00ac2d28ec1135604844af402b934225540158997094a12644d383a9050622ea090c9470ca625e403c899d1a2626841a7802b132e08ec20e8427000a227436982410d6102b60158997128e08ec329897900f22674022835103de393c33582091c52344c12089a712be14644d589a1131e179400285411b9a157a03cc65312f2))) (q (ReplayFast.packedGroup 6 0x3bec113435d83c60d72190c37d064101e62f88078881b11ec2064059808e016205ac029016909b61bb826c8a33130435244098a663d8a1dbc4c5076d0c260f283088203253c7a181010af50e4626287f508121fca090c619024106de0db83711ab10cae3cb879906561e8214dcd130e7903b61c88e92808303b414d804089cf361c3f344d986e2154419383fd02a6020a249ca250cd11246440833b10ed0d5e49c888d1b0e24da18ac315062e0d5a244c5190b9912161648ba288fb336c61282cd19850e162ce80c11de238bc2488384881b055411c41db9af2076c12b840d0e22050c2498319129a3bb4328440d817a34646bc4409817a1d0c76d4329865210f214dc1f303ea0a6a1ebc6770b4d0f2e32086c88793006472843b98f2a190478c43ad8c6e159a1cbc16f00fe06921c4c55907950d860f981f104b50d4625f86290db216c21a4c36110c10cfe31489368397030443d41c1884a18a45a8418587120e5c25740e39ae6193a067c4851d91001e003884c8123077c048406d86062aea003c06d000e3a5c443406d81c623fc03681a90772038c47f800700da061474b80cf1c121cc41eb84e70e1e351c24481c0830b01b40038e9701c623fc26181850fb202f46bc87110d423bdc44286e9111107066c18930830b001c74b888701c6001c03681df0c5a06a447f84c30b52233c3768ee117de1a8479f8711100901b60368007030a078c3388f35081a1f6407188ff017a397a0c2c06d08fa001a036c06d000e038c49689291d2e23fc2618595125e0fc4443418382de0692072c59911b501b600380e311fe03940c189230cde070407188ff0fb216a403681848383001c1848185925a0bec07185a91b3615cc31680071d2e23fc4668d091a1e32fc6a08f3f054e030444f4183800e038c47f80e50c8e248c6a1866f093e198c1858d2b0c721d8c294828b0df1039674b81e303be2484441892506a21f62036c34901be1bb4136405b9bca0702003c84d102a14bc0728671000e06cc0ee81cb08aa13cc206806c800f016c003806d81c623fc3ec80bd01ca0ad429786710f960c2c6cd80d100da1c2a003c0e30a5e039433881830b960cfc1d688ff00b61f6405e865f000e19fa0c1c52f01ca038c47f865f00b61f640c18007800e038c47f8887125a06a40c241839116025448a405b81ca0ad4297867101c623fc26181e5081a0c2c27982e108d2221c02d81a902c603040df869f0d46351c34d81831b45039629780e311fe03940ee83c90fb202f4204892b11fe16a406888cd14fd102607183c901ca14bc0ee87d911fe02f42d480d10c8a23346ae43c99eaa0396072881486a30f840d4835081cb24b407280e311fe1f6405e85a901a223340ad814914c90396443852f01c614f438981e5056624bc39b83c90e5e0fe407789a9025e034c07284d88793079447f83c91b0e23bc20485a901be1bb45f0473189b221ca389c52f0cde1c4a376c8cd0b3224aa29ec52f0a7a19bc0f280e311fe24bc376872f07f2221c39887379b0e24aa398c8ff07b22f5470f85950b522f82397c9131b0e21fa376c72f11121bb4442472f83521cbc51d892a8e5f1bb4496453d8a5e038c23a81e505660c2c1708d9b00b614f45da892b054e22a202dc8db00b6219a389c52f03ca1476159851c8e1702644e7467f8fb223fc48a88f107ee0f6c0378ae51ea6291a322c5a901a23b4446d453d91fe16a44668bf08a5f213440a8f4f12450f1e2ca83e1078d116e4a686a119950ee612b87d881c714bc071845b03ae36242648d43125a24a4497888711da1904517875708aa035c31b8a4509da1f641f783b9122114be42680e308b613246a18489125913664788d8711dd116e42680e303ba221c07181e3125a20540d4845b0913361c497445b82c607943ec86470cde198c69484530c6a23b4275847508b6244223ece97110606a44928e971106382451d89268783325c39785ec877316dc1dc40e386ee038c49143bb89721ffa0cfc1071749038e0cf884c8163031c1b881b701c602c21d9c27b197d067e1d9819f11fd0d5e1e08018833f3a5c0cf888702ce0eec1ab87d9125224bc1f4848b01ae0364488844786da17446e28de886af0eec0b382b303be06a425c8929125e1364496891107a23c3c24587110e26035c35086df037e02cc097841f02560ffc453806711da15641ab419f9d2e221c25c81a91c1a28ec0cf4401818e35fa1fdcec90926325a1ddce09125d0ece26f852f102a3d34426437b86f622cc2cc88a286f716742cb8906830307940e182ff06f60604103c1550ea906060f28ed708ee131c385837b1ab6060420089b30766081c22382b3116204944d7841d09ae3a740a981bb1ca2004c1fd83bb0f350fee09580a905c6066446a43b383ca3b5c38584c71ab6111c17481151a9e1cf21bdc4c71ab6060440d82e5030207942638d5b1dae23d440d847507f6214c29e81e51dae11dc263870b136610040e18303008106061d981e51dae1c2c2638d5b088e0fec4d78f27038611f40c0837b05d21de21bdc1e50aa60fe479384c71ab63b5c385818106f6141c28685d31a9e3a4c30b8477038626bc1fd8447121a165423e82b91366100420e84d719d60b9441180891df227220c0c1e51dae131c0e1870b1e4e154c6ad89af07f6111c1fc891d121a165423e82b911f6) (q (ReplayFast.packedGroup 6 0xa6c20e810f0ce20c142a983c309ae3c6c5b78273050209fc5cb8ce314ea0bd417980650b51043e26384771c2e0a6c0c084d709de1cd46168301078613a43dc827f05ea15bc56d40df821e077406f41b185ca07044a0410f83ba05dc263847703020a6c0e1867106061d5c0b884a51d6a369408786110b79043e0ee81c3060611dc0c084d705ea15bc10f40e384fe1f1a067c6831a9601240ce406d81c601b406788191d2e043c3c2826d000e11ec0ef81b102da089c24e849f133e0e6c27f85010a5237e424141b18172038c03688191d2e043c13680070396073c0d882ff05f60a4417c8c7b10ca0bb45aa41b18172033c071806d10323a5c087826d000e072c0e781df0dfa077c339830308160cac4ce835d05f206c424e849f06a10d7643280a90eaa034a1a8c7c105ee0b0c19ec4ff1ec106c623d81b116ae21943e08409066a0c3a195c2f90cae2b3454782ed058a2b0a0e5c0e300da033c40c8e97021e09b400381cf083a02e4265816d03960bfc17d829105f230c465389c718f60a0417a82f300ca33ca148c2f915bd072e13680070e9e1e140ef855d039509b617c8351126d073e03680b90182240c071806d019e206474b810f0172132c0b6826d05c20bfc17c8c3104fe073a136c0b303be072e37e874f081a077c3398303080a04bc05887851ca206ae0b58726821f01b444640cf821e01b407180b9019e1f72087c06d021e3a5c446416d88f6344c148830e821f01b440c40eb87e60db4075834280db038c05c816d0356078c0d481cb0656001c20d815100da0c24048810f04da242c47c80c107b20c6c5f382f90c6e0e02136c1510c9a16c43a2846d0d4e3984473410f870624ea036c00702a218b4068826d0ce216a4087833d0fca01b42cc890a867b03442cb86290cf62baa087c62d1e7e043c3ef426d81a218b41368d450cf62bba195c1cb03c6131c0c08e9905360d7406885a90b95072e0e58e7d0af6033c3f241cb88fe112c73e80cf0fbd06ae0d581cb000e056c31683910ce2149a0e5c1ab030203443c881cb0ce216a41dc881b00da1e720e5c29b03862a5417e830115b62afc169877b08122bba0d5c1a903560cf400341ab88ee0604225881b03960c1439a84eb0355072e26484ed1c2a06ae1e1879d01da20420b6c1ab02da0cac26981cb0baa16a400381510c5a3a5c7a2887d018216645b089a515d5072e2ea85a9000e054431485970c5a2d844d28e9703962baa269c16d0656134c3168e971e8a224c43e8671012203040688aee89a70cac00385b108da078c74b88910f9621da0b6c32b03c611fc26484ed078638546c4800709a60f042d885cd08da1cec43b88eb02da37f2269c1e308fe362422584d3070716c423688f48657131c74c8181065603441ae85a91d2e0e0c28c87b510fa166403645198b2e1ecc036c0bb055201b21c1c4c706ba0cac2d484d3030203440f185530786131c1ae829b1d32131474b88790182167428c83831522398417f82d115a90cae19583c19d2e225a195c18103c6131c1ae8553078611fc70a832b1d2e1ecc32083c10b6e2202269ce9711250cae74b8890835706ac19543b989a620742ce88088657001c0ad862d06560ee4293c5a902a2149c40d8b6109a7165c2cc880c877318b40ad80070ce20e460a88e408657001c2698d89072218b40ad81511036149c5b2830316860aa41dc8a4508aa11a4517832a87730ee43cf45278c522082269c1dd0fed0e4622581d708d20774195c5b10ff106ae0c081ab09a619c440d83910c9e154c1e182a90f261e7c293832a8c9f06040d584d30f22034414d8477098e385c1818ab3151214e4313c2c51561172e181821e872307743fc83910f25134e0c0879103861cd40ee83c30ff21fcc262859d0a32172a0d5c4d308ee112c26387f703ba362470a84ef035637dc75a8d211b4a174c181831e89a711dc225881a819f06a437f84d30d3e033a2d6c13b1cc515ee262859707e1150e7a883b681c702e42a180e312711576063872702d605bc200448385d215ea071c0e3104509b607c80bb1cbd038e071862d000e078c0d481510c8a043c1368e6112821aa43a38e7684db1f9c73e890c821f03e405d8b1b150222ec73140e3898e0d740c081e30aba1f9c2a983c301c624fc076891f07de243c2d4859904d903b60d480d9021e1a443498dcf0d42120c76440e383020edc28c80e301a216a4484859714fd038e2a9893d0b2e038c15486cb0c4203b22aec181119114662ce85188a87208c74b8898824311ec0908a1689f306a426986ff0d3e35ea269c2f90d6902e646e88db1b0e02e2225c6711a690cf641086291ea235f205cc5ad11a602e443641ab83ba131c0b884a4817302e446d40df82ee056c175855c8173077446e86410d92001c0c081c30ce2037c3b787710f86235431b816509a6052423a83b10ac61a5c34c8681091a06ac0d687490d42194c2258dad0372150c19e86230c4e02e427c45ad8b5a200474b88688b5b200c2d6886c80b70f843a1805a8c8b18a44a045cd8c521cca2e5c3831dc116d672c844c8af702246c889c11bb115be06884cb168d130e0c88f0c897f08942b7441b897e130c47f40e38b2e038c1db4161817a05840dc43b5848e106a0e9c1d30769159e1828f588a4b0bec292453d850616d2297c1131bd50c8e28f8322844f) (ReplayFast.packedGroup 6 0x10441ba84af0272162c4078d530ee618aa051c0d10b52355c18480a2812b1f5c48388fd01da230202dc06f095a02f404c801900ae001c323814b00b6162404a405b82c21fe43fa879302a2016a0b0c6bb112d02560ad862d072206a423785c30129052e0a5890b060e202a0acc1a9121619d4473414b8fe61aec43e4095923602543f24099829601bc00c80570302001c20b80cd095a05646d4833703c212c4423884108da0c6c429882b09aa215c42585951b66059c31a809882b30604003815b05d61fc417281c0829702f400c80570b520d7442983c706022fc205ec65f00dd028e06885a91aae236a04cc36906760f1438186e306fd01be26f80b900ae006403787a9108e215c2608859019a06044208099109901be26f80b900ae02f40e181dd1d32006441587f10e6a03e4068883f053619ec051840707ee21041da884b00de05641ce82d113a102f626f80b9017a015c0a581e3000e18b43ac414b803202f470d800710b2211c3f886410c5236f437d87410caa167441f40bd8032015c42b80070296078c4858f35078202f404a81a91c02246c1fa88f88297215c00c80071042242c0a5846f02c1028e2d4835d15d9006602b839300ae00640f28e388033132402b8d2909be00641f784eb09e21cd4229846903ba001c70381b90fe21fdc05188208373001c05c882b10ae21043d4816300de1ae200cc4c900ae34a40e580191022201c3ce83f9095a1fdc0d480571042131432386630cea18e400381670252186c70140198396015c69481d7095a00643e887b308ea06a42b187e48033075c25681cb0992015c69481b90e6a070c1e182fd0032131432386630cca059431a86390b5e04a40a18247040206a40de869f0d46112434d83b111d508060b288771102142c248847507621344172869712961c0a00cc0191a5208043c581431bea0cb424441b983ae12b40e580571a52001c23783190372028c44043198396001c0a581d7095a015c694820191f2246c0ac889683af0fe40e541b98296075c38086a91aee06e40d480bb10d9075e0a584191b7a3d140ac88f883971fc402b8d2910821ea4425847500de0f3c19d81cb095a20ac0b180d902b21cac0a186df06aa0c646fa814d000d072e3d480571a52072c42988590f52210442583cf00ae215c1e58007038607741c0883e8397015c694884100de075c22581dd08ee20ac42b800702c61ae20b4c54f0541026631484450d1501b60b48d8a80af19c433784df0a0a19c4337806d09be015c0c08007017218b442b83cb0c520224042808b1cfa20d42b983331082211c2ac831b19e9015e337805709be02e442c40578cde137c05c885700ae19bc26f80b90ce20c0c0e540578cde137c05c867105fe0c0c182806d1b1220fc02b8099048e08041e5800680af132423f80571c2a13b41e183818f5220ac1c0884b0bda03646e5872c839716a40e583c7907e034428c867b1575080623b8239053608046908dc6861323041e387c280db05bc03683e10ce20c14181866f0302001c18483cb8796215a184c181000e0b8418443f989be02e20b7c4df0cde02e2036c4df0cde02e403683e105ca1fc2036c4a70cde0c0c18283e105c219c423b81a502de137c0bb806d033a05546c8868f0aa61d9c42c83f9004a146c79e80a905361f0441f45058172214a253c0070cde0c0c18283e109be02e4253885709be02e41e5c7f107962162253c2e108fe06740d281371cc60fe63d488590a360fe2218c43117820b5c5b6423593ea2eb411a8b6a87f32e9c53b810713f1067e4fb819f14e906c620e81b087c319c426f830506060bfc33780b907c2060400383f902b6070642b87f1029a07021fcc181000e0c2623f8e7d061206740d28143026e398c09983f910b2211c420884b07023c121f0c4df0cde02e417f8303060a19c442984df01722164253851b0fe20f846c485048a3711fc6e882f91055146641f82a90f51142e43b806f0f65141641f88410f520aa46af43e18b521ea4423835d07c2338a222c445085113e6082810b139504260848a50870b13141c244ef93ae269c50e44d389f6134a274c6d50d9908f6229823c89a714142d54323805a0c8a252ce4f0265120e30a8e9a87e7002400980ca808b011445d815707a90f9e054806a87cb1d946b7402980a600a21efc49d1b75030e1f38576813f027c07d80c2844b132c11243d9815e017607b805d0d7d00a6014807680bb017407b437d86fa0f5e1ef83e486fb0f5c1ee87ce8187146c1be80c287af1f541f187c887070f643e9438190a616dc425435d839620f4422859d10a9072e0e588db0b3221220e5c597107503960e5893501ca24120e5c1cb11a2165445f405788fe015c70a801880af11fc02b8e150a150d5e5858b0505022c5a1a8c4ff0a1a169a195cb9f176609d4540429191b21e04139878284db000458b405b898a165405e805a839f13146dc41cb8b2e167448041b385da32520d8c6f307ad043e1418a7481bf08845ff40b9817201b406f835700da02e406f82e50366043c71e80b900da05240bb87dd017606c417e8171163a00d454141b196a62b6c2108d68821f02e403682e5029205dc18282ff02e23c6c58783cd02ae2dbc021827f14e9037e06f810f000e11bc0bb82eb02b605240d885b109f2225a087c1770a720b9426384771c2e))))) (q (q (q (ReplayFast.packedGroup 6 0x3c17f8503060607c40f985a70bf609740eb876c801f025428a81f503e207cc28181f701ea003c32b88cb02b20b7c166862b1c5a311a007c0db01ea1454007801d0a06073c1748d9b0c5600841c686ef00e5073e06d80f5001e007418587ed06c1036e06d876c82b307d40f881f303ee195c46582df17f22fdc13a8a8481b707cc04a81f903ee07c406d82fd0d9d008604a81f503e2008400781f71696302c1678157052103d617d830103e607dc07a40db83e207cc0fb81f905c630941a98bfa80d310d41d24017802207d40344015802e01fc0ce80138022004c00a402384be28fc12d401f812a095c181830102b1004600c87870ed21e341d783130022143c2898023003e140402d876b0352361c761820905861e3c06d875f08f633ec199843d093e16ac06286f9039e095a1d7c0190ed205443c34257812a095c10f43a38602189212bc3050371076e5c38b85058a2d9a0dfc36f0cee0e8a0dec0ef025504a67918b7e81b30ae412d40958032234c41f815100b621b40d48167075a200c46d8a3b11ba04a446a80d90f860acc04a83e307a20f7445e88c707da230204ac1df02a211ec0d484b909ca122c38880d70d4206f40df81430166267c095889b044e025404581a105fe151206cc05b10da06a41f482570916035c06c81da875b0b947184391854a0e441c9439d817220c2036c06d195a32d42ec8cb680db01b42f185dd197501b60368cae87272ca42f085e71a090e462ef85e919fd0e264c3898c8387070c587438385f612d21c0c7511741058e033816286ff0b345b7437d82a2215a19bce65066d0dd607782a0808b011406843698c0212921aecd13080a3aa430785691c09095610f82550de10d561498130867709f4633433783de1b8218ac30b0372046c11543119a262392145c4b7062211a423c8ed30ae61c445f586a10aea06a40df828312a20a2c5f8431192ea089c5bf827f050209cc5418bf1174216a41d082f303610a2e7328b7e8513132c3794255815235a20e7c28b05120c520accb7f17e20a1454140b7835212dc26786410a86073c2b58ef102b202dc39d87450882110c23887490e2e12546d68f0f075e0c4437a83ea844702e4427421798a2328410b8221044630ac51a825519d10cce265830e81df03bc1e440c381860df43e683830fb50cb63d481510fb9030e1eb80c311e60f6c480417d82fa225a0cbc33f1245060e04786d1032e0672040c081030505060a981408653361c3d9423b911e0544416423580b602e2116c235045a27bc11d8b76862f0a6c41843098972138a06fc31706123c9406f4327916e20d41d68860863717f43844319949a28f421389ec862f0c24508821714350c265148f2518350c1e4c2895d084e2622175c4ff05850a6e41c87eb090e2092134c8af10be20c46c388ac84cf22ac02d8834845f22ac0a88834845b08d4117822d13fd08f64d185310af105f67888820812b15cc31d84fb012900c601884bf06c5025631d82690129058e239816302fa392a094c2b50251083e1ee85eb0e2a3c3a0f1cb6d058e2dba073c47102b1036e06d80e682a3001c02d81510cfa3d142b241db9182111c46341c385a62c120d6c4b903b5053e24083fd09960c9c21b81e3074a12a42b741459cde2f0a07acbd317860b6c5c84015801200540dd406d8bae32c202dce971e9e01b432386b310363d5402d879c817710742ff406d9046208431b8f550c821b14003879d00b6206c401875d0eb6190425c814b0176202c07a881107a63c3c2a6870f0e22050c0a781450e921a844a685510cb6070c5808733100e16ec2dc848d035a166c311847100da35b2100cbd517760b645e4404183b236fc0208e3c83cb083c14a849280b7016c40141e3862e078a0eec28303b9030615a80c0818703e406141bb8376055a0dbc01d036d04fe15285b28037006c09f41e3881a13620c4c03d0311069e32581a683c30b4c3e241dd8c6214f20ebc2151355072e174874a83871314764405b80b620820e0c303096906e63bd88711ce1060644e88e11025058655782851819056625b86aa8083127c22a80408297116c38640a3856a028a02dc4c500b504a635980c1093a33ea076c30106062fd2066c00117e103062e48499014502f616c8f1a814719b42e486b31c16122424e823c813709fc5bf409984ea321204ac479065101be00c893280b70eec38886a1129a0fea02bcadb19460a0c67740198132016c0c0800700ae033403784ad017a006405180c1066e026c04a83c3025203b447c891b071222d2094c647082e224479f88f5122e13540a8846d0852059c19d8f050dee198438140ed80ae00640378099017a016c0518595030218b400385a91b91030602d818103ca015c28e40a38c8e0604003841708360334256890b10f6239c7a3815108da059c133842d10161bdc19b88fd1ada18d4331409583ca0ba437e405b812a016c0f180571d3202f404c80190b52034407680c10f86028c46a40c18c5a03040948d4515d616742cc87e0825303043168d571e7e2a0204ac05b03c6015c23f84f3078601bc04c8e99000e12b405e801910f605641fa809481db01bc02b8db30c7234ac0f18da9093e127417d87630a523d2204ac09510f5016e03780bd0032015c26b805b0e6a070c23b84c70c8e198c33284610c7204a42c48421083a) (ReplayFast.packedGroup 6 0x1174032402b9c9e05a418280cb0056369405e8095037e2dac5d281e105a22d0a0dfc095037e09cc14381e118e90a1e13982d103c22cd20dfc09516de2c1416a89a0817b05a400c80bd0c8e19ca05ec0110cd6010c7278009074205a418280cb001e0a1c0df402b86a2395c008858100120e840b4830506a2032c727802b001e0a1c05e80430cd606fe73980650026290205ec39f02ee001c0df806505de0c142b380bd174506fe4d889b512c100ae7278009073e05a418280cb012a080414381bf083a00ac335800704e60c1a0dfc0110b0200241d0839f0732003c0df8d1705de06d416c8043037639ca16cce4f0d090a1e4b4809484c7054405c420186a2395a0b4c3511cae0024100816904c61b9435682ef05e20bb433589ad00c9098e10080cb012a060410cc2ed0dc9069e4c6895b04fe26da0b4c00904020254065826303020e7c1c78399074201cc021866b04320ccc4f4869502ae113c22884530276069c6d9830b0a5e0ef40b442199cc6056c45d81df061501ce04a8263030201cc003823304e630ec619842716550806065835100120254689869d1c9e3b040bb81f3800e08cc0e5827503bb2bbc571842714d1072e6438b37084e31fa0d8c3811769032e06580ed855e3992065c35101963c4c18186e50a521ab2065c3510012132c06580ed1d5a05dc2d38d130b0a04d2076c0cb0012132c18180951d82072c0d8842f06060c041528f1b01da0b4c5bf41b18de606c42d385850711072e76080cb05e604d61818301054a02545418b7f04f204d20bbc4cb1cae10fa065c009073e132c1a88e57087e0ccc02184210566032a0b2c4b50129053613a897c8133232c46184e1058a0b1c04c40e59e761e2414e40c392ae25ec13f899881332c7c13a8a58811f180c107827704fa1aba004c1cb01ca0d4c04c81cf1a26006404a8009029a0e6c51f84ff02ca0ee4174852902ee0cbc00083610186023c1a240c38186105432e828315ba2b4416c8ac482ef0ba4185416585ca05340e78177143e28fc00481cb06a602646898095021e0bfc128824117d628145ef808d1721043e0878ba4829b07cc00380091b36072c07283530132073c68985a9003202540a683b9033a023c4cf80d1018610540ee82ed040105360a682e50efe28240b241f3839603941a98099039e344c04a821905ca000450482ed050e07cc5db837b859e2f42004c3530132073c0f7800905c20a1e17f83b4843310f423d83b883bb07744a380db084e25220eec27704fa13d2004c1cf1a96002410284fb0d0634540e58353012a084c10c837a839702640e7809505f6077450481cb05ca0acc33d8a748397073c0ee8a09050e0bec79d8cc706a602646898019012a0ee40678345039619ec061841514f5077604c809500020d4a0bfc17f041e0b1c0ee8b2e841f257c550417f8c5e09dc13e82c71561059659d828314c103960088099039e38ac714800b1472003c0068087007e1efc1a985a90032025407283b902ca0b940bf83b506060bfc301819f07763a6c32182950b5e0a5c12f812b0aae1e9c3d1820f0f550eee008809906a6073c3df8e2b1c52002c51c800f001a021c04a83b900320b9433983b5812a2f4c17d8bb505062a0a1d7c3b50c050b7e30183af058e0b7a10ec21d077633141678cec8777087416a82c719a90ed61d782c9197a2bac13a8c82875f323c563827518d10d4e04c85a917e20bfc1a98bcc86c3107c14981ca86a702541818099039e16a41a987bf1c561b8458b82ed058e2efa1a9c095060602642d48bef05aa0b2458b8bbf065e0bb4370432f839e012451f8efb05fe0c0c04c8d1300320344504837301a6287c04483451dea103c15085d10ce502660e785a905fa0c1419786cb19de02645b18e2b0736343c27f82c90a52335a04cc09505aa0b1c6878cd70f7e0bb404c8aec865f0c1418082fd039e02540d9832f1c0a03444ce8a0909fe077c16183b905ca1ee2197c353065d06ce04a827d050606cc6334353957e2b7c13b82d9155e0bb4565432f95b60a0c6514313858e2b1a16fc62f166508765b08b4905922d3a0f9c34d05062cea0e7c5a9012a0d4c0e7831303e60b7c0cc8c2d043a0c140fa42df812a0bfc17481b918621bac29082ed10ca3084595832f05be37dc1098bfe83e70ebc04a827b05020d8417f81b903e6319a1d7c095075e0ed417f8360876b06e465f8273190a07ce176886503e630821d7cc2905fe30e2189c1cf06a616a404a82e1062603440ef81f50de10e3605c882683eb219425d819c839f0d4c2d4809503ea0e341d78305043e02542d4835303ea0ed40e782ed071a0ebc1828a1f160a0b1c5b643b58b520d4c0fa838d075e0ec618286f101290ebe04a81b9143e113417683a38dd60b4414841f58b52025417e82ff019a02542d4835305fe06e450f82fd05da07d21c6c3530b5202540cc81cf185a0c145b743618eee073e17681ce86a70acc2d480d1003d0c4e2d4801e859702541d185bc850b0bf437841f598422dfc0f9c2cb118a2d120e7c1cf10ca07cc0fa82850c4e2aca0facc8f058a32720f9c27f11ad073e2ad88c282b30bf410f413f85f60c0c37240e38cce04fc4bf80e315b20b3454640f5987a0a0c54b40db98c22a9a010cba116fe09e4541401d96fe2f0c1668bf4801f003c1828303012a07d40f886f10a22)) (q (ReplayFast.packedGroup 6 0x4420e840d0996157452085bd095e013c1b882110255005e00d8091045e003c0088047081a101415e81df002e157406380551b2203bc09840558022011c2658195031a35bc09081b50281005e00880470996103423d8405057a077c39f812f00fe01540ca843b024212a45208765002e0bda02ac1df008e1cfc03f8405057a04bc206809512c612d4027c011015e06ac00b4047808e024400d822e808f011c15e804f12c6077c04a8997043e01540628754809f011c0ef82bd081611ec0278755066a102421e404f867a14a4023801108f6077c1cb800f02aa290408e82bd08160cd40a981bb067a134c18584090c7a18042f8830f1dea125c24d849d03120bdc1a38017077d011e0ef82bd081611ec007804f008e0cd419e8e57087a0c3c0ca81530a52127424f82f71a5a06f2023c04f08f6089c15e8155012a0bfc204843d0662011c2d585850301013e23d822703be0af40278055812a265c069821e809f004400781d305fe013c23d8227057a175400d81df012a02140aa8bed1bc636cc0dc80b9008e10f4310813d17e2015445c886305f22d5202ac59d0b22216c05b88a4809f20d400dc2b30022015410a80731cca0bfc00d8009001e077c1a88e57009e03241cf80e10666017c00880c70192077c3238db3017a06d46b7815f1bc5017e02f8094809f013c00d8055001201cc1a88e5705fe025410a8e65030216142d3853506660bcc73a805f83f230c40f18c3a809f0044039805500360d4472b82151cca077c00c800905fe013c00780950c8e1994331857f08a635ac29a828900f6001c0fc80a500be30d2052c09503f2054419f8933054e3062039c05505fe025403981b903be006c02a800905fe013c10a80950e5228e44cd8683040a0ccc27d8ef3047a3cfc1538a29189208a465c408b843e0252039c011042a01cc03f801b0012031c06481ef00aa0bfc0078095148207e40e182ed0dd501ce0ef80550036002410a81ef05fe08b4027c00f042a34542b9808b009e387412480de80bf214c2ac884080ab08544b18055024a006c0ef830b002a006433985cf0425015600d81df061608544b181cf003219cc2b9863b090235c41ff808b08c60d7a00dce09032e033c15e8215037e006c02f8055022202941b980c50eaa0bfc06f40558022065c15e81bf012a033c10a801b03be102c02f807303361f044ce80a1058601542908e97001e03a44d481f5148215c417b852d093a302c18781e281d3047c07480de83eb00440678197037e006c10a805f00e6152c15e81df0816066c4ce80a1058615242908e97001e26a4098854714820bfc17b8977042e12740c4847b0b19066e269867880e7077c15e840b0122049438482ff032a066c042811f0c1e0cd4204843d000e133403981ca80bf148415e8993042626440fa84d3022e182200dc011032e06fc74b800f057a08540ef8405018e032400d813104860a6402f89910b2629044a1860d0c12108c6c882ff00ca0bc410b4243857a006c0df8197019e3a5c38480df00fb004400781df05fe090c2ae862c803706fc0cb80cf001e0af410a81df00fe022c03e81f500360a7c04a8d550de1006e00880c71ade108c064807f1482101415e8125132a0bfc0e1860f05e2006a121c011001e0af40ef809505fe17ec2ae8c0b03c61f020fac993054106fe0cb80cf037d065e06782bd042a077c19b809481d3181408f8708819f004474b800f057a08540ef82ed01d2033c08e830b002a085c0cb81250c0a07d40978133015e08460d58d6e83eb00442ae81f4832f004415e8e9705da03a40ef8215019e047400a821708f6107400781970526084c346826f09ee05ac6b78211033a010c09542178c5a0b8c10b81e308f9085e10a82ab1322085a0f1c0071e8a0be432240e985ea0bb4179800f057a08540ef82ff04de09c40e181e303de03a409884050a42090c14387090bea0a8a143c2951322181a121c2150486134c10940e98022045c14980e9052e18344a2860b0a5616ac03284230801078e17f82bd03be3a540958293052e078c121c2151cca0c6a0f1c215012a181c68a81b8838700440ca83e4837f02540ef82bd0969065e0ef8215002a2642072c0e5032e0b44121419797a20b5c5b7416982d20c740f14169961a2c3c1628b0481cb070c58d404d809a205c4c4404d858a0b4c4dd403d938a263416289be805705a4182802b007a28342c2809503820134072414d829a254a0bbc019032d00f601e802b02d20c1406583510012025400c858f1cae19cc32381bf1a26388429b8ec102ee00342d380070b060b0c17b849f074a0f0c143833f06550a1e003837d096607863148eca837f05a401e802b03070c140e08094822b045456c82cd1581045616282d3159100f62c28da50d3a0bb434280090b0a169c0b480190ce607846f484530512119418282ed1b4a1a740658eeb012a056c0d2803d037e0a4c745844703060454209832d0cce1d8415488e91265078617a81690b0a169c29a8da505e61a74015830501960d440048297050e0a54092825d05b207842658437066618cc22b83871cf204bc08087ba85b305dc0df42878b0a169c34e80cb00120a240f041bf803206fa0f0c019052a06fe092825d045d00ae0b4800900320e841c78e4f0056161417982f505da369433984db095e19ac34240bd88b2) (q (ReplayFast.packedGroup 6 0x38ac714800b05da163c01382e11472057c122829502960a4c0f884830a760304179803f001a1efc00c806f0c0e0c141118087020204ac0e6817d0f66139c3d4415f85da009c0b687bf1c560b840cd830502be2c1a0b6c16d02ff163c01387bf1c5614ec363817e82db082c01382e11c520bb451c803f04be344c3df80191c5607c43168df703360c140b680a3034700242a8856c82db19cc1d38605026619ec0b6419b85c206cc096416d85b60b74561412d95960b1c534407783d61b0c38286c10d0e1504029851f069e123c2af8d5700ed03d60468a9c80af2abc13b8aec804f015c17e87bf05fe009c03cca8317e20a0c5da405780ae0c143df8027021e2f3202bc7bf00ae009e01380e702d9009e10080f51c5200fc3df853b004e01e474d8d510c2e0cf4316831108aa0c1400c82fd05ee04b40cd81d0825b079c096819b8526068c629824e832f1df427c4079893a01e406a86c705ed009e01380e7881201e6265862c804f28e410a8e29004e344c3df8e9b067a0d441bb85d5032e01e430082ff074e2f245e38bcf01ce2f2a0cbc7bf01ea38a401f8e9b06a20cf430b853b1aa2169451c819705ee1754185824104a6183414b810115fa14945f582371721065e092844f0622099207acd130f7e28e424f84ab01ea0bcc74d833d06a20e9430085f3080a05b40cb8eb90615065e00c8e5482db05b431640f585e61efc30182fd0dc1036e13b80f501b62aa404689d2831b094434140e181c2034208ac11503132db4170818882f305e44324189860a1b920b5c2bd0011045604a804d858a0b4c170804d022a21bc0b58667050209cc66a8c6b1a5a05e617982f500c905ae16282d306022f0208ac2c505a60b8408a816b192505be0b782d3058a26f20b7c98b059226020b5c30102d60b4c1628bc082d70c040b582c916d905ae1808b7c82cf270c1668982822b09fc08a416192ca25bc162896c828b05145e9415f970e0b1c5c2415182a217842f38d0c82a334042ed8d028297052c0a88c9d191e0b1c59f415182a2057c1638b410bae2cf20afcc9b0bae327a0a8cc910bae32320a5c14b0bb617945ae8cd1058e339a0a5cceb02960b1c5ad85df16bd052e66785df19a5040e217862c81ff041407f89d481df040c077410994aa04340844141886210ac58d413d97a20dfc5db4125872a1ce2090c07305ed047e4b38b7e81fb2eac53d80fd15f104766388ce504fa2b4a088c2d504d903ce0a9802481e3168c1128de081df1df452a80fb157103ae4a38cbd04fa2af2036c06d072217941c940e98a621822073c51f069614fc78540df959629a41678aee81bb078468e406f90a601bc02d80dd01ce225406f8f4f0fe9037e0a8801508f61ec4449864101be06b443c40e781ba01bc0a88095075a039c49f881f002a11ec3f183b7035a1a8448487110aa23c5447b40e7875a06a425c80950dfe361c34f881d1d9200543f040dd80de050c02d889100de02541d6835b01ba0be400a881e81c335a4335886b0996345a06ec1670352072438f82f90d3e1a8449f87e31a8e1c440a58e03038e05e4484891901ae34bc47b40d990a6036406e889081bf132c50b85510c42039c43a40dd80b624ca06cc16f10a5034e2d78326819f095404a40cb85922df2063c0c7012a002415e80cb0509031e04a8009057a032c2de899d018e066416382d5169607fc60540cb818e050c17680cb089a0bb418281688197032c17f82fd012a2fc4140852481970bfc17e8b7e818f002415e8015012a031c17e80d2818f025400a8009057a032c70480cf018e03640ec8305002a025418a81b9053622dc0598a1f116a19042a68b6311420de41c240d9802a025400482bd01a7095c50f8356819f002415e80d3019e0c1430280dd09760d5406c40dd80120af412b40cf80120af418580cf003d034e00482bd04c212ec12b40cf857a046c09180d9052a182a065c5bd143e0a42063c0c700320e72063c019002a025405c88430fde21442ce82e703f230a200bc2b3002d004600880f0818300440f240bd80220302051c011014502de00880ea816300440db40878022021a052c0110b7d024600881ba811300446cc40838022020a042c01101e501fe0088f0880fb0044520407b802235aa039c01106cd017e0088516804b0044012405580221014265841d19c1011e15e804185f6032a00dc7af1a4e09ec0b040178022010200ac01103be005c1748089057239fc00d820d002a267c0a180950616011c02a805f0266180430285bd1e5e012427f8ee9148214a40b58d9105ee037400382630c7e11a438e885680bf010c062899d1dea17e41ba4055802e0ba404482b9008e077c185801b041a3cb44cf8023080a1cfc0988365053218243c4807c808f005c174801b01120ae44cf802303be09bc1498361018a1014098401b802e0ba40ef801501120ae44cf80231baa39fc04a8019001200ac058830b00360bd414a86690ce5006e00d813902761be4339401b80220094200898e802f015402380170036077c04a8e97106a054445a852505fe0a2a02ac019003622aa023c017008e00240088017001e258c0ef80950aba0acc027c02b043d011e0238263000e011c00b801b012a20cc41b88390b2e12f474b83f11049011e00b80090566077c73e84db002e006c04a864712c600ac0078015045e) (ReplayFast.packedGroup 6 0x28fc33184fb0ba601bc0d986cb1d063422036c3050012344c180800b0066381427d84fd0a6201cc04180a10666132c04d80450e32114c0918db30ba601b2050c00702ee18a41be409b89960c42041c06f1e7e36cc2658453062101ce70281ef060a0c04005853105fa00cc03b808300e6343a041c3e7052a046c12f40779a56344403740738016330413b8c8680ab0c040198055060a015c55f40618c060ebc357827712aa083a02ac30505fa0c0400582ed15de2b6c1648aca806f00dc56482c715b100de16a82cf158100be01b821d042a094c1208061005e01545248d0718aa01dc67b406196b62d644f580cb1659015601782cf199a333c6258077145900de65e8b3f059e323a014cd13001600a402a862f04ee167c5708aeb006e0b54301818d13b6018454d822100ee02b457340618482041202ac00b0052344c555894714b60b3c16a8aa10c06063408282530482036a014c275050600a2019c2fd005500a6641805516660e6c27f8efb147e32040198029059214a463440339a2631f40c68033144101566898c7d05aa0b3c6398c69031a288408280338066085412982410496320403b8c40804f016c3d6402580c20ad41708095004e18b417e82ff0baa009420e84251bee0b04081800f08ae10840398043006a287c6b4813702760ddc07c80f100aa10143158ded0c2a0354041817908ce182c3078347052e0d6415b408392ca25ac4b881fd03f207ec15684e9064901ce03082b505c2025401382fd05fe03fc04d8a8280c33ad41708da500c2025417e82fb004e087a030c025006a22ec01280430d2a00d475a8da50c5a10cc20e8df70582003c17080951c56267417f82fd05f61c640598da50de225cc17a818500620a5c2fb81310a5a019c030806381fe2fc42f28bea80c3206c0bd8852806334ac186806e804b18b42198df705823ad4081800f032a054c0aa80251b4a00c417d806280630064004801505d21d4c0188d74804b0b043168153017a0184296862b0806055412682b5001e064420e8df70206025417480a100e609bc0128083068217f44b940bd856a18b40aa8df700c700541748d6907e637ac137872080c318b40aa82b5001e06540c881bd031610746fb810305c2025417f80bd004e0ba475d807304de00940d3846700c60184384810100a101ce15a807301fa018c061829c81ab04e417b40c38b82171c00785330e0e03bc30b80c300860bdc2518695002a0382061cec1012a0ad4061407b9a56198c2bf807a817f02540b5800d0016031a046cc3518662ffc508808d187102e60ed82dd067102d66f682f6813f335c1678b62813b167c532407580b61eda029c0190171014602d87bc805b0ad438440058c2604743018005198e13ba002c02900a6180c309802d069e02d4002827d064230fc36d823f0d123bec598828d15fe03ec028809f029201d2002ca99154608fc51c8efb15b22984002828d0da60a3c52983ab013a2b5a05ac029011a014e309805304fa344c63740538c26344c56740298c06184c6398ad503da331c68984ef19be0d3c28f802919da28e47158215047e2d3c627805303d61af405a86d5028e0c8a014cd1319be147c31080291df6041410e4029869e085411f8c4f0a8215841a787230e4a1b5434381e9017e00a202dc7e50f52035402d832881ab006432c80b981721e92065c1070461030e17e84b480e7030c0a6827904e62562006c0cb0602032c06a8109012a0c140c080cb01aa042c04a8305067a395c269800f0a6e08247608d1300e6003472e8007046609d40e5400d801a052a085c0cb02120bf41828adb0216047c104800d01960c1419e8ec102120b0c096411f8a6e042e06a80cb0212025408583050301042e18080ca81ab161406582fd060a03542d585370431032e08585850b5614dc29980cb023d04d60c48c1c8197025417f82ed009b04f40b0804d0196045208fc10b0b0a16ac299853705da0072085c095023e0b8417d81351cca388408580271b36003472e850d0b02052e24f86dc826b042404a8383023f052c08f81090269052e08f810902c9047e00480951cca388415d803f057e0da4185410b8a6e16aa084ce4f01a2005450f810b02120bb406a86848213042c0688015143e393c08484090d59042e20482fd05fe034400a8a1f1c9e047a084ce4f013101962998e571bda019419e4099812a0c140e08109002a026417f8305060602544b489a101ca010c0ab813b027a0b2408a41098132042417f83050306034445d83a1073e03946b48e63061e108204cc09502120bfc0158601060a0c0c2998e590b4a18b407384091bda0bdc25581b50216052c03480988297128c73981688217025400a84b502d203240ab410986060ec2044ca2f02e60222082cd4b040a0034175401180220f62009c00f002503fe2928f1a81fb16f404a40ef83ee186402f4091801e0242074c0fd01d2293c0858af681d304146b0400381d2000c07f819713c103a6077810880ff0db42d1807e818314dc074409d8afa0272051c9e704ea2732043c2e51035002e00580270f7e28e47148e2b0a761b1c31684831bee021c1008409081a3924051408785c200fc0f882df010e030417080a3081a081c33d40a38032028c11140c186262992051c2e510421fc441184c500b60fc43fb4087814603040d1400b82fe)))) (q (q (ReplayFast.packedGroup 6 0xbfc000802b060a005c0248143060602540058d1305fe00040158009000a0c1400f8d690122005409d815b013611a40598019013a004442b8def126d00462cb881b1266021c68d4001800a0bfc1828303012a006433680111a26002c0268ec1002e00046b480d1003f1084199886a800302541cd8143038a005401c8a1f02b60274202809b00020304234822302fa0a5c6f884b70262058c3f8401780161b84176808e8023004400281c5013219b417f83050606004c02681a1003e033c43284050c120a542d7825d064d004600281c50132004c181830505fe19b400686010b420bcc00882f505da00542d1800f009a01cc0d081610b4a18b4219842f1bee34f4032834301620f6403080e900a100463008005013219b417f83050606004c02682ed02b61074008816102f100461768017052609740084017825e03a402d87e68023068438d8338800b0bfc1828303002600640268005002205c474b8a2f02ae1fec01a815b08aa118c025826106c6005c3368235009e180401b82e304cd013e0028011009a3a5c1828171006a0c0c04540178032002401584cb002e35d2008c005009a0bfc182830300260264008804f0cda006401582f305ea056c00480bb09b61074176801f030a1d84448888d03420c7c1e8829504ba2172027c0190ce60c0c18282ff0022001404c82f305da0134009804f08ae05d40ad841d001e01cc0d08161058237dc75d8433085e02fc233808506920d1a027c303060a0bfc026801102b61074210800501320bcc176800f1ad201d40398161019e039c2048eb51d7610bc300807f07b203a2008c04d02860064027838d0112054c033804d0286013c00c8303060a0bfc1c6808908f6055420e801500ea001404c82f505da003c0398161019e3aec0708601002203a2033c04d06060c1417f8015000a02540158254809f0054002809905ea013417f83050606025426d866d01c2013a002c04d060a0e6c27f80670a520012033c1711d2e0f32002c303012a002c689804d028600640028067071a022406581430fee0ac44154067800a013404a8efb00923b04181800b02860bfc009801909b6191c33680e1001200540ad869501361be42298de9052a097c03388970102206c4998829010e0c22040c2ff060a02542cb809c800b013404a8ec10606002c68982ff0026006400282f505e60204049866d013e005419980d904763d142cb8cbd05521eca04fc2ff0102025402680130606002c760800505ea0bcc049866d060a225c04e810f0b2e021a049c04d00923b0418180950016344c0a1830500320e34044843706661d4c05d867308ae3aa403a809301ee0402044c019000e08ec131846b0e3a1904417408186060c1417f804d012a3b040058897013a167443d4061811211ec040404d85fe0c141818095013e00ac30085f10baa030c0058e4f1cca388405e8215007e0bb4195804d05aa2c2c52b8b091632028c030826a8187039472c8168813f0bfc1828303012a027c0468168813f002c05e82ed0002027c4bc40bd817a030c58d82c71781030e16482d5161901f603e8120811f023c04e8283021e29cc1648a80813b2efc5f782c91799023e5d98485174900be017809c80c304340838a6280a7014c02d80dd0fd100161d7808f000a0184164828301d502f65db837b161d02de2d6830f0071027e0888bee81130554079404d833e2e945e78b9704d629d201bc133033e009a014c21d006e0a0c06186b08027027c04a82ff0606037c00982ed011a28fc702800b0c0600a405e401381be0c0c17f8305012a003c00c804d1b2a002c28484030a0e185c31680ef0166026417980a9011205a40b08143086610bc02188651ad2061405b8091002a004c09b8467068e0d6409880d705260a5c12d821b0c860c5c1348d9d10c102260078e9702e228bc0448017006a115411c80d081df0254005801e809b037c18182ff060a025404f804d147e381410e80370506030c07f4037806e0d32026c2ff0099037e17f85fb005503560b780d481b700540ad4073827a01cc5be82c502de045204fc2ff0a5a14c427f809f0a52013604a8305009903560b389b88197005419980d0813f14c42968685011b0bb404c4057854a1dec04f805715da002c6898aef01aa023457182090a620bb45748acb05922b6c0c6824101ea277204fc2a5050609d4642800b1a1e032c02482ed013d032e1418d1319f20a940058d0f04ea32141048d4b0a620bb46848cd7059233bc0c682411496032c62b408d8092023206acefb011b0bb406f408381aa0154019830105fa0c14226808303322d2c16286ea81070c04019805500da020c06a82fd060a007c05482f505e600243358d69002a048c08d815b007a308421a84cb0176036c6d98d2b08060a540468281058a33ba06dc06f02a237dc2c340d580da0154019830105fa0c1417680fd0332035400a88bb03fd035607e80390745020e041805500660c0418282ed11bd020e18082fd060a3252036c05505fa0c1410c806c80e70b4c164813480db0c1417e805500660c04605819905a61baa02ac301006601b402a8073060a0bf400580828187030c16a82c71925030e5a182c9167102f607582d50c5e2cba041c0a10366343a039c06d00aa344c019800907be0c1417e83010016132c04d83a9087e114c1b6836f0736) (q (ReplayFast.packedGroup 5 0x447608003101e091c0d782971c8d000e12d82930005009e11a8026805b0044006802f09960bb400b802b1d8200b42028049094201a406a4049802200b400a845705e6003417a802f0176132c20e80170056168c176801d0b0a003c1c5804b009a27a46fb8ebb009101362288453085e187c02f87070aa9012e00882f5005e107400682f30716005c01680150d6e115c00e80bb1d820004025842f0431012e00684cb083a00ac2d189e90c4218ac6fb861500020c2c2338213068e012c08c83590546075c069404b802a000400c822b04d20c5c3fe815d1169012620e8e5302ea37ea016c011001a00bc0008017061600ac2d182ed1d820bd4179801903ce063c0c98187009218ac6fb8615034e000400b830b0032079c00882f3001a0bd405d84cb083a168c00e8585001e053c092820301620174151825b000617bc01680508093132c20e830f01aa0e2a017c0111d82005c000862d0431007617a800d001e000401585a300f5005e00880171d820bf400082ed004a007200bc0171b3600bc018c011001a002c2918e20802f0bb40088e65002d00be176801785fa005a008c0010022002c0dc801100160bb4000802f05fa0094094402f8152004400582ed00020c2c0418e09005e031c06481d90236048c30585af052a3bf41158326805f00046b4844c80230bb40118011015e0a5c017803102260bf46b486848063000402481170c1600c2024cd690281004601182ed002200be0ac80e28023008c17680290152004417a82f3008603143358d69002a115c0ad84cb086e00bc17e80490262061402c8ebe8093096404b402f80460bb400086e48023008c1768001005e004417e808301c602a47838d688023008c008402f80460bb4014c68505fa0502011c023015a0bec024802f052e00a2017c0010c0e01dc00480a10a460f52014c02305fa0bec017899b005100be024802305fa0bec04a818d05c2344c17680011b3610fc2658a09076a00ba024c02305fa0bec056818d05c20bd41798efb00e2366c0148049052e04ac0988865030a113c04d4049800234ac303806300dd00a604a800107ce01e2011c09505da0004024830b00aa012c0148a3f1df6181c30782970046013414a84c2809b00641e681af03cd008e09382950045012e01b83e680930bb418080bd055e3bea008c2ed002100de0008e4f15ea3c1a00bc0010251004e00081448023000400e4005889a0006008808d009a050c002801101320bfc000802b00120c1418180950026006417982f5002e19ac0548d69002a25cc0c28037103624cc2398df110a500de18f8649052a02e200bc02b011500460268303012a) (ReplayFast.packedGroup 4 0x7600e8023812a00ec01187bf198e393c689803d007e01ac068801f07aa028201fc023012a393c00080030236033201ec0030002321c68782771981008e01180318006000404a802f802e00b618080cc8047009400683a1073e008c014c0010d5a02dc3724023801a0e6401280010056008c72c803d005212a4070402982361b5a012c0251daa025417d82fd004d005e00180010dd6005c3ba4027800600045d08b7f04e62ed2012c0030002025417d818d0301006e00d8094804700042da401b800202cc011800303020ad400080b30046000c0c080410035008e059801d998e00fc04a80199c42004a00bc00300021bac47183b28027000c0008057197e0cec55f40118b4a0192002c2330632041c0ee4003812a001400182fb056a00aa002c00305da0014011813e800b000c18082fb05da0abc51c80128007000400882f3001a000c0548e4f071e0e841cf82ed05ea18cc00285a5095e005c21c80250079005e008800305e602a417a82ed0c5a0016006838f074218cc1cf8e4f13d200a406d8d688007000c00082ed000a002c01880a116ca3a841638cd8800b005c00182ed0009000e0088ec1002e007417a800d05e60004015830b005e107401684dd03aa07640928457004e000c1b58001003208ac13340038002005c18581d903aa))) (q (ReplayFast.packedGroup 3 0x14dc2c7800d014a148c003800500a5005e0088003000202540d880cd01da0082008c0350006003c04a80d107e6004418082fd0106007400b802507420e7c2d18043005235446fb807c803b02543df8e4f1a2600f419980a08023034401a801b00221efc0f78d1300d60ba400f819c8023034445d8035003600040118d691cc602ac053847b099600740d2845f0c3a1b940088030803b007404a4035917600d40118095117600d418082fd004a1efc7278045014200f2012c001002e16d43564023812a000c00080cd1c9e171400ec2fb004d006e012801b0006000404a802315b6007454a82cb05a60b145778e590dcd) (q (ReplayFast.packedGroup 2 0x9c17e8025005200e434a80b48017001c0008005008e393c01980268003000c000802f000a001c00180010f7e07bc15c835d00da0332003c0030002001c0168012800f00140018001008e060400c800b1a263b0429181f2800b006c001800f0002004400b809506020bf40c080190026002c0158d131d82) (ReplayFast.packedGroup 1 0x12a001400a8001001205ac00680c70026287c01b80228003002c00085a3000e0e7c1d08005008e393c06480150006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20442 : (runProg 6 (evenMask 217) (s20442,get4 s20442 0) p20442).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6629 := (m.poolC false [33, 39] [40] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h27 h30 h60 h64 h78 h87 h90 h91 h93 h94 h96 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u29 := (R u93 Z1466 93)
  have u86 := (R u96 (R u94 (R u93 Z1547 93) 94) 96)
  have u126 := (R u96 (R u94 (R u93 Z1549 93) 94) 96)
  have u95 := (R u96 (R u93 (R u87 Z1600 87) 93) 96)
  have u32 := (R u96 Z1625 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s20442 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4961 u86 86),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z925,(R Z6775 u16 16),Z925,Z925⟩,⟨Z2089,Z7411,Z2089,Z2089⟩,Z2880⟩,⟨⟨Z175,(R (R Z5295 u60 60) u124 124),Z175,Z175⟩,⟨Z1108,(R Z6930 u16 16),Z1108,Z1108⟩,⟨(R u107 Z2277 107),Z7623,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3339⟩,⟨⟨Z359,Z5828,Z359,Z359⟩,⟨(R u96 (R u94 Z1665 94) 96),Z7112,(R u96 (R u94 Z1665 94) 96),(R u96 (R u94 Z1665 94) 96)⟩,⟨(R u113 Z2509 113),(R Z7839 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3715⟩,⟨⟨Z589,Z6308,Z589,Z589⟩,⟨Z1965,(R Z7307 u16 16),Z1965,Z1965⟩,(R u113 Z2712 113),(R (R Z4664 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z5054 u60 60) u124 124) u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z995,Z6814,Z995,Z995⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7442,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2946⟩,⟨⟨(R u1 Z200 1),(R (R Z5394 u60 60) u124 124),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R u87 Z1198 87) u95 95),Z6960,(R (R u87 Z1198 87) u95 95),(R (R u87 Z1198 87) u95 95)⟩,⟨(R u109 Z2319 109),Z7650,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3452⟩,⟨⟨Z393,Z5853,Z393,Z393⟩,⟨Z1754,Z7190,Z1754,Z1754⟩,(R u49 Z2526 49),Z3793⟩,⟨⟨Z614,Z6422,Z614,Z614⟩,⟨Z1989,(R (R Z7331 u16 16) u64 64),Z1989,Z1989⟩,Z2763,Z4750⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z5162 u60 60) u78 78) u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1017,Z6870,Z1017,Z1017⟩,⟨(R u43 Z2210 43),Z7497,(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R u45 Z3108 45)⟩,⟨⟨Z267,(R (R (R Z5485 u60 60) u86 86) u124 124),Z267,Z267⟩,⟨(R u93 Z1299 93),Z6982,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 Z2337 45),(R Z7687 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3505⟩,⟨⟨Z455,(R (R (R Z5872 u60 60) u124 124) u126 126),Z455,Z455⟩,⟨(R u107 Z1819 107),Z7235,(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u49 Z2579 49),Z3876⟩,⟨⟨(R Z696 u30 30),Z6552,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z2048,(R Z7351 u16 16),Z2048,Z2048⟩,(R u87 Z2817 87),(R Z4809 u86 86)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5205 u60 60) u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1041,Z6907,Z1041,Z1041⟩,⟨(R u107 Z2238 107),Z7571,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3258⟩,⟨⟨Z328,Z5790,Z328,Z328⟩,⟨Z1413,Z7018,Z1413,Z1413⟩,⟨(R Z2457 u16 16),Z7754,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3661⟩,⟨⟨(R (R Z511 u78 78) u90 90),Z6186,(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨Z1886,Z7288,Z1886,Z1886⟩,(R Z2652 u60 60),(R Z4156 u78 78)⟩,⟨⟨Z821,Z6736,Z821,Z821⟩,⟨Z2065,(R Z7384 u16 16),Z2065,Z2065⟩,Z2850,(R Z4899 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5032,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z934 u86 86) u90 90),Z6781,(R (R Z934 u86 86) u90 90),(R (R Z934 u86 86) u90 90)⟩,⟨Z2093,Z7419,Z2093,Z2093⟩,Z2889⟩,⟨⟨Z184,(R Z5301 u126 126),Z184,Z184⟩,⟨(R u87 Z1177 87),Z6934,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u45 Z2306 45),Z7633,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3359⟩,⟨⟨Z366,Z5834,Z366,Z366⟩,⟨(R u96 Z1669 96),(R Z7175 u16 16),(R u96 Z1669 96),(R u96 Z1669 96)⟩,⟨(R u113 Z2513 113),(R Z7845 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3724⟩,⟨⟨Z593,Z6342,Z593,Z593⟩,⟨Z1973,(R Z7313 u16 16),Z1973,Z1973⟩,(R u113 Z2719 113),(R (R Z4712 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5069 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z999,(R Z6828 u64 64),Z999,Z999⟩,⟨Z2176,Z7449,Z2176,Z2176⟩,(R u26 Z2965 26)⟩,⟨⟨(R u65 Z226 65),(R Z5406 u126 126),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1217,Z6966,Z1217,Z1217⟩,⟨(R u109 Z2325 109),Z7669,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3458⟩,⟨⟨Z399,(R (R Z5857 u60 60) u124 124),Z399,Z399⟩,⟨Z1771,Z7200,Z1771,Z1771⟩,(R u49 Z2531 49),Z3810⟩,⟨⟨(R u45 Z622 45),Z6438,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1994,(R Z7336 u16 16),Z1994,Z1994⟩,(R (R Z2784 u86 86) u126 126),(R (R (R Z4765 u60 60) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5170 u78 78) u126 126),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1024,Z6879,Z1024,Z1024⟩,⟨(R u43 Z2223 43),(R Z7511 u64 64),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z286,(R (R Z5492 u86 86) u126 126),Z286,Z286⟩,⟨(R u26 Z1311 26),Z6990,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u109 Z2357 109),(R Z7696 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3521⟩,⟨⟨(R u26 Z471 26),Z5984,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1837,Z7244,Z1837,Z1837⟩,(R u113 Z2603 113),Z3880⟩,⟨⟨(R Z747 u16 16),Z6629,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z2052,(R Z7356 u16 16),Z2052,Z2052⟩,(R u87 Z2822 87),Z4868⟩⟩,⟨⟨⟨Z146,(R Z5217 u86 86),Z146,Z146⟩,⟨(R Z1065 u23 23),(R Z6916 u64 64),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2242,Z7584,Z2242,Z2242⟩,(R Z3263 u95 95)⟩,⟨⟨(R u87 Z332 87),Z5798,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u96 Z1456 96),(R Z7030 u64 64),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2481,Z7761,Z2481,Z2481⟩,Z3677⟩,⟨⟨(R u43 (R u27 Z532 27) 43),(R Z6244 u16 16),(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨(R u45 Z1892 45),(R Z7294 u16 16),(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2667,(R (R (R Z4180 u60 60) u78 78) u124 124)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6758,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z2069,(R Z7390 u16 16),Z2069,Z2069⟩,Z2859,(R Z4903 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5039 u60 60) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u87 Z981 87),(R Z6792 u64 64),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z2098,Z7424,Z2098,Z2098⟩,Z2893⟩,⟨⟨Z188,(R (R Z5307 u60 60) u124 124),Z188,Z188⟩,⟨(R u87 Z1184 87),Z6942,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u45 Z2310 45),Z7640,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3392⟩,⟨⟨Z380,(R (R Z5840 u60 60) u124 124),Z380,Z380⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z7181 u16 16),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2517 113),(R Z7852 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3759⟩,⟨⟨Z603,Z6356,Z603,Z603⟩,⟨Z1981,(R (R Z7319 u16 16) u64 64),Z1981,Z1981⟩,Z2743,(R Z4733 u78 78)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5083 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1003,Z6843,Z1003,Z1003⟩,⟨Z2199,(R (R Z7467 u64 64) u95 95),Z2199,Z2199⟩,(R (R Z2997 u90 90) u126 126)⟩,⟨⟨Z244,(R (R Z5412 u60 60) u124 124),Z244,Z244⟩,⟨(R u87 Z1233 87),Z6971,(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨Z2329,Z7675,Z2329,Z2329⟩,Z3464⟩,⟨⟨Z404,(R Z5862 u126 126),Z404,Z404⟩,⟨Z1777,Z7217,Z1777,Z1777⟩,(R u113 Z2552 113),Z3830⟩,⟨⟨(R u109 Z659 109),Z6466,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z2006,(R Z7340 u16 16),Z2006,Z2006⟩,Z2789,Z4780⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5185 u78 78) u126 126),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1029,Z6889,Z1029,Z1029⟩,⟨(R u107 Z2228 107),Z7529,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R Z5499 u86 86),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R u26 Z1321 26),Z6995,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7724,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3620⟩,⟨⟨(R u26 Z478 26),Z6012,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1856,Z7255,Z1856,Z1856⟩,(R u113 Z2616 113),Z3885⟩,⟨⟨(R Z776 u95 95),Z6716,(R Z776 u95 95),(R Z776 u95 95)⟩,⟨Z2057,(R Z7360 u16 16),Z2057,Z2057⟩,(R u87 Z2833 87),(R (R Z4873 u60 60) u124 124)⟩⟩,⟨⟨⟨Z160,(R Z5221 u86 86),Z160,Z160⟩,⟨(R u93 (R u87 Z1083 87) 93),(R Z6920 u16 16),(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,⟨(R u43 Z2247 43),Z7592,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u96 Z3310 96)⟩,⟨⟨(R u87 Z342 87),Z5806,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u94 (R u93 Z1499 93) 94),(R Z7053 u16 16),(R u94 (R u93 Z1499 93) 94),(R u94 (R u93 Z1499 93) 94)⟩,⟨Z2485,(R Z7768 u64 64),Z2485,Z2485⟩,Z3684⟩,⟨⟨(R u107 Z551 107),(R Z6268 u16 16),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u109 Z1925 109),(R (R Z7299 u16 16) u95 95),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R Z2678 u124 124),(R (R (R Z4359 u60 60) u86 86) u124 124)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z6765 u16 16),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z2078,(R (R Z7394 u16 16) u64 64),Z2078,Z2078⟩,Z2868,(R (R (R Z4918 u60 60) u78 78) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5048 u60 60) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z991,Z6801,Z991,Z991⟩,⟨(R u45 (R u43 Z2114 43) 45),Z7432,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R u113 Z2928 113)⟩,⟨⟨Z192,(R (R Z5311 u60 60) u124 124),Z192,Z192⟩,⟨(R u87 Z1193 87),Z6949,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u109 Z2314 109),Z7646,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3433⟩,⟨⟨Z384,Z5849,Z384,Z384⟩,⟨Z1731,(R Z7185 u16 16),Z1731,Z1731⟩,Z2522,Z3763⟩,⟨⟨Z607,Z6404,Z607,Z607⟩,⟨Z1985,(R Z7325 u16 16),Z1985,Z1985⟩,Z2750,Z4744⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5087 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1007,(R Z6857 u95 95),Z1007,Z1007⟩,⟨Z2203,(R Z7485 u64 64),Z2203,Z2203⟩,(R u107 Z3037 107)⟩,⟨⟨Z258,(R Z5417 u126 126),Z258,Z258⟩,⟨(R u96 Z1244 96),Z6976,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u45 Z2333 45),(R Z7681 u64 64),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3491⟩,⟨⟨(R u65 Z437 65),(R (R Z5867 u60 60) u124 124),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1782,Z7227,Z1782,Z1782⟩,(R u113 Z2556 113),Z3868⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z6496,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z2021,(R (R Z7345 u16 16) u95 95),Z2021,Z2021⟩,Z2801,Z4793⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z5191 u60 60) u78 78) u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1035,Z6902,Z1035,Z1035⟩,⟨(R u107 Z2233 107),(R Z7566 u64 64),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3211⟩,⟨⟨Z309,(R Z5505 u86 86),Z309,Z309⟩,⟨(R u27 Z1361 27),Z6999,(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7732 u64 64),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3639⟩,⟨⟨(R Z507 u78 78),Z6056,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1873,Z7274,Z1873,Z1873⟩,Z2647,(R (R Z4040 u60 60) u124 124)⟩,⟨⟨(R u96 Z811 96),Z6725,(R u96 Z811 96),(R u96 Z811 96)⟩,⟨Z2061,(R Z7378 u16 16),Z2061,Z2061⟩,Z2843,(R (R Z4891 u60 60) u124 124)⟩⟩,⟨⟨⟨Z165,Z5288,Z165,Z165⟩,⟨Z1101,(R Z6925 u16 16),Z1101,Z1101⟩,⟨(R u107 Z2270 107),(R Z7608 u95 95),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3319⟩,⟨⟨Z353,(R (R (R Z5814 u60 60) u124 124) u126 126),Z353,Z353⟩,⟨(R u27 Z1591 27),(R Z7062 u16 16),(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u49 Z2505 49),(R Z7829 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3708⟩,⟨⟨Z579,Z6298,Z579,Z579⟩,⟨Z1955,(R Z7303 u16 16),Z1955,Z1955⟩,(R u49 Z2682 49),Z4600⟩,⟨⟨(R u26 Z894 26),(R (R Z6771 u16 16) u95 95),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z2084,Z7399,Z2084,Z2084⟩,Z2874,(R Z4935 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z4963 u60 60) u86 86) u124 124),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z930 u86 86) u90 90),(R Z6777 u16 16),(R (R Z930 u86 86) u90 90),(R (R Z930 u86 86) u90 90)⟩,⟨Z2090,Z7412,Z2090,Z2090⟩,Z2881⟩,⟨⟨Z176,Z5298,Z176,Z176⟩,⟨Z1111,(R (R Z6931 u16 16) u64 64),Z1111,Z1111⟩,⟨(R u45 Z2299 45),Z7628,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3351⟩,⟨⟨Z360,(R (R Z5829 u60 60) u124 124),Z360,Z360⟩,⟨(R u96 (R u94 Z1666 94) 96),Z7160,(R u96 (R u94 Z1666 94) 96),(R u96 (R u94 Z1666 94) 96)⟩,⟨(R u113 Z2510 113),(R Z7841 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3716⟩,⟨⟨(R Z590 u16 16),Z6312,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1967,(R Z7308 u16 16),Z1967,Z1967⟩,(R u113 Z2713 113),(R (R Z4684 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5055 u60 60) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z996,Z6819,Z996,Z996⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7443 u64 64),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u26 Z2953 26)⟩,⟨⟨(R u1 Z206 1),(R Z5395 u126 126),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R u87 Z1199 87) u95 95),Z6961,(R (R u87 Z1199 87) u95 95),(R (R u87 Z1199 87) u95 95)⟩,⟨(R u109 Z2321 109),(R Z7651 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3454⟩,⟨⟨Z394,(R (R Z5854 u60 60) u124 124),Z394,Z394⟩,⟨Z1755,Z7191,Z1755,Z1755⟩,(R u49 Z2527 49),Z3794⟩,⟨⟨Z615,Z6426,Z615,Z615⟩,⟨Z1990,(R Z7332 u16 16),Z1990,Z1990⟩,Z2772,(R Z4760 u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5167 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1018,Z6871,Z1018,Z1018⟩,⟨(R u43 Z2213 43),Z7502,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u109 Z3143 109)⟩,⟨⟨Z269,(R (R Z5486 u86 86) u126 126),Z269,Z269⟩,⟨(R (R Z1304 u90 90) u91 91),(R Z6984 u95 95),(R (R Z1304 u90 90) u91 91),(R (R Z1304 u90 90) u91 91)⟩,⟨(R u45 Z2338 45),(R Z7689 u95 95),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3506⟩,⟨⟨Z459,Z5972,Z459,Z459⟩,⟨(R u107 Z1827 107),Z7236,(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u49 Z2587 49),Z3877⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z6564,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z2049,(R (R Z7352 u16 16) u64 64),Z2049,Z2049⟩,Z2818,(R (R (R Z4810 u60 60) u86 86) u124 124)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5206 u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1042,Z6911,Z1042,Z1042⟩,⟨(R u107 Z2239 107),Z7574,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R Z3260 u95 95)⟩,⟨⟨(R u87 Z329 87),Z5791,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u27 (R u26 Z1415 26) 27),(R Z7021 u64 64),(R u27 (R u26 Z1415 26) 27),(R u27 (R u26 Z1415 26) 27)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7755,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3671⟩,⟨⟨(R u43 Z519 43),(R Z6234 u16 16),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1887,(R Z7289 u64 64),Z1887,Z1887⟩,(R Z2653 u60 60),(R Z4166 u78 78)⟩,⟨⟨(R u96 Z822 96),Z6742,(R u96 Z822 96),(R u96 Z822 96)⟩,⟨Z2066,(R (R Z7387 u16 16) u64 64),Z2066,Z2066⟩,Z2852,Z4900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5033 u60 60) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z936,Z6783,Z936,Z936⟩,⟨Z2094,Z7421,Z2094,Z2094⟩,Z2890⟩,⟨⟨Z185,Z5302,Z185,Z185⟩,⟨(R u87 Z1178 87),Z6935,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u45 Z2307 45),Z7637,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3372⟩,⟨⟨Z369,(R (R (R Z5835 u60 60) u124 124) u126 126),Z369,Z369⟩,⟨(R u96 (R Z1676 u95 95) 96),(R Z7176 u16 16),(R u96 (R Z1676 u95 95) 96),(R u96 (R Z1676 u95 95) 96)⟩,⟨(R u113 Z2514 113),(R Z7848 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3733⟩,⟨⟨Z594,Z6344,Z594,Z594⟩,⟨Z1975,(R Z7315 u16 16),Z1975,Z1975⟩,(R u113 Z2726 113),(R (R (R Z4722 u60 60) u124 124) u126 126)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5070 u60 60) u78 78) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1000,Z6833,Z1000,Z1000⟩,⟨Z2177,Z7451,Z2177,Z2177⟩,(R (R (R Z2994 u90 90) u124 124) u126 126)⟩,⟨⟨(R u65 Z227 65),(R (R Z5409 u60 60) u124 124),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1224 u23 23),Z6967,(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨(R u109 Z2326 109),(R Z7672 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3460⟩,⟨⟨Z400,(R Z5858 u126 126),Z400,Z400⟩,⟨Z1772,(R Z7201 u64 64),Z1772,Z1772⟩,(R u113 Z2549 113),Z3825⟩,⟨⟨(R u45 Z625 45),Z6442,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1995,(R Z7337 u16 16),Z1995,Z1995⟩,(R (R Z2785 u86 86) u126 126),(R (R Z4766 u78 78) u126 126)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5175 u60 60) u78 78) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1026,(R Z6880 u64 64),Z1026,Z1026⟩,⟨(R u43 Z2225 43),Z7518,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R Z5494 u86 86),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u26 Z1315 26),(R Z6991 u64 64),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u109 Z2360 109),(R (R Z7711 u64 64) u95 95),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3545⟩,⟨⟨Z472,Z5989,Z472,Z472⟩,⟨Z1849,Z7246,Z1849,Z1849⟩,(R u113 Z2604 113),Z3881⟩,⟨⟨(R Z773 u95 95),Z6713,(R Z773 u95 95),(R Z773 u95 95)⟩,⟨Z2053,(R Z7357 u16 16),Z2053,Z2053⟩,(R u87 Z2823 87),Z4870⟩⟩,⟨⟨⟨Z152,(R Z5218 u86 86),Z152,Z152⟩,⟨(R Z1067 u29 29),(R Z6917 u16 16),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨(R u43 Z2243 43),Z7586,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3298⟩,⟨⟨Z333,(R (R Z5799 u60 60) u124 124),Z333,Z333⟩,⟨(R (R (R Z1463 u90 90) u91 91) u124 124),Z7032,(R (R (R Z1463 u90 90) u91 91) u124 124),(R (R (R Z1463 u90 90) u91 91) u124 124)⟩,⟨Z2482,Z7763,Z2482,Z2482⟩,Z3680⟩,⟨⟨(R u107 Z542 107),(R Z6248 u16 16),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1913,(R Z7295 u16 16),Z1913,Z1913⟩,Z2673,(R (R Z4244 u60 60) u124 124)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6760,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z2072,(R (R Z7391 u16 16) u64 64),Z2072,Z2072⟩,(R Z2861 u64 64),(R Z4905 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5043,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z986 u91 91),Z6794,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z2100,(R Z7426 u95 95),Z2100,Z2100⟩,(R u49 Z2902 49)⟩,⟨⟨Z189,(R Z5308 u126 126),Z189,Z189⟩,⟨(R u87 Z1186 87),Z6944,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u45 Z2311 45),Z7641,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3393⟩,⟨⟨Z381,(R Z5841 u126 126),Z381,Z381⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z7182 u16 16),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2518 113),Z3760⟩,⟨⟨Z604,Z6364,Z604,Z604⟩,⟨Z1982,(R Z7320 u16 16),Z1982,Z1982⟩,Z2746,Z4734⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5084 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1004,Z6844,Z1004,Z1004⟩,⟨Z2200,(R Z7473 u64 64),Z2200,Z2200⟩,(R (R (R Z2998 u90 90) u124 124) u126 126)⟩,⟨⟨Z247,(R Z5413 u126 126),Z247,Z247⟩,⟨(R u96 (R u87 Z1235 87) 96),Z6972,(R u96 (R u87 Z1235 87) 96),(R u96 (R u87 Z1235 87) 96)⟩,⟨(R u45 Z2330 45),Z7676,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3465⟩,⟨⟨Z405,(R (R Z5863 u60 60) u124 124),Z405,Z405⟩,⟨Z1779,Z7223,Z1779,Z1779⟩,(R u113 Z2553 113),Z3854⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6476,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z2017,(R Z7341 u16 16),Z2017,Z2017⟩,Z2790,(R (R Z4781 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z5187 u60 60) u78 78) u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1030,Z6891,Z1030,Z1030⟩,⟨(R u107 Z2229 107),(R Z7530 u64 64),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R (R (R Z5500 u60 60) u86 86) u124 124),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u26 Z1322 26),Z6996,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7727,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3632⟩,⟨⟨Z489,Z6044,Z489,Z489⟩,⟨Z1858,(R Z7256 u64 64),Z1858,Z1858⟩,(R u113 Z2617 113),(R (R Z3962 u60 60) u124 124)⟩,⟨⟨Z808,Z6718,Z808,Z808⟩,⟨Z2058,(R (R Z7361 u16 16) u64 64),Z2058,Z2058⟩,Z2834,Z4878⟩⟩,⟨⟨⟨Z161,Z5279,Z161,Z161⟩,⟨Z1096,(R Z6921 u16 16),Z1096,Z1096⟩,⟨(R u43 Z2249 43),Z7593,(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R (R Z3311 u124 124) u126 126)⟩,⟨⟨(R u87 Z345 87),Z5807,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u94 (R u93 Z1500 93) 94),(R Z7054 u16 16),(R u94 (R u93 Z1500 93) 94),(R u94 (R u93 Z1500 93) 94)⟩,⟨Z2486,(R (R Z7814 u64 64) u95 95),Z2486,Z2486⟩,Z3688⟩,⟨⟨(R u107 Z556 107),(R Z6280 u16 16),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u109 Z1931 109),(R Z7300 u16 16),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R Z2679 u124 124),(R (R (R Z4360 u60 60) u86 86) u124 124)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z6766 u16 16),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z2079,(R (R Z7396 u16 16) u64 64),Z2079,Z2079⟩,Z2869,Z4929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5051 u60 60) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z992,(R Z6805 u64 64),Z992,Z992⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z7433 u64 64),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R u113 Z2934 113)⟩,⟨⟨Z193,(R (R (R Z5324 u60 60) u86 86) u124 124),Z193,Z193⟩,⟨(R (R u87 Z1195 87) u95 95),Z6955,(R (R u87 Z1195 87) u95 95),(R (R u87 Z1195 87) u95 95)⟩,⟨(R u109 Z2315 109),Z7647,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3434⟩,⟨⟨Z390,(R (R (R Z5850 u60 60) u124 124) u126 126),Z390,Z390⟩,⟨Z1742,(R Z7186 u16 16),Z1742,Z1742⟩,(R u49 Z2523 49),Z3764⟩,⟨⟨Z611,Z6406,Z611,Z611⟩,⟨Z1986,(R Z7327 u16 16),Z1986,Z1986⟩,Z2752,Z4745⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5094 u78 78) u86 86),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1008,Z6863,Z1008,Z1008⟩,⟨Z2204,(R Z7488 u64 64),Z2204,Z2204⟩,(R u107 Z3042 107)⟩,⟨⟨Z261,(R Z5473 u86 86),Z261,Z261⟩,⟨(R u96 Z1245 96),Z6978,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u45 Z2334 45),Z7682,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3498⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5869 u60 60) u124 124) u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u43 Z1789 43),Z7228,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2557 113),Z3873⟩,⟨⟨(R Z693 u16 16),Z6526,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z2043,(R Z7347 u16 16),Z2043,Z2043⟩,Z2804,(R (R Z4796 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5200,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1036,Z6904,Z1036,Z1036⟩,⟨(R u107 Z2234 107),Z7567,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R Z3232 u64 64)⟩,⟨⟨Z315,(R (R (R (R Z5506 u60 60) u86 86) u124 124) u126 126),Z315,Z315⟩,⟨(R u27 Z1362 27),(R Z7000 u64 64),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7746 u95 95),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3641⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R Z6100 u64 64),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨Z1875,Z7283,Z1875,Z1875⟩,(R Z2649 u60 60),(R (R Z4109 u60 60) u124 124)⟩,⟨⟨Z812,Z6727,Z812,Z812⟩,⟨Z2062,(R Z7379 u16 16),Z2062,Z2062⟩,Z2844,Z4894⟩⟩,⟨⟨⟨Z166,(R (R Z5289 u60 60) u124 124),Z166,Z166⟩,⟨Z1102,(R Z6926 u16 16),Z1102,Z1102⟩,⟨(R u107 Z2272 107),(R (R Z7611 u64 64) u95 95),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3322⟩,⟨⟨Z354,(R (R Z5815 u60 60) u124 124),Z354,Z354⟩,⟨(R u96 (R u94 Z1662 94) 96),(R Z7065 u16 16),(R u96 (R u94 Z1662 94) 96),(R u96 (R u94 Z1662 94) 96)⟩,⟨(R u113 Z2506 113),Z7833,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3710⟩,⟨⟨(R Z586 u16 16),Z6300,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1956,(R Z7304 u16 16),Z1956,Z1956⟩,(R u49 Z2688 49),(R (R Z4612 u60 60) u124 124)⟩,⟨⟨(R u26 Z900 26),(R Z6772 u16 16),(R u26 Z900 26),(R u26 Z900 26)⟩,⟨Z2086,Z7401,Z2086,Z2086⟩,Z2877,Z4946⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z5023,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z931 u86 86) u90 90),(R (R Z6778 u16 16) u64 64),(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,⟨Z2091,Z7413,Z2091,Z2091⟩,Z2883⟩,⟨⟨Z178,Z5299,Z178,Z178⟩,⟨Z1114,Z6932,Z1114,Z1114⟩,⟨(R u45 Z2300 45),(R Z7629 u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3352⟩,⟨⟨Z363,(R Z5830 u126 126),Z363,Z363⟩,⟨(R u96 (R u94 Z1667 94) 96),(R Z7173 u16 16),(R u96 (R u94 Z1667 94) 96),(R u96 (R u94 Z1667 94) 96)⟩,⟨(R u113 Z2511 113),Z7843,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3719⟩,⟨⟨(R Z591 u16 16),Z6322,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1968,(R Z7309 u16 16),Z1968,Z1968⟩,(R u113 Z2714 113),(R (R Z4698 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5057 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z997,Z6823,Z997,Z997⟩,⟨Z2155,(R Z7445 u95 95),Z2155,Z2155⟩,Z2963⟩,⟨⟨(R u65 Z221 65),Z5396,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1201,(R Z6963 u95 95),Z1201,Z1201⟩,⟨(R u109 Z2322 109),(R Z7663 u95 95),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3455⟩,⟨⟨Z395,(R Z5855 u126 126),Z395,Z395⟩,⟨Z1756,Z7192,Z1756,Z1756⟩,(R u49 Z2528 49),Z3799⟩,⟨⟨Z616,Z6430,Z616,Z616⟩,⟨Z1991,(R Z7333 u16 16),Z1991,Z1991⟩,(R Z2781 u126 126),(R Z4763 u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5168 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1019,Z6872,Z1019,Z1019⟩,⟨(R u43 Z2214 43),Z7507,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u109 Z3145 109)⟩,⟨⟨Z272,(R Z5487 u86 86),Z272,Z272⟩,⟨(R u26 Z1309 26),Z6986,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u45 Z2339 45),Z7693,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3517⟩,⟨⟨(R u26 Z465 26),Z5976,(R u26 Z465 26),(R u26 Z465 26)⟩,⟨(R u107 Z1828 107),(R Z7237 u64 64),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u49 Z2588 49),Z3878⟩,⟨⟨Z724,(R Z6568 u64 64),Z724,Z724⟩,⟨Z2050,(R (R Z7354 u16 16) u95 95),Z2050,Z2050⟩,Z2819,(R (R Z4811 u86 86) u126 126)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5214 u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1063 u23 23) u29 29),Z6913,(R (R Z1063 u23 23) u29 29),(R (R Z1063 u23 23) u29 29)⟩,⟨(R u107 Z2240 107),Z7576,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R Z3261 u95 95)⟩,⟨⟨Z330,Z5792,Z330,Z330⟩,⟨(R u27 (R u26 Z1416 26) 27),(R Z7026 u64 64),(R u27 (R u26 Z1416 26) 27),(R u27 (R u26 Z1416 26) 27)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7759,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3672⟩,⟨⟨(R u43 (R u27 Z522 27) 43),(R Z6236 u16 16),(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨Z1888,(R Z7292 u64 64),Z1888,Z1888⟩,(R Z2654 u60 60),(R Z4168 u78 78)⟩,⟨⟨(R u96 Z823 96),(R Z6748 u16 16),(R u96 Z823 96),(R u96 Z823 96)⟩,⟨Z2067,(R Z7388 u16 16),Z2067,Z2067⟩,Z2853,(R (R (R Z4901 u60 60) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5034 u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z959 u23 23),Z6787,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z2095,(R Z7422 u64 64),Z2095,Z2095⟩,Z2891⟩,⟨⟨Z186,(R (R Z5304 u60 60) u124 124),Z186,Z186⟩,⟨(R u87 Z1180 87),Z6936,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u45 Z2308 45),Z7638,(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3375⟩,⟨⟨Z372,(R (R Z5836 u60 60) u124 124),Z372,Z372⟩,⟨Z1678,(R Z7177 u16 16),Z1678,Z1678⟩,⟨(R u113 Z2515 113),(R Z7850 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3756⟩,⟨⟨Z599,(R Z6348 u64 64),Z599,Z599⟩,⟨Z1976,(R Z7316 u16 16),Z1976,Z1976⟩,Z2731,(R (R (R Z4724 u60 60) u124 124) u126 126)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5071 u78 78) u126 126),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1001,Z6835,Z1001,Z1001⟩,⟨Z2178,(R Z7452 u64 64),Z2178,Z2178⟩,(R (R (R Z2995 u90 90) u124 124) u126 126)⟩,⟨⟨(R u65 Z231 65),(R Z5410 u126 126),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R Z1226 u23 23) u32 32),Z6969,(R (R Z1226 u23 23) u32 32),(R (R Z1226 u23 23) u32 32)⟩,⟨(R u109 Z2327 109),Z7673,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3462⟩,⟨⟨Z402,(R (R (R Z5860 u60 60) u124 124) u126 126),Z402,Z402⟩,⟨Z1774,Z7211,Z1774,Z1774⟩,(R u113 Z2550 113),Z3826⟩,⟨⟨(R u45 Z627 45),(R Z6448 u64 64),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1996,(R Z7338 u16 16),Z1996,Z1996⟩,(R (R Z2786 u86 86) u126 126),(R Z4767 u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5180 u60 60) u78 78) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1027,(R Z6883 u64 64),Z1027,Z1027⟩,⟨(R u107 Z2226 107),Z7526,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R Z3179 u64 64)⟩,⟨⟨(R Z295 u78 78),(R Z5495 u86 86),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u26 Z1316 26),(R Z6993 u95 95),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R (R Z2381 u78 78) u126 126),Z7714,(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,Z3546⟩,⟨⟨(R u26 Z475 26),Z6006,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1850,(R Z7247 u64 64),Z1850,Z1850⟩,(R u113 Z2605 113),Z3882⟩,⟨⟨(R Z774 u95 95),Z6714,(R Z774 u95 95),(R Z774 u95 95)⟩,⟨Z2054,(R Z7358 u16 16),Z2054,Z2054⟩,(R u87 Z2828 87),Z4871⟩⟩,⟨⟨⟨Z158,(R (R (R Z5219 u60 60) u86 86) u124 124),Z158,Z158⟩,⟨(R (R Z1068 u23 23) u29 29),(R Z6918 u16 16),(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨(R u43 Z2244 43),(R Z7587 u64 64),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u96 Z3299 96)⟩,⟨⟨(R u87 Z334 87),(R (R Z5804 u60 60) u124 124),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u94 (R u93 Z1497 93) 94),(R Z7033 u64 64),(R u94 (R u93 Z1497 93) 94),(R u94 (R u93 Z1497 93) 94)⟩,⟨Z2483,Z7764,Z2483,Z2483⟩,Z3682⟩,⟨⟨(R u107 Z545 107),(R Z6252 u16 16),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u109 Z1918 109),(R Z7296 u16 16),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R Z2675 u124 124),(R (R Z4302 u60 60) u124 124)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z6763 u64 64),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z2076,(R Z7392 u16 16),Z2076,Z2076⟩,(R Z2864 u64 64),(R Z4913 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5044 u60 60) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z989,Z6796,Z989,Z989⟩,⟨Z2101,Z7429,Z2101,Z2101⟩,(R u113 Z2921 113)⟩,⟨⟨Z190,Z5309,Z190,Z190⟩,⟨(R u87 Z1187 87),(R Z6945 u64 64),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u45 Z2312 45),(R Z7642 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3395⟩,⟨⟨Z382,Z5842,Z382,Z382⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z7183 u16 16),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2519 113),Z3761⟩,⟨⟨Z605,Z6384,Z605,Z605⟩,⟨Z1983,(R Z7321 u16 16),Z1983,Z1983⟩,Z2748,Z4742⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z5085 u60 60) u78 78) u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1005,Z6846,Z1005,Z1005⟩,⟨Z2201,(R Z7482 u64 64),Z2201,Z2201⟩,Z2999⟩,⟨⟨Z251,(R (R (R Z5415 u60 60) u124 124) u126 126),Z251,Z251⟩,⟨(R u96 (R u87 Z1236 87) 96),(R Z6974 u95 95),(R u96 (R u87 Z1236 87) 96),(R u96 (R u87 Z1236 87) 96)⟩,⟨(R u45 Z2331 45),Z7678,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3467⟩,⟨⟨(R u1 Z414 1),(R Z5864 u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1780,Z7225,Z1780,Z1780⟩,(R u113 Z2554 113),Z3861⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6486,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z2018,(R (R Z7342 u16 16) u64 64),Z2018,Z2018⟩,Z2793,(R Z4782 u126 126)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5188 u78 78) u126 126),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1031,Z6895,Z1031,Z1031⟩,⟨(R u107 Z2230 107),Z7562,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R Z3183 u30 30)⟩,⟨⟨(R (R Z299 u78 78) u86 86),(R (R (R Z5503 u60 60) u86 86) u124 124),(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨(R u26 Z1323 26),Z6997,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7728,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3633⟩,⟨⟨Z500,Z6050,Z500,Z500⟩,⟨Z1859,(R (R Z7271 u64 64) u95 95),Z1859,Z1859⟩,Z2626,(R Z3980 u78 78)⟩,⟨⟨(R u96 Z809 96),Z6719,(R u96 Z809 96),(R u96 Z809 96)⟩,⟨Z2059,(R (R Z7371 u16 16) u95 95),Z2059,Z2059⟩,Z2840,Z4879⟩⟩,⟨⟨⟨Z163,Z5281,Z163,Z163⟩,⟨Z1098,(R Z6922 u16 16),Z1098,Z1098⟩,⟨(R u43 Z2251 43),Z7595,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3317⟩,⟨⟨(R u87 Z346 87),(R (R Z5811 u60 60) u124 124),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u94 (R u93 Z1501 93) 94),(R Z7055 u16 16),(R u94 (R u93 Z1501 93) 94),(R u94 (R u93 Z1501 93) 94)⟩,⟨(R u49 Z2490 49),Z7825,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3689⟩,⟨⟨(R Z559 u91 91),(R (R Z6292 u16 16) u64 64),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨Z1939,(R Z7301 u16 16),Z1939,Z1939⟩,(R Z2680 u124 124),Z4592⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z6767 u16 16),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z2080,(R (R Z7397 u16 16) u64 64),Z2080,Z2080⟩,Z2872,Z4933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5052 u126 126),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z993,Z6808,Z993,Z993⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7434,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u113 Z2937 113)⟩,⟨⟨Z194,Z5384,Z194,Z194⟩,⟨(R (R u87 Z1196 87) u95 95),(R Z6958 u64 64),(R (R u87 Z1196 87) u95 95),(R (R u87 Z1196 87) u95 95)⟩,⟨(R u109 Z2316 109),Z7648,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3439⟩,⟨⟨Z391,(R (R Z5851 u60 60) u124 124),Z391,Z391⟩,⟨Z1743,(R (R Z7187 u16 16) u64 64),Z1743,Z1743⟩,(R u49 Z2524 49),Z3765⟩,⟨⟨Z612,Z6410,Z612,Z612⟩,⟨Z1987,(R Z7328 u16 16),Z1987,Z1987⟩,Z2754,(R (R Z4748 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5098 u78 78) u86 86),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1009,(R Z6868 u64 64),Z1009,Z1009⟩,⟨Z2205,Z7489,Z2205,Z2205⟩,(R (R Z3047 u91 91) u124 124)⟩,⟨⟨Z262,(R (R (R Z5478 u60 60) u86 86) u124 124),Z262,Z262⟩,⟨(R u96 Z1247 96),Z6980,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u45 Z2335 45),Z7683,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3500⟩,⟨⟨(R u65 Z446 65),(R (R Z5870 u60 60) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u43 Z1793 43),Z7233,(R u43 Z1793 43),(R u43 Z1793 43)⟩,(R u113 Z2558 113),Z3874⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z6528,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z2044,(R Z7348 u16 16),Z2044,Z2044⟩,(R Z2810 u23 23),Z4798⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5201,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1037,Z6905,Z1037,Z1037⟩,⟨(R u107 Z2236 107),Z7568,(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R Z3234 u64 64)⟩,⟨⟨Z318,(R (R (R Z5507 u60 60) u86 86) u124 124),Z318,Z318⟩,⟨(R u27 Z1365 27),(R Z7010 u95 95),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7747 u64 64) u95 95),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3653⟩,⟨⟨(R Z509 u90 90),Z6174,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1884,Z7284,Z1884,Z1884⟩,(R Z2650 u60 60),(R (R Z4111 u60 60) u124 124)⟩,⟨⟨(R u96 Z813 96),(R Z6730 u64 64),(R u96 Z813 96),(R u96 Z813 96)⟩,⟨Z2063,(R Z7381 u16 16),Z2063,Z2063⟩,Z2846,(R (R Z4895 u60 60) u124 124)⟩⟩,⟨⟨⟨Z167,(R Z5290 u126 126),Z167,Z167⟩,⟨Z1105,(R Z6927 u16 16),Z1105,Z1105⟩,⟨(R u107 Z2273 107),Z7614,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3325⟩,⟨⟨Z356,(R (R Z5820 u60 60) u124 124),Z356,Z356⟩,⟨(R u96 (R u94 Z1663 94) 96),(R (R Z7067 u16 16) u64 64),(R u96 (R u94 Z1663 94) 96),(R u96 (R u94 Z1663 94) 96)⟩,⟨(R u113 Z2507 113),Z7834,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3712⟩,⟨⟨(R Z587 u16 16),Z6304,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1962,(R Z7305 u16 16),Z1962,Z1962⟩,(R u49 Z2694 49),Z4624⟩,⟨⟨(R u26 Z901 26),(R Z6773 u16 16),(R u26 Z901 26),(R u26 Z901 26)⟩,⟨Z2087,Z7406,Z2087,Z2087⟩,Z2878,(R (R Z4949 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5026 u60 60) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z932 u86 86),Z6779,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z2092,(R Z7415 u95 95),Z2092,Z2092⟩,Z2888⟩,⟨⟨Z181,(R (R Z5300 u60 60) u124 124),Z181,Z181⟩,⟨(R u87 Z1175 87),Z6933,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u45 Z2301 45),(R Z7632 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3357⟩,⟨⟨Z365,(R (R Z5832 u60 60) u124 124),Z365,Z365⟩,⟨(R u96 Z1668 96),(R Z7174 u16 16),(R u96 Z1668 96),(R u96 Z1668 96)⟩,⟨(R u113 Z2512 113),Z7844,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3722⟩,⟨⟨Z592,Z6332,Z592,Z592⟩,⟨Z1972,(R Z7310 u16 16),Z1972,Z1972⟩,(R u113 Z2718 113),(R (R Z4700 u60 60) u124 124)⟩⟩,⟨⟨⟨Z35,(R Z5068 u78 78),Z35,Z35⟩,⟨Z998,Z6824,Z998,Z998⟩,⟨Z2175,Z7448,Z2175,Z2175⟩,(R u26 Z2964 26)⟩,⟨⟨(R u65 Z225 65),(R (R Z5405 u60 60) u124 124),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1214,Z6964,Z1214,Z1214⟩,⟨(R u109 Z2323 109),(R (R Z7666 u64 64) u95 95),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3456⟩,⟨⟨Z397,Z5856,Z397,Z397⟩,⟨Z1768,Z7198,Z1768,Z1768⟩,(R u49 Z2530 49),Z3800⟩,⟨⟨Z617,Z6434,Z617,Z617⟩,⟨Z1992,(R (R Z7335 u16 16) u95 95),Z1992,Z1992⟩,(R (R Z2782 u86 86) u126 126),(R Z4764 u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5169 u60 60) u78 78) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1021,(R Z6873 u64 64),Z1021,Z1021⟩,⟨(R u43 Z2222 43),Z7510,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z277,(R (R (R Z5491 u60 60) u86 86) u124 124),Z277,Z277⟩,⟨(R u26 Z1310 26),Z6988,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u109 Z2356 109),Z7695,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3519⟩,⟨⟨(R u26 Z469 26),Z5978,(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1833,Z7238,Z1833,Z1833⟩,(R u113 Z2602 113),Z3879⟩,⟨⟨(R Z746 u16 16),(R (R Z6628 u64 64) u95 95),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z2051,(R Z7355 u16 16),Z2051,Z2051⟩,(R u87 Z2820 87),(R Z4812 u86 86)⟩⟩,⟨⟨⟨Z141,(R Z5216 u86 86),Z141,Z141⟩,⟨(R (R Z1064 u23 23) u29 29),Z6915,(R (R Z1064 u23 23) u29 29),(R (R Z1064 u23 23) u29 29)⟩,⟨(R u107 Z2241 107),(R Z7577 u64 64),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R Z3262 u95 95)⟩,⟨⟨Z331,(R (R Z5793 u60 60) u124 124),Z331,Z331⟩,⟨(R u26 Z1427 26),Z7027,(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R (R Z2460 u16 16) u64 64),Z7760,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3675⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R Z6242 u16 16),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨Z1889,(R Z7293 u16 16),Z1889,Z1889⟩,Z2661,(R (R (R Z4178 u60 60) u78 78) u124 124)⟩,⟨⟨(R Z825 u78 78),Z6751,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z2068,(R Z7389 u16 16),Z2068,Z2068⟩,Z2856,(R (R Z4902 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5036,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u87 Z969 87),Z6788,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z2096,Z7423,Z2096,Z2096⟩,Z2892⟩,⟨⟨Z187,(R Z5305 u126 126),Z187,Z187⟩,⟨(R u87 Z1181 87),(R Z6938 u95 95),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u45 Z2309 45),Z7639,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3390⟩,⟨⟨(R Z377 u16 16),(R Z5837 u126 126),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7178 u16 16),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2516 113),(R Z7851 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3758⟩,⟨⟨Z602,Z6350,Z602,Z602⟩,⟨Z1979,(R Z7318 u16 16),Z1979,Z1979⟩,Z2734,(R (R Z4728 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5072 u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1002,Z6842,Z1002,Z1002⟩,⟨Z2197,(R Z7464 u95 95),Z2197,Z2197⟩,(R (R Z2996 u90 90) u124 124)⟩,⟨⟨(R u65 Z232 65),Z5411,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u96 (R u87 Z1232 87) 96),(R Z6970 u64 64),(R u96 (R u87 Z1232 87) 96),(R u96 (R u87 Z1232 87) 96)⟩,⟨(R u109 Z2328 109),Z7674,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3463⟩,⟨⟨Z403,(R (R Z5861 u60 60) u124 124),Z403,Z403⟩,⟨Z1775,Z7215,Z1775,Z1775⟩,(R u113 Z2551 113),Z3829⟩,⟨⟨(R u109 Z657 109),Z6456,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1999,(R Z7339 u16 16),Z1999,Z1999⟩,Z2787,(R Z4769 u86 86)⟩⟩,⟨⟨⟨Z87,(R (R (R Z5184 u60 60) u78 78) u124 124),Z87,Z87⟩,⟨Z1028,(R Z6885 u16 16),Z1028,Z1028⟩,⟨(R u107 Z2227 107),Z7527,(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R Z296 u86 86),(R (R (R Z5496 u60 60) u86 86) u124 124),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u26 Z1317 26),Z6994,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7723,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3613⟩,⟨⟨(R u26 Z476 26),Z6008,(R u26 Z476 26),(R u26 Z476 26)⟩,⟨Z1853,Z7253,Z1853,Z1853⟩,(R u113 Z2614 113),Z3884⟩,⟨⟨(R Z775 u95 95),(R Z6715 u16 16),(R Z775 u95 95),(R Z775 u95 95)⟩,⟨Z2056,(R Z7359 u16 16),Z2056,Z2056⟩,(R u87 Z2831 87),Z4872⟩⟩,⟨⟨⟨Z159,(R (R Z5220 u86 86) u126 126),Z159,Z159⟩,⟨(R u93 (R u87 Z1082 87) 93),(R Z6919 u16 16),(R u93 (R u87 Z1082 87) 93),(R u93 (R u87 Z1082 87) 93)⟩,⟨(R u43 Z2246 43),Z7590,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u96 Z3300 96)⟩,⟨⟨(R u87 Z336 87),(R Z5805 u126 126),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u94 (R u93 Z1498 93) 94),(R Z7036 u64 64),(R u94 (R u93 Z1498 93) 94),(R u94 (R u93 Z1498 93) 94)⟩,⟨Z2484,(R Z7765 u64 64),Z2484,Z2484⟩,Z3683⟩,⟨⟨(R u107 Z547 107),(R Z6256 u16 16),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u109 Z1924 109),(R Z7297 u16 16),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R Z2676 u124 124),(R (R (R Z4357 u60 60) u86 86) u124 124)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z6764 u16 16),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z2077,(R Z7393 u16 16),Z2077,Z2077⟩,Z2867,(R Z4916 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5046,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z990,Z6800,Z990,Z990⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7430,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u113 Z2924 113)⟩,⟨⟨Z191,(R (R (R Z5310 u60 60) u124 124) u126 126),Z191,Z191⟩,⟨(R u87 Z1190 87),Z6946,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u109 Z2313 109),(R Z7644 u95 95),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3432⟩,⟨⟨Z383,(R (R Z5847 u60 60) u124 124),Z383,Z383⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7184 u16 16),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2521 113),Z3762⟩,⟨⟨Z606,Z6402,Z606,Z606⟩,⟨Z1984,(R Z7322 u16 16),Z1984,Z1984⟩,Z2749,Z4743⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5086 u78 78) u126 126),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1006,(R Z6847 u64 64),Z1006,Z1006⟩,⟨Z2202,Z7484,Z2202,Z2202⟩,(R u43 (R u27 Z3018 27) 43)⟩,⟨⟨Z255,(R (R Z5416 u60 60) u124 124),Z255,Z255⟩,⟨(R u87 Z1237 87),Z6975,(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨(R u45 Z2332 45),Z7679,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3488⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5866 u60 60) u124 124) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1781,(R Z7226 u64 64),Z1781,Z1781⟩,(R u113 Z2555 113),Z3866⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z6492 u64 64),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z2020,(R Z7343 u16 16),Z2020,Z2020⟩,Z2795,Z4783⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R (R Z5190 u60 60) u78 78) u124 124) u126 126),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1032,(R Z6901 u16 16),Z1032,Z1032⟩,⟨(R u107 Z2232 107),(R Z7563 u64 64),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨Z300,(R (R Z5504 u86 86) u126 126),Z300,Z300⟩,⟨(R u26 Z1327 26),Z6998,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7729 u64 64),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3635⟩,⟨⟨(R (R Z506 u78 78) u90 90),Z6052,(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨Z1862,Z7272,Z1862,Z1862⟩,Z2628,Z4016⟩,⟨⟨Z810,Z6721,Z810,Z810⟩,⟨Z2060,(R Z7377 u16 16),Z2060,Z2060⟩,Z2841,(R (R Z4880 u60 60) u124 124)⟩⟩,⟨⟨⟨Z164,(R (R Z5282 u60 60) u124 124),Z164,Z164⟩,⟨Z1099,(R (R Z6924 u16 16) u95 95),Z1099,Z1099⟩,⟨(R u107 Z2269 107),(R Z7596 u64 64),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3318⟩,⟨⟨Z348,Z5813,Z348,Z348⟩,⟨(R (R u93 Z1518 93) u95 95),(R Z7056 u16 16),(R (R u93 Z1518 93) u95 95),(R (R u93 Z1518 93) u95 95)⟩,⟨(R u49 Z2495 49),Z7828,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3707⟩,⟨⟨Z565,Z6296,Z565,Z565⟩,⟨Z1943,(R Z7302 u16 16),Z1943,Z1943⟩,Z2681,Z4596⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z6769 u16 16),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z2083,Z7398,Z2083,Z2083⟩,Z2873,(R (R Z4934 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5053,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z994,Z6812,Z994,Z994⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7440,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2942⟩,⟨⟨(R u1 Z195 1),(R (R Z5387 u60 60) u124 124),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 Z1197 87),Z6959,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u109 Z2317 109),Z7649,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3451⟩,⟨⟨Z392,(R Z5852 u126 126),Z392,Z392⟩,⟨Z1744,Z7189,Z1744,Z1744⟩,(R u49 Z2525 49),Z3773⟩,⟨⟨Z613,(R Z6418 u95 95),Z613,Z613⟩,⟨Z1988,(R Z7330 u16 16),Z1988,Z1988⟩,Z2757,(R Z4749 u126 126)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R (R Z5099 u60 60) u78 78) u86 86) u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1016,Z6869,Z1016,Z1016⟩,⟨Z2206,Z7491,Z2206,Z2206⟩,Z3105⟩,⟨⟨Z263,(R Z5483 u86 86),Z263,Z263⟩,⟨Z1254,(R Z6981 u64 64),Z1254,Z1254⟩,⟨(R u45 Z2336 45),(R Z7684 u64 64),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3501⟩,⟨⟨(R u65 Z449 65),(R Z5871 u126 126),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u107 Z1815 107),Z7234,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u49 Z2576 49),Z3875⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z6532 u64 64),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z2046,(R Z7349 u16 16),Z2046,Z2046⟩,Z2815,(R Z4805 u86 86)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5203,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1040,Z6906,Z1040,Z1040⟩,⟨(R u107 Z2237 107),(R Z7570 u95 95),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R Z3236 u64 64)⟩,⟨⟨(R Z323 u23 23),(R (R Z5508 u86 86) u126 126),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u27 Z1371 27),(R (R Z7015 u64 64) u95 95),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2435,Z7750,Z2435,Z2435⟩,Z3654⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z6182,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1885,Z7287,Z1885,Z1885⟩,Z2651,(R (R Z4112 u60 60) u124 124)⟩,⟨⟨(R u96 Z820 96),(R Z6732 u16 16),(R u96 Z820 96),(R u96 Z820 96)⟩,⟨Z2064,(R (R Z7382 u16 16) u64 64),Z2064,Z2064⟩,Z2847,(R (R Z4898 u60 60) u124 124)⟩⟩,⟨⟨⟨Z172,Z5292,Z172,Z172⟩,⟨Z1107,(R Z6928 u16 16),Z1107,Z1107⟩,⟨(R u107 Z2275 107),(R Z7617 u64 64),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3327⟩,⟨⟨Z357,(R (R Z5825 u60 60) u124 124),Z357,Z357⟩,⟨(R u96 (R u94 Z1664 94) 96),Z7097,(R u96 (R u94 Z1664 94) 96),(R u96 (R u94 Z1664 94) 96)⟩,⟨(R u113 Z2508 113),Z7837,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3713⟩,⟨⟨(R Z588 u16 16),Z6306,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1964,(R (R Z7306 u16 16) u64 64),Z1964,Z1964⟩,(R u113 Z2708 113),(R (R Z4640 u60 60) u124 124)⟩,⟨⟨Z906,(R Z6774 u16 16),Z906,Z906⟩,⟨Z2088,(R Z7410 u64 64),Z2088,Z2088⟩,Z2879,(R Z4960 u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20442 ok20442)
