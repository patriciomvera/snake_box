import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s20482 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 138548129792016) (lf 90117) (lf 90117)) (node (lf 1417261) (lf 1144052852273938496) (lf 1417261) (lf 1417261)) (node (lf 1777877) (lf 8707908134668730171440) (lf 1777877) (lf 1777877)) (lf 14093884494345342271550)) (node (node (lf 2885804043) (lf 109955995090972) (lf 2885804043) (lf 2885804043)) (node (lf 34638307680295) (lf 846766899026231304) (lf 34638307680295) (lf 34638307680295)) (lf 876647) (lf 3391803)) (node (node (lf 97317584773261) (lf 1134993975837982750) (lf 97317584773261) (lf 97317584773261)) (node (lf 99135754527527676485877828) (lf 738678309348737038) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 16846282987) (lf 3539325)) (node (node (lf 10551960982613777399822) (lf 139646432886836) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 62128917192783) (lf 1540256) (lf 62128917192783) (lf 62128917192783)) (lf 1085498367919390896) (lf 109964249595958))) (node (node (node (lf 7158066364012550996100) (lf 1008885487811166224) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 95119232770189) (lf 14161182740) (lf 95119232770189) (lf 95119232770189)) (node (lf 1810635) (lf 936853188714823742) (lf 1810635) (lf 1810635)) (lf 3227913)) (node (node (lf 9887652997286160605194) (lf 1080973869248479260) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 35738356244511) (lf 12617580552) (lf 35738356244511) (lf 35738356244511)) (lf 7315726437) (lf 3457359)) (node (node (lf 12013707411) (lf 983092) (lf 12013707411) (lf 12013707411)) (node (lf 8560262138234951729288) (lf 1044938477173276686) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 139104396091621) (lf 1144021517400522768)) (node (node (lf 123705863954577) (lf 8053538870) (lf 123705863954577) (lf 123705863954577)) (node (lf 14027399313) (lf 8707655926492527198244) (lf 14027399313) (lf 14027399313)) (lf 68727329169461) (lf 1008916280780783688))) (node (node (node (lf 13221666949) (lf 1080950779503951900) (lf 13221666949) (lf 13221666949)) (node (lf 8707655931444491223180) (lf 14966718512) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6510321693) (lf 8781532989073698357310) (lf 6510321693) (lf 6510321693)) (lf 3490077)) (node (node (lf 113810124972175) (lf 94568603549726) (lf 113810124972175) (lf 113810124972175)) (node (lf 21475369022) (lf 10738565132) (lf 21475369022) (lf 21475369022)) (lf 9003074085041038983332) (lf 3539297)) (node (node (lf 10671546515) (lf 16912449594) (lf 10671546515) (lf 10671546515)) (node (lf 15906611409) (lf 129752305074196) (lf 15906611409) (lf 15906611409)) (lf 132507192058063) (lf 139651063988252)) (node (node (lf 15369347237) (lf 113254932676666) (lf 15369347237) (lf 15369347237)) (node (lf 102762974726248130400632852) (lf 12617826342) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 13872496543863466164312) (lf 1144046259834699888))) (node (node (node (lf 1188959098322862084) (lf 16912449564) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 132503030833297) (lf 720652915320127496) (lf 132503030833297) (lf 132503030833297)) (node (lf 2089183) (lf 129757942218856) (lf 2089183) (lf 2089183)) (lf 3309863)) (node (node (lf 44531361882121) (lf 954849988058726430) (lf 44531361882121) (lf 44531361882121)) (node (lf 1630279) (lf 96766418878476) (lf 1630279) (lf 1630279)) (lf 13282160193960349040712) (lf 3482023)) (node (node (lf 1269787) (lf 14228062292) (lf 1269787) (lf 1269787)) (node (lf 100949364644900102929465414) (lf 103365502828586) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 62129722695729) (lf 13423370312)) (node (node (lf 1351817) (lf 1008919572671742016) (lf 1351817) (lf 1351817)) (node (lf 2023641) (lf 8560090987698906873904) (lf 2023641) (lf 2023641)) (lf 2072701) (lf 711647909585862672)))) (node (node (node (node (lf 1138821) (lf 79168729956368) (lf 1138821) (lf 1138821)) (node (lf 24741897609229) (lf 8855392028460266979400) (lf 24741897609229) (lf 24741897609229)) (node (lf 761939) (lf 129754184122416) (lf 761939) (lf 761939)) (lf 1148555360443678942)) (node (node (lf 13624254603) (lf 131948912001052) (lf 13624254603) (lf 13624254603)) (node (lf 34638576115755) (lf 846773496096096264) (lf 34638576115755) (lf 34638576115755)) (lf 1990885) (lf 3408193)) (node (node (lf 114909770817673) (lf 954849990474891294) (lf 114909770817673) (lf 114909770817673)) (node (lf 99135754527527676485861384) (lf 846766899428884494) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 15772246187) (lf 3441023)) (node (node (lf 88521357615247) (lf 113254932676660) (lf 88521357615247) (lf 88521357615247)) (node (lf 53331750363153) (lf 1044949473497514064) (lf 53331750363153) (lf 53331750363153)) (lf 16846332147) (lf 109955995140131))) (node (node (node (lf 2483134469) (lf 1143993478645547024) (lf 2483134469) (lf 2483134469)) (node (lf 103915728511141) (lf 122608164306980) (lf 103915728511141) (lf 103915728511141)) (node (lf 2056415) (lf 13154877508) (lf 2056415) (lf 2056415)) (lf 3195149)) (node (node (lf 11610988683) (lf 1080977167783411740) (lf 11610988683) (lf 11610988683)) (node (lf 69823350956063) (lf 127552476479496) (lf 69823350956063) (lf 69823350956063)) (lf 7315693605) (lf 3539285)) (node (node (lf 46732801122323) (lf 14227767350) (lf 46732801122323) (lf 46732801122323)) (node (lf 1695947) (lf 130851414065166) (lf 1695947) (lf 1695947)) (lf 16980484325) (lf 1597468)) (node (node (lf 319523) (lf 116553870213174) (lf 319523) (lf 319523)) (node (lf 132506252353737) (lf 936852087592583204) (lf 132506252353737) (lf 132506252353737)) (lf 138554908754148) (lf 1144024269602144328))) (node (node (node (lf 1006706695) (lf 11543085084) (lf 1006706695) (lf 1006706695)) (node (lf 1450033) (lf 129757338894444) (lf 1450033) (lf 1450033)) (node (lf 15101305045) (lf 127556100358206) (lf 15101305045) (lf 15101305045)) (lf 3440927)) (node (node (lf 927820697673220230) (lf 10603724830) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 565315) (lf 7231862344203410636812) (lf 565315) (lf 565315)) (lf 16040927463) (lf 3228009)) (node (node (lf 10805764233) (lf 14227767360) (lf 10805764233) (lf 10805764233)) (node (lf 14832672909) (lf 792723705108496420) (lf 14832672909) (lf 14832672909)) (lf 1080995317913796814) (lf 107212987891742)) (node (node (lf 11879637157) (lf 8053588026) (lf 11879637157) (lf 11879637157)) (node (lf 8117540287063797563540) (lf 8560081977201117233194) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1693419988130267224) (lf 9663905808))) (node (node (node (lf 9731907719) (lf 113254932578332) (lf 9731907719) (lf 9731907719)) (node (lf 32439284441139) (lf 76974940848136) (lf 32439284441139) (lf 32439284441139)) (node (lf 12986944728738600517712) (lf 134156257230956) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3244331)) (node (node (lf 79724190736521) (lf 86865714036766) (lf 79724190736521) (lf 79724190736521)) (node (lf 15503794375) (lf 1044938477039058956) (lf 15503794375) (lf 15503794375)) (lf 132506789388489) (lf 3408249)) (node (node (lf 10671579283) (lf 15033368672) (lf 10671579283) (lf 10671579283)) (node (lf 100949364644899552838074382) (lf 11409817642) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 13577312604388730732592) (lf 16107724912)) (node (node (lf 1908913) (lf 1080980466318344256) (lf 1908913) (lf 1908913)) (node (lf 2023623) (lf 1044938479454978096) (lf 2023623) (lf 2023623)) (lf 139104664527037) (lf 7600770206279531741200)))) (node (node (node (node (lf 1204359) (lf 79169132642320) (lf 1204359) (lf 1204359)) (node (lf 59926672416805) (lf 14161084424) (lf 59926672416805) (lf 59926672416805)) (node (lf 680011) (lf 936852088532107314) (lf 680011) (lf 680011)) (lf 9408965512754617893054)) (node (node (lf 13624500363) (lf 113254932676636) (lf 13624500363) (lf 13624500363)) (node (lf 11585104751532957909018) (lf 8707655911099364409352) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 1990887) (lf 3547567)) (node (node (lf 7674566190327676371080) (lf 11543167020) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 119311039013061) (lf 846773496498749454) (lf 119311039013061) (lf 119311039013061)) (lf 13429788193594314408036) (lf 107212047613968)) (node (node (lf 105014031999119) (lf 8053588020) (lf 105014031999119) (lf 105014031999119)) (node (lf 15101206735) (lf 15973220462) (lf 15101206735) (lf 15101206735)) (lf 9224480056519836713138) (lf 113260637044800))) (node (node (node (lf 9463472261) (lf 9298239956233342550032) (lf 9463472261) (lf 9463472261)) (node (lf 130304812916909) (lf 14161362986) (lf 130304812916909) (lf 130304812916909)) (node (lf 1728667) (lf 13960183888) (lf 1728667) (lf 1728667)) (lf 3162383)) (node (node (lf 774698310208405636) (lf 116556286296092) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 69823216672799) (lf 6493893502061884063756) (lf 69823216672799) (lf 69823216672799)) (lf 16443580645) (lf 3359067)) (node (node (lf 14295408773) (lf 16912449590) (lf 14295408773) (lf 14295408773)) (node (lf 13893197963) (lf 1098966279941685268) (lf 13893197963) (lf 13893197963)) (lf 9298240007368016167084) (lf 10939269148)) (node (node (lf 1400995) (lf 138546787123254) (lf 1400995) (lf 1400995)) (node (lf 8855446076609906933904) (lf 104464611000356) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 138554908639444) (lf 1135023667417153620))) (node (node (node (lf 11208302727) (lf 475164) (lf 11208302727) (lf 11208302727)) (node (lf 62126769446929) (lf 1099005866588143720) (lf 62126769446929) (lf 62126769446929)) (node (lf 16980353237) (lf 130855037943876) (lf 16980353237) (lf 16980353237)) (lf 3178789)) (node (node (lf 1187857) (lf 10604183582) (lf 1187857) (lf 1187857)) (node (lf 1613893) (lf 91268860657676) (lf 1613893) (lf 1613893)) (lf 16040911047) (lf 3195245)) (node (node (lf 1319061) (lf 16912449600) (lf 1319061) (lf 1319061)) (node (lf 990906280788394124) (lf 882795697656070180) (lf 990906280788394124) (lf 990906280788394124)) (lf 1974385) (lf 1008913530458210348)) (node (node (lf 1450151) (lf 1080977167783411770) (lf 1450151) (lf 1450151)) (node (lf 974937) (lf 936852087995236394) (lf 974937) (lf 974937)) (lf 8523833403) (lf 927820693310242832))) (node (node (node (lf 9731907717) (lf 4295409692) (lf 9731907717) (lf 9731907717)) (node (lf 133052920774802) (lf 78074452492296) (lf 133052920774802) (lf 133052920774802)) (lf 123709622460577) (lf 3309873)) (node (node (lf 88520417992841) (lf 86869472133150) (lf 88520417992841) (lf 88520417992841)) (node (lf 15503777927) (lf 104463000387596) (lf 15503777927) (lf 15503777927)) (lf 1080992019110461640) (lf 3539321)) (node (node (lf 10478164980977407000588) (lf 138554572243056) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8781650092566125297862) (lf 11812470832) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 132507192074449) (lf 17047249022)) (node (node (lf 1400875) (lf 1080987063388209216) (lf 1400875) (lf 1400875)) (node (lf 1777753) (lf 104465416306736) (lf 1777753) (lf 1777753)) (lf 1139548161054572732) (lf 8264916043329066860560)))) (node (node (node (node (lf 1335435) (lf 1134986279256539152) (lf 1335435) (lf 1335435)) (node (lf 103915728511147) (lf 14161117196) (lf 103915728511147) (lf 103915728511147)) (node (lf 1007643) (lf 114361155321906) (lf 1007643) (lf 1007643)) (lf 3293443)) (node (node (lf 24740957921293) (lf 8053587996) (lf 24740957921293) (lf 24740957921293)) (node (lf 16912982188) (lf 882808890184990728) (lf 16912982188) (lf 16912982188)) (lf 1925283) (lf 3342661)) (node (node (lf 7674638256168252833928) (lf 524340) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 128106595131529) (lf 846774596010393614) (lf 128106595131529) (lf 128106595131529)) (lf 16175177963) (lf 107212047908880)) (node (node (lf 8191210140627843072142) (lf 1080977167783411764) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 114912858284177) (lf 846770199440212004) (lf 114912858284177) (lf 114912858284177)) (lf 68727597867093) (lf 131954482479168))) (node (node (node (lf 10000375941) (lf 86865713807388) (lf 10000375941) (lf 10000375941)) (node (lf 130303739076749) (lf 950373882396278832) (lf 130303739076749) (lf 130303739076749)) (node (lf 9224371956932425629850) (lf 1071986466303623276) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3227925)) (node (node (lf 87420906365067) (lf 131949449314332) (lf 87420906365067) (lf 87420906365067)) (node (lf 17047216286) (lf 81373255860236) (lf 17047216286) (lf 17047216286)) (lf 15906676901) (lf 3440993)) (node (node (lf 3691241495) (lf 14227767354) (lf 3691241495) (lf 3691241495)) (node (lf 15906463885) (lf 97866467393556) (lf 15906463885) (lf 15906463885)) (lf 13503521126143666995278) (lf 123158389325852)) (node (node (lf 10773348923200854310916) (lf 116556286296118) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1990867) (lf 130852890460196) (lf 1990867) (lf 1990867)) (lf 8523800631) (lf 1135030264486920288))) (node (node (node (lf 13355835527) (lf 14227767324) (lf 13355835527) (lf 13355835527)) (node (lf 1369155863667154960) (lf 15839518828) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 1040479) (lf 8781713142954398154832) (lf 1040479) (lf 1040479)) (lf 3326245)) (node (node (lf 26939175854089) (lf 86865713987614) (lf 26939175854089) (lf 26939175854089)) (node (lf 117111478853765) (lf 93467883945996) (lf 117111478853765) (lf 117111478853765)) (lf 9076870068535266164902) (lf 3342703)) (node (node (lf 14563942537) (lf 116562057658446) (lf 14563942537) (lf 14563942537)) (node (lf 1062970472298741900) (lf 792724804620124198) (lf 1062970472298741900) (lf 1062970472298741900)) (lf 62129856913489) (lf 1335354)) (node (node (lf 15637733513) (lf 1080973869248479296) (lf 15637733513) (lf 15637733513)) (node (lf 974871) (lf 8707746001783609655338) (lf 974871) (lf 974871)) (lf 16980599019) (lf 1134986279256293392))) (node (node (node (lf 1646729) (lf 131948911968284) (lf 1646729) (lf 1646729)) (node (lf 64324987297813) (lf 792721504474628104) (lf 64324987297813) (lf 64324987297813)) (lf 1013431976714698912) (lf 3359031)) (node (node (lf 114910844559503) (lf 954849988058808350) (lf 114910844559503) (lf 114910844559503)) (node (lf 44535120437257) (lf 129751768203276) (lf 44535120437257) (lf 44535120437257)) (lf 16040960235) (lf 3391869)) (node (node (lf 1279072873654419468) (lf 4295409716) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1712209) (lf 104466222415934) (lf 1712209) (lf 1712209)) (lf 132507057660081) (lf 10939727924)) (node (node (lf 128654404575394) (lf 131949449314368) (lf 128654404575394) (lf 128654404575394)) (node (lf 8120967257) (lf 8560226095687728234544) (lf 8120967257) (lf 8120967257)) (lf 2089087) (lf 9664200720))))) (node (node (node (node (node (lf 90119) (lf 139647641436176) (lf 90119) (lf 90119)) (node (lf 26941055131685) (lf 7822347338732888768584) (lf 26941055131685) (lf 26941055131685)) (node (lf 15101272265) (lf 8781695110963702595632) (lf 15101272265) (lf 15101272265)) (lf 115457101795695841518534718)) (node (node (lf 9597722763) (lf 113254932627484) (lf 9597722763) (lf 9597722763)) (node (lf 11437260579116744491030) (lf 7231862342004387381256) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 106994141370981130044981282) (lf 3506491)) (node (node (lf 114909770817677) (lf 1144001175226941470) (lf 114909770817677) (lf 114909770817677)) (node (lf 99135164195684672269221896) (lf 792721504877281294) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 16040943819) (lf 3359103)) (node (node (lf 10551960982613777367054) (lf 4295442484) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 53331750412305) (lf 1062953976402378814) (lf 53331750412305) (lf 53331750412305)) (lf 1085498367650955440) (lf 123158389325878))) (node (node (node (lf 872488965) (lf 1080943082922835984) (lf 872488965) (lf 872488965)) (node (lf 130303739125925) (lf 116009483894820) (lf 130303739125925) (lf 130303739125925)) (node (lf 2056413) (lf 12752224318) (lf 2056413) (lf 2056413)) (lf 3293449)) (node (node (lf 9887652997285959254020) (lf 1144024264971190300) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 69823350956091) (lf 8781505937789120135176) (lf 69823350956091) (lf 69823350956091)) (lf 7047258181) (lf 3375445)) (node (node (lf 12013756563) (lf 16912449588) (lf 12013756563) (lf 12013756563)) (node (lf 8560262142083443769480) (lf 1062952875682791438) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 16980517101) (lf 107212987154460)) (node (node (lf 15100813457) (lf 139646432919606) (lf 15100813457) (lf 15100813457)) (node (lf 16175079633) (lf 96768029491236) (lf 16175079633) (lf 16175079633)) (lf 139104664576213) (lf 1080973874818842696))) (node (node (node (lf 13221798021) (lf 86869471903772) (lf 13221798021) (lf 13221798021)) (node (lf 8707709976289488486540) (lf 14161428530) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8389369941) (lf 107764890763326) (lf 8389369941) (lf 8389369941)) (lf 3522845)) (node (node (lf 113810124955787) (lf 10603626526) (lf 113810124955787) (lf 113810124955787)) (node (lf 175926223028272) (lf 6272631652368769122316) (lf 175926223028272) (lf 175926223028272)) (lf 7449944167) (lf 3195235)) (node (node (lf 10671546503) (lf 17046683706) (lf 10671546503) (lf 10671546503)) (node (lf 14832771213) (lf 134150351650836) (lf 14832771213) (lf 14832771213)) (lf 140203907735759) (lf 13087522846)) (node (node (lf 1026915284114751620) (lf 116553870213178) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 134704738771093) (lf 129753513033766) (lf 134704738771093) (lf 134704738771093)) (lf 1693419988264583272) (lf 138551552344184))) (node (node (node (lf 9740205138888510980100) (lf 17046683676) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16174686353) (lf 6493884492663606050824) (lf 16174686353) (lf 16174686353)) (node (lf 1826975) (lf 130857453863016) (lf 1826975) (lf 1826975)) (lf 3326247)) (node (node (lf 44533509398541) (lf 1008893184392478750) (lf 44533509398541) (lf 44533509398541)) (node (lf 5302198343) (lf 97865930522636) (lf 5302198343) (lf 5302198343)) (lf 132506789404873) (lf 3506545)) (node (node (lf 2080612379) (lf 138552693194836) (lf 2080612379) (lf 2080612379)) (node (lf 100948774286038799349235726) (lf 855777398426681386) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 62129722499121) (lf 13826023502)) (node (node (lf 1908901) (lf 1080977167783411776) (lf 1908901) (lf 1908901)) (node (lf 1777815) (lf 97868346441776) (lf 1777815) (lf 1777815)) (lf 1711436586065756252) (lf 711647909854298128)))) (node (node (node (node (lf 1204357) (lf 79169132609552) (lf 1204357) (lf 1204357)) (node (lf 59926403964965) (lf 9372081006510169096264) (lf 59926403964965) (lf 59926403964965)) (node (lf 761931) (lf 130853695766576) (lf 761931) (lf 761931)) (lf 1148555360443547838)) (node (node (lf 10403045515) (lf 8053538844) (lf 10403045515) (lf 10403045515)) (node (lf 67623924949035) (lf 7231916385199915925512) (lf 67623924949035) (lf 67623924949035)) (lf 1876163) (lf 3440961)) (node (node (lf 114910844559497) (lf 9298113863140357341214) (lf 114910844559497) (lf 114910844559497)) (node (lf 114912455614661) (lf 90169483231246) (lf 114912455614661) (lf 114912455614661)) (lf 9224444023324234301610) (lf 3473791)) (node (node (lf 105014166282395) (lf 116553870213172) (lf 105014166282395) (lf 105014166282395)) (node (lf 62127843385361) (lf 13959954512) (lf 62127843385361) (lf 62127843385361)) (lf 16443662515) (lf 109962102112320))) (node (node (node (lf 4630618117) (lf 9298059812248247402512) (lf 4630618117) (lf 4630618117)) (node (lf 97318390243469) (lf 14161313828) (lf 97318390243469) (lf 97318390243469)) (node (lf 1826971) (lf 1044949475376562256) (lf 1826971) (lf 1826971)) (lf 3244301)) (node (node (lf 9731940485) (lf 1144027563506122780) (lf 9731940485) (lf 9731940485)) (node (lf 34638576148511) (lf 129751499767816) (lf 34638576148511) (lf 34638576148511)) (lf 7852564517) (lf 3408215)) (node (node (lf 46732801187861) (lf 15033172022) (lf 46732801187861) (lf 46732801187861)) (node (lf 1925323) (lf 134149948997646) (lf 1925323) (lf 1925323)) (lf 139104127590573) (lf 13086654492)) (node (node (lf 352291) (lf 123151745286198) (lf 352291) (lf 352291)) (node (lf 123709085524113) (lf 1044938478649671716) (lf 123709085524113) (lf 123709085524113)) (lf 138554908754132) (lf 1008922877850550356))) (node (node (node (lf 2617319431) (lf 900814488306286620) (lf 2617319431) (lf 2617319431)) (node (lf 35737416605713) (lf 1728700) (lf 35737416605713) (lf 35737416605713)) (node (lf 1843421) (lf 130854635290686) (lf 1843421) (lf 1843421)) (lf 3473695)) (node (node (lf 927828394321764490) (lf 109961766567966) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 1614019) (lf 8707601870102859120652) (lf 1614019) (lf 1614019)) (lf 16577798375) (lf 3309929)) (node (node (lf 1319063) (lf 15033172032) (lf 1319063) (lf 1319063)) (node (lf 15906414733) (lf 801730904363253796) (lf 15906414733) (lf 15906414733)) (lf 1144046262788374734) (lf 1144021518340046878)) (node (node (lf 1368229) (lf 139646432968762) (lf 1368229) (lf 1368229)) (node (lf 9003002018649834406036) (lf 8707655929791062081578) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2056315) (lf 79168461307920))) (node (node (node (lf 9731907719) (lf 116553870114844) (lf 9731907719) (lf 9731907719)) (node (lf 12013813906) (lf 720654014831771656) (lf 12013813906) (lf 12013813906)) (node (lf 1585320401457348696) (lf 134156391448686) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3178801)) (node (node (lf 88520417992845) (lf 900806791725006878) (lf 88520417992845) (lf 88520417992845)) (node (lf 13490512007) (lf 1062952875548573708) (lf 13490512007) (lf 13490512007)) (lf 16175145189) (lf 3424633)) (node (node (lf 10671579275) (lf 138553498501216) (lf 10671579275) (lf 10671579275)) (node (lf 131405666967751) (lf 103365905481776) (lf 131405666967751) (lf 131405666967751)) (lf 132507192107241) (lf 1597560)) (node (node (lf 15637815433) (lf 116556286296128) (lf 15637815433) (lf 15637815433)) (node (lf 1630359) (lf 1062952877964492848) (lf 1630359) (lf 1630359)) (lf 139104664395965) (lf 9297870661063897497616)))) (node (node (node (node (lf 1335431) (lf 900799095143612432) (lf 1335431) (lf 1335431)) (node (lf 59926672416781) (lf 116011094343692) (lf 59926672416781) (lf 59926672416781)) (node (lf 679963) (lf 1098981675117740082) (lf 679963) (lf 679963)) (lf 3195139)) (node (node (lf 7453250302387237781643) (lf 116553870213148) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11585104751532957843482) (lf 96766150443016) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 1892547) (lf 3195205)) (node (node (lf 7674638247921714299016) (lf 11543248940) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 128107132035269) (lf 7674638246268285353998) (lf 128107132035269) (lf 128107132035269)) (lf 13429734148749317144620) (lf 13087408144)) (node (node (lf 8191075032088930599054) (lf 138546787123252) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 16174948559) (lf 16375873652) (lf 16174948559) (lf 16174948559)) (lf 2007157) (lf 123156241842240))) (node (node (node (lf 10000343173) (lf 10603446300) (lf 10000343173) (lf 10000343173)) (node (lf 130304007577741) (lf 116011094638640) (lf 130304007577741) (lf 130304007577741)) (node (lf 2056395) (lf 1062977068025610344) (lf 2056395) (lf 2056395)) (lf 3244303)) (node (node (lf 1171471) (lf 1080987063388209180) (lf 1171471) (lf 1171471)) (node (lf 1564830) (lf 846754804666581004) (lf 1564830) (lf 1564830)) (lf 15638241477) (lf 3318163)) (node (node (lf 116558232961156) (lf 17046683702) (lf 116558232961156) (lf 116558232961156)) (node (lf 14027415749) (lf 10738630676) (lf 14027415749) (lf 14027415749)) (lf 1957999) (lf 13086752796)) (node (node (lf 1466531) (lf 139646432968758) (lf 1466531) (lf 1466531)) (node (lf 696403) (lf 114360215797796) (lf 696403) (lf 696403)) (lf 2023543) (lf 1144030866671910996))) (node (node (node (lf 13355786375) (lf 524316) (lf 13355786375) (lf 13355786375)) (node (lf 1369129474381414416) (lf 15570985064) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 2072797) (lf 8707908152260916215888) (lf 2072797) (lf 2072797)) (lf 3195173)) (node (node (lf 9346855575561) (lf 138549069316126) (lf 9346855575561) (lf 9346855575561)) (node (lf 11953940559313576148996) (lf 6494019602851450667020) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 16040911015) (lf 3244397)) (node (node (lf 1220745) (lf 17046683712) (lf 1220745) (lf 1220745)) (node (lf 1062963874826322060) (lf 1098968479770247204) (lf 1062963874826322060) (lf 1062963874826322060)) (lf 62129856946281) (lf 107213927415852)) (node (node (lf 11879637129) (lf 116556286296122) (lf 11879637129) (lf 11879637129)) (node (lf 729111) (lf 1044938479052324906) (lf 729111) (lf 729111)) (lf 8255266875) (lf 1008885487810871312))) (node (node (node (lf 1187977) (lf 109955995058204) (lf 1187977) (lf 1187977)) (node (lf 29140480991253) (lf 81372987424776) (lf 29140480991253) (lf 29140480991253)) (lf 1013431976714764496) (lf 3391797)) (node (node (lf 114908697059465) (lf 1144001175226892318) (lf 114908697059465) (lf 114908697059465)) (node (lf 8486430125394151096454) (lf 107761535320076) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 7449976939) (lf 3187075)) (node (node (lf 1279072873654468628) (lf 16912449656) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 8191291231262545068174) (lf 103366039699506) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 132507191877809) (lf 10939269172)) (node (node (lf 10994736873683535806474) (lf 123153356161088) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 6510288981) (lf 7674728336952530599984) (lf 6510288981) (lf 6510288981)) (lf 1139548160517701820) (lf 9664102416)))) (node (node (node (node (lf 1597579) (lf 1143993478645497872) (lf 1597579) (lf 1597579)) (node (lf 97318390292621) (lf 1004417075643023374) (lf 97318390292621) (lf 97318390292621)) (node (lf 104576584825608356753915930) (lf 129754318340146) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3350935)) (node (node (lf 80999653353768227677749252) (lf 139646432968732) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16912982188) (lf 936852085713534984) (lf 16912982188) (lf 16912982188)) (lf 1990851) (lf 3424585)) (node (node (lf 1204243) (lf 13825065012) (lf 1204243) (lf 1204243)) (node (lf 8560262142083443769540) (lf 97866064740366) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 16980484331) (lf 900827137522073616)) (node (node (lf 8191210140077751713934) (lf 4295442486) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 132505178595473) (lf 8707628904894762926116) (lf 132505178595473) (lf 132505178595473)) (lf 68727597867061) (lf 10939727936))) (node (node (node (lf 11074117765) (lf 900806791724777500) (lf 11074117765) (lf 11074117765)) (node (lf 130304812884109) (lf 1044951123838697520) (lf 130304812884109) (lf 130304812884109)) (node (lf 1810525) (lf 15839232108) (lf 1810525) (lf 1810525)) (lf 3375389)) (node (node (lf 113809185431691) (lf 1144046255204073500) (lf 113809185431691) (lf 113809185431691)) (node (lf 17047216286) (lf 738678309214519308) (lf 17047216286) (lf 17047216286)) (lf 16443547845) (lf 3473761)) (node (node (lf 1237139) (lf 15033172026) (lf 1237139) (lf 1237139)) (node (lf 14832771269) (lf 12617678868) (lf 14832771269) (lf 14832771269)) (lf 140203907735787) (lf 131954482479132)) (node (node (lf 10773348927598900822020) (lf 1144030862041055286) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1728659) (lf 134151425392676) (lf 1728659) (lf 1728659)) (lf 17114783987) (lf 1144037463741677664))) (node (node (node (lf 13356032135) (lf 15033171996) (lf 13356032135) (lf 13356032135)) (node (lf 11216124835161333661712) (lf 16376291444) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 778271) (lf 129756331606096) (lf 778271) (lf 778271)) (lf 3162407)) (node (node (lf 44531361898505) (lf 86869472083998) (lf 44531361898505) (lf 44531361898505)) (node (lf 15369674949) (lf 846773496364531724) (lf 15369674949) (lf 15369674949)) (lf 1908841) (lf 3375473)) (node (node (lf 1777825) (lf 138552290541646) (lf 1777825) (lf 1777825)) (node (lf 1695823) (lf 103365234393126) (lf 1695823) (lf 1695823)) (lf 62129856913457) (lf 1597498)) (node (node (lf 1450149) (lf 109959216431168) (lf 1450149) (lf 1450149)) (node (lf 103367511432038938879508502) (lf 127554758180906) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 17114816755) (lf 1143993478645252112))) (node (node (node (lf 1138699) (lf 8053506076) (lf 1138699) (lf 1138699)) (node (lf 1387137825643986964) (lf 103364831543304) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 1013431976446263456) (lf 3408183)) (node (node (lf 88520417976457) (lf 1008893184392560670) (lf 88520417976457) (lf 88520417976457)) (node (lf 57730333745221) (lf 130851279847436) (lf 57730333745221) (lf 57730333745221)) (lf 16846266603) (lf 3416479)) (node (node (lf 1302559) (lf 113254932594740) (lf 1302559) (lf 1302559)) (node (lf 53331750412361) (lf 127555966599272) (lf 53331750412361) (lf 53331750412361)) (lf 1085498367919587536) (lf 13087211572)) (node (node (lf 1053936882281627786) (lf 1135039055815114816) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8120901705) (lf 8707800048277673082928) (lf 8120901705) (lf 8120901705)) (lf 14093884496544902529118) (lf 116557896908816))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 79169132593168) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941055131661) (lf 9371873840927309676616) (lf 26941055131661) (lf 26941055131661)) (node (lf 1843417) (lf 127555160834096) (lf 1843417) (lf 1843417)) (lf 140204578824383)) (node (node (lf 10403029131) (lf 116553870163996) (lf 10403029131) (lf 10403029131)) (node (lf 11437512784544503578662) (lf 90169080578056) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 1892581) (lf 3350935)) (node (node (lf 114910844559501) (lf 9298059819944828796958) (lf 114910844559501) (lf 114910844559501)) (node (lf 99135754491495030974873608) (lf 855771899660582926) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (lf 16040943787) (lf 3383707)) (node (node (lf 86441664369572064459407374) (lf 131948912001076) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 62127843434513) (lf 12751994942) (lf 62127843434513) (lf 62127843434513)) (lf 1085497268139327664) (lf 13087211574))) (node (node (node (lf 2483101701) (lf 79172890787856) (lf 2483101701) (lf 2483101701)) (node (lf 103915460059277) (lf 116010423418930) (lf 103915460059277) (lf 103915460059277)) (node (lf 1810587) (lf 936856487249707076) (lf 1810587) (lf 1810587)) (lf 3326217)) (node (node (lf 9887652997286160605188) (lf 954876376337989660) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 35738356211743) (lf 104462731952136) (lf 35738356211743) (lf 35738356211743)) (lf 7047258149) (lf 3391829)) (node (node (lf 7748434236364146507923) (lf 475190) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8560262142083443753096) (lf 12617629710) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 139104396091565) (lf 107213926793244)) (node (node (lf 123156108132496) (lf 109955995140150) (lf 123156108132496) (lf 123156108132496)) (node (lf 15101206673) (lf 97867541135396) (lf 15101206673) (lf 15101206673)) (lf 139104664461525) (lf 109964249989192))) (node (node (node (lf 7231862348606289805445) (lf 1134993975837704220) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8707709974640019669132) (lf 14966734898) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6241820701) (lf 114361960628286) (lf 6241820701) (lf 6241820701)) (lf 3359007)) (node (node (lf 113810124955783) (lf 10603642910) (lf 113810124955783) (lf 113810124955783)) (node (lf 175926223028272) (lf 6493992581253686394892) (lf 175926223028272) (lf 175926223028272)) (lf 7047274535) (lf 3309923)) (node (node (lf 10805764245) (lf 13422362688) (lf 10805764245) (lf 10805764245)) (node (lf 15906513037) (lf 747687708834709540) (lf 15906513037) (lf 15906513037)) (lf 9372026984762366017742) (lf 954870333990141982)) (node (node (lf 1324114368157466630) (lf 123151745286202) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 134704470204565) (lf 846773498377797674) (lf 134704470204565) (lf 134704470204565)) (lf 1693419988264583256) (lf 139651063988344))) (node (node (node (lf 9740205138888510980100) (lf 3624304668) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 131953275011216) (lf 846753704886501384) (lf 131953275011216) (lf 131953275011216)) (node (lf 1843297) (lf 134155988795496) (lf 1843297) (lf 1843297)) (lf 3162411)) (node (node (lf 44533509398537) (lf 86869472100382) (lf 44533509398537) (lf 44533509398537)) (node (lf 4899528711) (lf 882808890453426188) (lf 4899528711) (lf 4899528711)) (lf 16175145191) (lf 3252619)) (node (node (lf 3959660571) (lf 139652204838996) (lf 3959660571) (lf 3959660571)) (node (lf 100949364644900102929465358) (lf 882798996190953514) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 62129454063665) (lf 14228676692)) (node (node (lf 15637717129) (lf 113257751363648) (lf 15637717129) (lf 15637717129)) (node (lf 1728711) (lf 882808892869345328) (lf 1728711) (lf 1728711)) (lf 1711436586065690716) (lf 711647910256951312)))) (node (node (node (node (lf 1597573) (lf 1008885487811084304) (lf 1597573) (lf 1597573)) (node (lf 59926403964941) (lf 8855392031758801862734) (lf 59926403964941) (lf 59926403964941)) (node (lf 1007709) (lf 134152230699056) (lf 1007709) (lf 1007709)) (lf 1148555359906676926)) (node (node (lf 11476787339) (lf 139646432919580) (lf 11476787339) (lf 11476787339)) (node (lf 11584834533905444192282) (lf 7674638242969750470664) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 1876131) (lf 3506497)) (node (node (lf 114910844690577) (lf 1080950780041494558) (lf 114910844690577) (lf 114910844690577)) (node (lf 128106595147973) (lf 846767998940528654) (lf 128106595147973) (lf 128106595147973)) (lf 1941613) (lf 3506559)) (node (node (lf 105014166282383) (lf 123151745286196) (lf 105014166282383) (lf 105014166282383)) (node (lf 62128917192721) (lf 15570567272) (lf 62128917192721) (lf 62128917192721)) (lf 16577880243) (lf 109955995164736))) (node (node (node (lf 2483200005) (lf 9371846788543219826704) (lf 2483200005) (lf 2483200005)) (node (lf 130304007577765) (lf 14966620196) (lf 130304007577765) (lf 130304007577765)) (node (lf 1728715) (lf 1062963873886077008) (lf 1728715) (lf 1728715)) (lf 3293453)) (node (node (lf 11611021453) (lf 1008922871206674460) (lf 11611021453) (lf 11611021453)) (node (lf 69823216705591) (lf 130851011411976) (lf 69823216705591) (lf 69823216705591)) (lf 6778560549) (lf 3424599)) (node (node (lf 10182981059645083369476) (lf 16107044918) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1663115) (lf 738678309751390228) (lf 1663115) (lf 1663115)) (lf 15906676909) (lf 10939187228)) (node (node (lf 1351843) (lf 131948912050230) (lf 1351843) (lf 1351843)) (node (lf 132505178546321) (lf 1062952877159186468) (lf 132505178546321) (lf 132505178546321)) (lf 134706416615636) (lf 1080980471888609364))) (node (node (node (lf 2617368583) (lf 426012) (lf 2617368583) (lf 2617368583)) (node (lf 62126769446957) (lf 1827004) (lf 62126769446957) (lf 62126769446957)) (node (lf 16980386013) (lf 134153170223166) (lf 16980386013) (lf 16980386013)) (lf 3490079)) (node (node (lf 927828394321764486) (lf 116558836432926) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1630403) (lf 90169349013516) (lf 1630403) (lf 1630403)) (lf 15638257863) (lf 3342697)) (node (node (lf 1237129) (lf 16107044928) (lf 1237129) (lf 1237129)) (node (lf 15906611341) (lf 103365100175396) (lf 15906611341) (lf 15906611341)) (lf 1144046262788341966) (lf 13087637548)) (node (node (lf 11208532105) (lf 927851479636181050) (lf 11208532105) (lf 11208532105)) (node (lf 9003002017000365523092) (lf 96768432144426) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 8523849851) (lf 79168729743376))) (node (node (node (lf 1122439) (lf 8053489692) (lf 1122439) (lf 1122439)) (node (lf 16241811618) (lf 6493893499862860808200) (lf 16241811618) (lf 16241811618)) (lf 1585320401457348688) (lf 3211569)) (node (node (lf 97316511015053) (lf 954849988058759198) (lf 97316511015053) (lf 97316511015053)) (node (lf 15503843527) (lf 1071960074803331084) (lf 15503843527) (lf 15503843527)) (lf 15638241481) (lf 3449251)) (node (node (lf 86871821664394) (lf 139653010145376) (lf 86871821664394) (lf 86871821664394)) (node (lf 131405666967695) (lf 882802294725836848) (lf 131405666967695) (lf 131405666967695)) (lf 132507192107217) (lf 16912769148)) (node (node (lf 1908873) (lf 1135023662652096576) (lf 1908873) (lf 1908873)) (node (lf 2023575) (lf 1071960077219250224) (lf 2023575) (lf 2023575)) (lf 1139548161054703836) (lf 9371657637358869921808)))) (node (node (node (node (lf 1597575) (lf 927820693310488592) (lf 1597575) (lf 1597575)) (node (lf 59926403915789) (lf 122608164110348) (lf 59926403915789) (lf 59926403915789)) (node (lf 1007691) (lf 12617924658) (lf 1007691) (lf 1007691)) (lf 3227907)) (node (node (lf 1155085) (lf 123151745286172) (lf 1155085) (lf 1155085)) (node (lf 1548460) (lf 846774595607740424) (lf 1548460) (lf 1548460)) (lf 1990891) (lf 3227973)) (node (node (lf 7674638256168252850316) (lf 442420) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 114912455598217) (lf 8560081961807954444302) (lf 114912455598217) (lf 114912455598217)) (lf 13429788191944845590572) (lf 107212047826960)) (node (node (lf 8191210140627843104918) (lf 139646432968756) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14027448465) (lf 846768000416923684) (lf 14027448465) (lf 14027448465)) (lf 68727597867123) (lf 131952334995520))) (node (node (node (lf 11074084997) (lf 86865042718748) (lf 11074084997) (lf 11074084997)) (node (lf 103915460010125) (lf 122608164405296) (lf 103915460010125) (lf 103915460010125)) (node (lf 1663131) (lf 1071984267280367720) (lf 1663131) (lf 1663131)) (lf 3293455)) (node (node (lf 43432789811215) (lf 123153356161052) (lf 43432789811215) (lf 43432789811215)) (node (lf 2080959) (lf 7674485122781442850828) (lf 2080959) (lf 2080959)) (lf 15638241445) (lf 3375457)) (node (node (lf 1237015) (lf 524346) (lf 1237015) (lf 1237015)) (node (lf 15906463941) (lf 90169885884436) (lf 15906463941) (lf 15906463941)) (lf 69826572574799) (lf 116559171977244)) (node (node (lf 1351717) (lf 1144024264971190326) (lf 1351717) (lf 1351717)) (node (lf 1745107) (lf 127554355527716) (lf 1745107) (lf 1745107)) (lf 8523817079) (lf 1080987068958376032))) (node (node (node (lf 10134610055) (lf 13422362652) (lf 10134610055) (lf 10134610055)) (node (lf 1369155863667154988) (lf 1099008065611399276) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 794719) (lf 8781695128555888640080) (lf 794719) (lf 794719)) (lf 3227941)) (node (node (lf 26939175854093) (lf 86865042898974) (lf 26939175854093) (lf 26939175854093)) (node (lf 11953940565910645915652) (lf 846770197829599244) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 16577781927) (lf 3309933)) (node (node (lf 1777813) (lf 123158724870216) (lf 1777813) (lf 1777813)) (node (lf 1062970472298791052) (lf 11007164452) (lf 1062970472298791052) (lf 1062970472298791052)) (lf 62129856946257) (lf 1335350)) (node (node (lf 15637815463) (lf 927851479636181056) (lf 15637815463) (lf 15637815463)) (node (lf 974919) (lf 1062952877561839658) (lf 974919) (lf 974919)) (lf 17114833147) (lf 1080943082922541072))) (node (node (node (lf 13490069641) (lf 116553870131228) (lf 13490069641) (lf 13490069641)) (node (lf 64324987412517) (lf 738678308946083848) (lf 64324987412517) (lf 64324987412517)) (lf 8302034753247350751392) (lf 3424565)) (node (node (lf 97317584773263) (lf 900806791725056030) (lf 97317584773263) (lf 97317584773263)) (node (lf 1646665) (lf 114358605185036) (lf 1646665) (lf 1646665)) (lf 7315742763) (lf 3219847)) (node (node (lf 1279072873654468620) (lf 17046683768) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 8781650092566125297806) (lf 1098976176351641650) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 132507057856721) (lf 116561319460916)) (node (node (lf 90068884532266470469812234) (lf 1135030259721961536) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8120901717) (lf 8560172052492199690288) (lf 8120901717) (lf 8120901717)) (lf 9335178535360133824700) (lf 9664118800)))) (node (node (node (node (lf 1335443) (lf 900799095143661584) (lf 1335443) (lf 1335443)) (node (lf 130304007577771) (lf 14161133582) (lf 130304007577771) (lf 130304007577771)) (node (lf 1827037) (lf 130853829984306) (lf 1827037) (lf 1827037)) (lf 3178761)) (node (node (lf 9887580933094851559428) (lf 927851479636181020) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1564735) (lf 1044938476770623496) (lf 1564735) (lf 1564735)) (lf 1990819) (lf 3359055)) (node (node (lf 3422724115) (lf 14227767348) (lf 3422724115) (lf 3422724115)) (node (lf 7969930299079227113608) (lf 882808890587643918) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 139104127639725) (lf 1008913528579162128)) (node (node (lf 10805829777) (lf 109955995090998) (lf 10805829777) (lf 10805829777)) (node (lf 15101206729) (lf 93469494558756) (lf 15101206729) (lf 15101206729)) (lf 66528306044981) (lf 13087211584))) (node (node (node (lf 13221601413) (lf 927828389891653660) (lf 13221601413) (lf 13221601413)) (node (lf 6936768500368374268044) (lf 1044957720908464176) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6510321749) (lf 15973449838) (lf 6510321749) (lf 6510321749)) (lf 3391773)) (node (node (lf 87420906365063) (lf 138546787581980) (lf 87420906365063) (lf 87420906365063)) (node (lf 175926223028272) (lf 792721504743063564) (lf 175926223028272) (lf 175926223028272)) (lf 16443547813) (lf 3490145)) (node (node (lf 1302679) (lf 16107044922) (lf 1302679) (lf 1302679)) (node (lf 15906513093) (lf 104463537258516) (lf 15906513093) (lf 15906513093)) (lf 132507192090831) (lf 13087211548)) (node (node (lf 88255274414894044026257412) (lf 1144037459110920246) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1744981) (lf 8707655927592038826022) (lf 1744981) (lf 1744981)) (lf 17114783975) (lf 131954482544752))) (node (node (node (lf 7305658333200028598407) (lf 16107044892) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11879686289) (lf 16376389748) (lf 11879686289) (lf 11879686289)) (node (lf 1843423) (lf 130855843250256) (lf 1843423) (lf 1843423)) (lf 3211559)) (node (node (lf 44533509398543) (lf 86865311350814) (lf 44533509398543) (lf 44533509398543)) (node (lf 14295801989) (lf 7674638245168773726220) (lf 14295801989) (lf 14295801989)) (lf 66528037642313) (lf 3441009)) (node (node (lf 1777801) (lf 123159530176596) (lf 1777801) (lf 1777801)) (node (lf 61028331806735) (lf 11141382182) (lf 61028331806735) (lf 61028331806735)) (lf 62129856716849) (lf 1335360)) (node (node (lf 11879620745) (lf 1135017065582231616) (lf 11879620745) (lf 11879620745)) (node (lf 1777875) (lf 129753781469226) (lf 1777875) (lf 1777875)) (lf 17114816747) (lf 86871082516496))) (node (node (node (lf 1006739467) (lf 139646432886812) (lf 1006739467) (lf 1006739467)) (node (lf 1387172460461703188) (lf 855771899257929736) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 843877) (lf 3506487)) (node (node (lf 97316510998665) (lf 1080950779504230430) (lf 97316510998665) (lf 97316510998665)) (node (lf 57729259970569) (lf 134149814779916) (lf 57729259970569) (lf 57729259970569)) (lf 15906726091) (lf 3441021)) (node (node (lf 10551960965571011592206) (lf 116553870131252) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 62127843434569) (lf 129754989854828) (lf 62127843434569) (lf 62127843434569)) (lf 1085498367919587504) (lf 138551552344116)) (node (node (lf 1053936882281627786) (lf 138546787582016) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 15101272277) (lf 8781587024572645507120) (lf 15101272277) (lf 15101272277)) (lf 14093884496544902398014) (lf 131951059927056))))) (node (node (node (node (node (lf 1106053) (lf 1080943082922737680) (lf 1106053) (lf 1106053)) (node (lf 59926672416811) (lf 8265096218100487585864) (lf 59926672416811) (lf 59926672416811)) (node (lf 1777865) (lf 8781713125362212110384) (lf 1777865) (lf 1777865)) (lf 140204310388927)) (node (node (lf 11476770955) (lf 123151745237020) (lf 11476770955) (lf 11476770955)) (node (lf 11437512784544503578646) (lf 846770197561163784) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 1925349) (lf 3375425)) (node (node (lf 97317584773257) (lf 9371846796239801221150) (lf 97317584773257) (lf 97317584773257)) (node (lf 99135754527527676485877768) (lf 10738581518) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 16846250155) (lf 3408255)) (node (node (lf 88521357615255) (lf 109955995140148) (lf 88521357615255) (lf 88521357615255)) (node (lf 62128917192777) (lf 13154648132) (lf 62128917192777) (lf 62128917192777)) (lf 16577896691) (lf 138551552344118))) (node (node (node (lf 4630585349) (lf 1134986279256588304) (lf 4630585349) (lf 4630585349)) (node (lf 130303739125901) (lf 1826976) (lf 130303739125901) (lf 130303739125901)) (node (lf 1827019) (lf 1044942878306795588) (lf 1827019) (lf 1827019)) (lf 3178765)) (node (node (lf 9731940491) (lf 1008919572671741980) (lf 9731940491) (lf 9731940491)) (node (lf 69823350956087) (lf 114358336749576) (lf 69823350956087) (lf 69823350956087)) (lf 7315693637) (lf 3424597)) (node (node (lf 1220629) (lf 524342) (lf 1220629) (lf 1220629)) (node (lf 1663051) (lf 127552879132686) (lf 1663051) (lf 1663051)) (lf 16175177901) (lf 1335324)) (node (node (lf 303139) (lf 113254932676662) (lf 303139) (lf 303139)) (node (lf 16174948497) (lf 882808892064038948) (lf 16174948497) (lf 16174948497)) (lf 1135041812513980628) (lf 1135017070347386952))) (node (node (node (lf 1105927) (lf 1144001175226662940) (lf 1105927) (lf 1105927)) (node (lf 8707709976289488437388) (lf 116012436914256) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8389369885) (lf 8781695118660283990078) (lf 8389369885) (lf 8389369885)) (lf 3408159)) (node (node (lf 711647915559436422) (lf 10603675678) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 21475369008) (lf 846766899294666764) (lf 21475369008) (lf 21475369008)) (lf 7449927719) (lf 3211625)) (node (node (lf 1237141) (lf 13825065024) (lf 1237141) (lf 1237141)) (node (lf 15906611397) (lf 765702107344224292) (lf 15906611397) (lf 15906611397)) (lf 1144046262788374758) (lf 1080971123556745246)) (node (node (lf 126455045701766) (lf 131948912050234) (lf 126455045701766) (lf 126455045701766)) (node (lf 9003002018649834406084) (lf 7231916403891613597738) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1693419988264484952) (lf 711647907975233552))) (node (node (node (lf 1188989884648439812) (lf 4295393308) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1466419) (lf 7231754255613330292744) (lf 1466419) (lf 1466419)) (node (lf 12986944728738600517712) (lf 130857722298476) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3195179)) (node (node (lf 10035389090457605734408) (lf 1144001175226859550) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 13893181639) (lf 936852085981970444) (lf 13893181639) (lf 13893181639)) (lf 15638257865) (lf 3375481)) (node (node (lf 3959676955) (lf 131956428636256) (lf 3959676955) (lf 3959676955)) (node (lf 100949364644900102929432590) (lf 1044928582776586282) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 13577312605488242360368) (lf 15033983072)) (node (node (lf 1450121) (lf 1008922871206674496) (lf 1450121) (lf 1450121)) (node (lf 2023635) (lf 936852088397889584) (lf 2023635) (lf 2023635)) (lf 139105067245757) (lf 7379409277394614468624)))) (node (node (node (node (lf 1138823) (lf 1143993478645465104) (lf 1138823) (lf 1138823)) (node (lf 26941055082509) (lf 1098994316682887176) (lf 26941055082509) (lf 26941055082509)) (node (lf 761883) (lf 855787295239290930) (lf 761883) (lf 761883)) (lf 1148553160883421374)) (node (node (lf 11476885643) (lf 109955995140124) (lf 11476885643) (lf 11476885643)) (node (lf 11585104751532957909034) (lf 8560081958509419560968) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 1925351) (lf 3522881)) (node (node (lf 6493974569610265067656) (lf 1134993975838441502) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 110514274869385) (lf 846770197963816974) (lf 110514274869385) (lf 110514274869385)) (lf 68727060930605) (lf 3539327)) (node (node (lf 105014032031887) (lf 131948912050228) (lf 105014032031887) (lf 105014032031887)) (node (lf 14027448521) (lf 15839002732) (lf 14027448521) (lf 14027448521)) (lf 16846315699) (lf 109964249595968))) (node (node (node (lf 4630814725) (lf 1008885489422041104) (lf 4630814725) (lf 4630814725)) (node (lf 103915728511117) (lf 122608164356138) (lf 103915728511117) (lf 103915728511117)) (node (lf 2056403) (lf 1071971073140834384) (lf 2056403) (lf 2056403)) (lf 3326221)) (node (node (lf 11610988677) (lf 1080980466318344220) (lf 11610988677) (lf 11610988677)) (node (lf 69823216705567) (lf 720654015100207116) (lf 69823216705567) (lf 69823216705567)) (lf 15906709733) (lf 3490135)) (node (node (lf 14295408787) (lf 983094) (lf 14295408787) (lf 14295408787)) (node (lf 15772278987) (lf 801728704534691860) (lf 15772278987) (lf 15772278987)) (lf 16980484269) (lf 13086670876)) (node (node (lf 1368227) (lf 8053588022) (lf 1368227) (lf 1368227)) (node (lf 132506252353681) (lf 12617809956) (lf 132506252353681) (lf 132506252353681)) (lf 1135041812513980628) (lf 116561319755860))) (node (node (node (lf 9597689991) (lf 442396) (lf 9597689991) (lf 9597689991)) (node (lf 62125695672337) (lf 14161526846) (lf 62125695672337) (lf 62125695672337)) (node (lf 1810645) (lf 129755526299716) (lf 1810645) (lf 1810645)) (lf 3522847)) (node (node (lf 927828394254614662) (lf 131951999451166) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1663171) (lf 846767998806310924) (lf 1663171) (lf 1663171)) (lf 16577847527) (lf 3178861)) (node (node (lf 10805747849) (lf 983104) (lf 10805747849) (lf 10805747849)) (node (lf 1062970472298791108) (lf 855774099891798052) (lf 1062970472298791108) (lf 1062970472298791108)) (lf 1144045712696983758) (lf 107213926875180)) (node (node (lf 15637733541) (lf 1080973869248479290) (lf 15637733541) (lf 15637733541)) (node (lf 729159) (lf 882808892466692138) (lf 729159) (lf 729159)) (lf 8389615675) (lf 79169132396560))) (node (node (node (lf 13490004103) (lf 3892756508) (lf 13490004103) (lf 13490004103)) (node (lf 133052920774802) (lf 846754804398145544) (lf 133052920774802) (lf 133052920774802)) (lf 1585320401457315920) (lf 3244337)) (node (node (lf 114908697059469) (lf 1080950779504181278) (lf 114908697059469) (lf 114908697059469)) (node (lf 13893165191) (lf 12617613324) (lf 13893165191) (lf 13893165191)) (lf 16175145161) (lf 3506553)) (node (node (lf 1279038238836817932) (lf 16107110512) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 131405532684431) (lf 1044931881311469616) (lf 131405532684431) (lf 131405532684431)) (lf 132507192107185) (lf 16913031292)) (node (node (lf 1044931881714614408) (lf 1144030862041055296) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 9076798002143725928598) (lf 12617908272) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 1139548161054703804) (lf 7600833256674315042832)))) (node (node (node (node (lf 1204363) (lf 1080943082922786832) (lf 1204363) (lf 1204363)) (node (lf 97318390292645) (lf 1098994316951322636) (lf 97318390292645) (lf 97318390292645)) (node (lf 614427) (lf 104465550524466) (lf 614427) (lf 614427)) (lf 3252619)) (node (node (lf 15944059559941) (lf 131948912050204) (lf 15944059559941) (lf 15944059559941)) (node (lf 2064573) (lf 97865662087176) (lf 2064573) (lf 2064573)) (lf 1925315) (lf 3293509)) (node (node (lf 7674638256168252850312) (lf 475188) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 128107668906181) (lf 96766553096206) (lf 128107668906181) (lf 128107668906181)) (lf 139104396091627) (lf 89619861864464)) (node (node (lf 8191210140627843104910) (lf 1080973869248479284) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 123709085573321) (lf 6494019616045590200356) (lf 123709085573321) (lf 123709085573321)) (lf 66528306159669) (lf 131948912074816))) (node (node (node (lf 13221568645) (lf 86865311154204) (lf 13221568645) (lf 13221568645)) (node (lf 130304812884133) (lf 950367285326413872) (lf 130304812884133) (lf 130304812884133)) (node (lf 2056347) (lf 15570796648) (lf 2056347) (lf 2056347)) (lf 3490065)) (node (node (lf 9961593089371192508422) (lf 1144037459110920220) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 17047216286) (lf 78074720927756) (lf 17047216286) (lf 17047216286)) (lf 15906676933) (lf 3408225)) (node (node (lf 3691175955) (lf 13422362682) (lf 3691175955) (lf 3691175955)) (node (lf 13624713357) (lf 96766955749396) (lf 13624713357) (lf 13624713357)) (lf 13503584177088541573222) (lf 116561319460892)) (node (node (lf 10773132750418740527108) (lf 1008922871206674486) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1728707) (lf 129753378816036) (lf 1728707) (lf 1728707)) (lf 8121147447) (lf 123158389522528))) (node (node (node (lf 11208351879) (lf 13825064988) (lf 11208351879) (lf 11208351879)) (node (lf 1369155862660481040) (lf 15839420524) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 778319) (lf 127557308317776) (lf 778319) (lf 778319)) (lf 3309861)) (node (node (lf 44531361898509) (lf 86865311334430) (lf 44531361898509) (lf 44531361898509)) (node (lf 14295834821) (lf 8707628891700623392780) (lf 14295834821) (lf 14295834821)) (lf 15503777959) (lf 3342701)) (node (node (lf 1319049) (lf 139651399532616) (lf 1319049) (lf 1319049)) (node (lf 1062970471896088716) (lf 765703206855852070) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 62129856946225) (lf 1597494)) (node (node (lf 1908903) (lf 1008916274136809536) (lf 1908903) (lf 1908903)) (node (lf 581655) (lf 12617859114) (lf 581655) (lf 581655)) (lf 16980599027) (lf 79172890492944))) (node (node (node (lf 13490069641) (lf 123151745204252) (lf 13490069641) (lf 13490069641)) (node (lf 64324987412501) (lf 765699906710355976) (lf 64324987412501) (lf 64324987412501)) (lf 1013431976714764448) (lf 3522869)) (node (node (lf 114909770817679) (lf 927828389891932190) (lf 114909770817679) (lf 114909770817679)) (node (lf 57729796874309) (lf 127552744914956) (lf 57729796874309) (lf 57729796874309)) (lf 7449960491) (lf 3375485)) (node (node (lf 10478164980977407000588) (lf 3892756532) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8781650092566125265038) (lf 11946688562) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 132507057856689) (lf 123158389325876)) (node (node (lf 94569476931722) (lf 1144037459110920256) (lf 94569476931722) (lf 94569476931722)) (node (lf 6510288969) (lf 8707746005082144538672) (lf 6510288969) (lf 6510288969)) (lf 1139544861982818492) (lf 9664151568)))) (node (node (node (node (lf 1597587) (lf 927820693310537744) (lf 1597587) (lf 1597587)) (node (lf 103915460059301) (lf 116009215361044) (lf 103915460059301) (lf 103915460059301)) (node (lf 1810643) (lf 134152364916786) (lf 1810643) (lf 1810643)) (lf 3211529)) (node (node (lf 9887652990688889487364) (lf 954873077803057180) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 35738356244535) (lf 1071960074534895624) (lf 35738356244535) (lf 35738356244535)) (lf 8929278100447367282850) (lf 3440975)) (node (node (lf 10403094675) (lf 15033172020) (lf 10403094675) (lf 10403094675)) (node (lf 8560226109437932765320) (lf 936852086116188174) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 15906726061) (lf 107212048367632)) (node (node (lf 15100813471) (lf 123151745237046) (lf 15100813471) (lf 15100813471)) (node (lf 16174948553) (lf 846773497975144484) (lf 16174948553) (lf 16174948553)) (lf 66528305913909) (lf 954873085252239432))) (node (node (node (lf 11074183301) (lf 954849988058529820) (lf 11074183301) (lf 11074183301)) (node (lf 8707709976289488486564) (lf 14161412144) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8389402717) (lf 16376103028) (lf 8389402717) (lf 8389402717)) (lf 3440925)) (node (node (lf 113809185431687) (lf 139646433427484) (lf 113809185431687) (lf 113809185431687)) (node (lf 175926223028272) (lf 103364831576076) (lf 175926223028272) (lf 175926223028272)) (lf 15369543845) (lf 3514795)) (node (node (lf 1237127) (lf 983098) (lf 1237127) (lf 1237127)) (node (lf 14027366541) (lf 114359142055956) (lf 14027366541) (lf 14027366541)) (lf 140203907735783) (lf 138551552344092)) (node (node (lf 11611185285) (lf 109955995140154) (lf 11611185285) (lf 11611185285)) (node (lf 102762974726248130400632900) (lf 882808892198256678) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 139654554599654) (lf 1135039060579942512))) (node (node (node (lf 1122313) (lf 983068) (lf 1122313) (lf 1122313)) (node (lf 16174686381) (lf 5239505895649074839560) (lf 16174686381) (lf 16174686381)) (node (lf 1827023) (lf 8781713156148537688168) (lf 1827023) (lf 1827023)) (lf 3227943)) (node (node (lf 26939175837705) (lf 86865714003998) (lf 26939175837705) (lf 26939175837705)) (node (lf 8412670170696942895236) (lf 8707655913298387664908) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 13282196226605860044900) (lf 3457393)) (node (node (lf 972865490509791368) (lf 131955623329876) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 61028197556239) (lf 792727003643379754) (lf 61028197556239) (lf 61028197556239)) (lf 62129722695761) (lf 1597504)) (node (node (lf 15637815461) (lf 1144024264971190336) (lf 15637815461) (lf 15637815461)) (node (lf 1777863) (lf 130853293113386) (lf 1777863) (lf 1777863)) (lf 1144052860663513322) (lf 711647909451644944))) (node (node (node (lf 2885787659) (lf 4295442460) (lf 2885787659) (lf 2885787659)) (node (lf 1387172460461588500) (lf 10738532360) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 876645) (lf 3359035)) (node (node (lf 114908697043081) (lf 86869472182302) (lf 114908697043081) (lf 114908697043081)) (node (lf 57729796874249) (lf 81373390077966) (lf 57729796874249) (lf 57729796874249)) (lf 15906726059) (lf 3506557)) (node (node (lf 10551960982613777399830) (lf 123151745204276) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 44535523123217) (lf 134153036365940) (lf 44535523123217) (lf 44535523123217)) (lf 8892402629997261095088) (lf 10939269174)) (node (node (lf 128654337392778) (lf 139646433427520) (lf 128654337392778) (lf 128654337392778)) (node (lf 14564368585) (lf 114361021104176) (lf 14564368585) (lf 14564368585)) (lf 14093884496544365527102) (lf 9664659472))))))
set_option maxRecDepth 524288 in
private def p20482 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x32ba698c12b1a61244669089109ba704ac0b94dd184ee05ca30cc0050d661862660c1b119810f2e1da84510795373e093817298df116c1588c6e9b9b0fac0af469d8e0a1a726e5c031016137262268dc788ba067c202847699a706c46694dc5883210340b94dc387660fd4095859f088a0f021e3c3b5078d345e1da8d169b771a3c16346e188aa36ea36fc6e10dbd370622985230bd936fe22985ec9b7b114c2f946bd8d7a1afc34682c69b7735546c74d1f88b6347a6dcc0d302e936a62e286f99b521be26dbcd3d0d1136d61578c9188b232426d9cd990b89351622c8d449b63166c6964daf865210e26d6c43506ad34961fc8c710b3e34926d5c12b088a167c6984da98df61ba26d3c6410d7e1bfa6d2c5cf1b47166c2f14c91992205fa6d0c4dd0acd367e2da82a31a893676326817e9a3b34741614d9b880235d26c5c45d1b15366635286e880d301c403480209a5b11541fc843f1a5919ee148867b0d031bec34046798e0a19e26cbc5bb0b7a127a6a9cd530589351e20c8d46879710041e54d958b2617121d4c45d0752100c239468f8d221a3a6c9c70b0d431b843504c8f88b60ac46474d918b36171263ec5b718f9363e1fc844108d5363622a85b70ba20ab42fe8d4f08d5362e1d784789b130a7c1604d8784d232326c2c3fb1b0713742e3446787ee0e1c2334d818bae17c21bbc39b06ed35fe2258d33874611ca68cc1731a3234ca647c5cd191e31ba6b2c3f7071211a2322c6870d1a1c1435f86450d7a35940bf4cfd876a33f2327c6910c9d35f622583a508e9323e6478d469a3f347c0bf4d438ba2350a6a4c6870d1a1c1435f86450d7a05fc207846a9a870a9c6a18d489a3b34743814d7b8d0e0afa6bcc5dd0bb6127a6a8c3b90bb61642326c64d1aa20b0a6bbc0c106e535d61da844f079535ce1da83ca878f0b5c1e34d71872a0ca41a84d6f895e14c26b6c175012a043a6b5c3b5078d35a635f86bc84d704841354d6782ca05ca6b2c3d308d5358e0a88b3a9ac309a460a4d31876634c26afc5cf0bc5303e1348c0e9abb14ec29f849e9ab711646ad4d3388b234ca6adc46b0d6a1c14699c6450e0634ca69ac4471a6935660b580b90325355e6388d558582354e35e8d518d7e1a326a7c6b51a9b1c143814d4b88a6148c2f94d4988b216e415385fc9a8f11642dc82b10bf934d61548d349a8b17f46a1c7030e0a1a1c1604d4182ce173c22d813904d20aac14886810df6191c0bf4d3f96da178a69ec6fb0df11bf622d82a102ce05fa353c6fd0d4e0f0269dc6b718e134e62f18b6d18e134de13482908d4f1bb43534d3588b2173468d86f90df6191c3838d3382fe0f642fe4d3187821a9c376863f02e534be26486089a5b178c2358b6d96da1be2695c6bf0c9934a664e81728c7b1bec31e4d27889a11da692c5c51a471af435f86ee9a430a946418d1f8582191468ec7050d0d346e2e685e29a331c1431d4cbd88ba32f20dcc02f0371345e22782d70791196e0438cc089af019432d86f30c39135626b84d507dd345628285469a27021c0584d1189760f142d84d0f81da02c20fec4ff010e089c0fe4cc39986194a686c4d30a8d342e047843886b3134c2828359038d342627f81f89a0f12ec2d44d0589f20912681c05507dd3406264854699ff02040f94cfd88920f2a67dc08d03f50b5616482d48d2f1acc34b4cf98cbe194228ac4f50a2933de175802099eb01fc05148d585420a7c46a4cf38ca6330c12a4cf187fe0fba364c6e50d9133be27c85308c531bd43144ced8cd2185c65d4ceb892a151a674c0d504a5339e32d86f319cb19ac12946138c260012671c4b90a6106460c880c699c3141c21c4cdf8dca1b4a66bccd704b10cd61a38335087117de21983548bdf17bc21185f699871bd433646d7835a330a30dc61b0dad197e379865a8c2f185c32f4cdd859a01641b784d105e5336e27c854699b3095466bc65b0de619aa138c01704e1335632e86678dea199a669c4ff03f533463328626999f0b2c02184bf05bd1996379866486b3003c0fd435386b210841a94ccd865a0d52316c6b30c59332e372869499931b4c32ac6e50ca9331e284809103f933162c58270998712f42c582710016070a660c50503f532fe33286f30d9d32f622483fd08e932ee0d5804d038932e63828644819b12dc2f640cb8196003c0664cb7809613140e24cb5812210e2659c08d09fe07fa658c2c50dd61bb43454caf88ba100c1d58474995b11741c8832906e5325e22f8c96862f021c10d80b0861b0c5c18683ee995714142a44ca98a0e07ea653cca30a893296644819b064b05ac010431f864a0f7c18f4ca38a06140421c4ca18d6e1a9637d86a4993f05c435386ed0c7d327631e8b6d8df61ada5a8cb5103b62db264dcabb03b62af264cc45f05ce0ca41c78372992f0b9c1bb4c9588ba0e74225847299270ca41a7454d8a0a07fa2a5c54d091e152a648c5fd191f193435f870c991b05941484c8b8a1210e2644c14102d2066a643c4b109e1321628d8529093d320e22d816318ed320628e852b093d31fe14f8c7d84d20a1a63dc079064131e6134827c8ef31dec3bc849e98ef0a946374c758ab215546194c7380e6057a638c45507e610f42354c6f827205fa636c085011210e2564c12104dd2a0e0d381b894cf2a0c014802514cd2a0e56480231505) (ReplayFast.packedGroup 6 0x348e2e28d2308d13246207840d19213a4617e8b869b5336a46d246678cce19b2747c165088e05d2557caaf14d6037c5814e8d871a11b2745c3f91cb939462208e5088ab0a9409c845505813a162208e850d21324e2918c92994332846e14d3b8c7a34ea744c4530a460d3a13ec3c10d5219dc13e4e87888a31c4742c6b70c7a3942741cd3d0bc53a0601d80b09cff02340104ce389fe338a73ec08703f539ee6a386b49cf30b3c21c4e77887a11a273ac54306e139ce2d08d5e98df1c246374e718076070a737c5b50b8913b627384ed093d39b605a817c9cd71a6432c4e6982c605fa733c6b10b8d1aae35586ee9c7738ec0be4e658962321c731c4910b5139862ea8451080235cc701860907da145c0af81ed03ce15f272fce511cbb32742354e5b8dde39666b4846a8b1316242d44e57810602c272ac2e706e1394e036813f02bd384e31e8d3d1c2517062278d750792164c16885c09ca3058c0b94e4f9ad211b228bc5210a2d39361f083ed02bd392e29183a70b09392621a83549c8f00f425d82de9c8b0b7c25b83549c87015c0e34c938726324a720c46307d20f94308818b087138fe09a817c9c7b16dc6924e3b87ae0d8a707c2ab02ce383a71cc2d10b2635aa6d9cdb3078138de21983569c6b02541ab45fb8b9a16d42fd4e339bde10e2718c3d90b8917ee29a85fa9c5f0d3c01e82de9c5b370c2cf8db29c573214195834e9c5310542fd4d4799723534637cd4718dd1b961fe86e49c4f164c6b9432f865e14f41b846158b9a0efe2da85fa85c30ecc191831f05c20b4430a86a5077d38960468cc08db3192434f86d89c471744710c5b508b137c62c98df09c3f0b9c1b94e1d865a0d4270dc44108d6058c35a8cb902f938666a7846a9b1f10f42cf8d8e9c2f05040104e158b9a1162709cdc50bc538466cc83be8b630ca41b845ab8b6212242d54cc39506330c12d4e07882e0d8a6c7c46919420f026c6c1410249359626981c69a93328c2a446198baa1832241c619090533fe2238d5e8b8333fc2e047058d621c1465282d10b260f3269cc0431a6312fc0e14d099a4607ca67fc3d50601329626e85c88e0b1a6c35884dd06020f542e346fb8baa182237ace030c111bce19483728ddb049c6ba46eb806600dc1e446e5889211ca36cc4571c0d1b462228d308d9b10fc69c445588aa3522322c4550c891b162318ca48d870fe46c6437788be0dda35fc4551ac906e625681b88d2311546c745fd835e3422237c1b11a110d660d48cfe84e306c41ac4019803209c20c0c45b030107ce22a846e838b06a40e241ab835607ca0fac1ab03e90b4e16482d2837b069c0de436388ae0d8a1e0c3b307810efe1d983be88db1154236445988b217f20c2c45b030905f622d817c8307116c0c145ff88b217fa2fdc4590bf5180e22c860286d3115c1b4436788ae0d9a1b0c45706c10d9622b83648377069c0dd41b7834e06da33bc6910ced1aae35f86aa8c6f1afc31b46418d7e1902002c6e5000918e637286388c431b9431046ad8dea1ab2309c6f50c251a4e37a86928ca71bd432946b38dea1b421edc6ed07b51ac637686ea8ceb1bb433a46738df619ca20dc705083519fe382867e8d0b1a1436c46af8d0a1b3234cc6850d3118d635986348c471acc31146318de618c2241c6c509051ab6361848288371ac420d43db8d5a0f6a355c6af07b5185635583da800b18540024db58b6a17440b38db488cf11542334e0f827205fe22d817e88d3115423443c787fe113c1e34e0d827a0652300c4590c0131de22d8c769a5f11846974d7d88ba35f26f5c4071bd509ae0d9826a9a4f11846934cfb836233ea32dc1b10cb532ce0d88cb2998b06cc6624e0b89a632aa654c1b1195115360d8854c838706b40e142df85960b7a2c8c3b90b2104961dd8124838f06bc0e341f7836207da23cc45d08f111de22e847688eb117423a447388ba11ca1e6c3b507990f261da83c886e7117c1b9447b88ba11ea179c2cd05e507fe0d881fe83f306c40fc41fb836207ea1bac45f06e90dc622f83708c231184308460988c21822306c4610c1909be0d9826e84db06cc1364ac983662b220ccc4630331064e2318192832b118c0ca419788c6065a305c4610c15183e230860e99bf100c66f4d518b7635420fec1b103f9331e0d88cc6992b100c64a4c8988c63222704c13b02bd066e231819a9c0f05f420b83629c0b0ca41aa4df3887e17342da8df29a5f16f46974e038b4a168c6ae45178a2e365a6acc4631ab11a9e2d086a699bf1174225839d08e91a562898cdf0d2938062238d669bfb16846fe46a78766111c3534d7f88ba35fa353c5e302561a9a6ffc0b9017a00826fec4471a6111ae22a846a9be70fe46f94dfb8b6e17126fcc5cf1a5937de194844b07220d3a6fac5b50b9a111c2cd8df39b52178a6eac37b1ba937c60938d729bdf17642eb849e8d371bb434d4ded8d82359c321c6910c8537ae09e819d00ea057a1d4c44d0751367e22c85d11b3d1c0e2e386e70e0a116438185fc9bd311746934de79a46171a2dcc5d108b20ab42dc85fc9ab711042e88165055e356c6f2c3d307a232426f1c5d1055a361a6f0c169064935de23182e7073235da6efc5b70b8d377605580209bb7058c6cec45b1b3937661ec85c69baf18f43444d33889a101422e8d329bab0b8c1834caf8346)) (q (ReplayFast.packedGroup 6 0x70a324c64918dd3e562ea85f296db2db46af4f93897a16a2028c051038d3ac62438eb093471bac0af48f38df2170a473c2a50542268a46ec8dd11ce23ca7c8c2c11a3e1a2420c8d3d1b4536de6db82c29f1f34747bf4f8d82ce3846150864c89cb13942758d789c1316dc2da89b293db27b42cd8599131527b64c9859f13d92fde200812f1c112f661fa8e1087c30f841f68c72978f2f1c109820517b12f1e5fb820d178d3e2e09d81249f1304fc02e4dcd87be3732473c2a111cd387e203807902bd1cd6383868105211cbe39a873700411cb6397872d0041170e2e183d10b91384670885c890130a84152880887330e6470f4f8785460a7c43e4f8587be11d2473c29f0546239a78dc2151e3539ee2208e7a8cf7059c33d4d8f87f2363a652c3f719491b362d086cc9e8b0a9c7a24f83840a3c32752c2031d4934d60b18d34851f12ec1474ef788963bda0dcc1a7037117f610e85fc9f0308742374f6387fa3d8a7bfc5d1054638827bec3f50ef93dee29a8ed50bfd3a1e0958e868c9b19340c04cf188ce0e1c35d86df0ad11ec62de85bb1af235743064361876a33c2187c37b05c60d82029c053061e0bca3becdfd08321a9a3bac7b10eea16643be47b18b3e166c3d84f7987fa11246b543ab85960b3420183ab00ee0c727bbc59918c911de22584769ecf0e847b34c558596126c24584010b5235aa629cc5317f2155c62a47a18f421ed27bac3ad1ecd3bee77d8bd09ee70abc22c83d902fd3dc61d38e889edf3c1411f4f6d880e0b2c16684ef18f53dae1c98e889ed310041e44e8985960b3c7444f6785960b3403a840706393d9616582cf08a6148c1ab4e75859e0b3473a4b2f887a19dc73b4b2d965e09d4596433181760cc41b94f6388920f22147c3c505bd0a36147841905193d862028d269ebf0b7c1a740cf800e0024067476d8eda1dbc24f4a49945e082c5244cb7835232da513c101144d3d7604381f68cd31af463846398c7219a27adc6230cad3d6631880b69e2f081478b49cb9396240a7abc4f503553d5629a88569ea713cc28942b185520ac44934f518852107475e4f4f809201827a6c65f1e613d2e67c8f309e93382c0f748dd85520a9c15188dc9e8f117423181a49e8b0ac415688e89e87012c79649cb8556272a7a0c08103553cfe17f84e09e7b03440654f3b88be11842a54f3989ee06aa79bc55b1e6b130c2704f3381ca095a798c04d1e593cbe02681c49e5b131c0e24f2b88be11842b5854a9e53147c24f4f27809a13140e24f2388be11842828f229e4b02342a6417182c611040b84e7787e639da791c4d30a9d1abe35786629e2b020478a8252836f00a40db4285880a11da141c28507b20a0a790c2031e3f00945414f1d89fe087467d4f1b89523c6466485129e2f01fc78b4f1980522a0a78bc4f704ae3c5633381aa9983134c16581b1198237bc047809108a610e2789c47d0902144a788c0651e1f1a643124f0d80fe06aa785c4051afb068c6be45418a820bb41b84e3388a638ca18cc319096600dc16f441187ee1042784c3f703e501c620080710262057a6aac4411aaa11aa783cadb173e08545f54f0583f207fc04382469e070bd42784f01896e12ec2f74eff97de2ebc1078aee9dfb2eac574820f17d13bd677a8bae9df72ea41048ae69de33bec7788ad504162b1a778c20d1de13bee5758bad04122f523d0c7b709ba1e8277cc28917ad3bde1c884729deb2bbc1048bd684ff167c13f4ef397522b9c1078be69de308545cc40cd88a216940668d6a9ddf05943684677993a05d213fcdc302561aa433b827e968709d45a14bb797462b341098bb69ddb14140fc486d90da222c134887a9dd7005c0994039807204ca721c4d31c8505e67568a8282df05bc20781789dd30fe4235452188a214842d285ec9dcf049c68b4ee58c1a183c2de8d789dc7031406180209dc3164c1e34edf807e010c1e44edd890e152276dc2d71d51324609c85b707f20ac46488e7b9cf611aa28bce030a2e160276cc5f30a2e17c26c1c5230b0934261fc83871a12360a208c43f08d10d8e32586a10c92116c05a82e307b610441b14ed787fa112423b4ed5882a0d82769c6b11b091636136858f0b1a182a68bc3ff1a2d3b4601c803d07911bd626e8c62828739ac0a145178baa145c37a41439bfe39ac0cc819702860c92767cd970c1d3a4e01d8e929d9b020c0644ecb88660d3a05fc2ef017e0dca758c4950b593aa603b8ea89cd705a40a081949b1b39ac1694d2b82d2363233ec2ab02723ac40b3867d1a560612764c4531d8f14bc2f94ec58a5e0d5a761c4e100ca3b0631186ca9d7f05a421c4e2d87ea38b275ec5250be536ae1fa8daa9d6b3ac475a8e0e9d7716844b94e178286385a75bc44b1d6d378e6f186810e0e16e233dc269055619ec7584eb98b6e16d443e46ab8d56171a75bc3a508f13ac609c8eb09d6b34ac33e4eb38b3637e2758c2ab18f936a621f8da89d5f16ac5c94ead8caa18aa755c23d1966091a754c4ef075a0c7a6d4c59b1b513a8e7518eab1d522f12755c203041e2b52754c20915b53a8e5cf8ea317313a9e101821117a93a961058bea9d4708145634ea1892216b274fc03f1d3b12f40e14e9b881a11aa74cc4cd09960fba1e0c43d07813a5e25e85ac9d2b30fc60a8275175d3a4e25c82390385203e2da85b7101d) (q (ReplayFast.packedGroup 6 0x219c33e887e8e0f058c220867708d519162208e5e8c23137467842e18c8a1c1a0b8c4411cba05c20becf0b051e18444dd8075074205f44c689ab13ce167c1fa8dfb0dd21a946e182e082fb26ec1d080750c223c2c14783f905c2058c220846b0d6a1adc65c863d1c7e101c03a8e1f1b9a04d40be83228f270e044ea42e1880e116c4338871112622542cf81390b6e0fd421e8db305c2049c26d8bd88c233c2c1478fc7080218444dd80751ece0e841e382d70b260c7443782e70f261e543bf87910e620fe42db83810882348a308cedb1f8e0a3c3088f0b13ae277c4d283f9190d18461d38e890c223b6c3c54c91994231c2643ce7b111d2e266c78918970f17542908e031aa2357253ec28f1295282629a8890937b17546a549bb851e25124c0c5d50a421ec24bfc5931cdd01de03b825d1f0921be22983a100ee0f1c16b85a3063e139c71584ec8f631ec43054685971205f60be81e91fed191634082928c2317541318684860f0dec4f1428f851e21bc14786450c2213740b183fb1f8e17547b083071f4a396a43cc4011ca60f2416e80208c230a3c308886f9e163484039816310f2347c160813507b21a346b4869112fe26f42008fc310dd21e6690816305523ea44c084410d223a147e086b50d6e1b0409389bb197218f43478401058e057c5048d6c90df3514432c865058118461478d210c22098c4964611851e3484496828f1f8e01cc308828f02c619141fd8fc71cb6136c72546119ec2175414e8fa50c163a140938e4c87c334bc7d68c870bd90c1e68485b309ba058c1fd84410d220e1c68486b50d6e1ae435d8dd907b20f5465c863d0d361b7c14e817d060e1844059805f0a6635b42b3428f851e3c2c42d428f87c219141fd8fc7109a115443c84dd1a120e1c38183d50d721ac41478ca50b3e2162147c3fb08a21004180404180820a3a382c38707f611443824703870e07ca342c3a70a2e37021f0c3e11f8e362c0bd8fd687c301cc32283fb02f60f8447382b714fa3a6c648870305fe3c2435a8d4d1efe21ba1f0c0730c8a0bd47e3817b0baa29fc7dd85b307c21a145c38041051e3702342c3fb05f20bf46f38f088cc71a143314e67824e359a6ecc6b50d7232e43588dd902fd396672c868c9cb70b0468f8e670d151c0e2da87030b8e103472d47038b6a1c0a7c6c453015a14bc7c646459e1619124cecd21133926f669089bc92ff26dc7e0897e9d37115443e487387f221ca6e7c2a910c5267e09c82a5030501162038131008922de6e78d7290e71a1c3468d4d1ad23a6a373cd9f116d191643986450dce01d44cf8d210542059c2038d1f058204d4344868b02be18f435881271ace38c42228593078e26da4cfc2a102ce3eac43b486b858216d46a288658d1218f46e246e7910e34844cf464590e601d47ed82a10c8a11547da86e10b26167c1e388748c8b0fe4322843d088221ac4328ee10dcd1916150816708d6191435a86b7197218f4707818110ca02cc7fd4fd9854a2492473c2a911cd21ce49b895507f23f6422a88729b1711346c54ffd8b2633f237eccb90df93fee2208d6d05853e161d08f849adb09246b64ff98baa37027fbc0b3022d3fd62e784431d05394635b863d1ca12f666e68bd906393fce5fb80209c7f049c7284a0d8b3637ea504c0b31c7d1bce1ca86f29407280c1c3837b1419280e504838114053fbe7f786ee9fdb01cc7f64ff18b6e3f327f7cd691fa53fb613181189fd712642984d038b3237e202cc0591a053fa602780209fcf0fd437cc4430b3237ec37c8d5e9fcb0e9c08c4dd78586375c0ba4e9b9d363882722ce4506a13f8e1d28cbc9fc30e541984fdf888616646af4fdd874e0d4a7d8cfb105813f6e22a89249fb30a846aa4fd79f4a0acc5c24f8d86520e541aa4bd985a22f62768c09902e9384605a82511f1936de12880b51c211bae1508db685b301dc08c404585b21bac7688edf00893f561f486089fa70fe47e74fd1815a0d4a7c2c0ad023125ee326897a9b6f173c6db85e298ef112c1c88f850b61193612880b50c9911d61c884748dcf37ec37386ef197235a463b840f08d53f3e21f846a9f9b0fe46914fbd876616dc09c8fbc9b7736ec3784fcb88960a127e4c68f0d513e462cd82c10d161ac47188f91081e347a718c3d31c613ec67d88d1e9f473f141288fa29ccf0f647334d078792341c6b94fc7852e2e026d3cda702e90eb61d685849f631a2c1e98fb09f8b13741fd86b106020f546c24fc3824e057a7e0c3f50b3e058c3684fbf85420b0222ac3f908a925de15082a512ed3ef617186aa962f2b8454980d3162d3eee2ea82b30c153ee615b8fb7982e2cf41398bb09f6b059c1508fb507a6347a7dac2a102ce0b0468f8fb10d150e5e201839708e532c665885c49f6709441634fb18d6238c27d1c68b058d33f61fe8cfc99ef0b3467b4e399bde3e8a2e4c6290c3d0c06358869b0b9238e41804faf89de15fa6dac203175d260e4c18db513293eb625784f09f5704e468f4fa985520a944de44d7996e012c26b4fa78b4a35ca7d2c2a512553af62ea8ebc9f4717cc2f885a319013e8603b8322893b123424e85a89cc712147314f9f8916124c2784f9d9d3213c21b0c5b50ba20abc3814091812207fa175c2eb06c13e6e0d681b104793e6626e8c569f2f162c7c94a0787ea0fec5034c6f8972) (ReplayFast.packedGroup 6 0x29d453c8a6114d600ec6874b4785fa009c6e04a779e822d942538cbf168e07840ed81e314ee2d7c5ab8b669e473c8c3634f41997e2d1c698c043040234c2791c6930d5d2d5e5ab86af804e1aba5abc6970d962d5a784c4b51ce12d5e0e581e316ae2d9c26282fd0ac21382762c0e91cad343e0418d0e997f082c5b440678d32189403344df898a137a5b0cb6904122d52387cb6116e519de5608b71040a2da20fac1f5095232fc28a464f834602ea325c44102ca026433b846c86cb193c387864b0d4202d429a83649d4f015c0644ea59c2e0fba734c2a91a5e35ea6fecf091ced37160b18d9d05860f6434386891a9a18f46e284589b53114421c4cd1997239a231bc6370d19328e2298ec48d5f128c6d44003898e13dc00143598cbe199465d848106b1137e0e286af09bd299e0138a6698eb113c16b834e93433a8c11e8912854b0a9415089a0986b33440d5490b877209ba0c2c5b702720aac1fd80b502ce0d8c0c2490984a21ffa46dc90911b51dd63ba8c349213242c48785a11211242e2cd859f121530e655e80d314f1231634288c5053e231a5cbc20d172d27b64f689fd13d616844c84c358f5e1dec2d087c2985f24d446482ab124d0a2614482811249263e1f78ca3131d2eb609e82b292230e2c26e8bf891833f2c424819f11822444489487390e60b0a5cfcb9f18ea30ac2a98c2c973f30bc61a855f18712e665cc8ea71d4a2f125cccb9f175a081c5cc46fd82c637f46e983d30dfa18ea6e9c4451ba5052e0ad814b07dd3c3e25482151e3111d6225847488bf111c22f4d29824e34a2019c03302651cd62e882ad04d21cd42dc4c8d8b9e323272cce5905853c266d986b49e0f0fe470c8f7e9d3730ec5d78e8584162f5a473c8e71a5e1ad2741c0a9015e0082676cced06b139ee27a8f409cf30be4169447b880a11ea5a9c27304ee2d4a5b0cb7905122d8272fc52706a506ee7a581ba960f2dc458380d5158104b62ab8f52823b04740964e2b804e38ac0324003838a000c0d54e5d880611ca67bc1a3050901be2038cf7004201bc18e4e5b82d2064a70ec13f033a02f40c9404580ea101c22782d71a2e0e84022831d025e33dc0538e1c8a2b082c28a4e51966609cc5bb4e4f975e2cec1398c149c972a8417e8c28802f004400b80c89c7f156c2b08c669c7716847774d6d8b6e35b2715cf5b037138a611f85f50bb207fa70dc3f91c35387e78782d29c0f32747004de78dfe35a473b4de587760ed40994ddb9bb630142ac8bfe9bb715742ad8c569347100409889a29bb3162c1364dcd8092008c06980649b83128c6d78cb68d531a4c32e43eb811a07fa0b7cdc302561aa4321816e87af0fac1eb4c1184d230426d9c69d1a9a0d92563c4470c7a34f47008ac71abd364e31d86f71c0233fc563c1271ff9180e200844f1a0d0fae1f58f07041e2baa1f5c21504222b6a1ebcbad158e3c1a1b4c50703f105c634e8cb902e10d9e22885d50bd90d961b3836507aa38a20c1c3eb032506060c1818107ae0f6420b841906d2364c3014daf8cba1a4c169400b8016002410f81fb092a09ba6d4c2fd05a5275e068879913ae0e2c4f84d99854a04e46ed46bd84a21af47464d8b89fe33ea6b6c3f91b511b0e22086c29aa311042354a0782ce0a840c048e782ce17446f281f291bb239c46e43c187e60f02284c3f9140d024628480908b830fec2e04cc19e4633021b1c37f06c5351621f86be8a170cac2854b6d887e2db47e74d2f82ce353465c85d11ee5348e1c48f089a13149c1cf8354994b3a0c3444ac784262b1a065c0b501962c92650c2cf05960d5a589c5cd0bc92ad655a80df1625180630083d51ef51e4e1768372860f1e4c18389d88f270e1c3c94c919c9e1c32643c01500360b34063837297b31a7465c80b5030606041eb8e0694fb10fc6d24093865a024a4efc3b71cf126ee1c681f2935b195478c49a9903a0e0c4ea47998f3220741c689d8931f13442a440138baa18242a1853f08c20ed42008e0307de004c179498b87120dec40f479987120e1c4114795877216b2399c3950e630ca41ba47078a5e17d2382c59f1bf51aae05f80208d0b0a847ec445f8a1e179220ac32907260d52204c45f1b5d0cc634e8cb90832105471d430185ba0f22147cc9909e105f634986c682e302d471d40bb80e602ea09ac59f1b8636642e140bb9e1629f405d870702fa0fec147817109ba04d41c383950602058c22084691a121ad41ec8cb90d090c06449887110ce10f42cf8ff0826b137409a8301192234242db89a886030fec22d889310e23ef44484171931e225a09ac3fb08b625e44c48fbd131502ee383817d07f63f1c229828f08b610045fb8135024e04c40b883310e661cc41808395065202fc01080a701750cc6147817d07f61c1c5fb8fc708b604d4093813102e21104728846886030fec22d8871112e224409c85b709ba0b8c18086ab0d721024233417186f20e1c18388970f321e541948171017e025401080bb8176044209acbf70802114c6e68c731aea0f2409a859305960cc438284410e6226ec7f088788e0b0fec7e684690b6e1ae438289ac93770fec4388897112216dc26e82e31a461024355433188020f241658379070e0c1c3ca833110f1263e4c78c9113d10c1e1c383068e0f05f41fd83a71fda0254383828f074e098c08b80b310e2)))) (q (q (ReplayFast.packedGroup 6 0x164c0938d9f003e1f043dd8dc90e35007e0b6801f0f0619cc3448d88803f05b43bb8c790f050056145826f058a005422086910d6e18f46b381271a2e1d9200ac3f90e6e1cec38883ff13761adc35c8d3d0d62005439f843f1dc2357a00ac3f90596003400f801b002a11446b585931bf61cb2162c28b0ebe1d8c006801f0036005421e83830e761c441c0825108da1b04347872d053e0b121c1c43d02ca1a4468186b70d8218f434781751b121c5404a86910d821a3c6c483830c960b2c167878719461d3a145c26f0ebe1d8c14587af07521edc21e873d07561ef41c0846d0d821a3c6c487848757059414587af05963dd438f8383165e025404c8753073e397a1d4c7630ebe09bc1d583a90f790eae7ba8e4487531cf40b283ab0e3e337c0cf8db70e910a2e14583a90f6d0ece2238e010c861c046af43a988923754657816d07521c7c3e287bd04a21744151853508250a2e1ff8c5505961cf422084970936124c2458451079235ac3bc81270b26359c31f867518f21e12137cb030dea169c137845105160ecc3db87a507ee0b2c200873d079211040938ded0e050ece58186f50b4e09bc1458451059610041e48d6b024e164c1d983f9083637ec2e184dd0f01106e006801f0036005437486ef0ce635a4348872b18f21cb21d9c5a704de114416584011ad6164c1e4812716061bd43d087770b861e0c374867318f10d7e2208d66851711443de87b50596100439d83c902ca1a442208d2884df2c0c3b58f9f0ec6125c249826f0f3e1eb426e828b0a8a1d2c3d9428b8ebe1bd42d38b030ed6114c13787ab14061eb414584630f3e1374165800d059e007c00d80150baa277c39781610d22110435b863d02ea1be471a428b8f561d1415088e70f6611846e0426f8ec20ecc37a875f1606169c3b585091f3e1d8c308874d087a0dec23486b50d761b7c391876f0e76118c6a68f7f0ec6114c22b82cb059e125c24d801f0036137437c8357069e02b408280ef0e821c940fd85d5049a277c6d08bc9162a09bc0b0835f17c20a2c20d46f98a1a14bc37c8cf08edf114c165800d059e006c1d88e728e471d7c37a876b0ec61d341bd850908d21b043478fbf0e451d3637a87388c23169c3af8b030dea18423a5c53518c518463b3844502ca114c3b5876306f62cbc04a8ca10a1a14bc3b486110df309343a645a78dea2c0c3b18c550df2169c3db87c30f5e0e0465f877a8b4f126c24586f5160631542d38f9f0e961e843dc8f770f551d2e24d848b0dea1d8c5818c550df2169c7cf874b0f4e13743ba8c648e971d8c58186f518aa1be41c08509087e11a435b8d3d1abe16643b246f98f461ef43da87bf0f5a0dec73b85991fea1ada37acb031f3e1d7c3b186f50df2126c245816d1baa169c3a5873d0f0a059414f844b1e161c7c6e3864d0e911d2e0b6874b0f4e1e047f3879e8e9713743a58f770ec91d2e0b6876e8df31e8c3de83fb02da37543df892d0df21eb2390c73b1a4224b237acb030ed21dac3af87630dea367c38dce210e960a84326864f0e411bd63af84971606124c2a28f9f0ec6372437a87a909ba30dc14c8ec50e4209442258c05046208bc65046f58a6a1bd40d08b908deb14d437a82a30e3609447c74da186fa368205dc76b01761d0a762c1a11d6d2c0e76283af9c8a0ebc5814ec58ec21d8c3b38ec506f61ca40b2844107ee07cc35b863d02ea1c4c04a8f6501321dac3a6876f0a4e340c650844f0ec93b565eb8bef040e30ea762c37b1d8a125c24d849309163dc43b64ec58b9e10fc20886b70c7a34f42f2850d0e520b2c74780951fb93afe1d380ad1cbd31562278c549d2306847f14e8b9ec63a7c7bc416d88c211342ea8dc902d939ce1a8834f0a5e02c2722c2cb001a0b3c00d844b1afe32541d183fd1c8a0d3c29380b0992332442dc4e2182ce05943914e15886e17b25c6ce91171937f631e8de78d120b026eac44918a937062ea816c9af705942208e8b02e535de1fb8dd49a9f112c2394d1f889a11ca68ec4f51f0533e606a8b24997f10fc6f38e7294c303545304c9b8ba238846a78ee8878316841e04c939f9e0f4470a4c7f88a61022607c3810a6a37f25b7c193086a35da153c251054e18063008d7a87c317541f04b6785c60df429a8ed5077d2d9600481c296bf0ebc65e46019a9a1a7429a83850c012d660b18d1e86cb04f415a8194830314d41b280b50301104e68e85fe87b733e478f436386c60f6c2098e6c96af3b7c74e499f8b6e267c09c836296a30eec75f4b4988a6324a5a2c67918fd18de1d08354857b18dc15e416d8036007c0b689de9607068c23d4b0187461b9255ec29f181d2aee32a81b894f30fec1b14a7788a2175476c4a75895e15ac2984a6b94d629dc1068207197e08045aa8c9b1ce212fc5a84a6b94ee08341038cbf040229ac5aa81db157a3c245b74a6b94ee081c65f8a6b05fa29d40ed8a7894eb29d45a44a6b94ee32fc535802715762c0453ac1e714e92c060ed8abb840e2d2453cc1e114f129ae53b8207197e29ac2628b0303b632fc53584c503a22d12535ca77040e32fc55d8a6b1606076c65f8b5495772aec53b8207197e32ec5808b039692072c5ac4b0183b62d5255dc4a71b5d29ae5a38a77041a081c65f820114d62c0c0ee8abb160200c407e8e56960708045a48abd160600d47624a6b8402) (q (ReplayFast.packedGroup 6 0x854570475380123baa3a8cacd174608145ce41238e52048a3a7c4bd1ce1048e091843882df02640b7474d8492039406c8ab48e9709245db8211041e2be221bc437084a3b1a3a4c49119d51c1e22987068e8f0fe46fd4745853e361c39682c08e87124c5d08bcb04122b7a3a0cd4d1ad2324a39fc4dd0716159a39ec4411bda31c239dc29f0dc11ce629483568e5711447d34701888e384a353c5531ea500ae253802b05a51a0e2528a82835701fc10481aa89af114c1aa43358046135a186c0ed1d99022e227840880ab132427c85470c0e1814795830d00aa022c19a430d89660c342784191889e381202ac0550321199e10380d90e0a199c12b464382ca111c6d38cfe8c831a0c61145dd8bb617746ae8ece8b9718ec1e98cd0832f23cc67f40cb8846172c2ea85db032e1904353872b052e032c136864313da16ac60987011bf2263439bc26913551c064c88269135d190e1368165088e0a0409381730c7a1adc3218d61135636c44d7464393223f4c4c640cb8baa0a5c35386410e56059422381970bb6108c6e380cb0cf60a0409381730c861c046d288ff1a8226ba33dc9ed0cf5032e2118cf7100a371c46c840508e60e4406589888e5f10146bf472b832e24d2144c28916b91b361fc859b1fde37ea35fc1271ac51a9e0cb88528d0b12cc2588d6a8c83065c2ea89508887110435f4197832e110c2118dc7123e213448b8915053e1b844904443832e0a2c15985d5052e308a145c8d512ee235a0cbc6410baa0a5c0cb83bd0b4219ea0cbc28b0e5e065c32085d50bb6172c211815105820a04343868913a622c433f863d1a7a059414884471ba233fa145c72f032e19042ea85db0b96108c7c8859b05821a2469e8da30886111c0a8815b1a0e0a2a1b5c06902bd0bce1b582f28cf716ac61f428b907e22c40cf8d2d11590a062008d06832f0a7432085d5052e176c21b85cb084609b43428197157a0a04706883511ca166c6968f7d0766238c4708127080a341a140c5d5052e19042ed826d053a065c55e85cb0cf60a0435386cd051604ac1d9428b851626da366c59b0b4226e2140c5d50bb6108c20082808d4f21dc3668874832b04f40a881948cf7067c46243e3827a067c0ca4197924a0f8c33d88c5032e17542ed84230503054468341978bb609b414e85d5052e10dc0ca819707da183c7218b7305022d6a33dc6850c8219ec41b88ed0b9623c41fa86a68cf70a7421b8e0d0c82172c0cf89390d9a24ea1f8cca51f650f8e14e843707c60fc40ad819487e31904342840107e2172c41b86a711d9178e22385cb084618f469e81731be2178a320c6410baa172c469894112e619ec49846839df23052320c72f0baa19040cf896a8c831cbc0ce872b088217543978737053a1cec0c685db04da0a5c2e58941100205941348d8716321a0c0ab86411b722a5239bc5db04da175414b87370baa1ce239dc5d512611ce655e89308e6f17544a0472f8baa3f1a396c67f0d0d1cae2ea88608e530eec485472587220ca47178e048e47037c0524721885a0ed420f8ccf06260d5236ac18d0571138634b86d50d963c4c270471f82fa138238ec3e507ba0c8419f83228e27129426284e08c7f157412b46158ade184627c85488a73012406c8064876f00c41db83bb01063fa224dc4c71e62198c29c449797d62b6c1068bc48927124c1078213040a2e6a249c4931596080c56b4493840e0844561448b890a121c2a343af8a8e345468241ab89ee3d0c66a81aa86e3008c07080648177003405d83930ed602ec24b849b0926122c1b88e890ed90dc61d7876701761b7c3b8800d059e0b341b8853307f218543868d691aa21ca21d7c3af01750e6620284728177003405d8391089611e400680bb07220b2c167844b06a20b3465680eb033e18fa05dc00d0e260e64060874301661d9c3b487290ed602ec3488e1b01ee1ae41ec801f0d6236143b043998ed21c4c3af8767001a0b3c1cc87610c221b04347875b1b121d5a389c7690ece1c4c3af872908821af238dc08301de0db47534715918a30ba22bc02f08ad1c462538e788a2b12a428a4709841e3c6216ac4ad05a91c161038e7a8e07088c67146f989f229d237ac05f14cd18fe167863e8dd317847e346df9cea003235dcf6b00191a7e22788788ceb0fd4382463f990e0032308c3f70e050b5601782d48c03055c0f745a7827a01c40a145458062395a284c031010e03fc0584457895a36340dc443d89522a0a091c1231989106e139827717750c06227830088272d0c59a43ab89523c7a1d4caf518b608545d943839fc6112c66f8f5e851726e46d8897c84df101468f41818d3e1c245b3416d870a0602006c00d0eb5007e20382cb059a01e418e4015824e164c1d9400d84de3db41378f67051609bc3af8763002a007c0068c950e3900360b6844502ca0fd416582cf001a1ed412887830b6e0a7c6588dd70b32025404c87b919461d42006c00d0e421d1c0cf8cde82db1ce4388800d0e75007e00a875f0ec6007c39b87390e220b2c7bc873b0936122c2d4825102da1d041518600803f0054137875f0ec6007c3fd87ad0f560036128838508060b2c00682cf059a006c225839d06a20c6c18e834f016207ac11d8be6803f0054137801f1baa1ee4162cee11dce0eca00fc26f0ebe0054145876307fe0b2c22883c91ad6) (ReplayFast.packedGroup 6 0xf6664a82a50db61a74327872d105a206c1508fbf16b21a2c1ec8ed28e5b1cec36dcc95054a1a7432786db07fa35fc40b8eb512591b6e1fe8d7f1dee24b415285b71d6a320c09c89d114f2273a2f1cd890d0e1a2c33c86b10bc51a7639c8c950d3a0e5c3a245e3854a0a7c2f18c7d024e389c718469d87fa35fc39645678a6a159c36d869d1a9a2d9a3a2c74511951cee1cb89568e731d142248cf70fb91cb63a288ce872f0e2c1cb45a7833a169a388c0a711c50eb613183ac8b7f133c2df46a789421a9a384c4530e711a0e39d82a48a8b009434140e981d21512370cd9f05491b7e01387108bf7129438445439f820a9228bc6e105490c06200830089e31a44152449d8a7e14ec2a1800d093d126e0118dae87070e941c144478dbe145a1f8caaf18720364530406f80de3b5a140c58b05010f4e6cf8940878f0d7424d432d81aa29c2037cb0100dd05c615482a510d60b041e98b5880df01bc4b8806f033e233c3ff893c80df1b941ce819f00de05c40d18801065a1b941bc816304a20a941e382a9106a0b0c6ce83d3824e1a2c1e98cfd0d6225fa1e3c39714150cb63728379072e1cb20b8c06f0dca0de40cf81a307fa0cb41e38ef7192a23c422483fd08ba0e5c0b88a04878f32540d1819f00de0a9419684470dca0de4461859b072e0fc42e68906872f0a9422483fd1f450cb6224832d11e2200a196c447054a1f7c3f6859b1bea346c1fd86f70fce35341cb85fb0fd101be196819f03460ff41e3806f02ca1274150864d1dee256a24ec19f065a234a1e3c2a510321fac1508fbf1f6a2d64345859307b21ac47bc8d8505ae20aa196c06f158e1a247d98ac70d12067c0d18fbf0fb901be0658dd508920ff422e83b5060213c468b82d7078e0e74097849d00de0cb4636835089e30a5c152819f08920ff422e83b51026137461b86851cca13c467e81451d31204e4ce88ea864f206c409832710291ffe56382a11bcd1efe46282c083033f140c04327864e06023decd391d150c9e22483fd06fa3f12152c32705491e7e20283319afe0472193c8e7064e24bc3cf80d111da1ef2193c92f0f3e09443df4171816a111c0b18fb30d0e1a240b883310c7a0c9c1f88593116d1e7e46887ff1d221e7a468c8d11a4224ba479c1a316bd23c62238163055234d42e6859319fa049c68c48ed96021e7a473c7450f3f25a449f892f0f3e2482472c38919212386291839f11c231d2471c3a7199923861968d1705ae0e7c097806e86d704f40ce8d5906d50a96152896091b704f40ce8c7290cb07c414646ed8b261bb2380cee70e010c060988300802f005c6444745833e3b5a2f1c29f10ca1d1220bc5931ae90c9e1da8417064e178c21c48b7884a058445b42a3854624e246bc12f1f150a961528921127e0a8c09584451bfa359a152c2a512e9172e2e5893291ab107c466c42d06ad21e605d802090b3378c496483f88a635c241ac2a91b8911d60cf84748e4b112c39246fd872216c22e5c29f12850ece1d28fd0854b1bf449083b301960a942e587bb8b261f1237ec921076625cc37e893e87671eec1d98dc911a10ece490812b077a0ecc1de89210b560a5c3dd819f1d762dfa1d9c8db121e0ecc47847c588a6106414a85f08f7725a463886c10d1e1eec16043ad89de0eb23e1ccb9140d1ef648687bd1b311f062968f288f7f366446847bd921225ba3ddc93f053e24ba3dcc6fb0a3a365a3b2c54d1e4a1d92399c15717011b4669f8fce8b97058c6e985cb0da1125624884948e5b325448246f3853e24f231ccf0f0bcb332428a4495892a152220cc52f1b7d0a9e060873285270304379411d92be025e4b089490e5a101408e8f0b0ff6025c466819f12ca24a4153847512b1025e4a4872d1e161fec08e8405119a067c69389291272025c4b1411d8c9e1fec1288d991251025e7d986890c7a34f420c86870cfe111c0b2829f0b9e38046d28e8f191a0a4c2f2809700fe3d5c31c811c8833111c20c47b18a96319a0a1c0bb028515061c98b491e0215022eec5dd0f611cb64ae87b510b10afe14f82690e5a0afa3d0c3f90f411ede35e82c1081e1034396c72d05211ed649c892912921e7c48e47878f0e3a323d9c42308660d423d7cd5b13dd1eb60b28ed088db103423647ab815a14b412047a99dfe07f43b847a7873e3eba3d2c3811b65117e0538ddc88333b4420c845e8f470cfc12347a18f0e26ea3cfc29f1aaa36241e983d1168a1a1a3c3c2511aa51e16225840887373d8c19f86e486ef2bbc61d820d17ad060e060819d027a060c0cc854305690b36166826300d2045a0c1c0c107360dd41bb8435030516fe30385870b7d1e0e5c9827916651e066378e9d0bdd1dee66b8f26859f012c2628ec2859b0b3c1664779840a2f4a3bbc2fd06691dd65f7876d8eda2f5a31ac0b70c6a19c23b8cbd71b6a2fba3b7c08703fa32a42f947678b0213242c242cd859a1d9c006476d840a2bba2a0c4330a8237ba3b5ca35145e081450a4497892e1dac3b6820515d51db65ea876b8426081c56a4769876a36a23b3c39b06e5001e008800702651d0e0958445193e370a249c4930e851d9604781928ec70ca42a0476183f207dc2438b648ebf2d5c6b542038406083c56c475b8eb62e8a2b5c4f90ad634023a1c7430ebe08545cb475f958a082c569475b979a082457047579812))) (q (ReplayFast.packedGroup 6 0x10f432c861b025a30f432b86970ca2199419f8c2905a61abc17a8c370d8e1b6c0778b250e0a196c5eb40ef975e2fbc10880ef06da23041d846db97de30ec5d784a90422009421e86590c3604b461e86570d2e0cfc61486af186e13243638623047e172c59280d91e9d1b1e2a885710a2613cc61e414f829e2cea31dc55b0c751b0607a8b808d7f03dc5c046bd8aca1dea0a6c14d07dd1a765508c291c96009c25185391d823cda344cd8b16491a0e2a98f348cf7008c04d85c90a71198e7868bd68c9f085c712464d85ee0b4a324cbd700fe3ce2321caef00462fbc06f8baf1dfe12b40bc80a48c77037c78b8bd709fe0bf42518f370d8e1b2c32986230bf637345d78b25044633ea2efc07f00fa177c5eb45e381d62e0204dc07d01a6026a2efcf1d1649172e1b68caa8b6b282444d459f90a6214414f884e8b33214c2b3cf8710a1150e7258c368a6f214c12887c88a6b30f428bcf5510c5141e28383ea89e339a445544758e6e2712224c7c9016a215a1fac20915dd0e8e27f80911a1607fa1cdcdcf10a50d860ea8bc08663024467042a38ac2128426f429b8a0e177a140c2010bea32a45cc427d94d62df20d1c20f1699061610082648303100469c875e82df049c1e54161854606140b0816f03460604699806f123204740b1806f066106060c0826f87fa35f20c0c1a304fa34cc037882300de2094226818104dd09f61fe8de90132099c57786bf0735099e100829483473c2c100829b00de19ec2028d4f04020a6c3de830103462ebc04c8aef068a02c461d80871d09068e037882709e220420b7c161030a0a0413e826700de067c0d188d911fe1f940b788f8850309f4100806f053627b42d58b7f00de067c46c88ff12023df447c427d9dae1014037819f034623fc3f28099050201bc3f28d33192a3bdc47e88f511ee093c13e428180de23fc46c89010b36190c474416d88020a046b9416185460584224816d11810cc66d5894e82db01bc0b68979132204e44c1416d82da099e2028de882db10140c2826702da0cc40b1806f1b56374c28b89ae84cf068c03784751bc620420b6c405089a01bc1588d7f04ce05b41d1836100de14bc29a89a5134e0e741fa453580de378c64a89be86c30e2c1b043a380de0e8a1b0c3fb09ba0d844cd8fc50c91112622481608a2f351c31d44f19a5e364a23ac9af0c9e202a224c18500de25440b1806f191e249a222c94d0a6a251a0c0c37907fa0e741c8818087eb0ca463a4181903a060440f43e380de25421eccde310150f4e037894c874727246f189ae872f01bc48c42a580de253a0b0c16112560e5c4b642a380de252a0b0c06f02c2237c47489031bc623620b0c2b500de0f8c0b08953124e24d439a891884cf01bc42c89c6830b254c037c18509e21b04347806f0f7d06565f18273174501be133806f054a11047838917054a13c435c86b107f239bc2c985b50d6e18f422085171c5a37d414e82a307a6100422888b7032a35ca1cbc93b1bc6247a037c26700de1b8449d4327898e07143318536851701c47f94267830a099c27886b70c7a11041938d67024e1a0c14586a50fea0a9448a88db1b861004494432785161fdc48b8759017613c435b86a5054a145c6e1829d0b4e24e2145c4f10d6e18f4220828b1ace049c15284f10d821a3c05d86830d6e34f43528755122a145c6e18a7d1f660a744948931125a18642008e031ae90a2e27886b70d4a1104152828b0176249448b87590a2e370c14e893913021af4379428b854a249448b86cd1281099e0c285cb0a2d0616037892b00de061448f82a50b6e01bc716893b12ba100422885e2830b01bc48f82a50b6e38b4037896b127625746c4868b0d621a2403782a50b36283438083fb12a905ee1d385230afd04d629a87a4812f09840568fe480df0a9409a864f04ce04d4037826f030a09446cc8163012e0e440bd828b12f509fe2458724830b06143fe8d3300dd061609a82a500de09bc04b83a3130a3254202818484fb0df40dac4dd0acd04d60378dc9036901be152806f0c9e04d4133c0970fe504d6133806f026a09f404b891684fb0a942cc84451fbe1bac32186f701aa1f0a037c06f04cf025c491406f826a01bc0dac097118501be152859900de067c75741719b76171209ac06f0f3d025e03780970a861e7a04bc2a500de0c9c1cb8171012e0fd42cf81351c5a13740da8267033e068c77787e284cf11342db8f61101e32bc4da41b5854a05c4037809707ea1114095859f04fa099c13f85ab036a0a5c74a4397864e0a9403785b51c5a3c2c3fd4327854a01bc0b880971f663f246e1417188960a9403784050f3e0fd42cf8eef1afe1b6a037c06f054a1a7432787f30d3a05c40b1806f07fa0c9c150864d1dee246a193c06f122d05c664a83fd00de0a9434e864f02e235fc403417187fa01bc152869d02e206166bf8ef7132e26640c2892c82e30ff46bf898480df0f640b882a507b2367c224806f195e0e5c3fb406f854a0f6403783970bf2367c78583fd0fc611d4193406f872e0a941ec806f1b3e24f44798dc90fc50e5e64a83968db7371c4774397854a0f646cf86db072e24da1eccc9500de0f642ea82a50d3a193c0b1872d10121eec7d8472d8d3a01bc1ec85d507fa0a9436d81631f660e5c343868b19721ac477b87c50b263ed47188e6d1399) (q (ReplayFast.packedGroup 6 0x28c5eb807b0a99053e0a781db175d069e5a38c28829f00145eb84f5041604a455081d3178213140028bd7041613d42508ced164a013c186836d1862157c28986d30caa10f401682ca825312842a286570cb21a5c30d86af0a2630a42af833f1861013603f820d0145001628285fa800703bc61e8003000a0774550804d186e04a45e0814f15de177c0118b471e8630a432e833d0c5230c4070809c829f130c5508345069630c46148e4b0ab2128c38f86ae825303bc0e48004809b03bc0ef8005800630f40778baf000a06ac61b8361178201345928f1d17ae08245778345069600bc6188c290d2e156417b86cb0e2501365d781ab186e0d845e084a5034e000c61e80ef009a3cc432e86290d2600bc57785df005206f404e81bb01ae30c45c0833d18520b2416a86130252053a017c4a5068a0d2c6188c29005e19321b0cc3d035630dc2618baf094a0014001836117ae08245778345069630c46148559005e0bdc38f82d286c3000c2fe80ee8597054c59d41bd986e2a8406984e105fe392c19e8c30835700145d78003187a03bc0ea8bc103562f5c1048aef068a0d2c6188c290a7212b4017804b05f236bc79641ab81de000c5d781d5178230f478e8b2503562bbc2ef8029037a027431586171e6106f60698538835707f400140338092036c05b4005975e001461b803317ae000c08d81798e662a8208dc5450cae18b434b862f0d5e046a019cbaf000a13dc0198002823730a404dc34b15dd00ce5d78c37094a07f46698aef00f600a40bc80a2800b2ebc00180ef000a2f5c61e81eb03aa2a845e081ab1e862bbc32e834b0ca606e4614400581de000c5d78c3d1e3a2c9404d81d3178201342538aef0bbe00a4051862b0c4e18c40028c29067a30c41ae80d7016d00166658655034e0b2425682d5000a06f41de811b025200cc59d409b80062ebc0778f1d164a30f4550802505962bbc04d862b0c2e3cc41b044f7800630f40778201046608745778bd70bbe13dc61a862e800703bc61d80030c3e14445eb820b03ba2eba288c1dd0c7d06a60d48553098613cc79684df0cba1acc35685950a2118fe61d8baf042a129c577461f8c3e076c077461f8006080461e8c3b09e603bc5d784a9042a2bbc1ed8bc10c7630dc2a983c782fa0cfc30f8c31078e2c9231dc1e901dd187e01e8d0e87b70744077417d954205f46144003987603bc1ed8c370006187c0ee8aa08c3f000c61e86a70d9e197c30f8cb71781187e0e480ee800730f435386d30caa1b3c332865f01de2ebc2a28aa10c3e2f5c0e98003178118be0148cf48c3f1a9c3698655175e151455086cf0cbe03bc30f8bc11e1e3cc45778b25043603a230fcbaf0a8a2a840e980ee8bf7086c73e43db87b6077c07743db81de30ec1ed853983d62a82253c0fd00620c5a1edcbaf095230f407781d51782012c26383db03890b2e077821b109103be39980ee84af088432d41b78a0a3dbc32d40ef97de2a8407781b704ae08042538c3101ca0b3c577876d09fe0b2c61b82ff09c233ec59244e1804601f46e685c901390b3e072834b1852009c17c8f09186e159425182cf09c1129e100833d068a30a4577876d004e037c27f84a7187a15b47128b25009201f404e862b0c4e332c31886af186e132405b84ab86b61522253c34515de037c19e8c29004e18ec61b81cf17823d0c32e8629013a01ec6694257836e03bc5508bef04ae30c407284a715de008c052862b0c4212ac61b82ff06e2012c270c1cb178112ae07781b717de2a8412b84a715de008c61880e5014a18ac30b86270cca12ac5eb8f0d0902073c5e0804b038912ae0db80ef17de2a8412b84a715de008c61880e5014a189c33284ab0c62088c7128b250226012403e88c10fe219ec1bd80b689572bbc61e8649187a2fbc5508c3101ca088c6c58b2502261cc41ae87ee894f2a8412b8c3101ca0d2c11c8c2905f2129c18f884a894f009c0e78bc10096019430e861f0cbe1a4c169847d0389095e19e834518522bbc01380df014a18ac31386171996188433286af186e073c5e0804b1e8630f42558bd71e1a12040e241b781de2a845f78c3b094e2bbc011821301be029431586270c5e18b436486170c42199430d86711a3a2f5c0db8c310ac63c4c0f18c3709423cfa0dbc213036e30f406f84ab186e158412b44ab81be008c2b884c90b963d3c59241b79e861a9c0db44a7987603bc25582011daa196c61e8d391852129c5508f09186e05f672586af02fa1a0a255c84917de2a842558c3101ca02b43e444ab987603bc5508bef067e30a425384ab1e1230dc2b08e4b09c21aba255c33f1852129c0778aa117de08845eb84f5059630dc2b086950d5d0b2e0f180ee836f2f04096c1cf186d03be5508bef175e0094077812d15de3bfc32180df1852029419e84b70c56189c3168c310caa185c33286710bf63c7c0db8c3708fa11fc2558c3f059614e461e86f90cc6292c7128cc1164a3cbc5e0453981be18fa165c33d18620b2c5f7812d15de037c77f8f9b0a5e18fc61e84c90f82162c6888e4e825b2fbc5d78025068a0d2c6188c29095a0be422b82d304021dc434c86250a721a22077caa117de2ebc0128c3b042210f432b862d01de1c8c57740ef97de30ec5d782111542009421e86530cda03bc61885631e6503be5f78c3b175e12a41088aa1004a) (ReplayFast.packedGroup 6 0x804237853683572fbc5508b2501b20124001806f005e074c5e081cf06e230c40d58e0b03fa044c4108c990f3106ae5d78bef01b2000c0378bd70ee23c54129847f03550dc60178bef000601bc2548e0b03fa0d6c5778eff06e112a65d78bef000601bc4d08771067e094c6148abb0cdd074e01784f917de2a8459280d90092074c11381f883a700bc5f7800300de2f5c0e984a9038a120478a4227800601bc0178201044e088c0e2825315de2ebc23e89ad0cdd14de017834503a507ee5508b25009200bc19e8c291c9607ea288c025005e0d1457782091e32195c316851089e7037c0728aef068a30c2270c33d0d390b2e6c582cb040206e45d744df95de08041b8c07d0c6a33a205bcbef000601bc0178bd7010202dc318866b06e2094a254ce930ee10f6e017834515de2a84069802f078f0cd419e8e4a838b339c0e243718ee23a4c3b6436d85fe012c0178cb7168e1984614862306960dc4577435981ca0c9a167cbef005e08047128771059e1db2147c4af09920a3c30a41a7867a069a193c55d0b29074e001806f17ae1db41ac41bb8376074a165c2231b15096e27c8d0c84b32c3c1048b08835306a453242558772176c0ec860a841727e403788b883f73c4435741d988c2181429b41d398562a6c17e8c24836f37bc2c88c8083532a1c1048a80829f06a40a781b6837312940128cc28283050472d41a983522aca0dbcb1101ae2f9a0d4cadb01ba2b9a0a7c0e301aa2c7a026c04d15122b6c0708be6825314ac3dc402f805e072c5d78c3b029e2fbc1088129000601bc4898247036e053c001806f18762fbc61e8557129a30ec0a78bef187a155c5d78211000601bc017857d03b22a8467983aa829f2ebc61d8129029e0014577802f03a62a8479285fb1649053e01781d5186e30ec61e855309e604a40d4814f1e362bba0a7cc3d0aa6000c037821b029e331c0768105164a30c41ba835d13c506a6001806f04c6097c0a78913025b08545774129987600bc0d4812903722fbc2b0812c837304a40e4802e835719bc32a8f208353000c037802f025207240e781cd17de3b5455089130372090c59281a90e36161461880e50bc6208a0d4c57d07a504a661d8bd709ea000c037802f175e082c4898245047e07540e98c3702522a820a4c5871f25006e00d8149151105f610081fa829f128432d8317187a00f4018817c805f000c0378bc1187600bc61b814f17de15840d48aef0426244c12381e1000601bc55080df04b606ac33741a98e6600bc61b8c3b029e2fbc2b084a1000601bc5e08aa103de012c01d8255044214e43c080d10ef62c94712857d187a1e5c16589fb09e60c9c0d48df309bd095661d8bef0ac2000c0378ed506d9053e0f38aa103b6053c577802f186e000c0378c3b175e085478789130cb2091430d85fb164a3c943538c3c829f00bc61b800300de30ec12a80fd03ba00c418b8baf17ae082c489825f029e30f42a983d284ab30dc5e082550aa6053c61e425587a6128412f814f187a13cc1e341b997de000c0378c3b17ae3b5427a83da805f000c03781e917de30ec0178aef0426244c0f18246805f07a45f78c3b005e15442ab8563187a30c40f1833f185213245f7800300de30ec5d782110372244c329823f0cda172c592825301b20962017c1e318762f045f78255164a000c0378baf0422244c11f802f04b307b4550402f89520844001806f004a00bc6618c3d01ca30c42b884e084ab000c0378255175e0794550866701b22f5c12c866f0c2e3d0c12b8c3c84ab000c037821104aa19bc33686170d663c4c79745fd870e20822fdcf0f0cae18b410a80250a2117de5918207161d165666b8f4286b30d646724539810e088474045378872023c2a6450b8c12142c6cb414982922f9a289c22b1ce1144603e80d3013d13de2ea8ec889c313242e544c38ff201bc3e443d387a62172224c7d500de208a1edc0d91e2900be2ab802e86db336465b40b1840202c21b0c04b00f50c3621185f685ab108c71b42d3884a3922165c9f100de22ca164c94b00de216a0dec4bf0086097c0e141bb8376309c17f8a9883770bdc17c8a9c82f305e4619415982b230b20bccbab04162f4a0accbd104162ea20a4c0db1621046e0ac814907dd028e29b885c809b028c02640ef88c63a92052ce170335028e07280df15cd006e00d8a9b01ba29ba050c4491065027637e83df1ded00060508001014901ee0118064809b29940718aa6805f33647a1401b81ca036458f400381de076c5d7804d01de000c550807b17ae006c5778029041218bc3158655150612940f58c368037074c5e08baf00362c940f58c37098a00bc3548cba803708cc0744003975e000c077804d00be0f6c5e0809d1862006c5eb80a315de082408d81e9186d028e02580250ade0d2c1198c29095a0be416986990c4a019406882648037013400180ef149629340d8821d1e3a07f46698cc7164a2bbc00d808f037a12bc2648e330df102765d7804d067a0d146148aef095a01ec5eb82090c5e3ab478f407b809a3e04077404d82f218ec61b80a3178203bc0018c3b029e2bbc011804d164a01f406981bb013901360778003187618ec61b814f15de008c03d864f17ae01340ddc62b0357185c65b40a381de072403dcbaf01de000c61d863b186e053c5778029042a3c3c32b862d0c5e))))) (q (q (q (ReplayFast.packedGroup 6 0x18f4010812706bd00861528021023a1004003802909ba11041fc806f0f3211a435c869b0d621702010c2a5000e0082014c441054a0fe4037879908d21ae435886b71a7a1a9431e8987134a36946e18dfb13ba04742c9816f1acd0086037844107f21e641cd8468800f0a941fc8165027a1104232806f033a35640618073000e0474200807108a22fdc46d8127018a11a435a86b70d7219e433f863d0ce61ac47e287890f1a1e3c3c58987134a00842d38dfb0b2e167413485b7008e0a740bb827b050e0a44141828d0b8e00a409b85d3098a01fc24140c586f20c1c1c383290f1e1e2c3554007854a0fe4220806f077a001c0628468800f01bc1bc8307070e0304194837505261e3c3c583df000d0e6e03780c58d6e1a946e1891881870a5c0398002803f1c5c1c0801f103e031464c401f86f20e341c0801f103e00840618c9886d726541cd89788223059403781110f6a04ac48c42f387b220a2088c44102e634ec3da4007827a06746ac84d119ba064c0b4806906d600e400382f302210d960ce836488ff03045b74325827a0c9223ec55317f90c960c98f89064911ce53f8b7101be2b02045c3b50115116e095873c8813114c14983e5081107162a881c4888b027c61b43f58d760fd21f0c3e11a951016250868287eb0c0447043e18d7615021edc09f17dd0f1e1f68bad0c150e6e70c85b886e326ac037887686db0804101846f0e961d5c5db42038eb6080c3a8429984020a621b1c6f70e821bfa1adc4251b590d667038fce865b10fc3684327817635e2189c24b1cb10b8e5358b8e85c308145ee42338b6e38b210ecaff163609cc58541b5890a3a8209cc1671a6d02d61968a68813f02d4037809f129d02de03787f8816b214c2258cf70f92101477b8857043a027c05a8e11111502d604f84051afe082a04fc44b19ee130c04f813900de101477b80b51312270475a89a6816b3254225840508e60de403780b5036a02dc49341b5816a01bc4df89870cfa269209cc09f00de112c6e388c881c7059c43f40b785c60fec22d81390b6e0d8c36c409f90a6112c2028ef71afe371c67b8c95052e178404f80cb07c202dc41982950a5e10642c980e309ba31840da80a3180906d610c8229045e2f6c5da863915ed038e7da8880816f112442088a1115224b41fd80b5133d027e225840508e60de477b8d7f1b8e33dc64a81b5016e0e6c11982c1013e038c34340b7880a35fc05b421d8896371c41941b5843a210412881b4859f22f403789fc85972404037884481ab2cac06a8c0c835723740d542b18a2e302a138c5b5112d0996232816084a701bc428423380de1f44128806f09e2220a116c06f1099014e029811a836b211c41e81b51075089e408806f0f9908763f2806f0f8d07ee0b188e883a72d4c5ba82791695071622289528373174417041ab8356272c4d941ab85623d1446f41a780de159a071c38517b102de03788bb1172367c444409f80de1f6c6cf87cc813703740718a5e80f70384558405580de217a017c06f109d0096037885480072a84001806f005e00940d380551862275c070809b063d01560d38c37016e00bc5508025000601bc1a28aef0132244c1168baf0a8a195c34b86af067a30a2012c0b7005e06ac78e8bd7004a07245d781c5098500960d580b7000601bc5e081b91862015461e8025175e077c61b85590d82208a012caa1016e00bc0d58f1d1782015461e8f430cc2188c0dc8c3100962f5c001806f004a071403285fd104501560dc8c311542012c0d580b7005e015461b82ff0d820994100823315de177c011809f0b9201ea02ac02f09f23c745eb800300de292c25781df099215ac5d781c50e32208c38b882104ca365c6bc83870402182c22b805518510716001806f04ba03b41fa891283732a8402580b7005e06ac78e8bd7000601bc1a280f915de208c0dc83c7186d06e6001806f10421104017834515de0924550850d09b6077c6788baf103a08241898e2b185106ae05b8aa1000601bc59281ab1782075461b81b9187a0714618855905fe0d744ec8c9713c5071605b81ab1782075461b81c9175e2a8401281fa837302dc0d58bc103aa30dc0e48baf094a2a840128b25009200bc27c84d30a920d6c0e28bd7010206e461882ff00ca3d6430e41c5843a09c20dcc511154106ae0d38c37154206ac1b68c3083570f6c59241a783d202de5f78aa1005e13cc05b8bef1542000c037802f034e30c40e28c370aca0b2c0d581a718622fbc0e28c370aca2a84001806f03962ebc3b881b8838b075c0d5c1a7186202dc5f78aa1000601bc5e0804b06b230f416789130356089c5eb41ab8096000c037802f04a60714337866b08fa120432a86651e423e0c5d7823915dd069e05b86bf098502de5f78aa1000601bc0178b2501b206ac61b80b71862159417f882313b2044c1a5831e816f06ac61b8bef164a00bc05b84e1187902de0d38bef15422c9406c8049000601bc01780b71c1607f4138835b09bd02de269802f09f22fbc06c8049095602da0d3c1ab186e2fbc5508b2501b2000c037802f17821af40d38c3083572c945f78aa1000601bc0d58c3d03a6073c1938c310aba2532193c02f068a2ebc0128bef01b2000c0378aef1dfe01f4674866d0c52027a0e9cbef164a30f40178aa101b20124001806f17820c9c2638c31038a) (ReplayFast.packedGroup 6 0x2ae413b8afc840308042704415840233ba157c2010829060e0c182ae850f0804143428384020a0a2f1cd09055d0ece1d982ae818b031415745df9d560aba263c4c7055d003600682ae816f02dc15741b7836e0aba27bc4f7055d06061008180812f025c15744a5894a0aba094c129055d106620c82ae8bbb3b2415745db84021e022e9c2011e11173e3d582ae8b9708043b745c984021d3a2e3c2011d011706100876083f308040fc40e9840203a22dccf8d055d16d61008d6e8b5308047ae43af875e0aba2d3c20119a5142610085088b3b08046c545979d7e0aba2cac2011ce10da610083688b2338a415745678402331a2adc2011d3901de03b82ae8ab33af41574545840231ba237c20108dd15067a882ae8a6f0804776453184023892297c2011cad14b61008e9e8a57080432d452784021b5a292c2011951108e21182ae8a3f147c157451d8a3a0aba11bc237055d06fe0df82ae838708040e1423184620aba114c229055d08ee11d82ae846b08d4157422184420aba112c225055d08ae11582ae845f08bc15740af815e0aba111c223055d087e10f82ae842f085c157421b84360aba10cc219055d02a605482ae83ef08040fb426184c20aba12fc25f055d144629382ae848f091c157424184820aba285c52d055d13ce29582ae83830704157423d847a0aba278c2010a61097612e82ae89db1c1c15744eb8a5e0aba272c8af00de27a2056c0ad055d138607e8dca84d31f2c13487cc8373059c0dc44df8a0a106a05dc0bb1bfd05de05d8176830702ec0c140138176004a263c0bb1d05131605d8ee2864b02ec19241b7817606da255c0bb0a1512a605d8ee481df02ec07740a581760292145c0bb0515129605d87c0825302ec094445f8176117a250c0bb0bb9127e05d85a6892f02ec70b448d81761a7a241c0bb170d120605d886e88ff02ec272447d817638ca235c0bb09d9116e05d8dee80d302ec03444438176365a21bc0bb0d8910d605d8c84884702ec640441b8176127a20bca9b0ab22a7220ac48d1fd5104e5188a3f040a2862144cb8505122dda1efcaf7176a08245ed43d994d2084c54943cd8b520f321decb5516ee09d45c9439b8eba01bc3934397886e0aba1c2c41b08250dee0d881ad1f363a8c157423f847e2e64157436b890a3b721afc4231d950d6605d81b11cfd0cc61cb884c865f21ec44585b9117d035606a8afc865b125c121c243055d09161228ef1055d0aa64638943055224d2183c3f905230a7c6c482690d0e1a3433f8d69052211aa180ce5116a90abe424806f122506e615781b91c450a46207840d05210a36124828d05250b6e22885a50d0a0b6c26042ef939201bc44542eb870a0dfc4ec42c59bb6302c631856518b90a9600382c8852b0a545fc8c010aaa300a14ac2950abe1564603429588fa2fea149cc530aba158c62f428d8ab6159462c417187f205c2143cd39074e3f742c284eb1ce108361068bcc85070f5c6898b98825b30ec0968bae84f72d545c78215158108e66ec8d8104d9060e2288e3882ef10bc2148e991bdd05d63e58007101905be3eb8007105d04de58b80b5816a036406f8ab682570cc40ff41178abe2fa2088c1e1000503360038160818b10d4212835104720d3a061cbf1154a037c57840b7867a1e8a014c34f03fa0d42010cb6d0dda0d6200fcde30fc1004e04582ef1bc1001e03780071269003620080cd0a4a0d9c2d1849d0df616f430c84511d7a0ed423186bb0a1602441128e3306ae062c1e28e60800f110400680070222030c348400780de1e6c088800d000e0fd4088800d058a0b3a006c00d000e0594220806f002606b40d887170f160e24221864b0d6e244c31e852702ea025412f82408027001c220806f003e0fe400986910d6e1ae431e86b10f5a244c06284010042032c01484510a4a03342f685930b46127437d85b30b8900a634886b90d621adc31e83f902ca11040378173024e045c75989b1082e37ea010c0c500de110400f86910d6e18f435c86b107f238241b58eb31ace00a40938d950795004e00f800d000e04f4220806f0e32201440580b71bc635b42db84011052209c0658a77019a0a5429283670b26004c7e683e91b2e0de41978020822f01bc4c984171bf1031600f83970d221adc3528dc30f6902de1fc816500de20143fd87431c7604ac04a88271b1e114c29184150041007e0068007088201bc0888401016e1e744ed8991135e007c1c4844304d2032c32586b50d6e244c33f863d1ace149c09380c51aea1cac4c08e03053a219428540c580de276c16783f70b9e105c196402980de26c43618a008043262c4d4401f888201bc41289db13fe23944d7400d800e007c76d819d000e060c03783a7001a06cc3b9878b0f220dec03980970efe0a54608400d800e0e9c0ce8183001a007c09e8d5900e6098c14580bd022d007e0ce80070f6a0e9c1528165072e1d0c04a8fec800f0f4c22082a507f201bc00380210052047400f846901871adc31e8e671a2d007e1c68d17060204bc00f402980de116c48c4021800e0a9409e8463088201bc0ce8d5908fe0034010811d0052030c7708fcc818701d42d985b705d61dfc145402987021e440224021854a001c6f58127027a067423f806f00420e045c4402180de262411989a6800f0a941fc844100de001c3cc84690d6e)) (q (ReplayFast.packedGroup 6 0xa961f283dd063a079418d429b81be1dda13fc5450a05019e1c88c77197a09fa013c2fd0d5e009c033425984b22aca0fbc56706d2342c0fb422d845a219a14cc0d1016101ae243806a8143034405042959e0a08fa149c52905b506be2c7829a80af06bc02b41d38362074a147c49304810a360d9858b08350a1e2ea839b090614842c5849c85030a042c842558ade0a3a123c5bb04a908f628b83d281af1dd411e409b87ae091a03bc077154e026c06b427588960e6206bc0d714d901ee17987ce80ef01dc03d41a396d6068c55f426b89d60d4a02bc08300ae21e204dc09b0e9a2a9a134c899000e27ca11dcb4715a106062ad800903ee0602106ca3b147a10e20c0c1810b9208ec570820d030234c42e48ae1178e078c0e5855b006a2a445de8c0105fa128c24d8cb6847708dc10982e0846f2b641038af884632b045c7821316e1026e3a6809a830306042f4844f0b5506062f481810b55074e26484de839f26ac0038870836f159c1aa41998b3a044a0c9c5d5083105f60be855d0ac6319a0becc5b0273155c62e40e582a6055c0be40db82720cc206bc0dd01ae298a03bc0db00ed01ee55a80e500f504a62888128828f06940cc4129839e051c094823704620cc404f8193033a37640db82a50145073e0948237052e0cc42f48134832704a411b83311bb205f20a3c129046e0cc40c98147026906de5d18b3704f230320c9c2370566064a0ccc1d3165a2cc2094c129028f17a414b4129852e05540a88153028e08dc11d823107360cc4135828d050e04a415a81cf033203342cf82750186305c060826882531474279812908860fbc26881b684eb0f4c2a585171772307413a8c6a851b0cc43948a43145609d452d428985122da2145c7b513cd0a1e5228a2d04ea29720cac195166d09c60d58fb8848704d40a883bc826b0e145d28135183d073e0d582b7189a2ec413a8c16832709ac6ec83310b1a06ac6268bb104f22cf20bec78316a905ae5d98b3f04e6306209ac279167104463948a23143e09cc51240ab86020cc2017c0ab005d03be2f08296817f04bc43c40ab80de0cc404f80ab116a3ad444340ab88aa0152053c4430c1501de3a68ab501a62b72034c9c500de221a02ec4b909e1011603b80bf08ca011402e80ab00fe114c2ea82670a6e17c4053852d0a4e34ac1338069000502ae03b80bf08ca017413385371daa077400140a78172029a03bc25d017e119402e8077052e044203bc1bf035a01dc0ce814280ef01740558495008a032c0e081bf035a181c20c826d026a02f405c818d10f201dc1dd8d2b19ba03bc1e185ac826b011427b821f015a029c0ce813480d306b40344135835a0504034810e817f3b1416440ab86520e5405f804508a61754204816b08bd0116066805d07a6011429982a70a2d01fe25c8414808b218c055805d00fe06b409a813d008904d6762829702d205ac0348002808b0f4c138843f026a1a8c35a8467033a38740c98d59016603042a58243008a073c44f8c5d01e60a2a022c3a1008a05f462e41358b9a35342ff829d033602cc060813510ad09c6762885a8487303c44e8deb024e0f0443440ab9d8a01fc280886080ff3b141388287048608a42dc80ad09d602ac037805d07a60a3403f854b056101fe03780d105262be4000807f0c4e199479c87b0852703442ab84f50a962bec000807f18690a365e68bdd0ac2078c5ed427184ce01742ed80350005090e27580ad04ba090a055c2c9000e226c05585d110fd02ae02e81ad051a34c413880ab04ce176a138c007107e09c2146c05d000e16e40d6827191320fe444d83d304e222441df83810e161c343508d691cee11a4449840b09020c3c447428780ba17042dc821f07a6152c066853484fb0d4c1a884b9065613c20e7c387070222720bec381114905ee27583b281d70a541468561052501ae247832b08f901761d380eb00ba098428880ad022607942c2405d80ba148c0358d311fb901ae69883a700ba148c075826302fa114c5a4834f065617247fc81c3090a12d42a7817a80bb098c76282a510c206b40758299039e01742cc853710c601ac0d0827d10b5029e053816b012509f621f83631626143476a406b874e0454053806a839f0e9c0d680eb039e029c0ce806a839f0e9c075811303ca160a0bec03b006a044a035c141059901761d3827d00ba160413e805d014e14ec0be82991da9017605580a701d60e9c0d6846309720d3419c805d0a7e127425083270772117c21c801103160b3202ec1ad092e0e9c0e7805d08fe160a02ec0eb074e06b422f801100d6017472082cc839f0e9c0e7858284fb0e9c07581e1022503ae05c80eb0a22169c143845304fa0a6407a834d0ee909f60758511050e0d3425c83a704c6046401a81c281db136420d40eb850e113c1d68453053203b407580f51fba0cb466785310f4d03b6143844f074e03b41a48ccf04c60b62076c3a7050e114c1d6829906a603b42c0853104f91406037800713e90eb6143844f0b2e0eb466742878bda098c1d3828703c615fa143c3a70bda098c3b385ed074e140414381c104c603040d6854f0b0a12840f2818d012d0a1e13182868a0734c41a74501817202f4281850108bd17b605c85110b4e148c1318e930bd917ee003894a8bdb0a643ba445f88c62d440d6887908be010c1a844e195c6) (q (ReplayFast.packedGroup 6 0x32c1cd800d0465028e04f80a3056209a2051c6690301016e00b809f034a0cc43fc816f02ea01bc2db87d31a4a1b340b887fb0fb2015e2c98366802f0a5c13385e1012229fc0038ac1002e08a45b880df0985005e0948b8f00a22da40038ac10c722d52003c09100a2005c0038267052e04a42f08b6914fe2d545c785e50755005e1338234800f027c0d2805107360cc4133822f025202ac00b80cb02a2044400384b1095637640ca82cf0b3e028c7db8571031a05ac06e80e2800f044404f81a502a2099c05780ab045e024419881ef1bb2016c0ca8d2b00de001c02b82ab01c6036454b405b84ce08bc04f81a5012207bc0a880ab02523d1c1cd83311bb20e140ca8d2b098e016c2cf80a302963edc2df857c8223027c0d2833101cb1fe40ba816f00de1f4c1fc82910f99005e0a8801f0156099c117809f034a02441988017031a37640ca80e301b209cc54240178156027c0d28f4701ca0eec6958169022216ac2f38c7f002d04462c5844f0c063da42f3833702450396055809f034a03341988cc50b323eda055c29704ce10642eb8151066209b409a406180a2080c030409182a602440ab8dd903c202aa071c21d0661029e2c385ac81230784072833080c304a4120405180c2099c14b8129044a08641cd809f012201a402881ed014e038c00f8365021e0ad41f5834f093e3ac2071c2b50185029e133805103da0244030809f00d2089410c819d003e04dc36a80c280a301841338091027a087c112821907663c943b2819d0c02007c2698051026d024604880a700c20584071823705dd038e04880a700c205842208267052e038c10f83311b561a4414d86b70c7a05cc09383cb1bb209c2053c06103e206e2048c2c300c3099c10f8219012204bc0e38061027a04c2030c1c7014e12240978267052e024428285d508c2087c09482190c0207bc136815300e6051c2f5811100c1071e05384850122153400781c6814f02442a6800f1aca0a5c2ea826701220f1c28280a7025e087c10c82b3026318043b2412f84ce0a5c2ea84190122141414b839b0bd612c4221813081230a5c2ea8267041607b430485bb04da1834230821f06620acc04881351c9a062c1234091852e175430682b30122082c0eb81ed0c1216ec1f483ed08c20e6c0a881ff08a21da44d1812f031e0c920ffc26704da087c198875303fe3ac41de420b852e1754133860d02520864198809f0afa0e641058967125a0fe4159800711120a4444b43b384ce04a410c83ad8afa0e641e9419186f20e040c889e487330e646318c610aae3012053c39b0196029a139ca9704e629ca1ccce3f1812154c2b08c0a870b0cc45218a2b04e628821b1c4910912116c27642ad89fe13c2014c5670051002e0058bee8223044419841478662027c0a342778662313460b8277167901a62cc806f000e073c4fb82ad00d10d3e2128e14864f168c2d2841a822f0c9c2b18116864f30ac2b08be686472ba43bc8be8861f337c6674307806a1512030c06103fd00fe01f828e81db0f941dc80ec85570cc404f847481b7383c155864719721a0435a846d01b50b66037809f11f623a46bd88fe858700bc0378837108e367c42142bf80de0cc412887870586103c20686870d1a35346b489bb07a2116444682bf10f90a6e04f88931386279c066829a830301bc198809f030221d4456830711090ac6198809f1126225471e887081fb03f477a41fb876a1e520b2c94b000e214a071c0e302ca07ea071c0e31071091e2f385eb09620e6c09883e71916110a098c6fb03a6024412340bf826202fa0dcc89b113221fc0dc8838803f007c03782b0839722640e589ea80c331b404782408047008c03042cf80de027c2fd429b8662059414d88f918e232746e9429b86623a1c3d7423791fe356c4ff420581de0b3a0e5c06f0662027c134830f11fd0606458806f13d5002e124874b001608dc57781811a620c8c57981c3096a2bdc0f081cb047629a2005c2490426081461d8bdd06620604634829b007e002c16c429b842634c462781c3096a31840f081cb15560a6c5e14323866200fc00584e0811f023c65a4233813e0bbc43688b510f605bc105829f0f6d0476198809f00de04741348233039d0c3e74389f2803f007c3ed417d82fa3024605855517fd0c0652c8a41042228b2179c5dd09d60b52178cc951bee0e443728e4685d70bac4f1838b13a90b86221860885b70bc47c442d9983609dc5a042b1803e20a2113cbb917be082457d4167813e11347ca407b8a0a13e411f401f844e0cc404f85f902ce007c0ba8d4300f5059e11382b10662059c6ad87350f95007e00f87c68563027c2fc81610fa50a9e2e4822a854b0ed41458ccf11990a2e0ed82a5097e0ac42f083b5085a0ee41f2841f07ba34c42d781e303c20a9c38e83230bc60cf41ce8a3f05160cc42d08a55142e283c52880df0ac21122145c7fb09ca0944145889285630ed41528d3105620ee425f842f0b5a1062158c2a5149634c411a842d083e04a41aa83150e4218dc2f1822914a6295c51f8a111432158406f8830854f0f941ee83a11f410a961f283dd054e0a942ca84b518f50a9615382a5073e06b421683b907ca107c1ee83570a8a00d419081df08d6146c15842cd9462284c1028a3285631c0c20942a7885a107c15383570252292a153c2351495) (ReplayFast.packedGroup 6 0x73e0e785390696015c0ed81cf869600f411a834b007a0c5c01c403f8696073c01f820b876a0a2c66741cf86960cdc1a484391a620c045138d31060200f40e78317041501d603a8024853f0c7c012429b84520034381836c852f1084219817280f301e4012405580aa253a14ac54b18b90a4e1948e550049094e1c58f9882f7094c49a4025804a2512014c3a5089a00a40bd42918aea0a2213cc13102420be40c84141828209e4072428f8186037c0774289834e00bc17c8096850f03bc1ed80df005d0a0e0088cdb0e610a060d681b1000509de06e808084e711bc0014271836a0b6c05f4081818602040b1426d816a03b42a980da800f001c1b141bb800e06ea08bc007022d0966003825884d3001c1914267800e0bca03dc00700f5068e00381a28037001c00d41a9800e06a20bcc00702f10566003815884af001c1cb4249800e36f2123c0070b95091600385428483001c2ac423f800e105a11cc00706f508de00382388307001c0c14235800e0a0a119c0070bbd0136003804c829f001c0a7422f800e13da114c0070ee9089600383ae843f001c320421d800e0cb210cc007173d084e0038e4e8423001c140409b800e026a105c0071491081600385408407001c78041ff800e3bf20fac0071df507c6003829481af001c06b41d7800e2b3a0e8c0071729073e0038a288397001c57441c7800e2b920dcc0071639069e0038c28832b001c5e74191800e2f920c0c007184d05fe0038bbe82eb001c2fa4173800e17ca0b8c00717d905be0038a9e82cf001c5764163800e2eba0b0c007174d055600382448297001c11f4147800e291a0a1c007184105060038b3a826b001c54e4133800e2fa2098c00717cd04be0038ae6825b001c5324129800e2afa093c007161904960038b5a8247001c5b54121800e2a2208fc007164104760038b088223001c55940fd800e2a1a077c00715dd03b60038c3681cb001c61f40e3800e2c92066c2130169020610880b480cf001c02e870309f613f43b582cd0871011e0038bef19f22bba013c00708b610d46de401186521e4a001c007004e004474d8ef50ee2148c0808eb70005009e003802700223a6c2918184805b001c06b8345047d009e03880108007001c07e8002803b001c77a4011800e13ac0088bd7000e178459d80b5175e145401686d30caa10f2008c00709d608fc12f800709d600741228011004e0e6c263806d018d009e1cd84c7008e02bc09980af1bca114c0cf847908021cbc23180a90736125c1498cdf1f3a0cfc275816700ce054c27581670e5e0f4c2a582b501020ad40e280cd154631040138c46819b03342cf408180de069c11e8c4a803b001c27585ef000e13ac1228011003a02bc11f81330b4602b456481d1034a0acc144401d82a20072008c00709d60914008808105e217ba040c00700221cbc275816708ca152c0b0823d18790076275816701c5004600384f7000e048400884eb048a02a405685e10102007406481510281007600384eb047e00741f081e7018f001c0014081800e069406382b90e1e0aa45b18b4f17062c1427a808103e9038e00382b703562de2033ccdf0e5e019a06ec0070f51036e0038c3c8017001c00582571da9030e0038bee816f001c05b403386ba00ca020c2f5008102ee17c8e1f1b9902d60038c3a8157001c4de40a3800e3bca04fc1cd07ce03b204bc007186101c6003877080d3001c2fb8b1080c3001c5bd405b800e29ea02bc0071da9014600385ee808b001c5c0403f800e04b42d48039800e3a6a017c0071541007e003812c802f001c1bb400d8016001e048800704ce007c0938017033a0034726802f056a032c0228608805f0e6c0ce81bf0285007e00f8039002e099c003812907360d9412e811f056a127c017401f803e00e600b8007033a2cca00fc267002e024400380cb052e007c09e819d04ba118c0948155005e0eec08f8141018236fc028839b0bd63ac401c85bb08863a5c2e740398c12025c4c7402f80a200e401f8132803f04f40ce825d07362fdc03880bb015a043a00bc0171066005c0178852802f027c164801707f201bc19880ef0d221adc35c86a50d62370c00f88f905960b6409383cb0b2637ec46f401f802e0cc434886b70d4a370c0378949052e0fe4322812702c61a4435c86b10d6a32e41e585931c621c540bf401784ce0034114823500de04a41cd809f039623fc4f982051392356c4ff8367135e036c1bc8191088e27e2006c2670252001c028825d015a0a3a003c017013e069400680cd000e225445a86e7110d001e14b8017013e069400680cd003e001c048806900b6355c0c08057049202d40c680c280b7027c03480cd066209a443f81cf1136326c207873480af0e6c16082bf0d0e1a341e98d4d1ad20fd41978d2310e6228a006c297001a001c00b809f034a099c11480910662015c09b80e480af005c04f81a5001a099c0658f4707360634305860d0b1a0f9c26780570382128202bc18d031204f41cd8151024a06fc2628d490bd6114413b811d0b3d00361338297002e027c0d282cf0252001c0308249013e0cc40068895116a221c1b882c7053e1a1c34586790d6231f433a8e3100ae22b2006c017013e06940038061049204a402d80cb01460d9c2c9859f10a60b1c34586b1001a05c43d087470b6624b41438608801b)))) (q (q (ReplayFast.packedGroup 6 0x72612e84c2817b02f426140c18182130a05cc0b9098503ee07d84c2833b067426140f181e2130a00ec01d0985019e02b8066838f06a413e41c580ae0a6a096c41d0259009e140802680d71264035400780ae001a0e1c057055906e602b82668353015c135407f80ae01fa02ec05700b9069e02b84148333060426b419580ae16d20c9c05709e1064602b825683170604124418780ae09020c2c057055d060e02b82048303015c275417f85ea0ec20bcc2f505bd009618d802482e70c74012416f871e00920b3c3150049058e16b802482c30e840124159861600920a3c4ef0049050627380248273138c012413389d20092097c311004904a61ff8024824f0ba401241219e76352206dc03b0a96036a039c0730985047602b81928227015c1174111873a009207ec05708b603f2082c057030503f6211817481f3045c05a40298afe00a203bc07701eb044c261403b80760f4a075c21d06b2043a059c4610b7a0fba02bc0bb01d6114c059824700ad02ce05980eb800a0c1c13940d983ca0f9414583b706e6009406c824b05d6051a06cc431085e28dc51c82f7041902ce05d845301660872004c31f004a03640758009151903ae17b82ff1515036618f80d9004903860e38161041e0642066c187019903665fc8a8f05f22fd2066c189031610da05dc1e7000902ce1b4817281330df400b407d838e03340c84065826603340e540638b0a0f4a026c1dd0009012e1f18860807f05040b1403d843608ac0014033880e0092015c03f154900a607583d2803b09840228107000900265f982fd17f1001600e8009000a00a40428105048a0612014c1e90039005e42b806f128d0026002802f002e1bd4015803d009601940048161023a00a404c808503ea12bc026822705f201f402480d3006618cc31080628133002400b8029009600bc032811d01a6130c059801c805311bc01e4009813200ac002801d005200240424029817600f404c84ff005600142da8029018d02ee025802f00ca005c12c80d3098608240028195095a1bd400e80bb03ea02ce0868b6080cb00f400e8f1d009600ac00b818501ea2d82025c01d00960444015818501ea04a2025c02b003a012c030c0d1030901360018414809700742618061005e005c00281c7007a1bd400e8085025e0be402480b303aa075c03282550c3a3d340b3403d805600bc00280170dea007405a803d009a02141d486df05f21a6431280d903aa06140eb80d10096019206cc0b50dbe1a6431282f9042a03840ea836103a1013600b802b003a01340c2409980560262030c10d025100f60e3821502c100ae00b801f000a00f400e4017800a00740158017007b15e42bb8084802f03bc00e802f002e00f40ef8005003a02140c280d101f206e408f8777024d00f60178017000a007406984c3007a021408680d9024a034c19a806081b30074261800501fa0212015c02f002e001401e801d016a021406c802b01fa0612015c02b038e05fc0c0818501a20cd2015c18501a203e4090802b0d32189409c8361024d04e601586990c4a3732090c23b039503f6086805a81b3001401e8085003a15cc05a802f0562069c07680db1e46101201ec1df0039005e0e4801c8013043475b80c6800b001400e80170309001600e8017001200741e980d9007a041408080c70552001425983370705001605a8219000a05642af817881b3002400f80c7192a09bc667404d821a09ea004c00908de00740ed8002807708f403781c4801300ec19e84b7082a11bc1a5801d001206a40b781df047e0f4a004c00905ae009416e833d096e11bc1a5801d009a077c06c404d8386013206ec05509ba1112026c1f505fe0f7a004c34b096e013466782df00120cf42d380d9804a00740fa81a905fe07a41ef404d867a00ec1a3804c8133061400e404d9cba031a01dc017003b013400e834b0075020619080248077020401d80c68107278403788a680770074026834501020f4c042803b09ce1324012809904f100ee0428081003a00ec2018fac807735f401d40818076007414881208077007402684c30076006c04185c701b901a664a8024807700741a2804c803b0134040803b003a14e429780b501fa0074261806901b2030a096c42704fd007605a804d025a06641e98139022e174c00e4199825a002c14481219d52009207ec121040e03f2096c3a7025901360068229009a066415a812d00990ad615b804d056a044c2988582856f01342ce81130aea04b61d280c68133025c2ae80da809b130c147804d024204b41ec824b049e026405a8897056b0cf42ba824485670e7c0124245873e0914012405b971a016a158c017048905c604d8cb301ad043e08783f1098504e609c85630aaa05c209cc13902610aae098813305ee0642148c2910489021618f8084855332f41874263885e04aa11ac2e7004907e62d580e48377100c01240b19cba0092042c1bb004900fe62182f91889002e00585190696005c0fc82288017005c005800c803b14ac0a5400b802e002c0a5833f0a561602005c33f002e002c2c04017807e005c01e80850161005e00e803f085610c421281f7002d00761a5851903b607e400e40b184c602c201fc235007e34c406e8f81003908d601f823503b6003211ac03f003d073e1e285ae807f0d2c0e783490e2200fc131852500ad) (q (ReplayFast.packedGroup 6 0x1624010405388c6033421c81af0b12235c1ac80d480a3001c19f80af011211ca00dc04b08c2032c21c808f003202fc43c816d1a560694374401980da11cc0d28189026d001e0038003009600641984007800616ac0038511002702bc00184bf0b1205247318013018d001e25f80031a2216ac2c481491f2e076c0038013089e02bc25f804300a2082c0298e530106016403b801b0159020e2318427034a02b41aa4013815e01cc044801308c60692029c1ad00a602b405484c7014e34ac0d24053835a0b4c0418084802702bc021820b035a01cc044811b00a6004c0d240af8e5e0f4c22e800300960cc425f804300a2082c02a859b00d205e426e80b11b3611dc0a280af18c902c61e9805509ba12fc0018e631e061112057ce991e05022619882d100be01cc0ee81cd00f2000c02580af06f20cf41648d2307ee1ae4358869b01120c0c1ea82e51b22048c05a82a3024902be0398079042a2e2a00ec01d018d028610e876502560cec2278119063200a2044c305079e0c22042c8d710f1020e10e808d00ed01ee05580ac80df0b141e94015802a167a000c015000101ae00a884e80830054419403f896e064a01ec1b30362087c0bd402181de00bc06f8c0c800f000c7318007099207a40104007802a001c1e9822d0006012c02a859b012e31942af8c68804b06ec1fe81788043001c0be83d2803301542cd80e4800f1cbc3b18767003a001c0128138800f1d9c1988491090a000c00380210a2600f400c8491090a000c22783cc807b00840a98084804300843b3402580de025a010c00b04bd00662d7803e800f15ec3b38353037a0cc400180070922121410981cf0485001e3b38353037a055424880190a99000e0c0802100060a5c0cc40038042000c0038181007a1d9a003c02108a606041cd8025000e1f1407e85d9061a0d7c25f803d03e10096001872f0662008422981810736009403581a90332381425d804106560a3419381f50086026c0b5806f003901ae00a802500061cbc22981870042060402b80ad007a020c0148089090e01ec29e81fb00de028403580af0b32050c0f0818f003502be0d28b8a814300542318f3d0142286a044c181004200f4041802900ae02bc01284530006061c1cd832703ea2d242a74083873612c40cb406f86fe0222012c003073600940998196804b000c02b825f000600846c140038042060404180b10052082401280eb0006044c68a40258302008404180b1005213441e9805500de02ac4888453036a058c09483c3004903ae0c08021010602c4014839b01d6114c003811d091603f2075c39b097a065a058c08300de01541e9802108a6060401e81991c0a0cac05880eb036a152410c40eb8352094c0b1408383d2078c0c083d300de02ac010809b01060e2c09840ab802a04fa041c0570152114c0c0821109620e6c0a08196807b015c01e406f8042081a013c38701050086037818100ae008412f809b0152114c01381910316060c1314021802a01bc1168209004e0084229818100ae06440c5842f0852084c055804105aa02a409540ab802a0084037822d0426062c2eb842f0412009c1cd816f0202058c2d283c3020a01e409340a797ee1232037c1e100de075c0ea80c680df015c01382210372015c0df8027044201bc10484bd042e0de40c08165014e02ac0f082868157164c00a805507f605ec07585c50b863ae426e80aa81d7005437786f11ad21a3c0f988951b120dc2053c111025e058c0ac816701d60694231813d014e0fba075ce5302be04ec0754165841212f41e2816480a300cc2008178804f0604013805082ef00544294027800612f40138164827f09444294027880206040288453076a000c02b839b097a168c10080a9067e0a9c1e480bf00da04fc0c0839b0316009c214817709aa09c41d684cf00b10806001818103b60872093c127028202020cbc45b031505960c585d70b5904060c584290226060414b819108a6015c2d681b50962080c3848ca704360eb2037c45303020a92010c453046d0056111801500de044c100401580aa0084115804b02f6065c0b280150201065e11580210e5e0f4c26e804b02f60cc42cd81968457044c111c265004108064f681f882eb0ca4702850b06a200dc0bc416582c63de2080c1631ec502c6210843302e90086037894b02ca23240588949080205ec6ad89530042044c025402182f600841fc8054816301bc0b2894b18e21ad446480b112a6351c49340b187e601bc08989510efa0cc2044c389010500e604483450446013401c40898202088c058822b07a600140ee820101d201e404b803901120e241bf856f06ea020a115c1010aa20182058c72f08960f4c05882278716025a111c4a70009070e25c81c30445081e1038433031508561c482c8841f052c1a580d6828f051c1e940b1822202c20bfc32902fd083639783d284130604028420780ae02b40cc42058a220f4a0fac4bb02f102ae05583d283bf097c1e941298252058c1e4417f846a0dca068c0d102fd032606880c8834b03440d241198232130a08ac115098505860b084c280eb01d426140ad815a130a0ebc3a7098507561d284c283a30e5426140f781ee130a081c1030985043608684c2820304042614107820e130a079c0f30985042608484c28217042c26140ff81fe130a0d0c1a10985) (ReplayFast.packedGroup 6 0x14006850b002e026c0078015000a00342858017001e006c16a801902de01e4019836b00223f540404019800a006c00b800d0a1613040dc800f00020d6c16a80d1011616aa00bc00d000a0702006c00d008900560f580c6801b003c0068157018d0046002801b000200ec068854b18a2115c5dc400f800200141c98511001e097c10e400f84be011c1478043005d0036000872f02220e441e9800d001e11c4008805509ba005402980511e06132c26684c901662eb430740158e5e0f4c088800107220034007801100aa13742258f3d0312063400a803d0952293c62484c90241004601d854b15f62ab40698b29033e3cf2007c11100021cbc1e98391001e00ec02a80ab07f6137439f86dd0d62377c035400f82263f1a006c44b02ae0a12003c059005d0016000800500c215e4003801f00720112003c04d000b001413b8035035a0004009827703ca004402f8379000e069409e800d0452025414c80e9001e10dc14e80e7057a05da009c24b02ed0036000827703ca00440d28509038a004c1a084ff097215b404f800c8027000413b81e5002214240e283930086002c2b381a5027a0d6c03e8357033610ec14e827703ca0044032800105660bec164831302ed003623181f6800f001c01685090345001e000800d000e0e4c33b8043160d00360008299010e0032008c05700960004397811107a6093c287805509ba004c1a28c00801b0d1417140078462070c33b40018002004400381d707a607440b08017001a008419e807300b5005e0038017001b042c0064017802e001c0eb83d30022006405a40178002001c1a2801703c2043a00bc00701e60cf4000801100b60582000c00702c2075c1e9800109ba0152000c017000e040c07b8109002204d40e5811f000218ac31080490045005e003810303ae04340e2401384d2070c032401189b6001c0eb81d503a205841bc80110302012c00b82c908221ae434d8d7700be031a008c00703ae0754036800703ae004405681d50026026a008c4db000e075c1e9816103aa0de402b804b0162143c2b486e31ad2104416440078022079c0034011800e003600281c8800f028c01b800d00220074225847900ee12dc012854b034e096c2b58283000e03c40f740258022028c00e844b00ee12dc0278d4f0dca02740378025063201d200ec011006e003400e802b0052009c03785b105da3c0a015c00d006e00440518239003a02342a587491e760214003828306de12941a3825b0ad607bc267817502ba0ed40a64011806e028c006801d06a600fc28f804100ce152c2a38011018206ac039802a80cf003401b808900820f4c03381ab01050226020803701460034225804f06a206ac194854b0076312a020c0a3014e1ecc1a9804101ae022422e844b07450226020803f006e0aec00680370146019c2a5822501820042033c00d006e007401380c10e61009e1e9803b004e3172020c00d012e00dc02782b8807f028c1a9800d0112007201bc00d014601042308239007e023c08a8119017a02e401b8879092e0eec0b480a102e20d1c0338006811f0674020404f834211ea01fc0a3003a0d4c02780d7007e0104119808e809f028c1a981c3009e024c0518041015203c423d809881270104051808f833a0452027c0a3014a0d4c0e180410472023c01a804f0125029621281c70189024e04980a4809f013c07880b91cd621e2047c041014604640d080988083028c00e800d011e02dc03980f502f608cc003817700820a8401540b7801a028c0e24089845200fe27f81c3032a00fc044400d814602bc114800d00e6167407a40af8a220212047c0a3038a023c0518085013201cc65980f48133028c06b80978026025c1e9408f81460714042850b0a3e0f4c11c801d1a9e0f7402a84dd0132035c00380c50f661e1404782e0813300741e9805509ba353c1ee80a30896071405781d90652023e047809918ad02be0518239010a142c28f80cb05c101de10e81b7010901d606780f4803b007405780b7000e083c05180750a0e01da03ac0bf014602bc00e808500ea142c28f823905c102fe05780750526028c00e80850a22036a05bc075052602bc051801d010a14441e9850b0a3e08e43d9806905c200ec05b8294815303d40c6811880eb02bc051801d010a144403a817f046a02a4003823280eb007405780a3011e01d414f80071e92083a05bc2c90702005a00ec01d020e011200ec0690039023e1b584950992074c308808f06a502c61268176814702b40518004815f01d40024097818603b42b28096815300cc03a8172814f107c2168350810b02141a940a381f60112047c00702a9009e1be8026811b003403f836c8113028c07082f703fd0216003809a80df160c037408398962fc42ae8c4480ef01d407a4029896e12cc014405981c6034c077401b80b2006c0884059812201dc02c401b80b2024400d807784be031a036c10b018d016600380b680a7286450880d31439014657b8b2701a62aa200dc01b0419010e046804f019100862a8809b02960e6407f8f488037001c05b81e901b9006607685610185004e0f280c6800f000c025833100aa166c07280070006004c2d540078006001c199833b067e0cf405784bf0086082c0d6825f03ae0acc10e81790036014410e804b066201542cd81a508c6014c03680190872))) (q (ReplayFast.packedGroup 3 0x31b414c40158006001407c80050002007400a80d70a62053a00ec003000a0b1200dc0450036067c0ab800c8037001400081a502b6353a001c00103d2000c106817704a20f6a001c1ed0006012c26d8001066201542cd85c30dde35a400681471a8a0b22003c001071a0e2c03482c8800b011400383310006012c1a1800502a201542cd8f6903f10016002801a803302bc1e940178aa20362005c00b07a500562a8807e8023154402e400f8aa20612006c551018d001e0068487000e001428581c107d60552003c0050036003428588d506b6000400b809b001e00442258391090a048400a81eb000d005613683d28023) (q (ReplayFast.packedGroup 2 0x4002800b000e2ffa005c00900f500060028275000200240ef4001800a000411380790019002605d8003000a0024005800f01220a7a007c0090016000c00282ab00260002004c00500060024000824f022e3022004c01503fa01c400a80050002093c001834b001200c419c834d001e0044096801709f6) (ReplayFast.packedGroup 0 0x280010012006c0ef80188003001400180010012001c1028062800f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20482 : (runProg 6 (evenMask 217) (s20482,get4 s20482 0) p20482).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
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
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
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
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h30 h64 h76 h78 h84 h87 h90 h92 h93 h102 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u20 := (R u84 Z989 84)
  have u28 := (R u92 Z1413 92)
  have u91 := (R u92 (R u84 (R u76 Z1447 76) 84) 92)
  have u96 := (R u92 (R u84 (R u76 Z1456 76) 84) 92)
  have u124 := (R u92 (R u84 (R u76 Z1459 76) 84) 92)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s20482 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4824 u23 23) u87 87),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1095,(R Z5788 u96 96),Z1095,Z1095⟩,⟨(R u107 (R u76 Z2272 76) 107),Z7678,(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u1 Z206 1),(R (R Z5139 u78 78) u93 93),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1371,(R Z6784 u30 30),Z1371,Z1371⟩,(R u49 Z2495 49),Z3591⟩,⟨⟨Z393,(R Z5275 u96 96),Z393,Z393⟩,⟨Z1858,(R Z7053 u16 16),Z1858,Z1858⟩,(R u113 Z2718 113),Z3879⟩,⟨⟨(R Z748 u16 16),(R (R Z5597 u90 90) u91 91),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z2057,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),Z2057,Z2057⟩,(R Z2890 u128 128),(R Z4480 u91 91)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4863 u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1127,(R (R Z6230 u64 64) u128 128),Z1127,Z1127⟩,⟨(R u109 Z2315 109),(R Z7770 u30 30),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3353⟩,⟨⟨(R Z271 u38 38),(R Z5161 u78 78),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1575,(R (R (R Z6855 u30 30) u64 64) u128 128),Z1575,Z1575⟩,(R u49 Z2523 49),Z3684⟩,⟨⟨(R u65 Z440 65),(R (R (R (R Z5518 u23 23) u87 87) u90 90) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1887,(R Z7140 u30 30),Z1887,Z1887⟩,Z2771,Z4048⟩,⟨⟨Z812,(R (R (R Z5660 u91 91) u93 93) u124 124),Z812,Z812⟩,⟨(R u102 Z2088 102),Z7430,(R u102 Z2088 102),(R u102 Z2088 102)⟩,Z2965,Z4604⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5069 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1144,(R (R Z6492 u64 64) u128 128),Z1144,Z1144⟩,⟨(R u45 Z2333 45),Z7800,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3456⟩,⟨⟨Z335,(R (R Z5208 u23 23) u87 87),Z335,Z335⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R Z6931 u16 16) u64 64) u128 128),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,Z2574,Z3764⟩,⟨⟨(R u107 Z551 107),(R (R (R Z5540 u23 23) u87 87) u93 93),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u102 Z1983 102),(R (R Z7289 u64 64) u128 128),(R u102 Z1983 102),(R u102 Z1983 102)⟩,Z2819,(R Z4188 u78 78)⟩,⟨⟨(R u84 Z922 84),(R (R Z5710 u93 93) u96 96),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z2178,(R (R (R Z7538 u30 30) u64 64) u128 128),Z2178,Z2178⟩,(R Z3073 u64 64),Z4720⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R (R Z5113 u23 23) u78 78) u87 87),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1243,(R Z6715 u16 16),Z1243,Z1243⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7845 u64 64) u128 128),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3505⟩,⟨⟨Z366,(R Z5252 u91 91),Z366,Z366⟩,⟨Z1784,(R (R Z6981 u64 64) u128 128),Z1784,Z1784⟩,(R Z2651 u20 20),Z3830⟩,⟨⟨Z618,(R (R (R Z5574 u23 23) u87 87) u124 124),Z618,Z618⟩,⟨Z2017,(R (R Z7323 u16 16) u30 30),Z2017,Z2017⟩,Z2853,(R (R Z4388 u23 23) u87 87)⟩,⟨⟨(R u92 (R u84 Z1029 84) 92),(R Z5769 u96 96),(R u92 (R u84 Z1029 84) 92),(R u92 (R u84 Z1029 84) 92)⟩,⟨(R u107 Z2229 107),Z7638,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3158,(R Z4772 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4838 u91 91) u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1101,Z5803,Z1101,Z1101⟩,⟨(R u45 Z2298 45),(R (R Z7684 u64 64) u128 128),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u65 Z227 65),(R (R Z5144 u78 78) u93 93),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1477,(R Z6820 u30 30),Z1477,Z1477⟩,(R u113 Z2508 113),Z3615⟩,⟨⟨Z397,(R Z5300 u124 124),Z397,Z397⟩,⟨Z1863,(R Z7073 u30 30),Z1863,Z1863⟩,(R u113 Z2726 113),Z3883⟩,⟨⟨Z752,(R (R Z5610 u90 90) u96 96),Z752,Z752⟩,⟨Z2067,(R Z7383 u16 16),Z2067,Z2067⟩,(R u113 Z2924 113),(R Z4553 u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4867 u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1132,(R Z6316 u30 30),Z1132,Z1132⟩,⟨(R u109 Z2320 109),(R (R (R Z7781 u30 30) u64 64) u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3373⟩,⟨⟨(R u102 Z283 102),(R Z5174 u78 78),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1582,(R (R Z6877 u64 64) u128 128),Z1582,Z1582⟩,(R u49 Z2529 49),Z3715⟩,⟨⟨Z469,(R (R (R Z5526 u23 23) u87 87) u91 91),Z469,Z469⟩,⟨(R u109 (R u102 Z1918 102) 109),(R (R Z7171 u64 64) u128 128),(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,(R u102 Z2777 102),(R (R (R Z4136 u23 23) u78 78) u87 87)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5666 u91 91) u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z2092,(R Z7455 u30 30),Z2092,Z2092⟩,(R (R Z2994 u90 90) u124 124),Z4620⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z5088 u23 23) u78 78) u87 87),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1201,(R Z6588 u30 30),Z1201,Z1201⟩,⟨(R u109 Z2356 109),(R (R Z7811 u64 64) u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3463⟩,⟨⟨(R Z349 u87 87),(R (R (R Z5225 u23 23) u87 87) u96 96),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6939,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2602 113),Z3795⟩,⟨⟨(R u76 Z596 76),(R (R (R Z5545 u23 23) u87 87) u96 96),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u102 Z1987 102),(R Z7295 u16 16),(R u102 Z1987 102),(R u102 Z1987 102)⟩,(R Z2836 u87 87),(R Z4244 u124 124)⟩,⟨⟨(R u84 Z1016 84),(R (R (R Z5714 u93 93) u96 96) u124 124),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z2203,Z7573,Z2203,Z2203⟩,(R (R Z3078 u28 28) u64 64),(R (R (R Z4754 u23 23) u78 78) u87 87)⟩⟩,⟨⟨⟨(R u76 Z172 76),(R (R Z5120 u78 78) u90 90),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1255,(R (R Z6730 u64 64) u128 128),Z1255,Z1255⟩,⟨(R Z2457 u16 16),(R (R Z7851 u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3521⟩,⟨⟨Z380,(R (R Z5258 u93 93) u96 96),Z380,Z380⟩,⟨(R u107 Z1818 107),(R Z7004 u30 30),(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2666,Z3859⟩,⟨⟨(R u109 Z657 109),(R (R (R Z5578 u23 23) u87 87) u124 124),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z2022,(R (R (R Z7331 u16 16) u64 64) u128 128),Z2022,Z2022⟩,(R Z2866 u64 64),(R (R Z4408 u23 23) u87 87)⟩,⟨⟨(R u92 (R u84 Z1033 84) 92),(R Z5775 u96 96),(R u92 (R u84 Z1033 84) 92),(R u92 (R u84 Z1033 84) 92)⟩,⟨(R u107 Z2238 107),(R Z7655 u30 30),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3202,Z4777⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4849 u93 93) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1108,(R (R Z6026 u64 64) u128 128),Z1108,Z1108⟩,⟨(R u45 Z2306 45),(R Z7699 u30 30),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3263⟩,⟨⟨(R u65 Z239 65),(R (R Z5150 u78 78) u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1489 u30 30),Z6825,(R Z1489 u30 30),(R Z1489 u30 30)⟩,(R u113 Z2512 113),Z3620⟩,⟨⟨Z401,(R (R (R Z5419 u23 23) u87 87) u91 91),Z401,Z401⟩,⟨Z1874,(R Z7109 u30 30),Z1874,Z1874⟩,(R Z2755 u38 38),(R Z3980 u78 78)⟩,⟨⟨Z767,(R (R (R Z5614 u90 90) u96 96) u124 124),Z767,Z767⟩,⟨(R u102 Z2077 102),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u102 Z2077 102),(R u102 Z2077 102)⟩,Z2942,(R Z4562 u96 96)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4899,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1136,(R (R Z6446 u64 64) u128 128),Z1136,Z1136⟩,⟨(R u109 Z2324 109),(R (R (R Z7786 u30 30) u64 64) u128 128),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3382⟩,⟨⟨(R Z294 u78 78),(R (R Z5180 u78 78) u124 124),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1591,Z6889,Z1591,Z1591⟩,(R u113 Z2550 113),Z3733⟩,⟨⟨(R u76 Z500 76),(R (R (R Z5530 u23 23) u87 87) u91 91),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u109 Z1931 109),(R Z7186 u16 16),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2782,(R (R Z4150 u78 78) u96 96)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5670 u91 91) u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z2100,(R (R Z7467 u64 64) u128 128),Z2100,Z2100⟩,(R (R Z2998 u90 90) u124 124),Z4688⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R (R Z5104 u23 23) u78 78) u87 87) u93 93),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1221,Z6682,Z1221,Z1221⟩,⟨(R u109 Z2361 109),(R (R Z7831 u64 64) u128 128),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3488⟩,⟨⟨Z353,(R (R (R Z5232 u23 23) u87 87) u124 124),Z353,Z353⟩,⟨Z1731,(R (R Z6958 u64 64) u128 128),Z1731,Z1731⟩,(R u113 Z2613 113),Z3811⟩,⟨⟨(R u92 (R u76 Z603 76) 92),(R (R (R Z5549 u23 23) u87 87) u96 96),(R u92 (R u76 Z603 76) 92),(R u92 (R u76 Z603 76) 92)⟩,⟨(R u102 Z1991 102),(R Z7300 u16 16),(R u102 Z1991 102),(R u102 Z1991 102)⟩,Z2840,Z4352⟩,⟨⟨(R u92 (R u84 Z1020 84) 92),(R Z5734 u93 93),(R u92 (R u84 Z1020 84) 92),(R u92 (R u84 Z1020 84) 92)⟩,⟨(R u43 Z2213 43),(R Z7599 u30 30),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u45 Z3121 45),(R Z4761 u78 78)⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R (R Z5128 u78 78) u91 91) u96 96),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R (R Z1305 u90 90) u93 93),(R (R Z6747 u64 64) u128 128),(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,Z2479,Z3550⟩,⟨⟨Z384,(R (R Z5265 u93 93) u124 124),Z384,Z384⟩,⟨(R u107 Z1830 107),(R (R Z7015 u64 64) u128 128),(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R Z2675 u124 124),Z3864⟩,⟨⟨(R Z693 u16 16),(R (R Z5582 u23 23) u87 87),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z2043,(R (R (R Z7342 u16 16) u64 64) u128 128),Z2043,Z2043⟩,Z2872,(R (R Z4420 u23 23) u87 87)⟩,⟨⟨Z1042,(R Z5779 u96 96),Z1042,Z1042⟩,⟨Z2242,(R (R Z7666 u64 64) u128 128),Z2242,Z2242⟩,(R Z3207 u128 128),Z4808⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4857 u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1123,(R (R Z6098 u64 64) u128 128),Z1123,Z1123⟩,⟨(R u45 Z2311 45),(R (R Z7722 u64 64) u128 128),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3325⟩,⟨⟨Z261,(R (R (R Z5154 u78 78) u96 96) u124 124),Z261,Z261⟩,⟨(R (R (R Z1569 u78 78) u93 93) u96 96),(R Z6849 u30 30),(R (R (R Z1569 u78 78) u93 93) u96 96),(R (R (R Z1569 u78 78) u93 93) u96 96)⟩,(R u113 Z2517 113),Z3641⟩,⟨⟨Z405,(R (R (R (R Z5511 u23 23) u87 87) u90 90) u96 96),Z405,Z405⟩,⟨Z1879,(R Z7119 u30 30),Z1879,Z1879⟩,(R u102 Z2763 102),(R Z4012 u96 96)⟩,⟨⟨Z775,(R Z5634 u90 90),Z775,Z775⟩,⟨Z2082,(R Z7414 u30 30),Z2082,Z2082⟩,Z2958,(R Z4576 u96 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5063 u78 78) u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1140,Z6470,Z1140,Z1140⟩,⟨(R u109 Z2328 109),(R Z7791 u30 30),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3415⟩,⟨⟨Z328,(R (R Z5187 u78 78) u124 124),Z328,Z328⟩,⟨(R (R (R Z1622 u87 87) u93 93) u96 96),(R (R Z6916 u64 64) u128 128),(R (R (R Z1622 u87 87) u93 93) u96 96),(R (R (R Z1622 u87 87) u93 93) u96 96)⟩,(R u113 Z2555 113),Z3760⟩,⟨⟨(R u43 Z531 43),(R (R (R Z5536 u23 23) u87 87) u93 93),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u102 Z1979 102),(R (R Z7247 u64 64) u128 128),(R u102 Z1979 102),(R u102 Z1979 102)⟩,(R Z2810 u23 23),(R Z4172 u78 78)⟩,⟨⟨(R Z906 u20 20),(R (R Z5695 u91 91) u124 124),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z7487 u64 64) u128 128),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u43 Z3018 43),Z4704⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z5109 u23 23) u78 78) u87 87),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1226 u20 20) u23 23),(R (R Z6700 u64 64) u128 128),(R (R Z1226 u20 20) u23 23),(R (R Z1226 u20 20) u23 23)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7837,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3496⟩,⟨⟨Z359,(R (R Z5237 u90 90) u96 96),Z359,Z359⟩,⟨Z1772,(R (R Z6970 u64 64) u128 128),Z1772,Z1772⟩,Z2626,Z3825⟩,⟨⟨(R u76 Z609 76),(R (R Z5566 u23 23) u87 87),(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R u102 Z1995 102),(R Z7308 u16 16),(R u102 Z1995 102),(R u102 Z1995 102)⟩,Z2846,(R (R (R Z4378 u23 23) u87 87) u93 93)⟩,⟨⟨(R u84 Z1025 84),(R Z5757 u96 96),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u43 Z2224 43),Z7614,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u109 Z3139 109),(R Z4766 u78 78)⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),(R (R Z5134 u78 78) u91 91),(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨Z1327,(R Z6767 u16 16),Z1327,Z1327⟩,(R Z2485 u128 128),Z3572⟩,⟨⟨Z389,(R Z5271 u96 96),Z389,Z389⟩,⟨Z1850,(R (R Z7033 u64 64) u128 128),Z1850,Z1850⟩,(R u113 Z2708 113),Z3874⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R (R Z5588 u90 90) u91 91) u96 96),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z2049,(R (R Z7362 u16 16) u30 30),Z2049,Z2049⟩,Z2882,(R (R Z4458 u90 90) u124 124)⟩,⟨⟨(R (R Z1090 u87 87) u93 93),(R (R Z5783 u96 96) u124 124),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨(R u43 Z2248 43),Z7673,(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3211,(R (R (R Z4816 u23 23) u87 87) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4825 u23 23) u87 87),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1096,Z5796,Z1096,Z1096⟩,⟨(R u107 Z2273 107),Z7679,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3237⟩,⟨⟨(R u65 Z221 65),(R (R Z5141 u78 78) u93 93),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1381 u28 28),Z6786,(R Z1381 u28 28),(R Z1381 u28 28)⟩,(R u49 Z2505 49),Z3595⟩,⟨⟨Z394,(R Z5276 u96 96),Z394,Z394⟩,⟨Z1859,(R Z7056 u16 16),Z1859,Z1859⟩,(R u113 Z2719 113),Z3880⟩,⟨⟨(R Z749 u16 16),(R (R (R Z5598 u90 90) u93 93) u96 96),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z2058,(R Z7373 u16 16),Z2058,Z2058⟩,(R Z2891 u128 128),(R Z4496 u91 91)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4864 u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1128,(R Z6234 u16 16),Z1128,Z1128⟩,⟨(R u109 Z2316 109),(R (R (R Z7775 u30 30) u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3357⟩,⟨⟨(R Z272 u38 38),(R Z5164 u78 78),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1576,Z6860,Z1576,Z1576⟩,(R u49 Z2525 49),Z3707⟩,⟨⟨(R u65 Z449 65),(R (R (R Z5519 u23 23) u87 87) u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1888,(R Z7141 u30 30),Z1888,Z1888⟩,(R u102 Z2774 102),(R Z4124 u78 78)⟩,⟨⟨(R u76 Z821 76),(R (R Z5662 u91 91) u93 93),(R u76 Z821 76),(R u76 Z821 76)⟩,⟨(R u102 Z2089 102),(R (R Z7433 u64 64) u128 128),(R u102 Z2089 102),(R u102 Z2089 102)⟩,Z2978,Z4608⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5070 u78 78) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1145,(R (R Z6530 u64 64) u128 128),Z1145,Z1145⟩,⟨(R u45 Z2335 45),(R (R Z7802 u64 64) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3458⟩,⟨⟨Z341,(R (R (R Z5222 u23 23) u87 87) u90 90),Z341,Z341⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z6933,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,(R u49 Z2576 49),Z3767⟩,⟨⟨(R u107 Z556 107),(R (R (R Z5541 u23 23) u87 87) u93 93),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u102 Z1984 102),(R (R Z7292 u64 64) u128 128),(R u102 Z1984 102),(R u102 Z1984 102)⟩,Z2821,(R (R Z4200 u23 23) u87 87)⟩,⟨⟨(R Z934 u90 90),(R (R Z5711 u93 93) u96 96),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z2197,(R (R Z7563 u64 64) u128 128),Z2197,Z2197⟩,(R (R Z3074 u28 28) u64 64),(R Z4724 u124 124)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R (R Z5114 u23 23) u78 78) u87 87),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u84 Z1246 84),Z6719,(R u84 Z1246 84),(R u84 Z1246 84)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7847 u64 64) u128 128),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3506⟩,⟨⟨Z369,(R Z5253 u91 91),Z369,Z369⟩,⟨(R u43 Z1789 43),(R (R Z6991 u64 64) u128 128),(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2660,Z3831⟩,⟨⟨(R u45 Z622 45),(R (R Z5575 u23 23) u87 87),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z2018,(R Z7324 u16 16),Z2018,Z2018⟩,Z2856,(R (R Z4396 u23 23) u87 87)⟩,⟨⟨(R u92 (R u84 Z1030 84) 92),(R Z5770 u96 96),(R u92 (R u84 Z1030 84) 92),(R u92 (R u84 Z1030 84) 92)⟩,⟨(R u107 Z2230 107),(R (R Z7642 u64 64) u128 128),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R (R Z3181 u30 30) u64 64),(R Z4773 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4839 u91 91) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1102,Z5816,Z1102,Z1102⟩,⟨(R u45 Z2299 45),(R (R Z7686 u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u65 Z231 65),(R (R (R Z5145 u78 78) u93 93) u124 124),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1484,Z6822,Z1484,Z1484⟩,(R u113 Z2509 113),Z3616⟩,⟨⟨Z398,Z5301,Z398,Z398⟩,⟨Z1864,(R (R Z7081 u64 64) u128 128),Z1864,Z1864⟩,Z2731,Z3884⟩,⟨⟨Z753,(R (R Z5611 u90 90) u96 96),Z753,Z753⟩,⟨Z2068,(R (R (R Z7387 u16 16) u64 64) u128 128),Z2068,Z2068⟩,(R u113 Z2928 113),(R Z4554 u96 96)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4874,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1133,(R (R Z6346 u64 64) u128 128),Z1133,Z1133⟩,⟨(R u109 Z2321 109),(R Z7782 u30 30),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3375⟩,⟨⟨(R u102 Z286 102),(R Z5177 u78 78),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1584,(R (R Z6880 u64 64) u128 128),Z1584,Z1584⟩,(R u49 Z2531 49),Z3718⟩,⟨⟨Z478,(R (R (R Z5527 u23 23) u87 87) u91 91),Z478,Z478⟩,⟨(R u109 (R u102 Z1924 102) 109),(R (R Z7172 u64 64) u128 128),(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,Z2778,(R (R Z4140 u78 78) u90 90)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5667 u91 91) u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z2093,(R Z7456 u30 30),Z2093,Z2093⟩,(R (R Z2995 u90 90) u124 124),Z4676⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5093 u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1215,(R (R (R Z6598 u30 30) u64 64) u128 128),Z1215,Z1215⟩,⟨(R u109 (R u102 Z2357 102) 109),(R (R Z7816 u64 64) u128 128),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,Z3464⟩,⟨⟨(R Z350 u87 87),(R (R Z5226 u23 23) u87 87),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6942,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2603 113),Z3799⟩,⟨⟨(R u92 (R u76 Z597 76) 92),(R (R (R Z5546 u23 23) u87 87) u96 96),(R u92 (R u76 Z597 76) 92),(R u92 (R u76 Z597 76) 92)⟩,⟨(R u102 Z1988 102),(R Z7296 u16 16),(R u102 Z1988 102),(R u102 Z1988 102)⟩,(R Z2837 u87 87),Z4252⟩,⟨⟨(R u92 (R u84 Z1017 84) 92),(R (R Z5716 u93 93) u96 96),(R u92 (R u84 Z1017 84) 92),(R u92 (R u84 Z1017 84) 92)⟩,⟨Z2204,Z7574,Z2204,Z2204⟩,Z3105,(R (R Z4756 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u84 Z173 84),(R (R Z5121 u78 78) u90 90),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R (R (R Z1301 u90 90) u91 91) u93 93),(R Z6732 u16 16),(R (R (R Z1301 u90 90) u91 91) u93 93),(R (R (R Z1301 u90 90) u91 91) u93 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7852 u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3545⟩,⟨⟨Z381,(R Z5259 u93 93),Z381,Z381⟩,⟨(R u107 Z1819 107),(R Z7005 u30 30),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u84 Z2667 84),Z3860⟩,⟨⟨(R u109 Z659 109),(R (R Z5579 u23 23) u87 87),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z2028,(R (R Z7334 u16 16) u30 30),Z2028,Z2028⟩,Z2867,(R (R (R Z4412 u23 23) u87 87) u124 124)⟩,⟨⟨(R u84 Z1034 84),(R (R Z5776 u96 96) u124 124),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u107 Z2239 107),(R Z7656 u30 30),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3203,Z4782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4850 u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1111,(R Z6066 u30 30),Z1111,Z1111⟩,⟨(R u45 Z2308 45),(R Z7703 u30 30),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3319⟩,⟨⟨Z244,(R (R Z5151 u78 78) u96 96),Z244,Z244⟩,⟨(R Z1490 u30 30),(R (R Z6828 u64 64) u128 128),(R Z1490 u30 30),(R Z1490 u30 30)⟩,(R u113 Z2513 113),Z3633⟩,⟨⟨Z402,(R (R (R Z5421 u23 23) u87 87) u96 96),Z402,Z402⟩,⟨Z1875,Z7112,Z1875,Z1875⟩,(R Z2757 u38 38),(R (R Z3996 u23 23) u87 87)⟩,⟨⟨Z772,(R (R Z5615 u90 90) u96 96),Z772,Z772⟩,⟨(R u102 Z2078 102),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u102 Z2078 102),(R u102 Z2078 102)⟩,Z2946,(R Z4570 u96 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5059 u23 23) u78 78) u87 87),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1137,(R Z6458 u30 30),Z1137,Z1137⟩,⟨(R u109 Z2325 109),(R Z7787 u30 30),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3385⟩,⟨⟨Z300,(R Z5183 u78 78),Z300,Z300⟩,⟨(R (R (R (R Z1619 u87 87) u91 91) u93 93) u96 96),(R Z6892 u30 30),(R (R (R (R Z1619 u87 87) u91 91) u93 93) u96 96),(R (R (R (R Z1619 u87 87) u91 91) u93 93) u96 96)⟩,(R u113 Z2551 113),Z3756⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (R (R Z5531 u23 23) u87 87) u91 91),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u102 Z1970 102),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u102 Z1970 102),(R u102 Z1970 102)⟩,Z2787,(R (R Z4152 u78 78) u96 96)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5671 u91 91) u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7478 u64 64) u128 128),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2999,Z4692⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R (R Z5105 u23 23) u78 78) u87 87) u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1222 u20 20) u23 23),(R (R Z6686 u64 64) u128 128),(R (R Z1222 u20 20) u23 23),(R (R Z1222 u20 20) u23 23)⟩,⟨(R u109 (R u102 Z2363 102) 109),Z7833,(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,Z3489⟩,⟨⟨Z354,(R (R Z5233 u23 23) u87 87),Z354,Z354⟩,⟨(R Z1754 u38 38),Z6959,(R Z1754 u38 38),(R Z1754 u38 38)⟩,(R u113 Z2614 113),Z3813⟩,⟨⟨(R u92 (R u76 Z605 76) 92),(R (R (R Z5550 u23 23) u87 87) u96 96),(R u92 (R u76 Z605 76) 92),(R u92 (R u76 Z605 76) 92)⟩,⟨(R u102 Z1992 102),(R Z7305 u16 16),(R u102 Z1992 102),(R u102 Z1992 102)⟩,Z2841,(R Z4360 u124 124)⟩,⟨⟨(R u84 Z1021 84),(R (R Z5740 u93 93) u124 124),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u43 Z2214 43),(R Z7600 u30 30),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u45 Z3125 45),(R Z4763 u78 78)⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),(R (R Z5129 u78 78) u91 91),(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨Z1315,(R (R Z6763 u64 64) u128 128),Z1315,Z1315⟩,(R Z2482 u128 128),Z3564⟩,⟨⟨Z386,(R Z5267 u93 93),Z386,Z386⟩,⟨Z1833,(R (R Z7021 u64 64) u128 128),Z1833,Z1833⟩,(R u49 Z2682 49),Z3866⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R (R Z5584 u23 23) u87 87) u124 124),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z2044,(R (R Z7344 u16 16) u30 30),Z2044,Z2044⟩,Z2876,(R (R Z4430 u90 90) u96 96)⟩,⟨⟨(R Z1065 u23 23),(R (R Z5780 u96 96) u124 124),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u43 Z2243 43),Z7667,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R Z3208 u128 128),(R (R (R Z4813 u23 23) u87 87) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4858 u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1124,Z6148,Z1124,Z1124⟩,⟨(R u45 Z2312 45),(R (R Z7729 u64 64) u128 128),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3328⟩,⟨⟨Z268,(R (R Z5156 u78 78) u96 96),Z268,Z268⟩,⟨(R (R (R Z1571 u78 78) u90 90) u96 96),(R Z6850 u30 30),(R (R (R Z1571 u78 78) u90 90) u96 96),(R (R (R Z1571 u78 78) u90 90) u96 96)⟩,(R u113 Z2518 113),Z3654⟩,⟨⟨Z406,(R (R (R Z5514 u23 23) u87 87) u90 90),Z406,Z406⟩,⟨Z1884,(R (R Z7127 u64 64) u128 128),Z1884,Z1884⟩,(R u102 Z2768 102),Z4016⟩,⟨⟨Z776,(R (R (R Z5653 u91 91) u93 93) u96 96),Z776,Z776⟩,⟨Z2085,Z7419,Z2085,Z2085⟩,Z2959,(R (R Z4578 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5064 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1141,Z6474,Z1141,Z1141⟩,⟨Z2329,(R (R (R Z7793 u30 30) u64 64) u128 128),Z2329,Z2329⟩,Z3451⟩,⟨⟨Z330,(R Z5189 u78 78),Z330,Z330⟩,⟨(R (R (R Z1623 u87 87) u91 91) u96 96),(R Z6917 u16 16),(R (R (R Z1623 u87 87) u91 91) u96 96),(R (R (R Z1623 u87 87) u91 91) u96 96)⟩,(R u113 Z2556 113),Z3761⟩,⟨⟨(R u107 (R u76 Z542 76) 107),(R (R (R Z5537 u23 23) u87 87) u93 93),(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨(R u102 Z1980 102),(R (R (R Z7264 u30 30) u64 64) u128 128),(R u102 Z1980 102),(R u102 Z1980 102)⟩,Z2815,(R Z4176 u78 78)⟩,⟨⟨(R Z907 u20 20),(R Z5697 u91 91),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7488 u64 64) u128 128),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u107 Z3037 107),Z4708⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z5110 u23 23) u78 78) u87 87),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1227 u20 20),(R (R Z6710 u64 64) u128 128),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7839 u64 64) u128 128),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3498⟩,⟨⟨Z360,(R (R Z5244 u90 90) u124 124),Z360,Z360⟩,⟨(R u102 Z1774 102),(R Z6973 u30 30),(R u102 Z1774 102),(R u102 Z1774 102)⟩,Z2628,Z3826⟩,⟨⟨(R u92 (R u76 Z610 76) 92),(R (R Z5570 u23 23) u87 87),(R u92 (R u76 Z610 76) 92),(R u92 (R u76 Z610 76) 92)⟩,⟨Z1996,(R (R Z7311 u16 16) u30 30),Z1996,Z1996⟩,Z2847,(R (R (R Z4380 u23 23) u87 87) u93 93)⟩,⟨⟨(R u92 (R u84 Z1026 84) 92),(R (R Z5758 u96 96) u124 124),(R u92 (R u84 Z1026 84) 92),(R u92 (R u84 Z1026 84) 92)⟩,⟨(R u43 Z2225 43),(R (R Z7626 u64 64) u128 128),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u109 Z3143 109),(R Z4767 u78 78)⟩⟩,⟨⟨⟨Z194,(R (R (R Z5135 u78 78) u91 91) u124 124),Z194,Z194⟩,⟨(R (R Z1328 u28 28) u30 30),(R (R Z6770 u16 16) u30 30),(R (R Z1328 u28 28) u30 30),(R (R Z1328 u28 28) u30 30)⟩,(R Z2486 u128 128),Z3574⟩,⟨⟨Z390,(R Z5272 u96 96),Z390,Z390⟩,⟨Z1851,(R (R Z7035 u64 64) u128 128),Z1851,Z1851⟩,(R u113 Z2712 113),Z3875⟩,⟨⟨Z724,(R (R Z5591 u90 90) u91 91),Z724,Z724⟩,⟨Z2054,(R (R Z7365 u16 16) u30 30),Z2054,Z2054⟩,(R Z2887 u128 128),(R (R Z4460 u90 90) u124 124)⟩,⟨⟨(R Z1091 u87 87),(R Z5784 u96 96),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u43 Z2250 43),Z7674,(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R Z3232 u64 64),(R (R Z4820 u23 23) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4828 u90 90) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1098,Z5801,Z1098,Z1098⟩,⟨(R u107 (R u76 Z2275 76) 107),(R (R Z7681 u64 64) u128 128),(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,Z3252⟩,⟨⟨(R u65 Z225 65),(R (R Z5142 u78 78) u93 93),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1382 u28 28),(R (R Z6792 u64 64) u128 128),(R Z1382 u28 28),(R Z1382 u28 28)⟩,(R u113 Z2506 113),Z3613⟩,⟨⟨Z395,Z5283,Z395,Z395⟩,⟨Z1860,(R Z7060 u16 16),Z1860,Z1860⟩,(R u113 Z2720 113),Z3881⟩,⟨⟨Z750,(R (R Z5604 u90 90) u93 93),Z750,Z750⟩,⟨Z2059,(R (R (R Z7376 u16 16) u64 64) u128 128),Z2059,Z2059⟩,(R Z2892 u128 128),(R (R Z4504 u91 91) u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4865 u96 96) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1129,(R Z6250 u16 16),Z1129,Z1129⟩,⟨(R u109 Z2317 109),(R Z7776 u30 30),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3359⟩,⟨⟨(R Z273 u38 38),(R Z5172 u78 78),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1578,(R (R Z6862 u64 64) u128 128),Z1578,Z1578⟩,(R u49 Z2526 49),Z3708⟩,⟨⟨Z455,(R (R (R (R Z5521 u23 23) u87 87) u91 91) u93 93),Z455,Z455⟩,⟨Z1889,(R (R (R Z7144 u30 30) u64 64) u128 128),Z1889,Z1889⟩,Z2775,(R Z4132 u78 78)⟩,⟨⟨(R (R Z827 u78 78) u96 96),(R (R Z5663 u91 91) u96 96),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨(R u102 Z2090 102),(R (R Z7443 u64 64) u128 128),(R u102 Z2090 102),(R u102 Z2090 102)⟩,Z2989,(R Z4612 u124 124)⟩⟩,⟨⟨⟨Z87,(R Z5071 u78 78),Z87,Z87⟩,⟨Z1146,(R (R Z6532 u64 64) u128 128),Z1146,Z1146⟩,⟨(R u45 Z2336 45),(R (R Z7807 u64 64) u128 128),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3460⟩,⟨⟨Z344,(R (R (R Z5223 u23 23) u87 87) u91 91),Z344,Z344⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z6934,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,(R u49 Z2579 49),Z3773⟩,⟨⟨(R u76 Z592 76),(R (R (R Z5542 u23 23) u87 87) u96 96),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u102 Z1985 102),(R Z7293 u16 16),(R u102 Z1985 102),(R u102 Z1985 102)⟩,Z2834,Z4232⟩,⟨⟨(R (R Z959 u20 20) u23 23),(R (R Z5712 u93 93) u96 96),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z2201,(R Z7569 u30 30),Z2201,Z2201⟩,(R (R Z3075 u28 28) u64 64),(R Z4728 u124 124)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R (R Z5115 u78 78) u90 90) u91 91),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R Z1251 u87 87) u96 96),(R Z6722 u30 30),(R (R Z1251 u87 87) u96 96),(R (R Z1251 u87 87) u96 96)⟩,⟨Z2435,(R (R Z7848 u64 64) u128 128),Z2435,Z2435⟩,Z3517⟩,⟨⟨Z372,(R (R Z5255 u91 91) u124 124),Z372,Z372⟩,⟨(R u43 Z1793 43),(R Z7002 u30 30),(R u43 Z1793 43),(R u43 Z1793 43)⟩,(R u84 Z2661 84),Z3854⟩,⟨⟨(R u45 Z628 45),(R (R Z5576 u23 23) u87 87),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z2020,(R Z7325 u16 16),Z2020,Z2020⟩,Z2859,(R (R Z4400 u23 23) u87 87)⟩,⟨⟨(R u84 Z1031 84),(R (R Z5771 u96 96) u124 124),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u107 Z2232 107),(R Z7653 u30 30),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R (R Z3182 u30 30) u64 64),(R Z4774 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4844 u91 91),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1105,Z5839,Z1105,Z1105⟩,⟨(R u45 Z2300 45),(R (R Z7687 u64 64) u128 128),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R Z3261 u128 128)⟩,⟨⟨(R u65 Z232 65),(R (R Z5147 u78 78) u93 93),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1487 u30 30),Z6823,(R Z1487 u30 30),(R Z1487 u30 30)⟩,(R u113 Z2510 113),Z3618⟩,⟨⟨Z399,(R Z5307 u124 124),Z399,Z399⟩,⟨Z1866,(R Z7086 u30 30),Z1866,Z1866⟩,Z2734,Z3885⟩,⟨⟨Z758,(R (R Z5612 u90 90) u96 96),Z758,Z758⟩,⟨Z2069,(R (R (R Z7391 u16 16) u64 64) u128 128),Z2069,Z2069⟩,(R u113 Z2934 113),(R Z4555 u96 96)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4875,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1134,(R (R Z6348 u64 64) u128 128),Z1134,Z1134⟩,⟨(R u109 Z2322 109),(R Z7783 u30 30),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3378⟩,⟨⟨(R u102 Z289 102),(R Z5178 u78 78),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1585,(R (R Z6882 u64 64) u128 128),Z1585,Z1585⟩,(R u49 Z2532 49),Z3719⟩,⟨⟨(R Z483 u12 12),(R (R (R Z5528 u23 23) u87 87) u91 91),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u109 (R u102 Z1925 102) 109),(R Z7173 u16 16),(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,(R u102 Z2779 102),(R (R Z4142 u78 78) u91 91)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5668 u91 91) u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z2094,(R Z7457 u30 30),Z2094,Z2094⟩,(R (R Z2996 u90 90) u124 124),Z4680⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R (R Z5102 u23 23) u78 78) u87 87) u90 90),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1216,(R (R (R Z6600 u30 30) u64 64) u128 128),Z1216,Z1216⟩,⟨(R u109 Z2358 109),(R (R Z7817 u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3465⟩,⟨⟨(R Z351 u87 87),(R (R Z5229 u23 23) u87 87),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z6945 u64 64) u128 128),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2604 113),Z3800⟩,⟨⟨(R u92 (R u76 Z599 76) 92),(R (R (R Z5547 u23 23) u87 87) u96 96),(R u92 (R u76 Z599 76) 92),(R u92 (R u76 Z599 76) 92)⟩,⟨(R u102 Z1989 102),(R (R Z7298 u16 16) u30 30),(R u102 Z1989 102),(R u102 Z1989 102)⟩,(R Z2838 u87 87),(R (R Z4316 u23 23) u87 87)⟩,⟨⟨(R u84 Z1018 84),(R Z5718 u93 93),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z2206,(R (R Z7577 u64 64) u128 128),Z2206,Z2206⟩,(R u45 Z3108 45),(R (R Z4757 u78 78) u93 93)⟩⟩,⟨⟨⟨(R u84 (R u76 Z175 76) 84),(R (R (R Z5124 u78 78) u90 90) u124 124),(R u84 (R u76 Z175 76) 84),(R u84 (R u76 Z175 76) 84)⟩,⟨(R (R (R Z1302 u90 90) u91 91) u93 93),Z6736,(R (R (R Z1302 u90 90) u91 91) u93 93),(R (R (R Z1302 u90 90) u91 91) u93 93)⟩,(R (R Z2459 u16 16) u64 64),Z3546⟩,⟨⟨Z382,(R Z5262 u93 93),Z382,Z382⟩,⟨(R u107 Z1827 107),(R Z7006 u30 30),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u84 Z2670 84),Z3861⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R Z5580 u23 23) u87 87),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z2032,(R Z7336 u16 16),Z2032,Z2032⟩,Z2869,(R (R Z4414 u23 23) u87 87)⟩,⟨⟨(R u92 (R u84 Z1035 84) 92),(R Z5777 u96 96),(R u92 (R u84 Z1035 84) 92),(R u92 (R u84 Z1035 84) 92)⟩,⟨(R u107 Z2240 107),(R Z7657 u30 30),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R Z3205 u128 128),Z4783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4852 u93 93),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1114,(R Z6068 u30 30),Z1114,Z1114⟩,⟨(R u45 Z2309 45),(R (R (R Z7704 u30 30) u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3321⟩,⟨⟨Z247,(R (R Z5152 u78 78) u96 96),Z247,Z247⟩,⟨(R (R (R (R Z1566 u78 78) u90 90) u93 93) u96 96),(R Z6830 u30 30),(R (R (R (R Z1566 u78 78) u90 90) u93 93) u96 96),(R (R (R (R Z1566 u78 78) u90 90) u93 93) u96 96)⟩,(R u113 Z2515 113),Z3635⟩,⟨⟨Z403,(R (R (R (R Z5509 u23 23) u87 87) u90 90) u91 91),Z403,Z403⟩,⟨Z1876,Z7113,Z1876,Z1876⟩,(R Z2759 u38 38),(R Z4004 u91 91)⟩,⟨⟨Z773,(R (R Z5616 u90 90) u96 96),Z773,Z773⟩,⟨(R u102 Z2079 102),(R Z7402 u30 30),(R u102 Z2079 102),(R u102 Z2079 102)⟩,Z2947,(R Z4574 u96 96)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5061 u78 78) u91 91),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1138,(R Z6460 u30 30),Z1138,Z1138⟩,⟨(R u109 Z2326 109),(R Z7788 u30 30),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3388⟩,⟨⟨Z309,(R (R Z5184 u78 78) u124 124),Z309,Z309⟩,⟨(R (R (R (R Z1620 u87 87) u91 91) u93 93) u96 96),Z6895,(R (R (R (R Z1620 u87 87) u91 91) u93 93) u96 96),(R (R (R (R Z1620 u87 87) u91 91) u93 93) u96 96)⟩,(R u113 Z2552 113),Z3758⟩,⟨⟨Z512,(R (R (R (R Z5532 u23 23) u87 87) u93 93) u96 96),Z512,Z512⟩,⟨(R u102 Z1975 102),(R (R Z7201 u64 64) u128 128),(R u102 Z1975 102),(R u102 Z1975 102)⟩,Z2795,(R Z4166 u78 78)⟩,⟨⟨Z883,(R Z5679 u91 91),Z883,Z883⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z7482 u64 64) u128 128),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u43 Z3005 43),Z4696⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z5106 u23 23) u78 78) u87 87),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1223 u20 20) u23 23),Z6694,(R (R Z1223 u20 20) u23 23),(R (R Z1223 u20 20) u23 23)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7834,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3491⟩,⟨⟨Z356,(R (R Z5235 u90 90) u91 91),Z356,Z356⟩,⟨(R Z1756 u38 38),(R Z6962 u30 30),(R Z1756 u38 38),(R Z1756 u38 38)⟩,(R u113 Z2616 113),Z3816⟩,⟨⟨(R u92 (R u76 Z607 76) 92),(R (R Z5554 u23 23) u87 87),(R u92 (R u76 Z607 76) 92),(R u92 (R u76 Z607 76) 92)⟩,⟨(R u102 Z1993 102),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u102 Z1993 102),(R u102 Z1993 102)⟩,Z2843,(R (R (R Z4374 u23 23) u87 87) u91 91)⟩,⟨⟨(R u84 Z1022 84),(R Z5754 u96 96),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u43 Z2222 43),(R Z7601 u30 30),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u109 Z3134 109),(R Z4764 u78 78)⟩⟩,⟨⟨⟨(R u76 Z185 76),(R (R Z5132 u78 78) u91 91),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1316,(R Z6764 u16 16),Z1316,Z1316⟩,Z2483,Z3566⟩,⟨⟨Z387,(R Z5268 u96 96),Z387,Z387⟩,⟨Z1837,(R (R Z7026 u64 64) u128 128),Z1837,Z1837⟩,(R u49 Z2688 49),Z3868⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R (R Z5585 u23 23) u87 87) u124 124),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z2046,(R Z7351 u16 16),Z2046,Z2046⟩,Z2878,(R Z4448 u90 90)⟩,⟨⟨Z1067,(R Z5781 u96 96),Z1067,Z1067⟩,⟨(R u43 Z2245 43),Z7668,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3209,(R (R (R Z4814 u23 23) u87 87) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4859 u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1125,(R (R Z6166 u64 64) u128 128),Z1125,Z1125⟩,⟨(R u109 Z2313 109),(R (R Z7731 u64 64) u128 128),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3351⟩,⟨⟨(R Z269 u38 38),(R Z5158 u78 78),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1572,(R Z6851 u30 30),Z1572,Z1572⟩,(R u113 Z2519 113),Z3680⟩,⟨⟨(R u1 Z414 1),(R (R (R Z5515 u23 23) u87 87) u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1885,(R Z7138 u30 30),Z1885,Z1885⟩,Z2769,Z4032⟩,⟨⟨(R u76 Z808 76),(R (R Z5654 u91 91) u93 93),(R u76 Z808 76),(R u76 Z808 76)⟩,⟨(R u102 Z2086 102),(R (R Z7422 u64 64) u128 128),(R u102 Z2086 102),(R u102 Z2086 102)⟩,Z2961,(R (R Z4580 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5066 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1142,Z6476,Z1142,Z1142⟩,⟨(R u45 Z2330 45),(R (R (R Z7795 u30 30) u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3452⟩,⟨⟨Z331,(R (R Z5190 u78 78) u124 124),Z331,Z331⟩,⟨(R (R (R Z1646 u16 16) u28 28) u30 30),(R Z6920 u16 16),(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R Z1646 u16 16) u28 28) u30 30)⟩,(R u113 Z2557 113),Z3762⟩,⟨⟨(R u107 (R u76 Z545 76) 107),(R (R (R Z5538 u23 23) u87 87) u93 93),(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨(R u102 Z1981 102),(R (R Z7271 u64 64) u128 128),(R u102 Z1981 102),(R u102 Z1981 102)⟩,Z2816,(R (R Z4180 u78 78) u124 124)⟩,⟨⟨Z908,(R Z5701 u91 91),Z908,Z908⟩,⟨Z2155,Z7508,Z2155,Z2155⟩,(R u107 Z3042 107),(R Z4712 u124 124)⟩⟩,⟨⟨⟨Z139,(R (R (R Z5111 u23 23) u78 78) u87 87),Z139,Z139⟩,⟨(R u84 Z1239 84),(R (R Z6712 u64 64) u128 128),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7841 u64 64) u128 128),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3500⟩,⟨⟨Z363,(R (R Z5247 u91 91) u93 93),Z363,Z363⟩,⟨(R u102 Z1775 102),Z6976,(R u102 Z1775 102),(R u102 Z1775 102)⟩,Z2645,Z3828⟩,⟨⟨(R u92 (R u76 Z611 76) 92),(R (R Z5572 u23 23) u87 87),(R u92 (R u76 Z611 76) 92),(R u92 (R u76 Z611 76) 92)⟩,⟨Z2006,(R (R (R Z7319 u16 16) u64 64) u128 128),Z2006,Z2006⟩,Z2850,(R (R (R Z4382 u23 23) u87 87) u96 96)⟩,⟨⟨(R u84 Z1027 84),(R Z5759 u96 96),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u107 Z2226 107),(R (R Z7629 u64 64) u128 128),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u109 Z3145 109),(R (R Z4770 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5137 u78 78) u91 91),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1330 u28 28) u30 30),(R Z6771 u16 16),(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,(R u49 Z2490 49),Z3578⟩,⟨⟨Z391,(R Z5273 u96 96),Z391,Z391⟩,⟨Z1853,(R (R Z7036 u64 64) u128 128),Z1853,Z1853⟩,(R u113 Z2713 113),Z3876⟩,⟨⟨(R Z746 u16 16),(R (R Z5592 u90 90) u91 91),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z2055,(R (R Z7366 u16 16) u30 30),Z2055,Z2055⟩,(R Z2888 u128 128),(R Z4464 u90 90)⟩,⟨⟨(R Z1093 u93 93),(R (R Z5786 u96 96) u124 124),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R u107 Z2269 107),Z7675,(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R Z3234 u64 64),(R (R Z4822 u23 23) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4834 u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1099,Z5802,Z1099,Z1099⟩,⟨(R u107 (R u76 Z2277 76) 107),Z7682,(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,Z3255⟩,⟨⟨(R u65 Z226 65),(R (R Z5143 u78 78) u93 93),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1383 u28 28),(R Z6809 u30 30),(R Z1383 u28 28),(R Z1383 u28 28)⟩,(R u113 Z2507 113),Z3614⟩,⟨⟨Z396,Z5284,Z396,Z396⟩,⟨Z1862,(R (R (R Z7067 u16 16) u64 64) u128 128),Z1862,Z1862⟩,(R u113 Z2725 113),Z3882⟩,⟨⟨Z751,(R (R Z5608 u90 90) u96 96),Z751,Z751⟩,⟨Z2066,(R (R (R Z7382 u16 16) u64 64) u128 128),Z2066,Z2066⟩,(R u113 Z2921 113),(R Z4508 u91 91)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4866 u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1131,(R (R (R Z6292 u16 16) u64 64) u128 128),Z1131,Z1131⟩,⟨(R u109 Z2319 109),(R Z7777 u30 30),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3372⟩,⟨⟨(R u102 Z277 102),(R Z5173 u78 78),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1579,(R (R Z6873 u64 64) u128 128),Z1579,Z1579⟩,(R u49 Z2528 49),Z3710⟩,⟨⟨Z459,(R (R (R (R Z5522 u23 23) u87 87) u91 91) u96 96),Z459,Z459⟩,⟨Z1890,(R (R Z7166 u64 64) u128 128),Z1890,Z1890⟩,(R u102 Z2776 102),(R (R (R Z4134 u23 23) u78 78) u87 87)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5665 u91 91) u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u102 Z2091 102),(R Z7454 u30 30),(R u102 Z2091 102),(R u102 Z2091 102)⟩,(R Z2993 u124 124),Z4616⟩⟩,⟨⟨⟨Z88,(R Z5072 u78 78),Z88,Z88⟩,⟨Z1147,(R Z6578 u30 30),Z1147,Z1147⟩,⟨(R u45 Z2339 45),Z7809,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3462⟩,⟨⟨(R Z347 u87 87),(R (R (R Z5224 u23 23) u87 87) u93 93),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R Z6937 u30 30),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,(R u49 Z2588 49),Z3794⟩,⟨⟨(R u92 (R u76 Z594 76) 92),(R (R (R Z5544 u23 23) u87 87) u96 96),(R u92 (R u76 Z594 76) 92),(R u92 (R u76 Z594 76) 92)⟩,⟨(R u102 Z1986 102),(R Z7294 u16 16),(R u102 Z1986 102),(R u102 Z1986 102)⟩,(R Z2835 u87 87),Z4240⟩,⟨⟨(R (R Z988 u87 87) u91 91),(R (R Z5713 u93 93) u96 96),(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,⟨Z2202,Z7571,Z2202,Z2202⟩,(R (R Z3077 u28 28) u64 64),(R Z4751 u78 78)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R (R Z5117 u78 78) u90 90) u96 96),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1254,Z6724,Z1254,Z1254⟩,⟨(R Z2456 u64 64),(R (R Z7850 u64 64) u128 128),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3519⟩,⟨⟨(R Z379 u16 16),(R Z5257 u91 91),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u107 Z1815 107),(R Z7003 u30 30),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u84 Z2664 84),Z3858⟩,⟨⟨(R u45 Z634 45),(R (R Z5577 u23 23) u87 87),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z2021,(R Z7327 u16 16),Z2021,Z2021⟩,(R Z2865 u64 64),(R (R Z4404 u23 23) u87 87)⟩,⟨⟨(R u92 (R u84 Z1032 84) 92),(R Z5774 u96 96),(R u92 (R u84 Z1032 84) 92),(R u92 (R u84 Z1032 84) 92)⟩,⟨(R u107 Z2233 107),(R Z7654 u30 30),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3191,Z4775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4848 u91 91),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1107,Z6022,Z1107,Z1107⟩,⟨(R u45 Z2301 45),(R Z7697 u30 30),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R Z3262 u128 128)⟩,⟨⟨(R u65 Z237 65),(R (R Z5148 u78 78) u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1488 u30 30),Z6824,(R Z1488 u30 30),(R Z1488 u30 30)⟩,(R u113 Z2511 113),Z3619⟩,⟨⟨Z400,(R Z5310 u124 124),Z400,Z400⟩,⟨Z1867,(R Z7098 u30 30),Z1867,Z1867⟩,Z2749,Z3886⟩,⟨⟨Z764,(R (R Z5613 u90 90) u96 96),Z764,Z764⟩,⟨(R u102 Z2076 102),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u102 Z2076 102),(R u102 Z2076 102)⟩,(R u113 Z2937 113),(R Z4556 u96 96)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4895 u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1135,(R Z6416 u30 30),Z1135,Z1135⟩,⟨(R u109 Z2323 109),(R Z7784 u30 30),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3380⟩,⟨⟨(R u102 Z292 102),(R Z5179 u78 78),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1588,(R Z6885 u16 16),Z1588,Z1588⟩,(R u113 Z2549 113),Z3722⟩,⟨⟨(R u76 Z489 76),(R (R (R (R Z5529 u23 23) u87 87) u91 91) u124 124),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u109 Z1930 109),(R Z7177 u16 16),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u102 Z2780 102),(R (R Z4144 u78 78) u91 91)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z5669 u91 91) u96 96) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z2095,(R (R (R Z7460 u30 30) u64 64) u128 128),Z2095,Z2095⟩,(R Z2997 u90 90),(R Z4684 u124 124)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R (R Z5103 u23 23) u78 78) u87 87) u91 91),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1217,(R (R Z6626 u64 64) u128 128),Z1217,Z1217⟩,⟨(R u109 (R u102 Z2360 102) 109),(R (R Z7829 u64 64) u128 128),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,Z3467⟩,⟨⟨(R Z352 u87 87),(R (R Z5231 u23 23) u87 87),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6950 u30 30),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2612 113),Z3810⟩,⟨⟨(R u76 Z602 76),(R (R (R (R Z5548 u23 23) u87 87) u96 96) u124 124),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u102 Z1990 102),(R Z7299 u16 16),(R u102 Z1990 102),(R u102 Z1990 102)⟩,(R Z2839 u87 87),(R Z4324 u91 91)⟩,⟨⟨(R u84 Z1019 84),(R Z5721 u93 93),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u43 Z2212 43),(R Z7598 u30 30),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u45 Z3115 45),(R (R Z4758 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u76 Z176 76),(R (R (R Z5127 u78 78) u91 91) u93 93),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R (R Z1304 u90 90) u91 91),(R Z6739 u30 30),(R (R Z1304 u90 90) u91 91),(R (R Z1304 u90 90) u91 91)⟩,(R (R Z2460 u16 16) u64 64),Z3547⟩,⟨⟨Z383,(R Z5264 u93 93),Z383,Z383⟩,⟨(R u107 Z1828 107),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u84 Z2673 84),Z3863⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R (R Z5581 u23 23) u87 87) u124 124),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z2041,(R Z7338 u16 16),Z2041,Z2041⟩,Z2870,(R (R Z4416 u23 23) u87 87)⟩,⟨⟨(R u84 Z1038 84),(R Z5778 u96 96),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u107 Z2241 107),(R (R (R Z7659 u30 30) u64 64) u128 128),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R Z3206 u128 128),Z4806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4855 u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1122,Z6094,Z1122,Z1122⟩,⟨(R u45 Z2310 45),(R (R Z7711 u64 64) u128 128),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3322⟩,⟨⟨Z258,(R (R Z5153 u78 78) u96 96),Z258,Z258⟩,⟨(R (R (R (R Z1568 u78 78) u90 90) u93 93) u96 96),(R (R Z6838 u64 64) u128 128),(R (R (R (R Z1568 u78 78) u90 90) u93 93) u96 96),(R (R (R (R Z1568 u78 78) u90 90) u93 93) u96 96)⟩,(R u113 Z2516 113),Z3639⟩,⟨⟨Z404,(R (R (R (R Z5510 u23 23) u87 87) u90 90) u93 93),Z404,Z404⟩,⟨Z1877,(R (R Z7117 u64 64) u128 128),Z1877,Z1877⟩,Z2762,(R Z4010 u96 96)⟩,⟨⟨Z774,(R Z5621 u90 90),Z774,Z774⟩,⟨Z2080,Z7411,Z2080,Z2080⟩,Z2950,(R Z4575 u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5062 u78 78) u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1139,Z6466,Z1139,Z1139⟩,⟨(R u109 Z2327 109),(R (R (R Z7790 u30 30) u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3397⟩,⟨⟨(R Z323 u23 23),(R Z5186 u78 78),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R (R (R Z1621 u91 91) u93 93) u96 96),(R (R Z6900 u64 64) u128 128),(R (R (R Z1621 u91 91) u93 93) u96 96),(R (R (R Z1621 u91 91) u93 93) u96 96)⟩,(R u113 Z2554 113),Z3759⟩,⟨⟨(R u43 Z528 43),(R (R (R Z5533 u23 23) u87 87) u93 93),(R u43 Z528 43),(R u43 Z528 43)⟩,⟨(R u102 Z1976 102),(R (R Z7237 u64 64) u128 128),(R u102 Z1976 102),(R u102 Z1976 102)⟩,(R Z2809 u23 23),(R Z4168 u78 78)⟩,⟨⟨(R Z904 u20 20),(R Z5693 u91 91),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z7485 u64 64) u128 128),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u43 Z3009 43),(R Z4700 u124 124)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z5108 u23 23) u78 78) u87 87),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1224 u20 20) u23 23),(R (R Z6698 u64 64) u128 128),(R (R Z1224 u20 20) u23 23),(R (R Z1224 u20 20) u23 23)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7836 u64 64) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3495⟩,⟨⟨Z357,(R (R Z5236 u90 90) u93 93),Z357,Z357⟩,⟨(R u102 Z1768 102),Z6967,(R u102 Z1768 102),(R u102 Z1768 102)⟩,(R u113 Z2617 113),Z3817⟩,⟨⟨(R u92 (R u76 Z608 76) 92),(R (R Z5558 u23 23) u87 87),(R u92 (R u76 Z608 76) 92),(R u92 (R u76 Z608 76) 92)⟩,⟨(R u102 Z1994 102),(R Z7307 u16 16),(R u102 Z1994 102),(R u102 Z1994 102)⟩,Z2844,(R (R (R Z4376 u23 23) u87 87) u91 91)⟩,⟨⟨(R u92 (R u84 Z1024 84) 92),(R Z5756 u96 96),(R u92 (R u84 Z1024 84) 92),(R u92 (R u84 Z1024 84) 92)⟩,⟨(R u43 Z2223 43),(R (R (R Z7604 u30 30) u64 64) u128 128),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u109 Z3137 109),(R (R Z4765 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R Z5133 u78 78) u91 91),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1317,(R Z6766 u16 16),Z1317,Z1317⟩,(R Z2484 u128 128),Z3570⟩,⟨⟨Z388,(R Z5270 u96 96),Z388,Z388⟩,⟨Z1849,(R (R Z7030 u64 64) u128 128),Z1849,Z1849⟩,(R u49 Z2694 49),Z3873⟩,⟨⟨(R Z696 u30 30),(R (R (R Z5587 u90 90) u91 91) u93 93),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z2047,(R (R (R Z7352 u16 16) u64 64) u128 128),Z2047,Z2047⟩,Z2879,(R Z4452 u90 90)⟩,⟨⟨(R (R Z1089 u87 87) u93 93),(R Z5782 u96 96),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨(R u43 Z2247 43),Z7669,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R Z3210 u128 128),(R (R (R Z4815 u23 23) u87 87) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4861 u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1126,(R Z6170 u16 16),Z1126,Z1126⟩,⟨(R u109 Z2314 109),(R (R Z7732 u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3352⟩,⟨⟨(R Z270 u38 38),(R Z5159 u78 78),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1573,(R Z6853 u30 30),Z1573,Z1573⟩,(R u113 Z2521 113),Z3683⟩,⟨⟨(R u65 Z437 65),(R (R (R Z5516 u23 23) u87 87) u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1886,(R Z7139 u30 30),Z1886,Z1886⟩,(R u102 Z2770 102),(R Z4040 u124 124)⟩,⟨⟨(R u76 Z810 76),(R (R Z5658 u91 91) u93 93),(R u76 Z810 76),(R u76 Z810 76)⟩,⟨(R u102 Z2087 102),(R Z7425 u30 30),(R u102 Z2087 102),(R u102 Z2087 102)⟩,Z2962,Z4600⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5067 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1143,(R (R Z6490 u64 64) u128 128),Z1143,Z1143⟩,⟨(R u45 Z2332 45),(R (R (R Z7796 u30 30) u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3454⟩,⟨⟨Z333,(R (R Z5191 u78 78) u124 124),Z333,Z333⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R Z6923 u16 16) u30 30),(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩,(R u113 Z2558 113),Z3763⟩,⟨⟨(R u107 (R u76 Z547 76) 107),(R (R (R (R Z5539 u23 23) u87 87) u93 93) u124 124),(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨(R u102 Z1982 102),(R (R Z7282 u64 64) u128 128),(R u102 Z1982 102),(R u102 Z1982 102)⟩,Z2818,(R Z4184 u78 78)⟩,⟨⟨(R u84 Z921 84),(R (R Z5708 u93 93) u96 96),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z2176,(R Z7532 u30 30),Z2176,Z2176⟩,(R (R Z3047 u91 91) u124 124),Z4716⟩⟩,⟨⟨⟨Z141,(R (R (R (R Z5112 u23 23) u78 78) u87 87) u124 124),Z141,Z141⟩,⟨(R u84 Z1240 84),Z6713,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7843,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3501⟩,⟨⟨Z365,(R (R Z5248 u91 91) u96 96),Z365,Z365⟩,⟨Z1781,Z6978,Z1781,Z1781⟩,(R Z2650 u20 20),Z3829⟩,⟨⟨(R u76 Z613 76),(R (R Z5573 u23 23) u87 87),(R u76 Z613 76),(R u76 Z613 76)⟩,⟨Z2012,(R Z7320 u16 16),Z2012,Z2012⟩,Z2852,(R (R (R Z4384 u23 23) u87 87) u96 96)⟩,⟨⟨(R u84 Z1028 84),(R Z5760 u96 96),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u107 Z2228 107),(R (R Z7631 u64 64) u128 128),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R Z3153 u93 93),(R Z4771 u90 90)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R (R Z5138 u78 78) u93 93) u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1333 u28 28) u30 30),(R (R (R Z6778 u16 16) u64 64) u128 128),(R (R Z1333 u28 28) u30 30),(R (R Z1333 u28 28) u30 30)⟩,(R u49 Z2491 49),Z3589⟩,⟨⟨Z392,(R (R Z5274 u96 96) u124 124),Z392,Z392⟩,⟨Z1856,(R (R Z7052 u64 64) u128 128),Z1856,Z1856⟩,(R u113 Z2714 113),Z3878⟩,⟨⟨(R Z747 u16 16),(R (R Z5593 u90 90) u91 91),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z2056,(R (R Z7368 u16 16) u30 30),Z2056,Z2056⟩,Z2889,(R (R Z4474 u91 91) u96 96)⟩,⟨⟨(R (R Z1094 u87 87) u93 93),(R (R Z5787 u96 96) u124 124),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨(R u107 Z2270 107),(R (R Z7677 u64 64) u128 128),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R Z3235 u64 64),(R (R (R Z4823 u23 23) u87 87) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20482 ok20482)
