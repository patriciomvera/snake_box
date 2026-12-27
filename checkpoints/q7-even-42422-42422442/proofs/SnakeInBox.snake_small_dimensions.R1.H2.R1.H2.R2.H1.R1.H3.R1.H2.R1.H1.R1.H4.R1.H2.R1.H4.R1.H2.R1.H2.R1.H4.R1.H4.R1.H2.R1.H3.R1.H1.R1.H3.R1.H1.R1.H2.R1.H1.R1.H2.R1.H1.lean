import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s18952 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7674476113383164837896) (lf 57349) (lf 57349)) (lf 126455112851590) (lf 100949364644900102929432590) (lf 7986913337)) (node (lf 92919001391241) (lf 102266662445202) (lf 2023641) (lf 3408153)) (node (lf 44533509398537) (lf 9224227824150620029098) (lf 2089183) (lf 3457359)) (node (lf 7969822190145161576596) (lf 6912860231) (lf 7449976939) (lf 123155503644696))) (node (node (node (lf 2483134469) (lf 8560226073697495678984) (lf 2483134469) (lf 2483134469)) (lf 1044936279962452104) (lf 44535388905489) (lf 17114816755)) (node (lf 11476770955) (lf 101716973740181) (lf 5973286937) (lf 3522847)) (node (lf 12013707411) (lf 69823350956091) (lf 876647) (lf 3408225)) (node (lf 1279072873453092876) (lf 99135754527527676485861384) (lf 139104127639757) (lf 109963242962996))) (node (node (node (lf 1105927) (lf 103366442352696) (lf 1105927) (lf 1105927)) (lf 15906349221) (lf 1008921229322158224) (lf 14093884496544902398014)) (node (lf 918813498284261508) (lf 9002839869819446395028) (lf 104576584825608356753915930) (lf 3162419)) (node (lf 117110136283283) (lf 35738356228145) (lf 7852564549) (lf 3252619)) (node (lf 88521357598865) (lf 15772262603) (lf 7852679219) (lf 1638472))) (node (node (node (lf 22541666230281) (lf 1099005865044639848) (lf 22541666230281) (lf 22541666230281)) (lf 16040583311) (lf 9003002018649834406036) (lf 3219847)) (node (lf 10671480971) (lf 105565532881064) (lf 761941) (lf 3178821)) (node (lf 10671546515) (lf 11953940561512800755716) (lf 16577798375) (lf 3539325)) (node (lf 1315079681179164676) (lf 112713566560397) (lf 112434676543674628493180980) (lf 138550948364346)))) (node (node (node (node (lf 155655) (lf 103364831543304) (lf 155655) (lf 155655)) (lf 31339370061861) (lf 8191291231262545068174) (lf 1693418338862694456)) (node (lf 7379382255801213173892) (lf 133053390676114) (lf 2023623) (lf 3522841)) (node (lf 79724190736521) (lf 12953559227) (lf 12986944728738600517712) (lf 3424597)) (node (lf 1269787) (lf 13490512007) (lf 7449960491) (lf 98966650126366))) (node (node (node (lf 4630814725) (lf 7674512144379207122956) (lf 4630814725) (lf 4630814725)) (lf 163834346430474) (lf 123709085573325) (lf 2072701)) (node (lf 13624500363) (lf 134702859460787) (lf 14564368537) (lf 3260709)) (node (lf 1220629) (lf 1432213955031851066) (lf 1990885) (lf 3539297)) (node (lf 1302559) (lf 114912455598217) (lf 16980484301) (lf 139650057355316))) (node (node (node (lf 9597689991) (lf 114361827065936) (lf 9597689991) (lf 9597689991)) (lf 129754989936804) (lf 1990867) (lf 17114833121)) (node (lf 43432789811215) (lf 4362543157) (lf 1728715) (lf 3309881)) (node (lf 117110136283269) (lf 175926222979120) (lf 15638241477) (lf 3449251)) (node (lf 123705863954577) (lf 1053955576194228362) (lf 9224480056519836713138) (lf 1671244))) (node (node (lf 79791760605864921497911300) (lf 1369129474381381648) (lf 974937) (lf 3318163)) (node (lf 113810124955783) (lf 864792845361676440) (lf 15101305045) (lf 3375433)) (node (lf 31337759285257) (lf 125907840344261) (lf 16040911015) (lf 3441023)) (node (lf 1315106070263537668) (lf 130306960629957) (lf 139104664461525) (lf 113263388508236)))) (node (node (node (node (lf 1138821) (lf 7674611221371986198536) (lf 1138821) (lf 1138821)) (lf 57728185999369) (lf 1712209) (lf 8523849851)) (node (lf 1006739467) (lf 64325255864371) (lf 6510288981) (lf 3473693)) (node (lf 114909770817673) (lf 16980091067) (lf 15101305041) (lf 3359063)) (node (lf 483355) (lf 57729259986953) (lf 16846282987) (lf 98967321215016))) (node (node (node (lf 13221568645) (lf 7674674273965792755724) (lf 13221568645) (lf 13221568645)) (lf 15772115115) (lf 123709085573265) (lf 1711436586065756252)) (node (lf 1140957189) (lf 134702859493557) (lf 761931) (lf 3227943)) (node (lf 3556974613) (lf 12953575583) (lf 1876069) (lf 3178861)) (node (lf 10551960982613777367054) (lf 8560226109437932765320) (lf 1648386740300103782) (lf 109963645616186))) (node (node (node (lf 13356032135) (lf 1099009161700474990) (lf 13356032135) (lf 13356032135)) (lf 12819194023) (lf 102762974726248130400632900) (lf 17047716064)) (node (lf 9731956875) (lf 4362543145) (lf 9224371956932425629850) (lf 3244351)) (node (lf 1677910035) (lf 12953559201) (lf 16443547845) (lf 3187075)) (node (lf 123708011454617) (lf 59928820162629) (lf 7852679221) (lf 1736788))) (node (node (lf 92919001325703) (lf 32439150206995) (lf 679959) (lf 3178761)) (node (lf 9346855575561) (lf 11585104751532957843482) (lf 16980353237) (lf 3490121)) (node (lf 10330573028832560988168) (lf 125908377247941) (lf 7047028777) (lf 98965710602256)) (node (lf 99517145063557) (lf 8707800064226900869260) (lf 1135041812513980628) (lf 950373879711924232)))) (node (node (node (node (lf 80273610948740) (lf 936852085713534984) (lf 80273610948740) (lf 80273610948740)) (lf 128105521160357) (lf 53331750412361) (lf 17114833147)) (node (lf 2885804043) (lf 64325255864357) (lf 6510288969) (lf 3408159)) (node (lf 936836693155217544) (lf 16980091061) (lf 8302034753247350751392) (lf 3490139)) (node (lf 12550660251) (lf 99135754527527676485877828) (lf 1941613) (lf 8264979106917989695528))) (node (node (node (lf 11074183301) (lf 103364831641620) (lf 11074183301) (lf 11074183301)) (lf 12684976269) (lf 123709085524113) (lf 139104664527037)) (node (lf 112709673787531) (lf 134702859460773) (lf 679963) (lf 3326251)) (node (lf 5704687637) (lf 17114325179) (lf 7047258149) (lf 3285391)) (node (lf 8191210140627843104918) (lf 1663051) (lf 17114718439) (lf 1572928))) (node (node (node (lf 40133315338247) (lf 134153036005424) (lf 40133315338247) (lf 40133315338247)) (lf 16040419471) (lf 121510330671253) (lf 16913268928)) (node (lf 113809185431687) (lf 106115288703145) (lf 8389402717) (lf 3440961)) (node (lf 2080563207) (lf 46734412161093) (lf 7047274535) (lf 3416479)) (node (lf 1008911880453079192) (lf 100344237589254090412032012) (lf 7852564565) (lf 138553498501216))) (node (node (lf 92918464454789) (lf 11289920815357093109778) (lf 103367511432038938879508502) (lf 3457297)) (node (lf 44533509398543) (lf 103916399648939) (lf 1040479) (lf 3539277)) (node (lf 119309428007061) (lf 1026937276696404100) (lf 128108541542568) (lf 113259361976336)) (node (lf 161630893957126) (lf 61028197556295) (lf 2023543) (lf 14161510560))))) (node (node (node (node (node (lf 90117) (lf 846754804398145544) (lf 90117) (lf 90117)) (lf 1384489) (lf 114912858300559) (lf 7852597305)) (node (lf 110511187435657) (lf 133053390684339) (lf 1777815) (lf 3424537)) (node (lf 10035389073414974177288) (lf 9224227824150620029082) (lf 1826975) (lf 3539279)) (node (lf 7969822186296669536392) (lf 5302181895) (lf 7315742763) (lf 1245208))) (node (node (node (lf 4630618117) (lf 8707800026287440527368) (lf 4630618117) (lf 4630618117)) (lf 1400875) (lf 53331750395921) (lf 17114816699)) (node (lf 13624254603) (lf 134702591025331) (lf 729113) (lf 3178789)) (node (lf 12013723795) (lf 69823350956063) (lf 942187) (lf 3440993)) (node (lf 156136825372692) (lf 128106595147973) (lf 16980484331) (lf 123157382692916))) (node (node (node (lf 1006706695) (lf 1044936279357980728) (lf 1006706695) (lf 1006706695)) (lf 15906152589) (lf 1008921229187940496) (lf 14093884496544365527102)) (node (lf 1171471) (lf 9002857885867424645268) (lf 1810635) (lf 3227955)) (node (lf 99516071190661) (lf 1441187619047669808) (lf 7852564517) (lf 3375481)) (node (lf 106113677910169) (lf 13758980235) (lf 16443662515) (lf 139651399532616))) (node (node (lf 40133852274697) (lf 130853293572238) (lf 9002984002601856041108) (lf 3227907)) (node (lf 113810124955787) (lf 105565532881048) (lf 8389369933) (lf 3227973)) (node (lf 10671546503) (lf 11953940565910847266820) (lf 15638257863) (lf 3359103)) (node (lf 1315106070263562277) (lf 130306155323589) (lf 139104664576213) (lf 139650460008506)))) (node (node (node (node (lf 155659) (lf 936836692550746120) (lf 155659) (lf 155659)) (lf 57727649128485) (lf 8781650092566125297806) (lf 1693418338057388088)) (node (lf 7379454317793767399558) (lf 1482805) (lf 1630359) (lf 3375389)) (node (lf 114908697059465) (lf 139101174472891) (lf 1585320401457348696) (lf 3473749)) (node (lf 253979) (lf 13893165191) (lf 7181262891) (lf 7084360459103108497438))) (node (node (node (lf 9463472261) (lf 103364831576076) (lf 9463472261) (lf 9463472261)) (lf 1342130966965346314) (lf 114912858316945) (lf 68727732084845)) (node (lf 1155085) (lf 134702322573477) (lf 15101272265) (lf 3309861)) (node (lf 1677893651) (lf 12953575611) (lf 1990887) (lf 3162467)) (node (lf 10551960965571011592206) (lf 128107668906181) (lf 1135037413930598604) (lf 8265096207105371308084))) (node (node (node (lf 11208302727) (lf 127555966599272) (lf 11208302727) (lf 11208302727)) (lf 129753781928076) (lf 1728659) (lf 17114833089)) (node (lf 43432789794827) (lf 3825639465) (lf 2056395) (lf 3359035)) (node (lf 810731505810817156) (lf 106115691421881) (lf 16443613413) (lf 3473785)) (node (lf 123708011454623) (lf 1679437) (lf 2007157) (lf 138552156323916))) (node (node (lf 84122371432583) (lf 167130062790696) (lf 729111) (lf 3326211)) (node (lf 13892706439) (lf 1531963) (lf 15101305037) (lf 3408201)) (node (lf 10330428896601853558792) (lf 125908377215173) (lf 1908841) (lf 3473791)) (node (lf 12148088997) (lf 130305886822541) (lf 139104664461493) (lf 9298167936022699835476)))) (node (node (node (node (lf 1204357) (lf 936823494652854280) (lf 1204357) (lf 1204357)) (lf 101716168335525) (lf 44535523156041) (lf 8389615675)) (node (lf 2885787659) (lf 29140480991253) (lf 5973385289) (lf 3490077)) (node (lf 720655664502898824) (lf 12953559221) (lf 15101304993) (lf 3424599)) (node (lf 3959676955) (lf 57729796874309) (lf 16040943819) (lf 116559507521576))) (node (node (node (lf 10000375941) (lf 7674701295563557027852) (lf 10000375941) (lf 10000375941)) (lf 12550758539) (lf 123709085556937) (lf 1711436586065690716)) (node (lf 5167521805) (lf 134702591025317) (lf 1007709) (lf 3162411)) (node (lf 5704458261) (lf 17114341567) (lf 7315726437) (lf 3195245)) (node (lf 88521357615247) (lf 8560262138234951729288) (lf 140203773485263) (lf 112162668904506))) (node (node (node (lf 7305658333200028598407) (lf 1098981674312433702) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11476983951) (lf 102762089264516544363790356) (lf 17047716032)) (node (lf 113809185431691) (lf 4362543129) (lf 1810525) (lf 3350935)) (node (lf 2080579607) (lf 12953526433) (lf 16443547813) (lf 3219847)) (node (lf 123708011454609) (lf 59928820162573) (lf 8389566565) (lf 138552693194836))) (node (node (lf 110511187370119) (lf 1378133375302656018) (lf 974919) (lf 3195149)) (node (lf 26939175854093) (lf 105016045559987) (lf 16980353229) (lf 3539273)) (node (lf 10330573028832560971784) (lf 117111747289221) (lf 128108608430249) (lf 1179664)) (node (lf 15369412773) (lf 8707854109071898132620) (lf 1135041812513980596) (lf 1004417075240370184)))) (node (node (node (node (lf 1089541) (lf 1098981672299167752) (lf 1089541) (lf 1089541)) (lf 828755251310133384) (lf 44535523123217) (lf 16980599027)) (node (lf 5033517067) (lf 64325255864341) (lf 794713) (lf 3440927)) (node (lf 1204243) (lf 1135012671898730676) (lf 843877) (lf 3539291)) (node (lf 12550627475) (lf 99135164195684672269221896) (lf 68726792478797) (lf 8265060171711282511912))) (node (node (node (lf 13221666949) (lf 103365100175396) (lf 13221666949) (lf 13221666949)) (lf 15906349227) (lf 1008921229322191048) (lf 9335178535360133824700)) (node (lf 9731940485) (lf 134702859460757) (lf 1007691) (lf 3178801)) (node (lf 83418980840614172431630340) (lf 140200551866527) (lf 7852630117) (lf 3342703)) (node (lf 8191210140627843104910) (lf 5302231115) (lf 17114718415) (lf 138551351017536))) (node (node (node (lf 40133852209159) (lf 936852088934760504) (lf 40133852209159) (lf 40133852209159)) (lf 12819161231) (lf 134704470204565) (lf 3162371)) (node (lf 10671497359) (lf 106115288703129) (lf 794717) (lf 3506497)) (node (lf 10268893331) (lf 55530505183301) (lf 7986864231) (lf 3441021)) (node (lf 1008911880453079184) (lf 100344827939109294114947084) (lf 7852564533) (lf 139653010145376))) (node (node (lf 92919001325701) (lf 102816485367955) (lf 1777875) (lf 3522833)) (node (lf 26939175837705) (lf 103916399648923) (lf 778271) (lf 3359055)) (node (lf 119309428007049) (lf 1026937276964839556) (lf 1049465172316979368) (lf 7379508360984463310872)) (node (lf 161635054714919) (lf 100949364644900102929465414) (lf 1040503) (lf 103366441721912))))) (node (node (node (node (node (lf 155653) (lf 7674485120582419595272) (lf 155653) (lf 155653)) (lf 26940786663461) (lf 131405532717199) (lf 1693418338862825560)) (node (lf 110512261177481) (lf 133052988022930) (lf 1728711) (lf 3473689)) (node (lf 10035389090457605750796) (lf 9224227824150619963546) (lf 1843297) (lf 3375445)) (node (lf 7969822190145161576584) (lf 13893181639) (lf 8255299691) (lf 116558433779736))) (node (node (node (lf 2483200005) (lf 8781587002582412951560) (lf 2483200005) (lf 2483200005)) (lf 163831125205002) (lf 53331750363153) (lf 16846315707)) (node (lf 10403045515) (lf 103915996995749) (lf 15101272277) (lf 3195173)) (node (lf 12013756563) (lf 69823216705567) (lf 1594336947366314084) (lf 3490145)) (node (lf 156136825372684) (lf 114912455614601) (lf 139104127590605) (lf 1474612))) (node (node (node (lf 2617368583) (lf 1071957877122252856) (lf 2617368583) (lf 2617368583)) (lf 15906349197) (lf 696403) (lf 14093884494345342271550)) (node (lf 17043571204107) (lf 1515577) (lf 2056413) (lf 3309875)) (node (lf 117108257235077) (lf 175926223028280) (lf 6778560549) (lf 3408249)) (node (lf 123705863954585) (lf 15772278987) (lf 16577880243) (lf 116561923440716))) (node (node (lf 40134926016521) (lf 130854635782286) (lf 9003002017000365523092) (lf 3252619)) (node (lf 13892706443) (lf 101716906541208) (lf 761933) (lf 3293509)) (node (lf 1253401) (lf 11953940565911115702276) (lf 15638257831) (lf 3383707)) (node (lf 1315106069458231300) (lf 114912724033677) (lf 139104664576181) (lf 112163608428616)))) (node (node (node (node (lf 1161938600137375748) (lf 7674584199774221926408) (lf 1161938600137375748) (lf 1161938600137375748)) (lf 57728186064937) (lf 8781650092566125265038) (lf 1693417238545760312)) (node (lf 7379454317793767399556) (lf 31339638579237) (lf 2023575) (lf 3391773)) (node (lf 114909770817679) (lf 12685107381) (lf 1585320401457348688) (lf 3490133)) (node (lf 221203) (lf 1646665) (lf 16846266603) (lf 1294366))) (node (node (node (lf 10000343173) (lf 936836692819181580) (lf 10000343173) (lf 10000343173)) (lf 1532075) (lf 123709085573321) (lf 14020088513050675347548)) (node (lf 1140957195) (lf 134702322573461) (lf 15101272217) (lf 3162407)) (node (lf 5704425491) (lf 106115691405471) (lf 1990891) (lf 3228003)) (node (lf 10551960982613777399830) (lf 8560262142083443769540) (lf 1957999) (lf 9298167918430513791028))) (node (node (node (lf 11208351879) (lf 129754989854828) (lf 11208351879) (lf 11208351879)) (lf 129754989936780) (lf 1744981) (lf 17114603713)) (node (lf 9961376916589078724614) (lf 3825639449) (lf 1663131) (lf 3391803)) (node (lf 954862087049461892) (lf 12953575609) (lf 15906676933) (lf 3506553)) (node (lf 106113677861009) (lf 59928551710789) (lf 8389566579) (lf 1687630))) (node (node (lf 92918464454791) (lf 167129056083984) (lf 680007) (lf 3547567)) (node (lf 13892837519) (lf 34638576115755) (lf 16980386013) (lf 3424585)) (node (lf 10330573011789929414664) (lf 117111478853765) (lf 7047274569) (lf 3506559)) (node (lf 11342749829) (lf 8707854109071898132676) (lf 139104664330421) (lf 139652204838996)))) (node (node (node (node (lf 1138823) (lf 7674647250169005228040) (lf 1138823) (lf 1138823)) (lf 128104447402149) (lf 53331750412365) (lf 8523833451)) (node (lf 5033271307) (lf 64324987412517) (lf 729173) (lf 3522845)) (node (lf 936828446616682632) (lf 139101174472885) (lf 15101272225) (lf 3359067)) (node (lf 10671579283) (lf 44535120437257) (lf 16040943787) (lf 1376296))) (node (node (node (lf 11074117765) (lf 7674728317161321299980) (lf 11074117765) (lf 11074117765)) (lf 12684976293) (lf 114912724066449) (lf 1711436585663037532)) (node (lf 9887797105876965343236) (lf 134702591025301) (lf 761883) (lf 3195179)) (node (lf 3556941829) (lf 140200686117023) (lf 7852597349) (lf 3244397)) (node (lf 105014166282383) (lf 8560262142083443769480) (lf 17114718443) (lf 123157785346106))) (node (node (node (lf 1122313) (lf 936852087995236394) (lf 1122313) (lf 1122313)) (lf 16040419495) (lf 102762974726248130400632852) (lf 139654889996480)) (node (lf 87420906365063) (lf 3825541145) (lf 6510321749) (lf 3375425)) (node (lf 1677910023) (lf 869299194305118368) (lf 15369543845) (lf 3375485)) (node (lf 864779649745617040) (lf 59928551661581) (lf 8389566549) (lf 139652204838996))) (node (node (lf 110512261111943) (lf 1378164162030895155) (lf 581655) (lf 3244303)) (node (lf 44531361898509) (lf 105016045559963) (lf 794719) (lf 3391821)) (node (lf 101715094462613) (lf 954875284611965060) (lf 128108474212521) (lf 109960827043856)) (node (lf 125906229436549) (lf 8707854107422429315212) (lf 1135041812513849524) (lf 116009215361044)))) (node (node (node (node (lf 1409359877) (lf 7674701293364533772296) (lf 1409359877) (lf 1409359877)) (lf 1044928033423917192) (lf 53331750412305) (lf 16980599019)) (node (lf 9597722763) (lf 64324987297813) (lf 6510288921) (lf 3473695)) (node (lf 3422724115) (lf 1564735) (lf 876645) (lf 3318163)) (node (lf 12550627467) (lf 99135754527523827993837576) (lf 1639378441399517284) (lf 112161460944936))) (node (node (node (lf 13221798021) (lf 103365502828586) (lf 13221798021) (lf 13221798021)) (lf 15906201741) (lf 941365585509941392) (lf 2089087)) (node (lf 112709673787525) (lf 6936804533563976614036) (lf 614427) (lf 3211569)) (node (lf 99516071190675) (lf 17114325151) (lf 7315693637) (lf 3482023)) (node (lf 8191210140627843072142) (lf 5302214667) (lf 1990771) (lf 116561655005256))) (node (node (node (lf 13745036271621) (lf 936853188714823742) (lf 13745036271621) (lf 13745036271621)) (lf 16040583335) (lf 9003002018649834406084) (lf 3187075)) (node (lf 113810124972175) (lf 101716973658265) (lf 6241820749) (lf 3522881)) (node (lf 10671562903) (lf 42336097181701) (lf 7449927719) (lf 3473789)) (node (lf 1008911880453030032) (lf 114912724082885) (lf 7852433461) (lf 2064508))) (node (node (lf 110511187370117) (lf 133603213615283) (lf 1827033) (lf 3293461)) (node (lf 44531361882121) (lf 138001394393267) (lf 1843423) (lf 3408207)) (node (lf 6789122479188201341064) (lf 1630279) (lf 128108541313192) (lf 98966247473176)) (node (lf 1324114368224616454) (lf 100948774286038799349235726) (lf 17114783987) (lf 134154580099188))))) (node (node (node (node (node (lf 90119) (lf 7674512142180183867400) (lf 90119) (lf 90119)) (lf 26940786663433) (lf 8781650092566125297862) (lf 1693418338862825528)) (node (lf 110512261243017) (lf 1089973376486105234) (lf 1728663) (lf 3490073)) (node (lf 10035389090457605750792) (lf 106115557187765) (lf 12986944728738600517712) (lf 3391829)) (node (lf 7969822190145161560200) (lf 15503794375) (lf 7449960523) (lf 139648178307096))) (node (node (node (lf 4630683653) (lf 9002947931467330224136) (lf 4630683653) (lf 4630683653)) (lf 163834346553387) (lf 114912858317001) (lf 16846250171)) (node (lf 13624270987) (lf 103915996995733) (lf 14564368585) (lf 3227941)) (node (lf 7748434236364146507923) (lf 1432179870104240158) (lf 1892581) (lf 3514795)) (node (lf 156136825323532) (lf 128107132035269) (lf 16980484325) (lf 138550545711156))) (node (node (node (lf 79187223900077411688054791) (lf 107764757299268) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 103365502861452) (lf 1745107) (lf 9408965512754617893054)) (node (lf 17043571204103) (lf 35737953542169) (lf 1810587) (lf 3211577)) (node (lf 117110136316053) (lf 175926223028272) (lf 16443580645) (lf 3424633)) (node (lf 106113677910161) (lf 13893197963) (lf 16846315699) (lf 123158993305676))) (node (node (lf 40134926082057) (lf 35737416572945) (lf 729171) (lf 3293443)) (node (lf 10671480967) (lf 105565532782744) (lf 1024093) (lf 3342661)) (node (lf 31337759301641) (lf 117111747322053) (lf 16040911047) (lf 3408255)) (node (lf 10773348927599102173188) (lf 130306155323533) (lf 134706483601589) (lf 113263120072776)))) (node (node (node (node (lf 1106053) (lf 7674593206973476683784) (lf 1106053) (lf 1106053)) (lf 57727649128457) (lf 8781650092016033906830) (lf 2056315)) (node (lf 1138699) (lf 31339638579221) (lf 9076798002143725928598) (lf 3440925)) (node (lf 114908697043081) (lf 139100906021045) (lf 1585320401457315920) (lf 3539285)) (node (lf 221195) (lf 57729259987013) (lf 15906726059) (lf 8264952085320225423400))) (node (node (node (lf 11074084997) (lf 7674584201973245181964) (lf 11074084997) (lf 11074084997)) (lf 12550758539) (lf 114912858284177) (lf 1711436586065756268)) (node (lf 5167489035) (lf 103916265447573) (lf 14564270233) (lf 3211559)) (node (lf 1677893637) (lf 140200686117051) (lf 133056612319460) (lf 3309923)) (node (lf 10551960982613777399822) (lf 7969930299079227113608) (lf 69826438324303) (lf 139650057355316))) (node (node (node (lf 11208417415) (lf 134153036365940) (lf 11208417415) (lf 11208417415)) (lf 129754989887628) (lf 64327135043605) (lf 16980385985)) (node (lf 87420906365067) (lf 35737953443865) (lf 2056347) (lf 3162431)) (node (lf 1237015) (lf 12953559225) (lf 15906676901) (lf 3539321)) (node (lf 123705863905425) (lf 59928551710733) (lf 7852679253) (lf 123159530176596))) (node (node (lf 110510650499207) (lf 167130062790672) (lf 974931) (lf 3457287)) (node (lf 1187857) (lf 11585104751532957909018) (lf 14832804045) (lf 3457353)) (node (lf 10330573028832560988180) (lf 125907571875973) (lf 7047258153) (lf 3539327)) (node (lf 15369314469) (lf 8117504253868195217548) (lf 134705544077493) (lf 116009215262728)))) (node (node (node (node (lf 1204359) (lf 7674674271766769500168) (lf 1204359) (lf 1204359)) (lf 128105521160359) (lf 44535523155985) (lf 8523833403)) (node (lf 1812062219) (lf 31339638464533) (lf 5973385241) (lf 3359007)) (node (lf 936836693155233928) (lf 16980123837) (lf 15101206689) (lf 3391835)) (node (lf 10671579275) (lf 57729259970569) (lf 15772246187) (lf 139649252048936))) (node (node (node (lf 13221601413) (lf 9002947933666353479692) (lf 13221601413) (lf 13221601413)) (lf 11476967565) (lf 123709085556881) (lf 16980549821)) (node (lf 9731940491) (lf 103915996881045) (lf 1007699) (lf 3244331)) (node (lf 5704425477) (lf 12819325087) (lf 7047258181) (lf 3342701)) (node (lf 8191075032088930599054) (lf 8560262142083443753096) (lf 140203773452495) (lf 1523770))) (node (node (node (lf 13745036271623) (lf 114361826410544) (lf 13745036271623) (lf 13745036271623)) (lf 16040583339) (lf 134704738771141) (lf 17047486656)) (node (lf 9731956871) (lf 11511056563710483300376) (lf 6510321741) (lf 3408193)) (node (lf 2080563219) (lf 1613893) (lf 7449944167) (lf 3391869)) (node (lf 1008894837821472912) (lf 100344827939109294114947140) (lf 8389566517) (lf 1835104))) (node (node (lf 84122371432581) (lf 1378164161628233746) (lf 974871) (lf 3375377)) (node (lf 44531361898505) (lf 138001528627387) (lf 778319) (lf 3457357)) (node (lf 101715631349909) (lf 1026932878649892996) (lf 128108541542600) (lf 112159850332176)) (node (lf 1026919682362613892) (lf 8707854109071898083468) (lf 1135041811574325428) (lf 12617777235)))) (node (node (node (node (lf 4630585349) (lf 7674728314962298044424) (lf 4630585349) (lf 4630585349)) (lf 1044936279962468488) (lf 53331750395977) (lf 16980598971)) (node (lf 10403029131) (lf 103916265447603) (lf 729161) (lf 3490079)) (node (lf 10403094675) (lf 35738356244511) (lf 942181) (lf 3375457)) (node (lf 156132396138508) (lf 99135754527527676485877768) (lf 1639370194860933196) (lf 8265096200508301541416))) (node (node (node (lf 7231862348606289805445) (lf 103366039699506) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12684927117) (lf 1008921229322190992) (lf 14093884496544902529118)) (node (lf 13758505101) (lf 9002857885867424759956) (lf 1007643) (lf 3244337)) (node (lf 117108257235091) (lf 1581121) (lf 7315693605) (lf 3277173)) (node (lf 8191210140077751713934) (lf 13893214411) (lf 8255348851) (lf 123158724870216))) (node (node (node (lf 40133315338245) (lf 1098992670905106512) (lf 40133315338245) (lf 40133315338245)) (lf 16040386703) (lf 8117540287063797563540) (lf 3195139)) (node (lf 13892722831) (lf 106115288604825) (lf 8389369941) (lf 3547567)) (node (lf 10268893319) (lf 46734143692805) (lf 16040927463) (lf 3506557)) (node (lf 55528894308389) (lf 130305886871749) (lf 68727329169461) (lf 2080894))) (node (node (lf 110512261111941) (lf 133603213598867) (lf 1777863) (lf 3375385)) (node (lf 44533509398541) (lf 7010609527555859234970) (lf 1827023) (lf 3440975)) (node (lf 7969714099905612644488) (lf 5302198343) (lf 128108407095464) (lf 109961363914776)) (node (lf 11342766215) (lf 100949364644900102929465358) (lf 17114783975) (lf 720652915320127496))))))
set_option maxRecDepth 524288 in
private def p18952 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x207c403845b0c4b04840a642b78a9600d4406801b00520094010881f100e200422d82b68027004c2f0c29f1031154e412855d0b12154a009c80f00260a0417585350ab31acc3568227044a148400381fc80271acc4078035101a004c0908807004a156431282830a5216f42e188270a860a740f386a70d521d0439c87350e7e197440c823b104619942f08629069e0c6a332c035101a150c226844f103e0dec330c3cb0b3d197635986ad102208a400381f88c4b0bac11385348ab31ab4407852103f50906253848e847f18e42fb4219903e00d44068293052a201c41382138076164a01ac035103107de12f8804806b00d410c8213102e22b440882031026090411f88231002160c04982290d66197435d826b04da0d0407981f7103914ee0ce819b0031086640780350a7608644108559040607ec35786610d6a22b431288108a7714ec456880f102200d410181fb0d5e198435a8625903208fc12088011046024c2c182288aa71ab435981fd0a9f001c114453b915a204429d80930dc514ee01a880f0aba209429088ad1022080c11486b50cc21abc0fc8045100a098440e88ad102200d4101852104521acc32e86bb102e204c1a0826a8a671d943a143e98cb600321efc65f00190bce08a80f30ee10ae60fd81f90aba0114412825910090ade1f5837a854b129c230427787d20f7c2684035806a206211ac7510d810856336868883ef096c4024035847e20040fb82b7100e0a9440a811d042a209c2e08035046a090440888230b06024c11486b70cca1b0c13b41f7842a209c2aa881f0a8207dc2a78823047e200411a88110457160c11541f7842a209c2aa881f0a8207dc11a823f0482006c01c88111002208c40380930b060f54227822906ca1acc3a886e0842b22b410a42918ce60a3e3a986bc842b206440888ab1046160c15c823f0aaa200440f809307aa14f43bc4035842a00d441388ab05e500d61458215051e07dc01c8807006a200400d8555103e150440c823504822044411855301260f5411483f7112d0a3e37182150a9e22b440888230aa614c41458555103e08ae04983d50ef1085611582eb051622b44088215102a0a3c40b82191042206411f82411002208c04985830a6608a435982830cba170c39888270bae21b2147c215102a08ac175828b051e209c14d88b3100d0a3e10a881504560bac14585c3050508564568811103208fc12088011046024c2c1853b102e0a44413828f100e22b41158811103208fc40080930482208c2c182ed103a07b4312872d042a208429987798b3e1cc432e86b304511cb640885830406203c11486b50cc21abc0fd81f90aba01144128261100914ee40882030426086440788210ab207ec450822884871d44356422b9156090c1798827115a20442a988230a760a2c2aa881f04561b8e400823f103108ae04983d50fd208aa2aac03d0aaa07da2a9c6e310450bce411828b0aa607dc00d8035007a00e4400881f100e0bcc371c583115d0bce411853d07aa167c39a86650dc62252121c20305e620543968817051e0a444568819100e209c40881ed047e0904121880110461acc35a85830cba198439886af0c4a167c28d853303f6208410a880e8e5b22b4454462587960f542c9881e8a6b0be440842f3914e201c090803904060a2c4568811116a0bcc40b82130432203c41082430ab2219435a86b70b7a170c31286610cca209c357872d0a6a07f43bc8041100a149400c85890b06067441288230482098418247bb901605dc17142f3916a229c403828b102621942e1882710320bcc1848311103a0d042eb87ba916b229c403812105160a02459c121050122a64088203115122c635687510d75229e45388af902222b611a8818914f0a2c0f788a7102e086441088ab1046160c29982270d661974398886d0c52175c41385c30be522ae12088189153084c10c880f104215640fd86af0cc21ad4121c8a3044e20042c182431045229e0f7828b0536206441385c30c6e17ca452c583044d228e049822491431abc44fc7530d69227608e82728cfb00f42aa83768cd315541bc413b827619a433e43f78ea21aca1f8c3f709860fc2143c5c3050d226e3a086a6913314fc01281e885f30be440c48978dc2225609c83648fd3167c35987510e611f9e27484a50a311de602281fc8eef1d9434b47758eea1fa43bb84130ef11dd63ba87e5082e1f9a3f4c42108361fa2449c0a909a122462e185470be115fe39e86ee8afb13f425584390a31149e2bf85270af91db627e8429077e10221d5c4ff0ed90e8e1d583a3091d223e31386250a5d0ede0cb801887630edc23f83b08b27116c2a8837a8b23164c2c884d0911b12bc0c1488b895e0612444c721110f1d64383488589c2114c441c1a10e1222063a4868e90ff136c0d0850910fb1a3443dc7590e4121e61dd83d890ef0f1c207487589fe0e141df8427081121ce116826490e3187c1168311060921be27e842d0edb0e14206469f870a133e27e842d08110c0634b87650cfd061e320869f0e4e1db20bec187090605f217fc301099e0bfa436c5830b3915de2a385768b4f0b241a245a18b42169429745a38b46169c297486b833206e2434c17f03020204170486789ea124426a850a89af135c21183d88a0f127428340a3813e028c268486582420a12431c0330181) (ReplayFast.packedGroup 6 0xd4406828d024720641a788168133151c2bc4051902600d440688190246082440b834f00062074009881505da20440288255104a094c04c8813006a2034400880501e6079441185810a7e008440c82eb03ee09bc35f86bd0e821d4c353873303d216741458629063507de01a880d0006014440e8013102a0bb440882530132204c400880501e6048c1018209102e082c410856503ca208c29f809100420c7c10082e100820a2c06681e9113619d20f2c81d00262054176881103bf08ec40c412380062074009881505da204404c8801006a203401088190246079429f823b1045048e4098003103a004c40a82ed1022014412988050132200407986a50ea61af4136409980062074009881505da204411c881880a3000c40e8013102a0bb44088819102600d4406880f040a02644028259104a15740fd86ad0ea21a8c02882391001014601a880d040a004c40a802103c607941458293052a14c42a2853f100e01444134099902600d4406880f040a004c40a8003103a20641768811008a07e435686af0ea21d4c351865f03c609c411c88010042024400640078a3e146c35886c303f6077c13a40038006001c4084003800600d44068251102608144074007800600d440680070e821adc4098205101e097412d81fc800f001c3538003040600d440688130412205c04c88230246209c1a682e105160ad444c88068247004c40a8035101a0a5444c8819100e0d3415782e08133004c40a8035101a0264413829503d2008440082451031026601a880d056e07a4145881906960b82003c003040600d44068543104e20644098209102e0d2c15882e08007004c40a8035101a000c407825104ba096c4088825100a162404c86b70d721d0436986a70e6e078c1458293052a201c4138819000e14c42a2853f00a3207c411845b047d001e0098815006a20340f18295104e0a4c40381e5003600a415b881f104619842c94003806a20340fb88110246208c29f858300021d0435b82290006001c0f2805103f1000635386b103ca00040fc41239032086417b82f505d607dc4088013102a00d440681230ab20a4c14a8751100e209c351827f056e079210cc013102a00d4406812305160a541468827102e18e41a5831a824707dc4088035101a078c09186a3100a1d44130855283ef095c412855d03f61ab43a887310d4620940098815006a20340f188190476208c29f85810b3e07941e580290431078e01a880d03c2078c00d8029004a008429f8543103e201c4008823104e0fac2c9401384d6203c14081f704861a8c3a886b30d5a004c40b8035101a204c10482b903f607e440885210a9d09ae135881d050207dc12186a30ea21acc128825d04b607f4408426b90260a040098817068207dc01a880d041209ac1214283851e1a92140c53510320bac17e82fb05060a041214283902600d44068013102e082414582970532201c413865d04fe0794140c6a30ea21acc45188a510020914411427f806a20343f887f30501090e40c8013102e00d440688130412090c13f42818a8a14fc40f8823007609dc2c9427f806a20340f181e10a8619744134243806a203415482a7104e201c2a1802503cd07de0098817006a203414b8299100e07dc41341fd904a201404cc5890131048e022824303fa146c29081e302460262121c6ad0d5e1d443a986a30d6a078c28e809883ef048415682868133026411441798aba16c20bac4e908c1048e1fb86a282370a8c2e1828480a3090c351404f83ca080c170404d82ee0ba200bc3890031004e01a880d0fe21fcc409801304060814105880f104215941008017009e0134140828905160a8415185290b8a201c41380250a8607a4355857b0e3a0e341d186e5103e113c1b1404d902600d44068013040a203c101820b10421594100804f00a2005c3f887f302ea14a42e2827d091e0b94257857a8027004c08d82eb05e6204402681230402206410b829f0cca0bf441081790b7a09fc2e1882705061a8c3a886b30e5608941f0809903ee2092141c035101a1fc43f981e303ca0a7400d80290042201c00c881f1002028c22c814c82f300d440688650506201c412802504be079440286a301321d443598224824700d4406852b0ad2159441288210a720a0a026c2eb0fe21fcc007801700a2013c0268179100a17142e1827d091e048c41342f385f2046a141c035101a162411386b70e821a9c0f181e505160094432880682f3005c0bac5e10509048e01a880d0a86026411286b70e821a9c0f1829d100e05e40a5411b8246046c00b8174824714ac2f082828237204c0098035101a1fcc1008217104214e4179881110320a7c14182810b7a170c08d8125024604844138807004a0a740f086a30d4a1d443a9865b0d661cac35e83e1104a097412f881d037e201404c8225001a171c13480c7069e1e2a2e3c31f0f110f862c485570a490bce00982531032204c4028035101a0a7c14182810b860484413880704720a74179880084d71a94147826a82eb17841404013806a20343f887f300261d443518819053e19940f2801b00520094010881f100e2004090814b029a05e40ba845910ca14a42e385c50146123c00c838906ee0f8426882fb0501199614f8035101a150c41385c3006a2034298853f104618e42f9465d806a203400d8029004a)) (q (ReplayFast.packedGroup 6 0x1ab60e7857c83f313840fc46ab8272068a354c13903f1199e006871d0ccd0ade26d818b09f60ada17cc5ed05f116d60a9816e8b0716d42dc85828d4f0f0c26846a58e421a863ac868d03491a5e245817e8c731d1c3a486388cb7139432d467b8e4e1c32339c6df0cf505ce3b286fa82d705cc235816a805313f40e280288cdb04a4332c4bf0966068a330c2a70db1197e2228495027217742708454851f111c1474009888e002232ec571093e01941bf841b073d094e27a82fd04a6169a32dc0b3034d18e636c8348854b111c27885ed05490d2e24b834a85f3111c27882f88c43057428181c1036e06140c080cf027a01aa2f4c0550769026627d80988bc3111c17c40f181e206922e4c6090ad315a43ab4051863e054c1a280510469171e11d86d68b8b139c09882f504ea05ba0c3c4f9030d15ee251857a8b8305b427280b30d0622040d045218a42182211fc4f9047d151622281330a8916f60a48141003116c62eb81e48b3f064417a459d816606822c9c3bf09a1160e2f485e30a5d16060a180188af705bc01286088ad31d643a2455d8d261c9c3af45598c26154e2eb863085ef0bdc3024187830e06b22a7c4c5098e0c0a2a2c5d508a9097627384a30baa09722a1c5fb064208fa29ac0b303490a1e06182868a631d6434681a28a47020c4454521910e1d12035c07700d6006210cc6130431079627a849b09b2079228fc7590d9908e622284d510ce177411c451d84a21d0a28dc7650e2211e2230c5fd0bfe14ba22cc5cb0c11112636f86dc87ef1dac1f0c73d0e010e8e25e81a486c7018c0b8434b826605ba18dc2db02f90c062eb860885fb126c26d850a85f7140c19d886a85f3051c23042f788e60e7a17ac13103450ba628182e885e7065400c42ed8932109428442e9865a21aa172c4db04850ae606d81dc84d31b5436d87650e4e1a5c3928269035905d62238174856f090c0a98729035a0ad636f86a0855f13ac21b8518855b136c24e824302de0aa639182a78e921a0a04cc09903590a7e281833710d50a762818029866e00a212bc2570d2d0a6622486210b910a5e28086230676191a14ac44709de1182149c44708c10a3e1b3845c851b02ac0d242878156044a141c44708b90a06393872484ff06440d14279834609d6091868084e30c040b7426f82a608d2046c31d068d022e045800f011909ae34b87650daa0d1a134c46b0a1509862da85b90a5d097e031839a84bb04cc0fcc44503f1096e309863083f713e40fd42578eca1c7a0fdc50b0e3e1d9434b876303f507f627381fc832f065c06781b68413125c222820884ab0d14129c7250e4e1b6a128c7650ec5091607881a083fb0c8c0fe4243893a142a11fc6410ec61d9436a8344847b0e141da423b8eb21d5a11cc88908a908d627d831f032606b2113c75b042e115210cc70d0e4e1d7c31842178e921c22105c7570eb21d9a104c45502de081638387590d0107f627c8611009e1d5c3ac86990ece07ee0d684770c8107e622a81f78e121d2434781a283cb18c428581e390f61d5a0efc4bf0c6105de2e5863082471d6434640a18e4a1c9c3a64099868a014634b87650da9013e3088630806b1a5c3b2868a80530574435401389fa1f9a005c37f07350026277836708bd001616984a302e1000e1e3869e800301444098013102a00d440680050012203c0018821041614e40f186a30ea21acc360872b000209e400582251022095441285570a4a16040ef8822800300144098035101a000c410820b03c61a9c3a087350d461d4436086b300a2004c40a8523113a201c0028009101e00040778051102600d440682271022094c40280f3100200cc05080c1047a0f2c411853f0b3d000e0018818804b1d34003c7270d0d000e002800101de01444098003103a00d44068007102e08241a081e30d461a943a887530d9e1b1c19382d703520594405835103a9001e00280510026205401a880d0052209c2a185c1000e0abc4038025023a013a003c0050012203c10b800680530014004880f042e0ac4003c34f05c1001601a880d00262054146881710320a4c403828b069e1eea000c81300062074000833f0682205c4058005101e001c004c813006a20341028013102a01440f186a30ea21ab436081f9001209ca003c013102a00d4003880c800b0004001881d1026202c1a08817067e004c40a8035101a00a43a08005000f0a2c149800705c500a600080291026011635f826c8053000c40e8813101620641a08817067e01440098815006a20341018029008a201c012811d05c20ac441385430b82013e0f48279009b08d43514045855e0132014c013102a00d4406828b05260ba4003c177100d000602888130026205401a880d00522014000880f04be094c41288110b12089c35a87530d7a09ba000c20504d21afc3a08007000100a64098035101a00a44078205008a09a445881f88053048c0f288170026205401a880d01321d04353800505160a4c14a8819100e209c31b81f7103e1514014804e83ef154422d85f68133204c35f826e800b01444098013102a00d440686a70d86078c10588210aca00140f18203013107964098013102a00d4406828d041209a414181e2800b209c2a185c103d2001413c4123902600d440681e503ee1afc3a086a703c6082409141f784de204a0f2c013102a) (ReplayFast.packedGroup 6 0x1e260b1878891db036c0dd48eb8662036c0de48e9858a05ba473c3310379236618488d891cb1c5c30548e3816613940d245218a4211423d5c5d70e1117262eb85c88ac7175c2ea87aa84e3054c13886f28ac3158c2b0848e91c3135422a4825892a177426e882491bf0d6422940a18c12028428448dd8bf61f6a46dc4a30e2e0a9c305847702dd2366195822d0609235e1168246913f17543d345c98b92156235ec89f0d792356057866691a7064427381a491a3136c24d88b088bb136c22e48c589b6231417e48cf82620ab2105c611064a1d4410586409113222432f48cd82660ab2465c5d50c11232611d8698848b054c0c584970266138410284550e0a1c3c3bb8695048a06aa373c131059a0ab21b0c0b3015a00361b086e7001901d603a8018918f21f403348c58e42048c22e48c38b66101a460c4d50a1122fe2b985750a5d141e03082d50a0d21de064887707fd22f606481028b6f03240d545b38b6e16cc29748bb8a9a0dda45cc18b035922de309866e8ed311e43b448b58d161ddc0b98881910206aa459c52b0be51cd618e8734916321f428548af8e2e1822456c6230c8d22ae1b8845e87470e8c1ec48a9870a101a453c07102be05fa452c48d03011d261bf87488fcf1f9c22a48a381c2039c00c481f903e18ea450c61f061e18ea17bc0650ae20bda44dc1ff00a5225e040817c912b11fc245818291230af444882c2910b0b840c2488188ea0ff243fc4150e910dbe1b7803e90f716ec2034877897a06aa436c385087d21ae059881290c7132c31d48258a421152411c5ad0c7d208601b837687ef0fec1fb863e8dff0a9c37f4205840a1152403c6df07350e8625085cb08ca0d5c1d088070735207e26583f4903b1bdc348481987c21a7240bc2cd02de205623b86089027139409186f5034212f41ec4811897618fa119c233060901fe03f836d075d203e25182cd0df5203630885fb0c7d202e0cc81be8e4f00b404446ff8d361bfc393480788ea180c0b845918bf61902202c591080a0f22402c37f07f91fce39780888fe313542ea8867111211423f4c4db0a16062c38f8777035500d601a81aa8fcf221c390850a8f77114c443878b8e4214223c4c16100311de62fd87718c2219023b5c33b0ca91d962a883768bef0efc20345f58bee14a42fa4763897a0ff23acc4650cfa0b0a3abc6670e291d4e2a483768d670a9c38b84a30d660d2a3a8c4e704b50816102816c8e930eec1fd42f582460bd239fc4db0e7d1d1e1eb84bb0c651d062cc83f28e7b12f40d1473b870a0eb2398c2a900cd1cbe016803108bd1cae1c3852e8e4f13dc398472589521c92354c4e10d510ab627a82ac84d313d4134471b888a221238cc4f510fd0bd627382f485db13d417642fd89ea0bf20d7c4fb035d143e27a850e87fb13dc1fe4455888a1152228c44508a1143627a850c8c8313e432041ab89f606aa0d8c4fb0361190e27c86428c7f13e431f440189ee10021fdc4f707f50ffe27b83fe8e271c9c38946938e4e1a4a378c7270de1198e3a0866287bf1d4c1ef40478e7a011a37bc73d0ded19e639e867888f31d2423c47178e921d1a335c7590cd51bd63ac86f48cdf1d9433746cb8eca1b2a369c6d30e751b9e36986e68a4b1d4429243e98ea20fa2367c7510d9d149639585248e2b1cbc29244c18e361302389c719098119be38a84c08cd71c5c26044798e2611e2023c66f008d0036335800c8cc7198c00641ad89f606b239fc49d0a1313d4284428f894e13bc147464589f21912157c4fd055d1b8e25786e28e7313fc43b41278896049a28cc4fd0a311196223846488bf111c22f4463888e118a39bc09f10c5102627f8408881713fc205440789fe101a206c4ff0819103e27f840e8c8f140432341bd8a0606f20dbc503036d1cd6281886a8373140c0dc41bb8a0606ea388c4ab0e210a662fe82988e67056c0bf41bf8a0606fa398c1ab097a0ff2396c385085e0ed2283c49d09ea05c41548506804b15c401247258302061409f806a832f140c0cb42278bbe089a388c4fd09d610cc28c46ef89ce1172343c4e704fd1a162ef8710844f111427382268d0719ec3af445d8316068a1cec61105cb139c31842278c6204e4113424389ea090c39287230e4e1d243a686830dc9019e27a82e4804b111c03384a305aa009423b847302e21a14343873d0e4e1bbc3a6839d0c1a0d5c2e5845c8e3b033c06a80188a8b128c27385448dcb128c16a80670ae21b92388c4e70d511c360ae82fa8a1713d428547098c26079213cc27902d5009622384a305aa15c4012860b08ea1d2c3a6873d0e4e1bbc343839d02d60d5c094845e804b128c16a80670ae205c4012860a8df717ec30884e70bae18243a287590eae18c2379c4fb02a606b2376c4e1026609fa357c57108321aba30ec5710c1514ce29986fa8c37187430d852e8dbf1d2437646898d120e6c36f86f28e0f1ca413f86958dbe1a52380c4e1026605ac13a827e8dcb1acc0b846e382ba0704041817e8a8713e430b85428dbb182c3a186cd8eca13e43b186408d87136c346c61703220c940fdc1fb08d611a40c345358eb21a3429a42f989520be2360c0ab07b51afe28184c7067a06e2229c44508a51aee281831d01b606f2104c4e10266082235ac4c9091d1ace23b860a8d63048c36b46af86fe0e7a2cec4e50b39))) (q (q (ReplayFast.packedGroup 6 0x7bc2d688ad0bf21f04125849f0ee6182405986a10e89092e2fc87c10f06127c3358609025214c43a241ef89d2004c31185010bae0b2422383cb067e225421885bb115a211442885fd05c214b42f98873045a15440f784030c6a092c39b84d0912b004c20888950dfa1f043a487cc912b175c27183cb024608ec0d281a30c5e02ac09485990c6a19f4116824a8e67175c16488a50e660d123f5c18b02a6128c2e247338db211ac4b84715867e194a30ac18b094a0b242d380990dae1b6423b81230e2e18244ae81a28bb704a40bf45d1867e19622abc5050cb104d6272818b059217ec191873312ca169c11f85d10bb6055c0ac86d50dae1b6430a825102461c5c32281a3034a182c2ab81350e291aa624a85dd0d511e9e3e887a5044e1fac3d34891845a24423d3c7a7092a1aa60c586a88fd7177444f47ad86b21c2e24a84dd08a1165e2cb84d08c831c1438582510dee255432045638fd6158c3d64589895e021c16e81eb112a1624161889111f51cce19185fb0e660d1423588af0db11fae14585630bba1faa4bbc2c903260c7c4bb897988d602624bbc31f03260b242d3809912e21b624bac2c90a85224e44984d08d8308b412482470b321b02299c5330c11171e18f825b0b8e0d12449c3390b2f188c44983050793165c1e44973882e21e24b8c717102925be20b83fc92db12940ba496b89560e1421683ae92d30e4423c45e982e215ac2f4425f8842097a4b3c4a500661d924b2c5fb0e651bfe03180c906fe1bfc00249638ad608f24b0c6fd0e0608ec15a8553097e06aa4afc8010a2e1ffa4aec1290b9605d24adc3570b96249a4acc3230fb5255e4ab87b48bcb17ac2f28260914b138c452495785a601421e3c3c709a1255625d83d88433125410c495384a219123b2c4a502ea1d9431a43a987521cbc1bb4577844222fc10d456588ca086e110821b0aca15da4a8c355065e19424a7c1eb049d1d4e1d387528b57091c2c785aa9167151c45985788af7054c2bd491581920ff2296c52d12291e5e2fd87968be314b42f8454b8a961534232452d8a5214b42d548b789f622da4a6c055022d17c62a585f088df1d7c237871292970b641aa49498bf61f7a436c3b310da0ec21e6c23b110e138c24a85d508a20f3430349478b76191c265840b081e0e1422148938a02188c44983048eb3018c1d0462d8eb20a4a1e6c3cd0c591d66253875891ab1e0c16687a4855316d415488d480a701b402949458b32172c31d49438e5e05fa3bdc2c905a61dea452c34501321b5c25f823b0aa508f6255842d047920661dd80c9035620641fe46978eee094434b47338646026425f823e80eb22fc255842d070a0eb41da803100e91a5e1918591097e1bca21dc77704a206bc25f85908147140422384f10c32028a05bc0b70176006206bc4a9027e1cca029c0d703fe045c029838b0875049e13d81268cd712042468868824f056c093448788f6121c0c0460d890222922a4c47f0d2d0dee1da83af0a920dea303c44509ba19aa234c60708d2183245bc193116d250616e8896927f0b0c15e85c305111ce60728738927b057c039817e8a43127c26e83590bba148249dc08705ba05f2482c337120924e6255842d0a311a0e27185d506b2096c3418450926f10c428c847f0906102426681b691bf137446f451d8bf61472492c2d9124901fe253807e8fe312443f841fd831607f23c5c15d0f151eee24884d50f7524ce0ae89328c6b129431a49358c2e0c842c8429984fa0a62113c495044d07ee308832303f5242e206840b0716242a499c1c305d10906223824087f710641bf83fa92631ddc27d8613046a064c238866e880b134405384048b13162416142278d0a12fc113492f8332140c30f84f309a124b60cc81b6925707040ae8185032e01aa42ec3bb1241216e42e834110b5177e08c811301be10ea10cc5df04321152494c31d06a9249e25284e905050c96192864110fb11dc0d6459f8e7e21f42cf492583d60882460c2d3122d034e06983c7081118d6274845e8c5f18bc259863484af143412b81ae8b130af42e185f08a7b0cfc2c4422b8a7a08aa0f4c04d03d11af644c804d1139162628084fd0cad0a4619f865684db062c26d81a083c31244460402180420782049c0930b1209b435e8228816b09b414880b491db0cc44764923895a073c157492186fe10641fe48ed838e23b2084c1cd06a902760158109013922f620b88bc823f126420c8508814b047c0528018923f12a403b814502fd247626d82550a151e2e0e181b8834f048c3c5419f833e12d40d3491b8936142a48cc037013b0274060403d807200f422f4917894605ba0a5c4a509d2052c2e18865122524562a585f2922717cc2a8845e82970a4c14181210076052a488c4c5098e0c1231fc22d0491147630886090a3a18fa487c0b30842040a486c441001210fa485c3c7003100262538008921304040b84033806600dc22f471d82c21c741dbc161037a06ec0b183b6920f034406b801891ab1274285471591aa1c52475c1c711d524160cc81ba9207120c24583b292031c8c39f48ff85b21e9247ec38b01b210222d7c6150b5e18fa47dc551076505860ca816103711f9e26a87e691f30cb40dd48f782c20ba22b4c6090ad218d247ac22d04990d86058836091e71c8403348f1833221c2477c22d05fd) (ReplayFast.packedGroup 6 0x14f618f87b68a7317e432344b78622212a0c3c2d302a6127c27d85fb0d2e0c8c0c387430cfe1bcc25b860b000a25a434d42a1861e212a09ec2a106ea13b42be87c0824f04f409342a185421f5a053c7cf0d521e8a051c4f1088e140430f853b0032134405180a702250a8615087c105fa1c84091871f0eee136c39b818b095e020c143c17f029e0a1a068c0a301a114c62578145007d116622c863a8967044c08c80c308220ff2247c6d702461992209c4b30c290a8620982a106ea13b42be877e88270b4c0a982a10826062c04c444d8bda25b2209c37509da15f419186490f850b8e2e5896c854311343c08375091e0a8416982e2854311343c08413089a0dd40a984a305a60a844ac87db0d2e062c33f8271069604a415287ce85430b4c209844d091e0dd4187884102760a84152883902661f3a247c44d12ae1e02171c31105c62102226c44d0f05121e2d98646889b0bf4169849b02a61c7c39087230eee048c153817100aa062c26d8286817f10d405f44138f7e1dfc226877b02a6104a226c77f02a60b4c4668375089a0b4c0a982b7055a0c7409486570f7a187c2f684f108ca2284149854d0902191c14c8260889b0b4c02887b08827233c3d0402182a600821f2c91f00310f4624d85f30e42048c22e43c7825211721d4c703056a06aa1bac01d0f7109260f5822d061a09221b4c36908c2123a175c75f05021e9a159c90702250aa620f83d6854713641544275892a232a139c3470d620692093c19b024d0346068811284bb1ac41a2401d803a1f720f7c31f1239046e19c803c809b15b43ab403d861a2242010c1ab02e2030c4a6401d8ba200f4273818b004212b40f7801d09d6248c28c8429009a17543b987b70a621f32026c4ad09d61464214892309ce062c3e887730f6e1f340a38295063e03242e58412803b00840f7801d092a17540c581f90252013449d84e70f6e046c3ca41e9885a1f3208dc2d10b8d013624a87c10f6e1a0c3e4401d804207bc3e8801309ce12b40b2828b09d2051c31a82930aa2172c2f383a901ae05f414482c50562171c00e403d807a175424a8021095a07bc19f818b03f204dc0968129009a1c4427586530c460c3442787f905d614f408d818102fa21040ad815f05a21e5403d810e82370a2c16e82a30566149c41f883b109609cc29c81e8821f1a9c00c404d83de008401e818b067e194c22685d5095a12540fc8129025a04dc1758623021e146408d830d109e2124026818102fa210424582d104ba0f1c3ba425d898621ea08dc44d0baa09744a0811b02fa020c03b852706ea0c3442688491096211c1e8874682371754226811a821f11342ea825d095a12540fc8129025a04dc29e811b030205f40ad815f021e0c34420851105a209d41e3c0870f2909d60be8487087a1e5403d853b078e0062087c44d0872250403b810f06ea09d212ec5f104b909d61868527109a212c415884707aa1d1a026c28b0be20a8c15982b1107e20ec026884c82370bac08d825d861a213a08dc28b0be20a8c15982b1107e20ec42682730a7e07a201ec7d103de008429e833f088e004c274814704ba194c31a862307ba13440cd8013028e18d41f183e5095a13a414982eb007a0a2c158811b056619aa026c273009a226201ec03d02be060212ec02103de0a2c0b282eb028e004c27484ad0c6a0a4c2a883a902fa0ac406b811b003904ee19c8274803b20fc4048839113a047400e813b0d890086010818b0aa609743c145538f06004c214843708221c443b987c10aa61f32298c0c9063e104e12d88c9035d00f60ce853b0b7a0dcc397803c84eb0c34477403f86da1cbc019803d807a00fa135c26b0359008601087830316097612e87d082eb104c3a440218f920b9c0ba84e903161e0c2518275004224e427484a50252117c1ab80130822139c3b987cd0166238c1dd881d07b100863c184a304ea004c2088531063e07bc19f802082eb05d4173c2d30f0505d60098439082207bc19f8531063e1e0c251827500431edc27484a50252117c33e896702ea0084186884080430a2c15882a305ce20fc415883b0406227402680208d7b098445642758b6a09d4377466b907620fc41c86bd109914c6273818b09f602641a284710daa1b5c36c8123047614c438b81a50a6618ac33547a7893617ca143c1a5050e06aa0f7c33f03de194a26fc4df04b51d1e3f285710f3902fe05f81188e6f04a446246a78a761a9a399c43900251bfe1b8892683df07bc3d246a1900e1c8a2f9c4d90a1507be0f785d08143126c05041ef83de1f722a9c1530dfd07be2eb897703de1eda299c46b102907be0f782270fa2139c0c582c90be6004c29984330f9114ce350831d0ee6004c208853308521f22299c533093e1f02299c4e70bae0b243e087cd01920dfc29985ad115a17e430487430e8a05cc11d83fd0976154a299c0c90bae0b24399840108ee14ca399c0c912c21002350c013086e1f22335c4e30cde0f3c31941ef83de1e922aec47711c907be19f865903de1e9c164818b09ca15743f0831f0be725e430a455d83de175c4bb87b68a631bd411d852d12b618ba0f7c1ef0f4914b62718746880715740d241ef8e2a0cfc32c87a7002610443ee8733063a0b24271818b0fd607bc21c842d0ee61f34059824b81920eec45a81a483df175c16484e3067e)) (q (ReplayFast.packedGroup 6 0xae637c86f70d2a1d740efc1df03490a1628086231125027e04f80c0809707fc0258884843301cc03e8052841f1384355420783821c32100c1cb11f106de0ae81c5125900de24d818b09b6142c390872302461c5c01b418583320cdc438415f867a23c20adc42906e9053620286468093071425685c7009206e2068c49906fe03420a2c4e90e5e1d92090c1b9057206fa08cc54b08ca0a4c1f584a71041027648c809d075d044e2508362821712bc00b801900e60eba05fc15d030a24ac05dc10b032a06da05bc1730eee062c09e40a78862107201cc039014e0c2405b834d11dd00e60538309016e0b7c16d8145039a020c25780bb007205fc0ad82850a5214ac2bc855511ad00e60e68145016e0b6c05d80a7061204840a6803911ad02ee05d86250225029e05b80a705b61e92053c1cd016e04640898129010602fc0a280a7015602ec100815f0f8e193c2be84d30f8a1f2c10c87b28227020c257856d022605fa0afc2db05be0b141a7815f040e192c3e7856309ba148a103c8dd104a1f3a0afc083095e13f432784390bea0dec2458389040e1f4c2eb815e840f17740af4201895e020c0e682db05be0b14100843906f619342a481290f3a1e443c98797104908063cf879b0f1e1e6426e81390cbe064444141198106073408c8439014e1f5a0afc7fd10362164107820710c2214c2b08200816f029c0e680831116056c0af80b7023210e43eb4473865611ca291c49508aa085c3ad87d904b61ed2089c15b016d029e0e68083014e057c0ad80b702ba053c3c68113018617c2053c083039a051429184af02fe0b6c0948238806b029c23580348af3020c2bc8902828b073404181450156035c05b856d0252185431085e1039a1ccc3eb46218106073406b8145017610444838116806b062c01a826c8c2b020c0e680d7028a02dc0af85fb91d61e322f0c4db04da048c390850c828b073404180d7022617842fd82db05be241c04184af06da247c0a284631166240a2fdc083039a044c06b817d028a241a2f8c49b0fd1095e0c582568bc3020c0e6811301ae13c4298890686370734041831a82ef071c19682e906aa053c47440a582ee25b2024c1850302012401680a48bbf05740e188e689c712a40a28942834f138c05981a711a5176e2de896c8b2f0cec0cc86230a02165a1cfc46b08ea0e7a2c9c4a108ea059c1cf44b98952178201fc4a7007d09ae3088323031609ac1a384770971143e24d850e859f05cc12882ce8b1f128c169860885c7139c091823b0d0e0b8c12d458d8d161d54343875105c704a41714553895213bc489829483c7219c0f18750896b163c2c6830488e70c241aa411f82e61ddc08f4427884e1cea1ffc33f00090b3e20083ff08e62042049c0670e52112439081230e3e094436584db093a185c19081910c860bc448e8347034a0b3c049441d81ba164c0e484c3098e102424581b683ef10740fb871f096a154a2e3c15d038a06f22d9c621032a24aa18fc4db0a15064e0c9831f035d07de0b9877703ed154e286850f0962154a2c9c1c9126d124624888e08543124415044938926237a2b6c4af12790bde24f82f689b3128c40b41fb89b207ea102c4970409157602f839a881f0df42398823081d0c960c982510eee185c192455388d60ea225ac4b50a190ea606483a907fd149e20e850d03621c7a26ac00107161fca25cc6cd0da9123e3bb82510c86191425f887c8827184431941b182e61ddc06481b1035e11d43b1427185ba09c21ebc70b128a0f5a1c8c9530e3d0dde1fa83f1077e11021bac3bf08150c061f883f308b6218a173c153118108e624d87a504721f42150c4d508a10a6e20e87cc850f0b241804271810e223211fc4ff0b2508ce0b98777097e12ec44041f7819221dc23a8400830f02ac3a0406580ca15c41cf413d8776047e064888081a31064350811e814f136c458826c8147222443340538a7608cc00c40378c16181414d81a2804304cc22a40058f72008400282a1027a127c029803712461f243ef81350f4900de040818b006e034404c8345029e11dc36d828105fa029c3ed84a90bb6028a068c18b064625643d484db05fa2314354871f0e4204a43ea8777024612a414340a3847e123c1a240538542001401083750c9200dc040813d093e0e343eb87a503de231435487b702521f4427884a901ae014c06888a708be0dcc00c4037858a0b2444b87370f45008609e82a1000a2504094837505f2062c24f802112461f243e884e503ee237a010c8c50fad001617383750042001409e8037093e028c0c3877d0f0e1aa42fd823f08261e120c3c18b093e061c13881310f5d028e01b87830316127c0c38271025204cc22687ec806f0c8c3ef40218cae00161ba86490fae0dd430c818b027a127c1c682fd0e3e1c8c3bb82a70f06054c1698051119a16d400281ab119e1edc3e8812900aa030c3d2830f09e217b431d84650042044c2a5803707c60dda029c08101ae12a427886490bbe00cc051815f00a5061e0a9849f09f617ec1918697030e1d0c33f84b9097e0e4430544b7845a20f21c8c0050b220e443b442a18f2a04f424f857105a2062c2a98375027a15c41c68527096e0c8c18f82a10fc5154e1a280990aba1b6229fc5fb0db90a861ba813d071a149c2b882d110860b8432482a1093e0b443eb81ef0f6d) (ReplayFast.packedGroup 6 0x23c3d2402792461f2400e80a70f9a0eec27b815d038a065c17d87b7032219243ee861309ce009c3e887250e66247c16287c10eca127c0a387a50b9211bc2ac40278c2611142ea87130ebe137a00ec78d004e1f5c02287b9003a01c43b9401d8f1a01143dc801d0a7a1edc01387d7008e062c32487dd09ce026c3bb81af01ea03e41394047808a1ee400e87b70f1a14f401387d70316011c05287c909ca02cc0d280cb0d161f343bb85bb035e030c20583b912620272052c18b0c921f7404d8777036206bc3e680c30b76056a04dc7550b1a1d4402cc5d50fa1011e02287b9003a1edc3c6853d004e1f5c0c5863d013602c405980ad0f9210cc21487c10f9a0dfc06481b103261a2c34c869d0a3e0f8420089150b0e12ec25882f105de09fc114811d0d6e1ae433186d300b205640bc8046813701143dc801d0f6e1e3429e80270fae02740c584e70c26234c345868f0eee1b2c0d889310dbe06bc11a82f10f9a026c2c580c708d611d40ab8229085210b435b87c90f82198c1ae855c803b009c3eb801d013b19243ee401d816a1dcc311878d008a1ee401387d70316140431484e7003a0ce428b8513013a1f3406480cb0f9202943bb85b708d611dc08587c10836047c11983b9025a1a3c3ad81a5030e18ca096c41b0e2e1b7c096410b826e111c004853106ce04fc0878015021504de314818b0fa21aa42ea81f90f4a04a418685890f2a0b44133863904e902963c680450f7202d43b984e7013a1f3406587c90c52062c36a868b034a068c09480a5083603fc3e0834900120b2416887a50f2a0c342c440a5816a1dcc27380450f721e340c5868b034a068c09487550e0a1ba43a1809d0f9a032c3e480270fae18a400e85170672188c09b86470b5a07bc3e88009014a1f0425d812d08ee0ea20f7c22d09ce1aa424a85d50f4a1144317830d0456215209bc4e703161a2c0d181290dd21d0c06587c90bf204b43e080090fa21aa413a87a5061a0eca096c65d093e1e5414387a5061a0b7442d88568197062c0598417049502763c680270fae12b402287b9016a18a400e85170ee6062c19c84e70c4613ec2dd8647091217e42fb8407081a1ce43e483b9078a030c07580b308c20694345868f0d221ddc38b86790dee06bc0d5846b08e20a1c33787a5024e00640a181f5013a1f04210890f020a0f6c1ec8397068218ac234409d813a01f41b740b58f1a01143dc80270fae01c60e7864900390116013864d0fad009e3c68027008a0ccc32587dd0f4e1c7c0b980710f4a1eac2d887b7097622b42d685bb0f9a07dc1fd877300721f02038c3330c961f743d387210476136c0388647098a183c31880a38b961754047c4b90fa101c616d864b0fba01c43d387230dbe126c2d685bb0f9a07dc3b981cd063625040be87c10f2a015435740718a461e9a022c78d0e6e1ee4013878d00e21f7405180450b761f342d684db0316126c17e82530e3e1c8413485270f4a1ddc0b9812305f222e40d7808f0fa211d406587b710fe07bc13f82d1068e069409b80b4808b186426d818b0c8e0ce424d82fd04a609a43db871f0e421e940f7877702460be416888c5068e069445c81af0fa204dc09680f30122056433180448147186418e853d0c8e0bf43908887011e1e9432f87d1095213c42c18292811f16e42f2829904c20c3c2d181f30c7d01c63148556804f14143c684810bf2126c01387d100e2023c3dc81db05fa1cdc3068723058a1c5c30485cb052613c400e408f80e21dcc2fe84810316028c04782f90fba078e3d387230dbe1c5c390823b0246136c0d280ab01661f2414a80090626172c3e0862f084a0bdc2cc894f0f29023e0c5808f0c961f72047c4db0c521e9c2a987210a6a1f22038c5f9091a120403887b9011e028e094864b07a21f72047c481091a17e403887b9039a18340bf82db05be020c3d287950f8215c401b407189360bf422c87230f6e1c5c26980710c12172c39b829309e21f742eb811b0f4901c616282c90306051c3d24027893617e4246848101461f742ea87a70fce1c8c094871704ea0b143068183004e1dcc0e684d30f71009e240848d09361e3428280a30fba17543f381290bf21e9c391871704ea0b140c1860d0c0a062c34287a503c61edc09386230dbe1c7c09687f1004e111427d816501de0ce40ed833f060e0ecc3e0842505ee0e3c3ca82d70a3601c403d86c902b2006404786668767120424682c50306049c10c40a38a0a1e3405183b301de192c0ed43b38146186424d85f90912123424084db0ee607343dc82fd0d521c8439187a50dea221c38b84590f6e0c3c269873703060b1416e860b0f2a15ac2b887c107660ed43968357082210d43e687c90776046c1eb45238e42137609183c689a7020c04087c10f2a0b4430e445985fa1c84091849b09b607bc13f82c505a204a43ca80810305028e30c849b0bfa17fc2fc84db03160c7c05187210e461e94091871709a61dcc46281a5025202cc30687c9058a1684279831908b1134e3258004887303ec1a4441d84ce036c3b9440582b61f321f5c0db12090dee19587b686eb136c28581990e0e1eda1b1c4f30b52207a1a6c123038e0ba413f87b6844309b40d0878d0322071c17487b680930574024421f8332188c19d830483ff088410f81f103fe014a12ac25500cd0cf621f828f0881)))) (q (q (q (ReplayFast.packedGroup 6 0x13a02fc1d1095a0b6c0a3814502f900de3dc80270fae248c3e4801d0fbe193c3ee861103a200d427c8227079a1e943b382db062624a42c84027803a136c3dc8027006e246c39187170e3e252424d81cd00721f0402f831700ee094400e87b90fbe0d5418e85910c2e01c623987b680bf141400e8650806f00dc09184db006a06943b9807100be1eda038c01d0fbe1b0c2ef878c80bf02ac26d8037047600743ef8309045a0934032859908261f7201bc4db0e4200dc3b982ed0f82143402cc423053621d43e44037839a1c8426d850b0a1a126420887c10106045a01ac18b03221e3449987b6804f1ee400e87df006a1edc01386c30f19009e3db80370fba00743ef86170322009c3b980c309b613e40ae81c3066203b407380e10f1605843e6829b0032131c27187d10936252428784450e3e1c84391866f059e048c443871707f2197c28d87a500e20c540a1893f005e05f201bc0270ee6136c00e87df0d861e3419880ed0f160a6c263850d0e4208ec02240358f7224cc3c6818b004e1dcc06184db0a0a007424d850b0be21c843918729029e048c38b867300e2016401b856b00be1f0421287370ca2009c3b9822d12661e3419580c3061600d430f82ff060a0494032810300aa07fc0c187a5095204e43e84065815602cc3e485a9049900d60c5859d006a1f2405585a911e9017e06185f1029e12bc04383c7030500de3dc80590406136c01387730936007428587230e2e24cc3c680c30be2053c4a4850502ca00dc302860b0f4a0b5c363865105f21f4402f87c100f609c202fc4db0a161c8c36f815902ae11d4212839f0732017c22783df015a00d202cc0270ee624cc3c6818b0936030c2f884db0a161c8409187230e2e01c436f847506561e5403982cb0f4a0c1c02c87c1084a019202cc2cb0f4a049c26d849b003a142c39486730e461c5c06185f1029e25241c684af00fa181402c807b0432060a03dc5cb0be205640ab849b0252051c03d85d90fa101662e584c50c3e12e402c87dc80fb030c2b58211041a041c208842305361f241c280eb01ca109c1da8031003101ce3ca80270ee624cc3c6818b093600743ef80c30be2136c285872102461c8c38b807102b2055c0a789490656182c299856f0ae2172c3e084af00f604a40c1807300fa02343ee86fb0baa1e943e88307024e12e42628052811b14ec195887080f71f0426d850b0e42221c091818b0b3a00d43e48361051e114c3e84071803a252416282db05be182c29987a50f2a172c2ee85d70ae21f443ee87c1095213c414782930f92011e094859c804f030c26d8505003a1f7c023849b1292009c28487c10e461c5c06d878d0d1a095c3db831d00e201de16282df0c1615c43ca407182120c2c3284047804e1f0420c80df0f99009e04184af039a030c00e87df0936009c3db89330f1a17c418f814f0e4213740bf40278d86036c3c6401d803a057401387b9038624cc19a864b0c9a06e43db87dd0fae131c1758044804f009c3eb84db003a057402384110a1a1c8409180710ee6070410387b704fe04a437187c1093201ac0be82c50d762472035c15d0382065c05d806a80e3009c3eb84db008e1044286872908921c84091801d02ba03bc03887b7032209fc0d28129015602cc3e480770c3216a4279849b00f6023c04681830b9618dc162891d0692028418e80f301f617e4323824d04b2200a047c4f30b521f5c26d8123034a02ac44384af09520ddc3e88357041e0a843d285cb063218ea03dc0270fae136c03887b7008e10442868721024606440d280b30f9201dc27985a90c3209fc09480ef003a01ec0bd80a480f701dc01387d709b601c43db80470822143439081230322069405987c909e616a430c80ab04fe04a4077801d02ba023404785cb0bf2028416882c90f2a1e94138807b05f217ac1bc8376814b1f5c26d87b703220694055847b095e12a422083770fa208fc0188379041e065433485290aa21e9414482c0811f01dc01387d709b601c43db80470822143439081230322069405987c909e616a430c80ab04fe04a40778887003a0574280808d0b96023c3d282f90fa20a841ab837707ea0e9435a408f89e618643eb84db08221434390812304fe04a439484490272169c3e8831d08be0dc42f184871219023631d829306321f4410787a480ef009c2e84071804e0cfc00e81850cb1011e00e80470f6e009c19f815f0cb1011e01387d709b600740ae8191008e1f7430c849b05fa1c843948123110e11240d2827f025201c425487d1041e1e9403b8773038225043ca82d1123a0d2418e841d037901de05580b30f9216a418c84f307e218ec1ab85cb054101c601387d709b60bf4390812304fe04a40c881a501561ca4224871f02e6126c19f801d02ba140403887c909e601dc3b985a907e60fc426483b9099a0f041df87cd0536023449083fd0f820df41b4408d818603cc04681be80ef0cfc0ae81c110d216cc0bf82c500ee247418e871c80e3136c0d2815d01661dcc0e086e310d21f0418c841f1091011e013833f0c521962013c01d02ba12b40e2864905f61f743db8027008e1afc28c40478ee60714256815d0a2201143af87610d261bc422488d30d0e02cc09487c9030205fc2198429058a1f043e683450cba0c743ca81bd02c201ec451404589ce1d442ac85cb0baa) (ReplayFast.packedGroup 6 0x15403187c1075e175430087dd0a36192c27987df0f9210fc2ce84bf081d01f63b987d7007201dc3db801d0f0604cc26d849d0a121c8c15387b903ba24b40a788c080f700e43e880770f6e066400e878302661eec1ab84db093a142439182a70b960cb4405814f02da015403180610f821e5448185730aea175411c888f0fba0c1c31d8303096a09f445f4077803a1e0c09984db093a1c1c28440298fae1dcc01c801d0f06136c24e85090e460a9c36f85cb00521edc02f806b0f920a3c039c7c100c60e84094816b02da180c2c9406b803a1e0c26d849d0a121c8409180658322238a02fc01d0f06127427884ef0fba069c3e4402980521ee43eb8773007200743c184db093a142439182a70e42172c1968199101606ec241814f0916123402584ef0f92017c3ef82970b5a0d443738507043e153c3d287950b2a09f42dd877301661f5c00e878309b6127428487210dea1c7c0b987cd067a21e40ba83570f8222fc1d6405f8ee6172c00e87830fae127401c84db0a121c8439182a700521ee4196880b009613c431e86508097053c241801d0f060a0c1498357025205b44358063008b1f2414787c080531f5c3b98039003a1e0c26d849d0a121c8c15386df0e42048c19f81dd005200d648287b68053172c00e8783032209fc47181290f920a3c27787590f81009e0c581fa803b019401a802700521e9400e87df00be1f5c022878d12ea0a743db4035804e00a43d2801d0fbe00d44ba81850f6d00d60138035067e1e340ed8045804e00743ef832300521e9402286d50b4d01160c58027003a1f7c19180350ee600a43d28777091e06b40d785ad08d6030c06487cd02b604d43e4403580521e94013801d0fbe252416480450fae12b42768923039e00d435687c90a320ffc30b87c10f1a1edc290815d032e01ac0db87d101ae03541f2404580521e94013801d0fbe094c4ba831d06461edc3c6819902ba07040dc403580521e9401382c9003a25243ef833f095a13b449181cf0d5a1f2428c83ff0f821044218878d093e14843e6815d032e01ac05f87d107760dfc170891f01ae0fdc38e80190b5a0c7406a853f00960acc2b58263046e0872014c027003a1f7c27c803500be1f5c01487b70322185c022892308621f243e683bb00ca0be43e886070ece24d2032c01d0e2a009a022c02700521edc00e87df0642017c3eb80450fba01663bc825101350116013877300521edc00e87df0c2e0c840c882f90fa2138449a87670246147c18c81a505e2088c032402980b2009c039877304ce1e541248035045a0c340f5824707ce1f24014804480e7009c014878d00be1f5c0e783fe80b3049c02f87d7095a00d403981cf00b21e340ae81b7032e01ac06a858102fd01660e7805880e7017c3eb8035004e00743ef877300521e34191818b04d61f7417c807301921f3421487c901661f44270827280e7062c20881af0d3a0ad41f086790ede041405987c9086610a43e087cd06fe245425d85908053017c01487d680bf00740138505052101661ff802680930cdc405403980b210943e0403787d61eda01ac027006a00741484035804e0cfc00e84ad006e1dcc0e78034806f009c00e87df006e07143c683230316144c02487c900721ddc24781af0b5a030c06484048073062c013801d0fbe0c8c27c86d50d161d541a382670f2a07ac02f87dd09ce18440fe80390826172c05580f30b3212e41f981af0fa20ee415a84450981017e17c85a906321f4412784e10519012601b81c5008b1e3400e87df004e139405980390fba062c1918273034a099c34586910f2a0c64128832508761bdc0f585910f6e03e425d86c08073062c19181a50d161ddc12888b908ee1dc201bc027095a0cfc00e80358a3213b432940278f72009c3eb84ad03a200dc3b980390f82011402f851909d61f242108034808b011400e89490fbe1ee401387d70c9e1f7430884e703a21e942eb804f0eaa09442c8831d00920d543c6830904161eda02fc0270fae104401a87c909d61ee432787dd014600743ef87b9004e1f5c32787dd0c22017c18e85910ece08ec3a8837a80bf011400e89490fbe1ee401387d70c9e1f740e880490f1a082c3db830706a900d602280390f8200744a487df0f72009c3eb864f0fba00dc3b984e703a20f2c059803500be1f442ea83590f5a190418e807186260d5201ac01d0fbe1ee401387d70c9e1f74273803500e5011601c87c1093e1ee401387d70c9e1f7400e87df058a0b6c37d87a4807300743ef87b9004e1f5c32787dd0c22139c0e8803509f21c443e48039058a0b6c3d285d70df6013c23384950eaa1f443378013077607a201cc7b9004e1f5c0e887110f9200743ef864f0fba00dc3b98611095a00d427c80390a32004c26187d1079a1a6437e87670b22203418e85ad009222a43c687cd082e04f201cc7b9004e1f5c0e887110f9200dc3b980350822144421687cd077600e4238846d10321e341988048807300743ef87b9004e1f5c32787dd0c22139c0e8803509f21c4c3af804500e100de01c80370fa100e603b80ab0f7200e43e0849f004e1f5c49187c90c9e1f7427381d1003a1f7c009805f08621e943e686fb0bae0b2c02783bb06fe1e543aa808102e612ca03bc7b90072009c3eb89230c9e1f742738035003a1f7c01b87d100be01ce3d285d70806)) (q (ReplayFast.packedGroup 6 0x6aa01cc773003a1e0c02b80630f82015402380290f1a172c02e87c9051e1c443e8803903a901760c5801d0f0602cc00587d10266125c38d803506ae1a2c4b580b70f99002e05984e5031600743c18153124e25b41ab812910d6167434c8691001606ac37b87cd01860f641dc869e80af011c014878d031600743c181530b961dcc02b87d100ba1f2427280b300e6249c4b68357025221ac2ce86990dd61a04348800b035605b437b87cd018612841ec80870f820ee426740738ee601743e480b309ca011c014878d031600743c187d70d4a1cfa02ec77300521e3402380570fa200743c181530b960a3c3e084a100ba05b4094896d00f61f5c36f890080bb1dcc014878d008e015c3e885cb051e062c00e878302a619fc15387770e4616dc0d5873f0f9a030c3eb876d085225b41c587270001015e0c5801d0f06054c2708133092e05b433f8681054e1ddc09188870e4616dc01a859d08a61cfc3e680ab0f920d5c3eb83bf09d610a41f7404780521e340c5801d0f06054c2e58773008e015c3e88133092e05b433f86810eee048c0d580f50069015e3b985cb00521e340238411031600743c18153008a1f5c25284e912da146409481d50c9e1f7425184e702da19fc3408777024606ac07a81a0808f062c00e878302a6018c07e80f70f8206ac34c8123006a1f44022828f0fae1f24023896c806b138409981a080531dcc00e8783005200d43e8807300ee015402e806300c2015c07e879500fa1f04208808f0fae13b4046408f803a1e0c24b8133084623cc006c4e10246221c0d08453031a063c2a0800c811b172c00e87830956193c28c85dd0f7206d40d986490f4a0b4c3ef85430f6e187c18788a1060612d413e88bf07620ed42a6872a80ef01cc01a87d100521dcc03b87b90baa1f74046864f0fad0236076829a80ef00d43e8807d003a1e0c01a87d100ee02343db4077867e01cc00e8783006a1f4409980290ee601dc3eb81dd08460a6c3e480e301d20efc497844b0fea1fbc016801880ef187c0cc8411003a1e0c24b813309c2140c2e584ed0bba0b4c3d2816b061e228434082150c92221c3a7894908a6182c1ab856b07261f042558519075a06d42428385070e0c1418184d1015209f42d083c880e700d43e880730bba1e92039c0350fa201cc3eb807700721ee42e5807d003a1e0c24b813309c21dcc04787b7061e0b4c0b586810246221c229819f06ae02ac05983630f91023e00e8783011b0b4c380407780e61f5c01a87d100ee00e43dc40778ee600743c1805700c600d43e884970266138404680770d02048c443819f08a61504051408d8ee600743c180630f82015c02e805500e61f5c01a87d1092e04cc2708029018611d40a88167011a1c0c387845306ae15044b587cd07fa0eec1de800c811b1dcc22486950872067a03bc01d0f0604cc4604073803a1e0c01a87d1092e04cc270802901861dcc28281e10f7601dc39087230e5215043db8123054e19cc03987c9010602ac04681dd011e018c02b80a386c202760c681a2811f00743c1816d029e0a7a046c01d0f061edc09987bb06ae172c184836300f9020e081871900ba018c02b818d031e0032039c01d0f061dcc01a87d103c21c8409181330cb500d601480c3006a03b40394045884a108c0224073803a1e0c3eb849d0b961dcc3e6829b067a1cfc39186df054e020403987c8810300743c1873f0e5219cc39086f50e3e05cc05983bb010225bc42e810306ae0df43e08055094e0eba03dc5cb003a1e0c039c28f09de01ca01dc0e90b7900d62e5892712da04a41ab80290ee600d40cf800b01da1f3201ac5cb12da04a4493835709d21294014801d0f061dcc05987c9051e1f0403180350d1e002c15387cd02d6038c07484290bb614643d281cb058e1ee201ac5cb0ee602cc3e4828f0f8225b40948029003a1e0c01a87b703221a1c0d187dd0962193c3dc82d3007500d63b9850309d2172c493896d0332023c01a87dc80771dcc00e878300c6030c0b5867f02e603b43e6841b100900d62e5892712da00ec01485d70f4a050445140298b9600743c18773005200d4493896d06ae04a4251808d0f6e066410087b905a601ec0cf80b30f920a3c04187c10f9a018c20d837f0d1205aa04dc19912da04a449384e90a061dcc047819e80f700743c1808d0f6e066410087b912da04a434782a700f62302047c4470c3e134405580b30f920c441ee827706010236493896d007600743c1808d0f720b4c2a187df013a00743c182d3032225b4094892706ae139c34382790d1e002c02a806311b61f344b187c0811b072c326864f076e1f7c3ee831d00b1021e00e878306fa0e143e084a104bd020e27484470dfe056c11f876d0ace223a005c6910dee1a3c36f801d0f0602043e4828f0f821284031841b0015020627280b312e501f62ea87dc80f7053c024403580521f4401c87b90baa1f743e88035003a1e0c16986490a2e14543ef894909f2150c3db8049003a1e0c169849702661384222814f0916230433f8681042a146c443874f08a6182c1ab838f0ad60eb43e04035803a1e0c16986490fbe150c01a40398baa193c3ee4029803a1e0c3b987d709ea136c24e80390a121c7c390872304a2048c15380290fa2111409987bb06ae01dc3db807d065a01ec40584c30906053c245834b02da) (ReplayFast.packedGroup 6 0x1dcc05987c900061ee400e878305a60004014805500c603ec3e0834908661b6438b84690a6615ac10483b106ce1f4200ac0030f7200743c182d309460004014816b02e204a409984750a661f443a580090c6a15fc3e083570735002e09882c7033e10e40b540038002000c3db8017005200743c1864d0c9e1f7c4a487dd101e01643a8820b0f4a0c743ad878d0e2e072c30482c500e1000e005832b0005002e0008773003a1e0c01480150f1a09143e88153002e00ac00586990d3608ec153816d025204c43d2844d0fba139c027864d0fbd00ae3b9801d0f0600a412287d109d2129422384fd00aa018c03087c10f2a0024219828f06ce193409483b1075e25242bd85470ae60e2446a888f029205040874017803a128c3c1400b80021dcc00e8783005209143e884e9094a062c0a985b703561f34061842910ea13543b640038ee600743c18029002a1e3412287d10316054c00087c90166000c3e084a100c6170427484a5025205144b3895e80070c2400a878d002e1dcc3e4801d0f0600a412287d10002002c015802d0f9a000c34f886f099613341e285ad0c9a193c18187df0fba052c13d85c30946147403a82d50f2900b605980b70cee22f2015c0150f1a005c3b9801d0f0601843ca802d026223fc015402d803a1e0c3b980610f2a01543e48029048a1f44000800b0166062c2ce868b016e1f34216800312d60e1403f80c108b620a2015c01d0f061dcc030879500aa1f2400a878d005209143e88001001602cc2748129026205a431a803f0f4a179c0f589250aee0e9c31382311062027c18240178ee61f2405984e5003a1e0c01482450fa2062c0a98001018606ac34c869d02461bd433c859d020604a4098806102d218d43d2879506ae246416c887903d220c200ac001005200743c1877303960ba40a7864f0fba139c00a87d10266125c22a82050e1e018c34a87c10e22196c3e44015800219343ef81cb05d2120c32787dd02c60cb40cc81bb11ee00743c184e9101e1e941838015002e228c0a4803e802f1dcc3e480b3002613a400e87830f8210f403180e30b7a05144b387fe802b13a400e87830e221f04012894b0f290006014801d0f061dcc3eb84db093a1cfc3908123110e08ec01087d100021f2400a801700561e94098859f0f6e0664196802d0f820a3c0048665061200c431887dc8063178c30f8865060500b639f87290ce61c8c15386df093a018c0b6816b029e11d40a881550b26202c1cd85370186020c05880ad07d21b841b2402b802e0054014801d0f061f5c26d849d0e7e1c8444380210fa200043e484ef0e460a9c091877300561edc183832d005a04a4332802f0096217c405833d01c600ea017c0290bda07943ee402d802e1f5c00e87830e7e1c84091802909b6127444380210fa200043e4802b0f6e0c1c277823b0ee6002401685ed0fba079431784bf0b3206940f180ab08ae0dda016c773003a1e0c00087c900521f5c26d849d0e7e1c8444380210fa200243e08063002a005c19684ef0e460a9c02584651036217c4058373011203a419e402b89b600a400e87830ee606440d181a5025202ac00487c10626018c38487dd0b5217b44a7808b1035005e00a8029003a1e0c3eb84db093a1cfc390888700421f4411d87730f72077401587a5002e0c343db831904b61f72015c01d0f061cfc39484490e460a9c3908123093a136c098859f033e1edc163816f02d603ec0a787350685005e00e81dd0052213c2f68658802b00043e4801d0f061f5c39f8723054e1c7c3bb849d0ee61e340eb815303161bcc2db81ab063a1f3406180c7018a21d43e08063022605b41628131025604bc3d286630d6e01c43dc826f0a7a089418684b6800300743c187d70e7e1c8409187730002062c4714001803a1e0c3eb873f0e42048c3b9800100ca1eda000c01d0f061f5c39f87210ee602cc091819f0f1a066400a80010a06011c014801d0f061f5c26d849d0e7e1c8444380210fa204a409887a5054a17bc186802b0676188c10f8303045e08c43c48461048209ec00b402b8fba1f5c00e87830e7e1c8411d802900370e743ef401580021e343b980b3005200743c187d709b6127439f8721110e00843e8812300561edc0cc8015018600e401f84c5003500ae00e87830e7e1c84091819100be1674094803e802b1f5c3c68773003a1e0c39f87290ce602cc08180550052136c24e8721110e00843e88001094e0db41e5886d0ad61c8c38b8199002a0cdc21f80ed037e12344a389490c09006e48288d903b9005625383af09160e143e6808101860122000c78d079600743c187730f82110c0318015003600ac000401b8f1a005400d801d0f061f5c3b987c100c60f2c22180b3105a20040ee808b005a00c4017833f00d6080c4148835105e1edc098835b03ce0cb435188330d9e0c9a00ac77301660f2c221801d0f061f5c39f87290ce61f04031890f002a030c0608789105a077403587b7065a202a00ac773003a1e0c3e08063002a00440448000808f1dcc05983cb0fae00a400e8783008e1f042218063106e209c0158089002a0302023c029003a1e0c26d849d0e7e1c8444380210fa2129c3b980b30dea048c47184bd09ae0d5c23180398252067a014c01d0f061dcc014878d02a6062c023805700721f5c26d873f0e3e1c843bb812301e2))) (q (q (ReplayFast.packedGroup 6 0x1f742f987210e46048c37a823b0e2e0a9c00487b700061e9400b81290042002c0158283094e1f04372879503d6139c0cf8665002a0f54319402b8fba0084094801d0f06000c3d2849d0be61c8c15387170b9617bc15d802d0f7200743c187dd00061e9424e85f30e460a9c00081770f1a0a8c2f080ab0051002e3ee8021003a1e0c00187a5029204a424e85f30e421f241ab881301560c34005867d1176093a005c01d0f061f7400187a50f9212742f9872100420d5c1868129102602ac39182a700020dac01482ad0b6a053c3c68375066e06fc067800a805300743c182d50f2a07ac2d5824e804300743c180030f4a05040a4849d0be61c7c12887c90002104420f84150f821f34253838501a616f403788fd01b20ebc39683c51216084c1b585ad0abe203429782990fbd005e00e87830fba1f5c00187a5000e1f2400487b7093a17cc39182a70e2e005c149845f0b96179c2f780210822107c20a87c10f9a0e14014879505aa11a429985e880530e1400080850e5a15ac45f8605078a230c4a4402186ae00743c187dd0fae000c3d2849d0be61c8411d86f502461f2427380150b9600743c182ab03d61e5416a80a10276252200bc01d0f061f743eb80030f4a12742f98723054e1c5c25387c10dca1e540f5801d0f061f5c3ee849d0be6129c3e080070f92107c23f80030f4a00243db872104761bd40918447002e0c3432c801d0f061f5c3ee849d0be61c8c15387170f821b943ca80030f4a000447f8951057a086c13d811100f201b429d801901a60a14328401788ca0d5c3e487a5002b139c2968599061a093c05583a2801300743c1849d0be61c8c36f87210476048c38f84f509ce0644309868711a61d443198129025604bc05785cb0b9a174c1e783d307aa166c149866f094e11b43e083990736016c0264007803a1e0c3eb87dd000e1e94001c13100060bf2003c007077e1f341e083c3099a132c1dc801d0f061f5c24e87dd0be61c7c3908173024600543c682b7063a0f1c00486510f820fec2d68647090222ac2304015803a1e0c3eb87dd093a17cc390812300020054094800b0d0e1edc196876a802b00743c187d70fba12742f9871f02e6000400486510cb21f0419a81c71242030c0dd400b829216f43c480d5037d001e00e87830fae1f7424e85f30e460a9c38b87210246001c145844709ce000400584bf0c1e19943088613034a04a4095812f0fbe1edc00485010cb21f0426886e5067e06640cd819d0f2a1e3447f81530fd20adc048801500320dcc0f880790ac9005602086630da20ca2005c01d0f061f5c3ee849d0be61c8c15386df0e2e1c8411d8123000e139c00086310c66172c2cc828f0f82002c094829308ca194432c848106ae0dc43728795002a1edc46980ab07e6104421583a10f9a01541bf83990ad6249200ac32f05321af2005c7dd09ce00743c187d7093a17cc390823b0c62172c14787c10c661664091871f02e6111c0008687033e068c22e87b70156062425e878d07ea0fcc2818373085613443e6862312421954061832d038e0eda003c01d0f061f5c24e87dd0f4a04c42f980038e42048c33285b08003000c3a280070fba00743c1874d0502019c3eb88870a8a1f4400080150f7100060008411003a1e0c001874d0502019c3eb8013000e1f7427387450476048c0148773067e0754005863100561e92003c01d0f06000c3a6828100ce1f5c3a2888702461d0c1288001082200a43b984a30c9e1ee400387d1002619240ea87df126a1edc04d85ed00161e92003c4e10041000e014801d0f06000c3d280170fae00543dc80070fa21384099849700421c3c10a802c800f000c3d280170fae00543dc8029003a1e0c00384e70fba19244a4858e800f00743c184a30062000c3d280170fae00543dc8001005200743c1877305a6163c29989490c921f74318875f0ec2001c224802e8063000c3d280170fae005400e80010822004c0ea87b900521e0c3b9802b0d1e048c15386d705a614cc017c909069100b61698533118100ae30784bf09d2111c000877311c619943e48129089a00243ee87c10c26106c3db87cd033208fa00bc001005200743c1877309b61274212842300ce1f043e487210246221c01087d1008a0024336802e802b00042088029003a1e0c3b9864d0c9e1f7c3ee84e7009e1d543af87770d2619ec2a287d10026072c3c681530316069407a81aa80070004014801d0f061dcc00187b9002a0a9c39180670fae005c32682cd1292182200ac01d0f0604c401484d8800704c41638003033e1a3c09182a70dae05ac0808348800703fc07e83490cc205aa000c029003a1e0c3b9800100061ee400a87a50262002c2c784d912921a04324812304761f7433282e480171d143a6874f0246001c224800a802b0004014801d0f0600540168745024608ec0cf812902661f44226802a805b00b400187b9003a1e0c16984a3000200a43b984690b1e14cc2b589490412044c48b81710c921f443e0812900aa1f7431a8009047a139c15c83570f9225cc3e6402d80061ee40008029003a1e0c3408215024608ec3a7858f12921924015c7dd09ce077a00ac0030f7200743c182d3000200a43b980b30f9200ac00a8681054e085411d86d90e9e0d242c7853304ce252410487950c921f443ee82e30c5e1edc2cc82488057) (ReplayFast.packedGroup 6 0xfec200805b012a002a002c0070252000c00e878302661f4409887a5089a0024000878d03b20012004c01d0f06001c09481330fa2000c09887a5089a1f5c26d82a50f8217b4278846500020c54325806704861f7c38f87950eee23fc31682bf06e600243c6815303161a3445c81ab0f6e0c74061861f114209ec08c83e300a601b408a4009803a1e0c003812902661f4400181310f4a13c42f68293090623ac00040078006001c3eb80090c9e1ee2004c003000e1f5c00486490fbd002600e878300121e340a9818b064606b434d82a71181002600e8783000e1f5c00081c905a6150c01b40078012001c2828656801300243db80070f7200743c1850505fa1c8c15388c105ce053c3c6819906760482004c01d0f06136c463827e800f00743c188c7000e1edc26d827e800f0004003878d038e0faa003c01d0f06001c3e880670e460a9c00184f10616187c24e800102a609b405582b70fd20ab418e80c3058a05b402a811505aa23543ca85ed114200241f1862d029205043a981fe80130a0c232847f090605240a0889b00a5001e00e87830e6200743c180070e46019a003c01d0f06127426d8001042e114c1ab80070f9a00240b68055001a1f041c2842f075e120c46080670f721c84091822101560d3408a878d01861fa2006c4db003a1e0c24e845306ae000c0008493072a1f2439f84f308560efc39088fd07de048c05580bd01720684136801903221e34225892f0f6d002627f84db003a1e0c24e845306ae000c00081530f1a037400487c109261f24279842b077e102c20488fd07de0fb42b38485017a02e42d2861b05e61342004c001003a1e0c0a9878d01ba11dc0a7849d085e0eac1ba85ad037e0c7400487df06761edc46886ec80130e440334007803a1e0c00080070f72004400787df0012085c24884db003a1e0c24e84530a82111427a800101de0d2c0b6801f0b9e180448d82d508f21c7c1c0838304a201a433885af0a49001e004801d0f06230400e878300ce1c8409184db093a085c22980070046067a003c01d0f06055439082170922136c24e845306ae1f0400985410006000400387c9001a10d405585a907e1003e00487c109b600743c1849d042e114c1ab800300020bf439081230c961ee4173827f11820b4c359878d0f6e053c0b5856b03320cec17d8055002e0ec2003c4150e42048c38f8173003a1e0c23a815102aa21fc1fe800f000d004e00e87830006000425e83b907761f24279843507de02ac46380348013136c00e878308321cfc39081230e7a0022008c14f02a617ea004c01d0f06106439f872102461c7c0b9837f09b6127410b845306be12442a083fb12420024007809d000d003e04880970069001e22284db09ea0004077801d0f06198c33a800700221d5c2df800e8023136c27a8585001f19bc0c580cc800f127427a855b019a054c23c4003800203bc00e87830fba139c00187d10266125c00387d70be61c7c390872302e6048c443823b054e199422e81a3033e114c31984bd031a063c055802306ae16641ea87c907e210ac21a87cd0f822484004800b8cc619d40664009808605540b64007803a1e0c00187d102661f742ea85450e1e221c10a8745005a1ee432687dd00061f4400e87830a8a085c3ad85d50035000e003800309d212943ee8001003a1e0c00487330f8200943ca800b0fbe194c40788ff0f4a0c4c1aa8473063a01643db400b801213a427e844700021934002878d001606240c887b705f60cec311848d029a06ea005c01d0012000432680050f1a1e0c3dc82d3094a13a439987c1004a1e543e4801308621f341dd837f09ce003c01981ed00f2002c25987a505ea1bf2007c7330eca1c74094831d04ba068a005c01d00021934002878d094a1e0c27487330f8200943ca87c9002610c43e683bb06fe111c0078011006601e42ed84b304361bf415882e30b2e1eda004c01d0f06128c273800103a607243dc878d05a601440a9818b013225943db85c5063a1f7c3d2830d027608b413e8009034a068c055812911ae0aac4b6400982a61a2c3478777054e06ac17380c30252099431a896d0aa20982003c01d0f06128c00184a50fba0004157843703a607243dc878d0ca60b4c028815303161edc2e287a50c46062c0a982d301320c7425180070d1e1c5c15382e7025218d44b683710b96179c13085390b1d001e27484e7034a068c05581290c6a25b41b885cb0bce098432385f908c215a41e0874080071f7400e87830fae001c27780030f4a00243ef801d0f061f743eb80030f4a1f2400a878d00161ee4013801d0f061f7400187a50626062c24e85f30e4208ec091871f0f92139c309868711a618cc09483cf004222dc1a987f6802b1f5c00e8783002a0c7419a87b905a6095200ac01d0f061f743eb80030f4a12742f987210476048c38f84f500020054013c11b0f6d008600e87830fba000c3d2849d0be61c8411d81230e3e1f2427a84e7034a079431980ab0b960f3c161866f03e600a43fd401589ce064430988d30c660f3c3378659002a0c4c0e38354802f04340df40158cb20d3c0e387f6801700743c182b7063a00f429e4009803a1e0c26380090f72002c3c682b70d860c7401e87b6801723b40004009803a1e0c00080ef0126009c3db878d066e00f2003c0070f9200743c187d7093a)) (q (ReplayFast.packedGroup 2 0x1c8437a800500021edc30f81991142134413b859907720aa43e44001800a06a40038129003a1e0c09987d1000604c43d2844d0fae00243dc82fd0e42048c38f817305a6136c27885ed05261204251846506ae0a943e0812f025600040778191012624743ef81a5063a186432385ad0b761f341bf841901a2) (ReplayFast.packedGroup 1 0x1d0f06000c0038129026604c43e887a5088e13c42f6844d054a119414987d70f820d5c23e84db05fa)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18952 : (runProg 6 (evenMask 217) (s18952,get4 s18952 0) p18952).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  intro h16 h22 h27 h30 h56 h60 h64 h78 h87 h88 h91 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4497 u27 27) u56 56) u91 91) u120 120)
  have u81 := (R (R (R (R Z4498 u27 27) u56 56) u91 91) u120 120)
  have u33 := (R (R (R (R Z4499 u27 27) u56 56) u91 91) u120 120)
  have u97 := (R (R (R (R Z4500 u27 27) u56 56) u91 91) u120 120)
  have u14 := (R (R (R (R (R Z5134 u27 27) u56 56) u78 78) u91 91) u120 120)
  have u86 := (R (R (R (R (R Z5450 u22 22) u27 27) u56 56) u91 91) u120 120)
  have good : Claims4 f s18952 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z6725,(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R Z986 u81 81) u91 91),Z2021,(R u60 Z3056 60)⟩,⟨Z184,(R (R Z1301 u81 81) u91 91),(R u107 Z2229 107),Z3433⟩,⟨Z372,Z1514,(R u109 (R u107 Z2420 107) 109),Z3684⟩,⟨Z614,(R u43 Z1801 43),(R u49 Z2682 49),(R (R Z4997 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6869,(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z1041 u88 88),Z2062,(R u109 Z3143 109)⟩,⟨(R u65 Z226 65),Z1336,(R u43 Z2251 43),Z3467⟩,⟨(R u65 Z440 65),Z1576,(R u49 Z2495 49),Z3759⟩,⟨(R (R u14 Z693 14) u16 16),Z1863,Z2768,(R (R Z5589 u27 27) u91 91)⟩⟩,⟨⟨⟨Z88,(R (R Z7353 u16 16) u30 30),Z88,Z88⟩,(R u86 Z1139 86),(R Z2100 u120 120),(R Z3234 u64 64)⟩,⟨(R Z295 u78 78),Z1357,(R u45 Z2312 45),Z3553⟩,⟨Z495,Z1630,(R u49 Z2530 49),Z3854⟩,⟨Z808,(R u109 Z1924 109),(R u49 Z2902 49),(R (R (R (R Z5676 u27 27) u56 56) u91 91) u120 120)⟩⟩,⟨⟨⟨Z158,(R Z7789 u30 30),Z158,Z158⟩,(R u87 Z1194 87),Z2204,Z3320⟩,⟨(R u87 Z340 87),(R (R Z1461 u91 91) u124 124),(R u45 (R u14 Z2336 14) 45),Z3632⟩,⟨(R u107 Z551 107),(R Z1754 u33 33),(R u113 Z2603 113),Z3879⟩,⟨(R (R Z904 u17 17) u22 22),Z1976,Z2971,(R (R Z5748 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z6770 u16 16) u30 30),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1000,Z2044,(R (R u60 Z3075 60) u64 64)⟩,⟨Z189,(R (R Z1306 u81 81) u91 91),(R u107 Z2238 107),Z3439⟩,⟨Z380,(R u86 Z1547 86),(R Z2457 u16 16),Z3710⟩,⟨Z618,(R u107 Z1819 107),(R u49 Z2694 49),(R (R Z5235 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6911,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R (R Z1065 u17 17) u22 22) u23 23),Z2077,Z3158⟩,⟨(R u65 Z239 65),Z1340,(R u107 Z2272 107),Z3493⟩,⟨Z459,(R (R Z1594 u23 23) u27 27),(R u113 Z2508 113),Z3764⟩,⟨Z724,Z1876,(R u86 Z2780 86),(R (R Z5597 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z7364 u16 16) u30 30),(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R u86 Z1143 86) u88 88),(R u109 (R u107 Z2140 107) 109),(R u128 Z3293 128)⟩,⟨Z309,(R u60 Z1426 60),(R u109 Z2322 109),Z3586⟩,⟨Z505,(R (R (R Z1651 u16 16) u30 30) u64 64),(R u113 Z2551 113),Z3861⟩,⟨Z812,(R Z1939 u97 97),Z2942,(R (R (R (R Z5683 u27 27) u56 56) u91 91) u120 120)⟩⟩,⟨⟨Z164,(R (R Z1222 u22 22) u23 23),(R u43 Z2213 43),Z3326⟩,⟨Z344,(R Z1465 u124 124),(R u109 Z2356 109),Z3652⟩,⟨Z579,Z1769,(R u113 Z2614 113),Z3883⟩,⟨(R (R Z908 u17 17) u22 22),Z1986,Z2989,(R (R Z5819 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z6812,(R u65 Z20 65),(R u65 Z20 65)⟩,Z1009,Z2049,(R u45 Z3108 45)⟩,⟨(R u1 Z195 1),Z1311,(R u43 Z2243 43),Z3455⟩,⟨Z397,(R u86 Z1554 86),(R u128 Z2475 128),Z3716⟩,⟨(R u45 (R u14 Z628 14) 45),Z1847,(R u113 Z2718 113),(R (R Z5348 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6995,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u86 Z1077 86),Z2084,(R (R Z3181 u30 30) u64 64)⟩,⟨(R u14 Z258 14),Z1346,(R u45 Z2299 45),Z3501⟩,⟨(R u14 Z471 14),(R u87 Z1606 87),Z2522,Z3810⟩,⟨(R Z749 u16 16),Z1886,(R (R Z2809 u23 23) u56 56),(R (R Z5654 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z7395 u16 16),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u87 Z1185 87),Z2176,(R u128 (R (R Z3311 u120 120) u124 124) 128)⟩,⟨(R u87 Z329 87),(R u60 Z1431 60),(R u109 Z2328 109),Z3609⟩,⟨(R u43 Z516 43),(R u128 Z1667 128),(R u113 Z2556 113),Z3866⟩,⟨Z822,Z1955,(R u60 Z2950 60),(R (R (R (R Z5694 u27 27) u56 56) u91 91) u120 120)⟩⟩,⟨⟨Z175,Z1260,(R u43 Z2218 43),Z3351⟩,⟨Z354,(R Z1490 u30 30),(R u109 Z2361 109),Z3658⟩,⟨(R Z590 u16 16),Z1774,(R u60 Z2648 60),(R (R Z4834 u56 56) u120 120)⟩,⟨Z923,Z1992,(R Z2993 u124 124),Z6006⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R Z6850 u30 30),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,Z1030,Z2054,(R u109 Z3134 109)⟩,⟨(R u1 Z206 1),Z1322,(R u43 Z2247 43),Z3462⟩,⟨(R Z405 u88 88),(R u86 Z1563 86),Z2483,Z3739⟩,⟨(R u109 Z660 109),Z1858,Z2734,Z5368⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z7179 u16 16) u30 30),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u86 Z1129 86),Z2093,Z3202⟩,⟨Z277,Z1351,(R u45 Z2308 45),Z3525⟩,⟨(R u14 Z478 14),(R u87 Z1613 87),(R u49 Z2526 49),Z3823⟩,⟨Z773,Z1890,(R u87 Z2831 87),(R (R (R (R Z5668 u27 27) u56 56) u91 91) u120 120)⟩⟩,⟨⟨⟨Z148,(R (R Z7658 u30 30) u88 88),Z148,Z148⟩,(R u87 Z1190 87),Z2199,(R u128 (R (R Z3316 u120 120) u124 124) 128)⟩,⟨Z333,Z1450,(R u45 Z2332 45),Z3616⟩,⟨(R u43 Z530 43),Z1742,(R u49 Z2579 49),Z3875⟩,⟨(R Z826 u78 78),Z1965,(R u60 Z2960 60),(R (R Z5700 u27 27) u91 91)⟩⟩,⟨⟨Z179,(R Z1279 u17 17),(R u43 Z2225 43),Z3395⟩,⟨Z363,Z1497,(R u45 (R u43 Z2394 43) 45),Z3679⟩,⟨Z607,(R Z1781 u97 97),(R (R Z2676 u120 120) u124 124),(R (R Z4885 u56 56) u120 120)⟩,⟨(R (R (R Z957 u17 17) u23 23) u27 27),Z2008,Z2999,(R (R Z6258 u16 16) u30 30)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z6739 u30 30),(R u1 Z4 1),(R u1 Z4 1)⟩,Z989,Z2026,(R u60 Z3067 60)⟩,⟨Z185,(R (R Z1302 u81 81) u91 91),(R u107 Z2230 107),Z3434⟩,⟨(R Z375 u16 16),Z1515,(R u109 (R u107 Z2421 107) 109),Z3688⟩,⟨Z615,(R u43 Z1802 43),(R u49 Z2688 49),(R (R (R (R Z4998 u27 27) u56 56) u91 91) u120 120)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6870,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1042,Z2064,(R u109 Z3147 109)⟩,⟨(R u65 Z227 65),Z1337,(R u60 (R u43 Z2252 43) 60),Z3488⟩,⟨(R u65 Z446 65),Z1582,(R u49 Z2499 49),Z3760⟩,⟨(R (R (R u14 Z694 14) u16 16) u30 30),Z1866,(R u86 Z2769 86),(R (R Z5593 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z7357 u16 16),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u86 Z1140 86),(R Z2101 u120 120),(R Z3235 u64 64)⟩,⟨Z300,Z1359,(R u109 Z2315 109),Z3557⟩,⟨Z499,(R (R Z1646 u16 16) u30 30),(R u49 Z2531 49),Z3858⟩,⟨Z809,(R u109 Z1925 109),(R u113 Z2928 113),(R (R Z5679 u27 27) u91 91)⟩⟩,⟨⟨Z159,(R (R u87 Z1197 87) u88 88),Z2205,Z3321⟩,⟨Z341,(R (R Z1462 u91 91) u124 124),(R u45 Z2337 45),Z3635⟩,⟨(R u107 Z556 107),(R Z1755 u33 33),(R u113 Z2604 113),Z3880⟩,⟨(R (R Z905 u17 17) u22 22),Z1981,Z2978,(R (R Z5749 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z6773 u16 16),(R u1 Z12 1),(R u1 Z12 1)⟩,Z1002,Z2046,(R (R u60 Z3077 60) u64 64)⟩,⟨Z192,Z1307,(R u107 Z2239 107),Z3451⟩,⟨Z386,Z1549,(R (R Z2458 u16 16) u64 64),Z3712⟩,⟨(R u45 (R u14 Z622 14) 45),(R u107 Z1828 107),(R u49 Z2700 49),Z5237⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z6923 u16 16) u30 30),(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R Z1067 u17 17) u22 22),Z2079,Z3163⟩,⟨Z247,Z1342,(R u107 Z2273 107),Z3495⟩,⟨(R u14 Z460 14),(R u87 Z1600 87),(R u113 Z2512 113),Z3765⟩,⟨(R Z746 u16 16),Z1877,(R Z2781 u120 120),Z5638⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z7365 u16 16) u30 30),(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R u86 Z1144 86) u88 88),(R u109 (R u107 Z2141 107) 109),(R u128 Z3294 128)⟩,⟨Z315,(R u60 Z1428 60),(R u109 Z2325 109),Z3589⟩,⟨(R Z506 u78 78),Z1652,(R u113 Z2553 113),Z3862⟩,⟨Z813,Z1943,Z2946,(R (R Z5685 u27 27) u91 91)⟩⟩,⟨⟨Z172,(R (R (R Z1223 u22 22) u23 23) u56 56),(R u43 Z2214 43),Z3327⟩,⟨(R u87 Z345 87),Z1466,(R u109 Z2357 109),Z3653⟩,⟨(R Z586 u16 16),Z1771,Z2628,Z3884⟩,⟨(R u86 Z920 86),Z1988,Z2990,Z5855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6823 u88 88),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1017,Z2050,(R u45 Z3115 45)⟩,⟨(R u1 Z200 1),Z1315,(R u43 Z2244 43),Z3456⟩,⟨(R Z400 u88 88),(R u86 Z1556 86),(R u128 Z2477 128),Z3719⟩,⟨(R u45 Z634 45),Z1849,(R u113 Z2719 113),(R (R Z5357 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z7010,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u87 Z1082 87),Z2086,(R (R Z3182 u30 30) u64 64)⟩,⟨(R u14 Z262 14),Z1348,(R u45 Z2300 45),Z3517⟩,⟨(R u14 Z472 14),(R u87 Z1607 87),(R u49 Z2523 49),Z3811⟩,⟨Z752,Z1887,Z2827,(R (R Z5655 u27 27) u91 91)⟩⟩,⟨⟨⟨Z139,(R Z7537 u30 30),Z139,Z139⟩,(R u87 Z1186 87),Z2177,(R u128 (R (R Z3312 u120 120) u124 124) 128)⟩,⟨Z330,(R u60 Z1432 60),Z2329,Z3613⟩,⟨(R u43 Z519 43),(R u128 Z1670 128),(R u113 Z2557 113),Z3868⟩,⟨Z823,Z1959,(R u60 Z2957 60),(R (R Z5696 u27 27) u91 91)⟩⟩,⟨⟨Z176,(R (R Z1275 u17 17) u27 27),(R u43 Z2222 43),Z3373⟩,⟨Z356,Z1493,(R u109 Z2363 109),Z3660⟩,⟨(R Z591 u16 16),Z1775,Z2664,(R (R (R (R Z4845 u27 27) u56 56) u91 91) u120 120)⟩,⟨(R u86 Z927 86),Z1993,(R Z2994 u124 124),Z6008⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z6854 u30 30),Z35,Z35⟩,(R Z1036 u88 88),Z2056,(R u109 Z3137 109)⟩,⟨(R u1 Z213 1),Z1323,(R u60 (R u43 Z2248 43) 60),Z3463⟩,⟨Z406,(R Z1568 u78 78),(R u49 Z2490 49),Z3741⟩,⟨(R u109 Z663 109),Z1859,Z2742,Z5392⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z7298 u16 16) u30 30),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u86 Z1130 86),(R Z2096 u120 120),Z3209⟩,⟨(R u86 Z285 86),Z1352,(R u45 Z2309 45),Z3545⟩,⟨Z483,Z1614,(R u49 Z2527 49),Z3825⟩,⟨Z774,(R u45 Z1892 45),(R u87 Z2833 87),(R (R Z5670 u27 27) u91 91)⟩⟩,⟨⟨⟨Z150,(R Z7735 u30 30),Z150,Z150⟩,(R u87 Z1191 87),Z2201,Z3317⟩,⟨(R u87 Z334 87),Z1451,(R u45 (R u14 Z2333 14) 45),Z3618⟩,⟨(R u107 Z542 107),Z1743,(R u49 Z2586 49),Z3876⟩,⟨(R Z827 u78 78),Z1967,(R u60 Z2961 60),(R (R Z5701 u27 27) u91 91)⟩⟩,⟨⟨Z181,Z1286,(R u107 Z2226 107),Z3399⟩,⟨Z365,Z1498,(R u45 (R u43 Z2395 43) 45),Z3680⟩,⟨Z611,(R Z1782 u97 97),(R Z2678 u124 124),Z4982⟩,⟨(R (R (R Z958 u17 17) u23 23) u27 27),Z2017,(R u60 (R u43 Z3005 43) 60),(R Z6533 u30 30)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z6742,(R u1 Z5 1),(R u1 Z5 1)⟩,Z990,Z2038,(R (R u60 Z3073 60) u64 64)⟩,⟨Z186,(R (R Z1304 u81 81) u91 91),(R u107 Z2232 107),Z3436⟩,⟨(R Z377 u16 16),Z1516,Z2435,Z3707⟩,⟨Z616,(R u107 Z1815 107),(R u49 Z2692 49),(R (R Z5043 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6871,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R (R Z1063 u17 17) u22 22) u23 23),Z2067,(R u109 Z3150 109)⟩,⟨(R u65 Z231 65),Z1338,(R u107 Z2269 107),Z3489⟩,⟨(R u65 Z449 65),Z1588,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3762⟩,⟨(R (R (R u14 Z695 14) u16 16) u30 30),Z1870,Z2777,(R (R (R (R Z5594 u27 27) u56 56) u91 91) u120 120)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z7359 u16 16),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u86 Z1141 86),(R u45 (R u43 Z2103 43) 45),(R Z3236 u64 64)⟩,⟨Z302,Z1413,(R u109 Z2316 109),Z3560⟩,⟨Z500,(R (R (R Z1648 u16 16) u30 30) u64 64),(R u49 Z2532 49),Z3859⟩,⟨Z810,(R u109 Z1930 109),(R u113 Z2934 113),(R (R Z5681 u27 27) u91 91)⟩⟩,⟨⟨Z160,(R (R u87 Z1198 87) u88 88),Z2206,Z3322⟩,⟨(R u87 Z342 87),(R (R Z1463 u91 91) u124 124),(R u45 (R u14 Z2338 14) 45),Z3639⟩,⟨Z565,(R Z1756 u33 33),(R u113 Z2605 113),Z3881⟩,⟨(R (R Z906 u17 17) u22 22),Z1982,Z2979,(R (R Z5792 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z6787,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,Z1007,Z2047,(R (R u60 Z3078 60) u64 64)⟩,⟨Z193,Z1309,(R u107 Z2240 107),Z3452⟩,⟨Z388,(R u86 Z1550 86),(R (R Z2459 u16 16) u64 64),Z3713⟩,⟨(R u45 (R u14 Z625 14) 45),Z1837,(R u113 Z2712 113),(R (R (R (R Z5254 u27 27) u56 56) u91 91) u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z6926 u16 16),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u87 (R u86 Z1070 86) 87),Z2080,(R Z3179 u64 64)⟩,⟨(R u14 Z249 14),Z1343,(R u107 Z2275 107),Z3498⟩,⟨(R u14 Z466 14),Z1601,(R u113 Z2515 113),Z3769⟩,⟨(R Z747 u16 16),Z1884,Z2787,Z5645⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z7366 u16 16) u30 30),(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R u86 Z1145 86) u88 88),Z2155,(R u128 Z3300 128)⟩,⟨(R Z321 u23 23),(R u60 Z1429 60),(R u109 Z2326 109),Z3591⟩,⟨(R Z510 u78 78),(R u128 Z1658 128),(R u113 Z2554 113),Z3863⟩,⟨Z820,Z1949,(R u60 Z2947 60),(R (R (R (R Z5689 u27 27) u56 56) u91 91) u120 120)⟩⟩,⟨⟨Z173,(R (R (R Z1224 u22 22) u23 23) u56 56),(R u43 Z2216 43),Z3339⟩,⟨(R u87 Z346 87),Z1477,(R u109 Z2358 109),Z3654⟩,⟨(R Z587 u16 16),Z1772,(R u60 Z2636 60),Z3885⟩,⟨(R u86 Z921 86),Z1990,Z2991,(R (R Z5859 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6833,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1019,Z2051,(R u45 Z3119 45)⟩,⟨(R u1 Z201 1),Z1316,(R u60 (R u43 Z2245 43) 60),Z3458⟩,⟨(R Z402 u88 88),Z1558,(R u128 Z2480 128),Z3733⟩,⟨(R u109 Z657 109),Z1850,(R u113 Z2720 113),(R (R (R (R Z5359 u27 27) u56 56) u91 91) u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z7016,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u86 Z1126 86),Z2088,(R (R Z3184 u30 30) u64 64)⟩,⟨(R Z270 u22 22),Z1349,(R u45 Z2301 45),Z3519⟩,⟨(R u14 Z476 14),Z1608,(R u49 Z2524 49),Z3813⟩,⟨Z758,Z1888,(R u87 Z2828 87),(R (R Z5658 u27 27) u91 91)⟩⟩,⟨⟨⟨Z141,(R Z7599 u30 30),Z141,Z141⟩,(R u87 Z1187 87),Z2178,(R u128 (R Z3314 u120 120) 128)⟩,⟨Z331,(R u60 Z1433 60),(R u45 Z2330 45),Z3614⟩,⟨(R u43 Z521 43),(R Z1672 u88 88),(R u113 Z2558 113),Z3873⟩,⟨(R Z824 u78 78),Z1962,(R u60 Z2958 60),(R (R Z5697 u27 27) u91 91)⟩⟩,⟨⟨Z177,(R (R Z1276 u17 17) u27 27),(R u43 Z2223 43),Z3385⟩,⟨Z357,Z1495,(R u45 (R u43 Z2383 43) 45),Z3672⟩,⟨Z594,(R Z1779 u97 97),Z2670,(R (R Z4872 u56 56) u120 120)⟩,⟨Z929,Z1994,(R Z2995 u124 124),(R Z6170 u16 16)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z6857,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1038 u88 88),Z2058,(R u109 Z3139 109)⟩,⟨(R u65 Z221 65),Z1327,(R u43 Z2249 43),Z3464⟩,⟨(R u1 Z414 1),Z1572,(R u49 Z2491 49),Z3756⟩,⟨(R u109 Z664 109),Z1861,(R (R Z2756 u22 22) u56 56),(R (R Z5393 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z7323 u16 16) u30 30),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u86 Z1131 86),(R Z2098 u120 120),Z3211⟩,⟨Z286,Z1354,(R u45 Z2310 45),Z3546⟩,⟨Z488,(R u87 Z1618 87),(R u49 Z2528 49),Z3830⟩,⟨Z775,(R u45 Z1905 45),Z2893,(R (R Z5674 u27 27) u91 91)⟩⟩,⟨⟨⟨Z152,(R Z7770 u30 30),Z152,Z152⟩,(R u87 Z1192 87),Z2202,Z3318⟩,⟨Z335,Z1453,(R u45 Z2334 45),Z3619⟩,⟨(R u107 Z545 107),Z1744,(R u49 Z2588 49),Z3877⟩,⟨(R Z829 u78 78),Z1970,(R u60 Z2962 60),(R (R (R (R Z5703 u27 27) u56 56) u91 91) u120 120)⟩⟩,⟨⟨Z182,Z1287,(R u107 Z2227 107),Z3418⟩,⟨Z366,Z1499,(R u109 (R u107 Z2409 107) 109),Z3682⟩,⟨Z612,Z1784,(R (R Z2679 u120 120) u124 124),(R (R Z4987 u56 56) u120 120)⟩,⟨(R (R Z959 u17 17) u23 23),Z2018,(R u107 Z3037 107),(R Z6594 u30 30)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z6758,(R u1 Z8 1),(R u1 Z8 1)⟩,Z995,Z2043,(R (R u60 Z3074 60) u64 64)⟩,⟨Z187,(R Z1305 u81 81),(R u107 Z2234 107),Z3437⟩,⟨(R Z378 u16 16),Z1546,(R Z2456 u64 64),Z3708⟩,⟨Z617,(R u107 Z1818 107),(R u49 Z2693 49),(R (R Z5053 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6872,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R (R Z1064 u17 17) u22 22) u23 23),Z2076,(R u109 Z3151 109)⟩,⟨(R u65 Z233 65),Z1339,(R u107 Z2270 107),Z3491⟩,⟨Z455,(R (R Z1593 u23 23) u27 27),(R u113 Z2506 113),Z3763⟩,⟨(R (R (R u14 Z697 14) u16 16) u30 30),Z1875,(R u86 Z2778 86),(R (R Z5596 u27 27) u91 91)⟩⟩,⟨⟨⟨Z113,(R (R Z7363 u16 16) u30 30),Z113,Z113⟩,(R (R u86 Z1142 86) u88 88),(R u109 (R u107 Z2129 107) 109),Z3263⟩,⟨Z305,Z1425,(R u109 Z2317 109),Z3582⟩,⟨Z501,(R (R (R Z1649 u16 16) u30 30) u64 64),(R u113 Z2550 113),Z3860⟩,⟨Z811,(R u109 Z1931 109),(R u113 Z2937 113),(R (R Z5682 u27 27) u91 91)⟩⟩,⟨⟨Z161,Z1218,(R u43 Z2210 43),Z3325⟩,⟨(R u87 Z343 87),(R (R Z1464 u91 91) u124 124),(R u45 (R u14 Z2339 14) 45),Z3641⟩,⟨Z573,Z1768,(R u113 Z2613 113),Z3882⟩,⟨(R Z907 u17 17),Z1985,Z2982,(R (R Z5798 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z6800,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1008,Z2048,Z3105⟩,⟨Z194,Z1310,(R u107 Z2241 107),Z3454⟩,⟨Z392,Z1552,(R (R Z2460 u16 16) u64 64),Z3715⟩,⟨(R u45 (R u14 Z627 14) 45),Z1840,(R u113 Z2714 113),Z5347⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6940,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u86 Z1076 86),Z2082,(R (R Z3180 u30 30) u64 64)⟩,⟨(R u14 Z256 14),Z1345,(R u107 Z2277 107),Z3500⟩,⟨(R u14 Z470 14),Z1602,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3773⟩,⟨(R Z748 u16 16),Z1885,Z2801,(R (R Z5649 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z7368 u16 16) u30 30),(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R u86 Z1147 86) u88 88),Z2175,(R u128 Z3306 128)⟩,⟨Z328,Z1430,(R u109 Z2327 109),Z3606⟩,⟨Z512,(R u128 Z1664 128),(R u113 Z2555 113),Z3864⟩,⟨Z821,Z1953,(R u60 Z2949 60),(R (R Z5693 u27 27) u91 91)⟩⟩,⟨⟨Z174,(R (R (R Z1225 u22 22) u23 23) u56 56),(R u43 Z2217 43),Z3345⟩,⟨Z353,(R Z1489 u30 30),(R u109 Z2360 109),Z3656⟩,⟨(R Z588 u16 16),Z1773,(R u60 Z2643 60),Z3886⟩,⟨(R u86 Z922 86),Z1991,Z2992,(R Z5966 u16 16)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6842,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1024,Z2053,(R u45 Z3121 45)⟩,⟨(R u1 Z205 1),Z1321,(R u43 Z2246 43),Z3460⟩,⟨(R Z404 u88 88),(R u86 Z1560 86),(R u128 Z2481 128),Z3735⟩,⟨(R u109 Z659 109),Z1853,(R u113 Z2726 113),(R (R Z5362 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z7025,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u86 Z1127 86),Z2090,(R u128 Z3197 128)⟩,⟨(R u86 Z276 86),Z1350,(R u45 Z2307 45),Z3521⟩,⟨(R u14 Z477 14),(R u87 Z1612 87),(R u49 Z2525 49),Z3817⟩,⟨Z772,Z1889,Z2830,(R (R (R (R Z5659 u27 27) u56 56) u91 91) u120 120)⟩⟩,⟨⟨⟨Z146,(R (R Z7654 u30 30) u88 88),Z146,Z146⟩,(R u87 Z1189 87),Z2195,(R u128 (R (R Z3315 u120 120) u124 124) 128)⟩,⟨(R u87 Z332 87),(R Z1434 u27 27),(R u45 Z2331 45),Z3615⟩,⟨(R u43 Z525 43),Z1731,(R u49 Z2576 49),Z3874⟩,⟨(R Z825 u78 78),Z1964,(R u60 Z2959 60),(R (R (R (R Z5698 u27 27) u56 56) u91 91) u120 120)⟩⟩,⟨⟨Z178,(R (R Z1278 u17 17) u27 27),(R u43 Z2224 43),Z3392⟩,⟨Z360,Z1496,(R u45 (R u43 Z2393 43) 45),Z3675⟩,⟨Z603,(R Z1780 u97 97),(R (R Z2675 u120 120) u124 124),(R (R Z4879 u56 56) u120 120)⟩,⟨(R Z933 u81 81),Z1995,(R Z2998 u124 124),(R (R Z6257 u16 16) u30 30)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z6863,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1040 u88 88),Z2060,(R u109 Z3141 109)⟩,⟨(R u65 Z225 65),Z1334,(R u60 (R u43 Z2250 43) 60),Z3465⟩,⟨(R u65 Z437 65),Z1575,(R u49 Z2492 49),Z3758⟩,⟨(R (R (R u14 Z692 14) u16 16) u30 30),Z1862,(R (R Z2757 u22 22) u56 56),Z5403⟩⟩,⟨⟨⟨Z87,(R (R Z7344 u16 16) u30 30),Z87,Z87⟩,(R u86 Z1138 86),(R Z2099 u120 120),(R Z3232 u64 64)⟩,⟨(R u86 Z289 86),Z1356,(R u45 Z2311 45),Z3547⟩,⟨Z489,Z1625,(R u49 Z2529 49),Z3847⟩,⟨Z776,(R u109 Z1918 109),(R u49 Z2898 49),(R (R Z5675 u27 27) u91 91)⟩⟩,⟨⟨⟨Z154,(R Z7785 u30 30),Z154,Z154⟩,(R u87 Z1193 87),Z2203,Z3319⟩,⟨(R u87 Z336 87),Z1456,(R u45 Z2335 45),Z3620⟩,⟨(R u107 Z547 107),Z1746,(R u113 Z2602 113),Z3878⟩,⟨Z898,Z1975,Z2965,(R (R (R (R Z5704 u27 27) u56 56) u91 91) u120 120)⟩⟩,⟨⟨Z183,Z1299,(R u107 Z2228 107),Z3432⟩,⟨Z369,Z1513,(R u109 (R u107 Z2419 107) 109),Z3683⟩,⟨Z613,(R u43 Z1789 43),(R (R Z2680 u120 120) u124 124),(R (R Z4993 u27 27) u91 91)⟩,⟨(R u87 Z968 87),Z2020,(R u107 Z3042 107),(R Z6715 u16 16)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18952 ok18952)
