import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s17709 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123155906297886) (lf 57349) (lf 57349)) (node (lf 7583703057) (lf 1146892) (lf 7583703057) (lf 7583703057)) (lf 2056413) (lf 3227955)) (node (node (lf 9597722763) (lf 136351656640566) (lf 9597722763) (lf 9597722763)) (node (lf 1573044) (lf 127555160834096) (lf 1573044) (lf 1573044)) (lf 1908841) (lf 3277173)) (node (node (lf 5704458261) (lf 123157516910646) (lf 5704458261) (lf 5704458261)) (lf 1053955576194228362) (lf 140203773452495) (lf 123154966773776)) (node (node (lf 10773348927599102173188) (lf 8855392024062220468288) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 123709085573265) (lf 8389615723) (lf 9371765728147973521432))) (node (node (node (lf 4630683653) (lf 8855355976573503766558) (lf 4630683653) (lf 4630683653)) (node (lf 133053122248883) (lf 129751768203276) (lf 133053122248883) (lf 133053122248883)) (lf 15101305045) (lf 3342661)) (node (node (lf 79174300680324) (lf 139650862661696) (lf 79174300680324) (lf 79174300680324)) (node (lf 139650863194294) (lf 1949806) (lf 139650863194294) (lf 139650863194294)) (lf 132506789388489) (lf 3408255)) (node (node (lf 1677910023) (lf 9298167919530025418806) (lf 1677910023) (lf 1677910023)) (lf 130306960662733) (lf 132507057856721) (lf 9371954874934276915216)) (node (node (lf 126456052375686) (lf 9298086866831360507980) (lf 126456052375686) (lf 126456052375686)) (lf 990910679573102740) (lf 1720444884832075838) (lf 9371810764144247308312))) (node (node (node (lf 11208302727) (lf 9150404808059149271080) (lf 11208302727) (lf 11208302727)) (node (lf 1499191) (lf 6493992585651732906004) (lf 1499191) (lf 1499191)) (lf 15101264080) (lf 3539285)) (node (node (lf 927828394321764490) (lf 138552290541646) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 954875284611965060) (lf 129753378816036) (lf 954875284611965060) (lf 954875284611965060)) (lf 16040960235) (lf 8264852992934283558928)) (node (node (lf 1677893641) (lf 113263388508236) (lf 1677893641) (lf 1677893641)) (lf 12322920481182758518798) (lf 8389304373) (lf 6641584554839210524696)) (node (node (lf 97318121824393) (lf 78074452492296) (lf 97318121824393) (lf 97318121824393)) (lf 2023575) (lf 3326217) (lf 7527028273677414498334))) (node (node (node (lf 92919001325703) (lf 9150539916047970631720) (lf 92919001325703) (lf 92919001325703)) (node (lf 4362526745) (lf 93469628776486) (lf 4362526745) (lf 4362526745)) (lf 7315693637) (lf 3490145)) (node (node (lf 114910844559501) (lf 7379517383576880857140) (lf 114910844559501) (lf 114910844559501)) (node (lf 99135164195684672269221896) (lf 114362363281476) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 132507057823949) (lf 138548129792016)) (node (node (lf 156136825372692) (lf 138554572243056) (lf 156136825372692) (lf 156136825372692)) (lf 62127843418185) (lf 16577880247) (lf 123155503644696)) (node (node (lf 3288686605) (lf 78074720927756) (lf 3288686605) (lf 3288686605)) (lf 14564368537) (lf 3473693) (lf 98966650126366)))) (node (node (node (node (lf 1138821) (lf 139648580960286) (lf 1138821) (lf 1138821)) (node (lf 106114751733905) (lf 8707601870102859120652) (lf 106114751733905) (lf 106114751733905)) (lf 2056347) (lf 3277119)) (node (node (lf 10403045515) (lf 1638472) (lf 10403045515) (lf 10403045515)) (node (lf 16913006772) (lf 127555295051826) (lf 16913006772) (lf 16913006772)) (lf 66527500509225) (lf 3449251)) (node (node (lf 117108257235091) (lf 7379562420672666271798) (lf 117108257235091) (lf 117108257235091)) (lf 59928551710733) (lf 1144045712696983758) (lf 139647641436176)) (node (node (lf 125355601207428) (lf 9372081002112122585152) (lf 125355601207428) (lf 125355601207428)) (lf 123709085556881) (lf 16980599027) (lf 116558433779736))) (node (node (node (lf 13221568645) (lf 9150512888952648220702) (lf 13221568645) (lf 13221568645)) (node (lf 3557187621) (lf 93468018163726) (lf 3557187621) (lf 3557187621)) (lf 16980353237) (lf 3375437)) (node (node (lf 112159850864772) (lf 138551887888456) (lf 112159850864772) (lf 112159850864772)) (node (lf 1581121) (lf 6494019616045590200356) (lf 1581121) (lf 1581121)) (lf 136905372803273) (lf 5829855753602429288464)) (node (node (lf 3691241495) (lf 116561118134336) (lf 3691241495) (lf 3691241495)) (lf 130305886822541) (lf 1085498367919390896) (lf 6198817661073102192664)) (node (node (lf 7046766631) (lf 9150666036628746534988) (lf 7046766631) (lf 7046766631)) (lf 729159) (lf 140204511772862) (lf 9371846792941266337816))) (node (node (node (lf 7305658333200028598407) (lf 123156577386536) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 100617327796375) (lf 6567806583544469602324) (lf 100617327796375) (lf 100617327796375)) (lf 1892581) (lf 3473751)) (node (node (lf 26939175854093) (lf 136353669906516) (lf 26939175854093) (lf 26939175854093)) (node (lf 5302198343) (lf 6567833617236861780010) (lf 5302198343) (lf 5302198343)) (lf 16040943787) (lf 6715371526736136437776)) (node (node (lf 972861642219094152) (lf 138552156323916) (lf 972861642219094152) (lf 972861642219094152)) (lf 1071970524325265550) (lf 13724936103171109584948) (lf 7527028270378879615000)) (node (node (lf 128104984289445) (lf 93467615510536) (lf 128104984289445) (lf 128104984289445)) (lf 5973385289) (lf 3457297) (lf 9297915704756752678942))) (node (node (node (lf 92919001391241) (lf 9372080988917983051816) (lf 92919001391241) (lf 92919001391241)) (node (lf 8120623129) (lf 127554489745446) (lf 8120623129) (lf 8120623129)) (lf 15638241477) (lf 3195235)) (node (node (lf 7674638247921714299016) (lf 109963242962996) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 128107132035269) (lf 1080994218402152652) (lf 9297969740255699828752)) (node (node (lf 1288046537603203086) (lf 139654889193596) (lf 1288046537603203086) (lf 1288046537603203086)) (lf 62127843418129) (lf 2039929) (lf 139648178307096)) (node (node (lf 7315218445) (lf 6493920523659648335884) (lf 7315218445) (lf 7315218445)) (lf 16711885001) (lf 3408159) (lf 9371756724247253647390)))) (node (node (node (node (lf 1204363) (lf 7822284265248361283614) (lf 1204363) (lf 1204363)) (node (lf 131953274978448) (lf 6567833600744187363340) (lf 131953274978448) (lf 131953274978448)) (lf 6510321741) (lf 3408193)) (node (node (lf 1155085) (lf 1835104) (lf 1155085) (lf 1155085)) (node (lf 69823350956063) (lf 1556542) (lf 69823350956063) (lf 69823350956063)) (lf 108807751456828358694338600) (lf 3391869)) (node (node (lf 117110136283269) (lf 8855301946572114755638) (lf 117110136283269) (lf 117110136283269)) (lf 100344827939109294114947140) (lf 62129722695729) (lf 7600959357463881646096)) (node (node (lf 1324114368224616454) (lf 9371873840927309676616) (lf 1324114368224616454) (lf 1324114368224616454)) (lf 132505178546321) (lf 2072701) (lf 138548666662936))) (node (node (node (lf 11074183301) (lf 9298239963929923944478) (lf 11074183301) (lf 11074183301)) (node (lf 3557187605) (lf 93468420816916) (lf 3557187605) (lf 3557187605)) (lf 1585320401323098192) (lf 3359055)) (node (node (lf 87420906365067) (lf 123158993305676) (lf 87420906365067) (lf 87420906365067)) (node (lf 1613893) (lf 6567833613938326896676) (lf 1613893) (lf 1613893)) (lf 9150666052579048063176) (lf 7084234350616960499728)) (node (node (lf 12282175639) (lf 112163608428616) (lf 12282175639) (lf 12282175639)) (lf 8707800064226900869260) (lf 16577880243) (lf 86871619387416)) (node (node (lf 7046766629) (lf 9298239990318203011150) (lf 7046766629) (lf 7046766629)) (lf 581655) (lf 3162371) (lf 9298167903037351002136))) (node (node (node (lf 40134926016521) (lf 7527136365566029725736) (lf 40134926016521) (lf 40134926016521)) (node (lf 1107989974220161174) (lf 8707664924895688933396) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 1990887) (lf 3391835)) (node (node (lf 10035389090457605734408) (lf 138553498501216) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1035941177416278150) (lf 8707718980185845383210) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 68727060930637) (lf 98965710602256)) (node (node (lf 118757524668552) (lf 136353267253326) (lf 118757524668552) (lf 118757524668552)) (lf 62127843434573) (lf 8523800691) (lf 9297915701458217795608)) (node (node (lf 1044931881915941000) (lf 127552476479496) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 8120967257) (lf 3277077) (lf 105563719991326))) (node (node (node (lf 6198790635083801870468) (lf 112162266251316) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8120606761) (lf 97867943788586) (lf 8120606761) (lf 8120606761)) (lf 15369543845) (lf 3309929)) (node (node (lf 1204243) (lf 136351522422836) (lf 1204243) (lf 1204243)) (lf 7969930299079227113608) (lf 69826572574823) (lf 7527091316375616405520)) (node (node (lf 10551816850382935736334) (lf 8855337980866691924032) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 62128917192721) (lf 136905708339416) (lf 8264952076524132401176)) (node (node (lf 7315169293) (lf 91268860657676) (lf 7315169293) (lf 7315169293)) (lf 761931) (lf 3227941) (lf 8264961087021922041886)))) (node (node (node (node (lf 1409359877) (lf 8855337962174994251806) (lf 1409359877) (lf 1409359877)) (node (lf 1378164161628233746) (lf 104463000387596) (lf 1378164161628233746) (lf 1378164161628233746)) (lf 761941) (lf 3178821)) (node (node (lf 5167521805) (lf 2080894) (lf 5167521805) (lf 5167521805)) (node (lf 140200686117047) (lf 1704016) (lf 140200686117047) (lf 140200686117047)) (lf 132506789404841) (lf 3506557)) (node (node (lf 954862087049461892) (lf 8265060179407863906358) (lf 954862087049461892) (lf 954862087049461892)) (lf 100344827939107644646129676) (lf 13577312604388730732592) (lf 9298077826646756917264)) (node (node (lf 100066833784966) (lf 9372062992111659581512) (lf 100066833784966) (lf 100066833784966)) (lf 1744981) (lf 139105000063196) (lf 7600923333064909127704))) (node (node (node (lf 2617319431) (lf 100066832859176) (lf 2617319431) (lf 2617319431)) (node (lf 3557072917) (lf 127553281785876) (lf 3557072917) (lf 3557072917)) (lf 123709823844560) (lf 3375445)) (node (node (lf 113810124972175) (lf 139651667968076) (lf 113810124972175) (lf 113810124972175)) (node (lf 11953940565911115702276) (lf 96768029491236) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 9150666052579047833768) (lf 6641539514444890226704)) (node (node (lf 12282224791) (lf 131954818023496) (lf 12282224791) (lf 12282224791)) (lf 61028197523471) (lf 8389550165) (lf 7822131139562495524888)) (node (node (lf 7046766601) (lf 9298276037806919712880) (lf 7046766601) (lf 7046766601)) (lf 2023641) (lf 3318163) (lf 6715371534432717832222))) (node (node (node (lf 79791760605869319544422404) (lf 9298059825442386935848) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 3691421737) (lf 97867541135396) (lf 3691421737) (lf 3691421737)) (lf 7315726437) (lf 3375457)) (node (node (lf 97316511015049) (lf 139654083887216) (lf 97316511015049) (lf 97316511015049)) (node (lf 44535120437257) (lf 8707908134668730171440) (lf 44535120437257) (lf 44535120437257)) (lf 110016824881924623630630988) (lf 112159850332176)) (node (node (lf 10671579275) (lf 131956428636256) (lf 10671579275) (lf 10671579275)) (lf 44535523123217) (lf 17114800375) (lf 1245208)) (node (node (lf 15704875146) (lf 96766150443016) (lf 15704875146) (lf 15704875146)) (lf 8120901657) (lf 3424537) (lf 131951999451166))) (node (node (node (lf 7379454317793767399558) (lf 105565330604086) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 8120705049) (lf 129753781469226) (lf 8120705049) (lf 8120705049)) (lf 15638257831) (lf 3457393)) (node (node (lf 12013707411) (lf 9298167918430513791028) (lf 12013707411) (lf 12013707411)) (lf 8560262142083443753096) (lf 140203907735783) (lf 105562780467216)) (node (node (lf 104464276209806) (lf 9298077853035035983936) (lf 104464276209806) (lf 104464276209806)) (lf 114912858316945) (lf 136905708339416) (lf 100065759117336)) (node (node (lf 3288670225) (lf 107761535320076) (lf 3288670225) (lf 3288670225)) (lf 614427) (lf 3260715) (lf 109961766567966))))) (node (node (node (node (node (lf 155655) (lf 131951999451166) (lf 155655) (lf 155655)) (node (lf 35737416572945) (lf 6272631652368769122316) (lf 35737416572945) (lf 35737416572945)) (lf 1810587) (lf 3178809)) (node (node (lf 10403029131) (lf 138550679928886) (lf 10403029131) (lf 10403029131)) (node (lf 16913006772) (lf 129754184122416) (lf 16913006772) (lf 16913006772)) (lf 66528037642313) (lf 3309941)) (node (node (lf 5704687637) (lf 136351656640566) (lf 5704687637) (lf 5704687637)) (lf 1679437) (lf 1080995317913796814) (lf 131951059927056)) (node (node (lf 125906229469349) (lf 9298113881832055013440) (lf 125906229469349) (lf 125906229469349)) (lf 132505178595473) (lf 8523833459) (lf 105563317338136))) (node (node (node (lf 9463472261) (lf 9150503881753393463326) (lf 9463472261) (lf 9463472261)) (node (lf 1089971177462849682) (lf 81373390077966) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 15101305037) (lf 3375433)) (node (node (lf 918813498284261508) (lf 112163608428616) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1144019871287656606) (lf 6494001601647080685604) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 132506789388457) (lf 3441023)) (node (node (lf 3691192343) (lf 9371954895824997842998) (lf 3691192343) (lf 3691192343)) (lf 121510062301325) (lf 132507057856689) (lf 9298239956233342550032)) (node (node (lf 1384489) (lf 9371873843126332932172) (lf 1384489) (lf 1384489)) (lf 120960776315028) (lf 1720444884563640382) (lf 8855337958876459368472))) (node (node (node (lf 11208351879) (lf 9297978760649094119464) (lf 11208351879) (lf 11208351879)) (node (lf 3691405351) (lf 6567779561946705330196) (lf 3691405351) (lf 3691405351)) (lf 843877) (lf 3359063)) (node (node (lf 927828394321764486) (lf 139651802185806) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1026932878649892996) (lf 8560081975002093977638) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 16846266603) (lf 9297870661063897497616)) (node (node (lf 10330573011789929414664) (lf 123158993305676) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 131405666967695) (lf 13724936103172049240116) (lf 92369177608216)) (node (node (lf 128104984289447) (lf 81372987424776) (lf 128104984289447) (lf 128104984289447)) (lf 135254427353238) (lf 3293455) (lf 7600815249972386922526))) (node (node (node (lf 84122371432581) (lf 9371954888128416448552) (lf 84122371432581) (lf 84122371432581)) (node (lf 8120705079) (lf 96768163708966) (lf 8120705079) (lf 8120705079)) (lf 827461) (lf 3514795)) (node (node (lf 114910844559497) (lf 8264961099116549947444) (lf 114910844559497) (lf 114910844559497)) (node (lf 99135754527527676485877768) (lf 8707908145663846449220) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 139104396091597) (lf 139647641436176)) (node (node (lf 156136825372684) (lf 139654083887216) (lf 156136825372684) (lf 156136825372684)) (lf 44535388905489) (lf 17114783975) (lf 131951596797976)) (node (node (lf 7315267627) (lf 81373255860236) (lf 7315267627) (lf 7315267627)) (lf 15101272265) (lf 3490077) (lf 7379508364282998194206)))) (node (node (node (node (lf 1204357) (lf 7379562407478526738462) (lf 1204357) (lf 1204357)) (node (lf 132504104607913) (lf 90169349013516) (lf 132504104607913) (lf 132504104607913)) (lf 137453719077018) (lf 3309887)) (node (node (lf 11476787339) (lf 1671244) (lf 11476787339) (lf 11476787339)) (node (lf 1564735) (lf 129754318340146) (lf 1564735) (lf 1564735)) (lf 108807751488355205487820872) (lf 3187075)) (node (node (lf 99516071190661) (lf 7527136373262611120182) (lf 99516071190661) (lf 99516071190661)) (lf 59928820162629) (lf 1974385) (lf 7379562399781945344016)) (node (node (lf 1026919682362613892) (lf 9298077857433082495048) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 132505178579089) (lf 16980599019) (lf 123155503644696))) (node (node (node (lf 10000375941) (lf 9298086841542593069086) (lf 10000375941) (lf 10000375941)) (node (lf 3557187605) (lf 96766553096206) (lf 3557187605) (lf 3557187605)) (lf 16980353229) (lf 3391821)) (node (node (lf 1171471) (lf 139651399532616) (lf 1171471) (lf 1171471)) (node (lf 175926223028272) (lf 6567806592340562624548) (lf 175926223028272) (lf 175926223028272)) (lf 136905372803241) (lf 83572547584016)) (node (node (lf 10268893331) (lf 136352327729216) (lf 10268893331) (lf 10268893331)) (lf 130306960629901) (lf 1085498367650955440) (lf 86871619387416)) (node (node (lf 57727112241161) (lf 9298239989218691383372) (lf 57727112241161) (lf 57727112241161)) (lf 974937) (lf 140204511707326) (lf 8855355973274968883224))) (node (node (node (lf 1122313) (lf 138549740404776) (lf 1122313) (lf 1122313)) (node (lf 105015642742935) (lf 8707628896098669903892) (lf 105015642742935) (lf 105015642742935)) (lf 1925349) (lf 3490135)) (node (node (lf 44531361898505) (lf 139652204838996) (lf 44531361898505) (lf 44531361898505)) (node (lf 13893181639) (lf 7010555475006696325162) (lf 13893181639) (lf 13893181639)) (lf 16846250155) (lf 92368640737296)) (node (node (lf 118757524684948) (lf 139651667968076) (lf 118757524684948) (lf 118757524684948)) (lf 1712209) (lf 2023543) (lf 7600815246673852039192)) (node (node (lf 128104447385737) (lf 96766150443016) (lf 128104447385737) (lf 128104447385737)) (lf 8120901717) (lf 3522833) (lf 98966650126366))) (node (node (node (lf 110511187435657) (lf 100067638165556) (lf 110511187435657) (lf 110511187435657)) (node (lf 4362510377) (lf 129753513033766) (lf 4362510377) (lf 4362510377)) (lf 15638241445) (lf 3309923)) (node (node (lf 936845489248256140) (lf 112162266251316) (lf 936845489248256140) (lf 936845489248256140)) (lf 128107668906181) (lf 1135039063399416012) (lf 9371756716550672252944)) (node (node (lf 1288063580369010710) (lf 7527172407557188288576) (lf 1288063580369010710) (lf 1288063580369010710)) (lf 62128917192777) (lf 991351) (lf 98966247473176)) (node (node (lf 3288637453) (lf 6567707499954620760076) (lf 3288637453) (lf 3288637453)) (lf 14564270233) (lf 3440927) (lf 100066161770526)))) (node (node (node (node (lf 80273610948740) (lf 8855301933377975222302) (lf 80273610948740) (lf 80273610948740)) (node (lf 1378131176279400466) (lf 7010555458514021908492) (lf 1378131176279400466) (lf 1378131176279400466)) (lf 8389402717) (lf 3506497)) (node (node (lf 106507) (lf 1966192) (lf 106507) (lf 106507)) (node (lf 69823216672799) (lf 129755526299716) (lf 69823216672799) (lf 69823216672799)) (lf 108807751488355205487591464) (lf 3416479)) (node (node (lf 810731505810817156) (lf 9298023804341949300790) (lf 810731505810817156) (lf 810731505810817156)) (lf 100344237589254090412032012) (lf 13577312605488510992464) (lf 9298059812248247402512)) (node (node (lf 10847144912192706764806) (lf 9150666034429723279432) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 132506252353681) (lf 1711436586065690716) (lf 139648178307096))) (node (node (node (lf 13221666949) (lf 9298275992726942973982) (lf 13221666949) (lf 13221666949)) (node (lf 3557072917) (lf 96766955749396) (lf 3557072917) (lf 3557072917)) (lf 193520556802136) (lf 3408207)) (node (node (lf 113809185431691) (lf 131955086458956) (lf 113809185431691) (lf 113809185431691)) (node (lf 46734412161093) (lf 7010555471708161441828) (lf 46734412161093) (lf 46734412161093)) (lf 9150666052579048063144) (lf 7526956208386795044880)) (node (node (lf 10671546515) (lf 113263120072776) (lf 10671546515) (lf 10671546515)) (lf 8707854109071898132620) (lf 16846315699) (lf 7084261376612771282968)) (node (node (lf 3288670217) (lf 9298276019115222040654) (lf 3288670217) (lf 3288670217)) (lf 974871) (lf 3187075) (lf 9371954879332323426328))) (node (node (node (lf 40134926082057) (lf 7822284270745919422504) (lf 40134926082057) (lf 40134926082057)) (node (lf 1107986125593821334) (lf 91270471270436) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 1990891) (lf 3440987)) (node (node (lf 79724190736521) (lf 139653010145376) (lf 79724190736521) (lf 79724190736521)) (node (lf 1646665) (lf 8707664940288851722288) (lf 1646665) (lf 1646665)) (lf 8389533805) (lf 100065222246416)) (node (node (lf 1269787) (lf 138552290541646) (lf 1269787) (lf 1269787)) (lf 44535523155985) (lf 8523800679) (lf 9371702677753190219800)) (node (node (lf 163834346430474) (lf 129751499767816) (lf 163834346430474) (lf 163834346430474)) (lf 6510288921) (lf 3293461) (lf 112160789856286))) (node (node (node (lf 7379382255801213173892) (lf 123157382692916) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8120606745) (lf 107763548586026) (lf 8120606745) (lf 8120606745)) (lf 1062977070777794724) (lf 3342697)) (node (node (lf 3422724115) (lf 138550545711156) (lf 3422724115) (lf 3422724115)) (lf 8560226109437932765320) (lf 69826572574799) (lf 8264961079325340647440)) (node (node (lf 105014031999119) (lf 9298059838636526469184) (lf 105014031999119) (lf 105014031999119)) (lf 114912858317001) (lf 16712122600) (lf 9150395792063801491480)) (node (node (lf 1351139265060618276) (lf 93467883945996) (lf 1351139265060618276) (lf 1351139265060618276)) (lf 1007709) (lf 3162407) (lf 9297978755151535980574)))) (node (node (node (node (lf 4630585349) (lf 9150485867354883948574) (lf 4630585349) (lf 4630585349)) (node (lf 133602945179827) (lf 8707745985290935238668) (lf 133602945179827) (lf 133602945179827)) (lf 8389369933) (lf 3195205)) (node (node (lf 630797) (lf 112163071557696) (lf 630797) (lf 630797)) (node (lf 140200686117023) (lf 129757942218856) (lf 140200686117023) (lf 140200686117023)) (lf 136904835915977) (lf 3539325)) (node (node (lf 954862087250813060) (lf 9371864823832450269238) (lf 954862087250813060) (lf 954862087250813060)) (lf 100344827939109294114897932) (lf 132507192107241) (lf 9371864802941729341456)) (node (node (lf 126456052383911) (lf 9372081006510169096264) (lf 126456052383911) (lf 126456052383911)) (lf 5704818709) (lf 2089087) (lf 7822284261949826400280))) (node (node (node (lf 2617368583) (lf 7379517376979811090472) (lf 2617368583) (lf 2617368583)) (node (lf 12148170917) (lf 129752305074196) (lf 12148170917) (lf 12148170917)) (lf 123709823844560) (lf 3391829)) (node (node (lf 113810124955787) (lf 123159127523406) (lf 113810124955787) (lf 113810124955787)) (node (lf 117111747322053) (lf 8707664933691781955620) (lf 117111747322053) (lf 117111747322053)) (lf 9150666052578913616040) (lf 6715326490739862650896)) (node (node (lf 12282159239) (lf 136352864600136) (lf 12282159239) (lf 12282159239)) (lf 12322920481182758551622) (lf 8389599317) (lf 8264852997332330070040)) (node (node (lf 97318121824421) (lf 9372081028500401651824) (lf 97318121824421) (lf 97318121824421)) (lf 1777815) (lf 3350935) (lf 92369580261406))) (node (node (node (lf 79791760605869320014209030) (lf 9371846801737359360040) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 3691421721) (lf 114360215797796) (lf 3691421721) (lf 3691421721)) (lf 860261) (lf 3408225)) (node (node (lf 114908697059465) (lf 139654620758136) (lf 114908697059465) (lf 114908697059465)) (node (lf 57729259970569) (lf 129754184122416) (lf 57729259970569) (lf 57729259970569)) (lf 139104396091627) (lf 116557896908816)) (node (node (lf 86871821664394) (lf 136354475212896) (lf 86871821664394) (lf 86871821664394)) (lf 62128917192783) (lf 16712130791) (lf 105563317338136)) (node (node (lf 15704875146) (lf 104462731952136) (lf 15704875146) (lf 15704875146)) (lf 15101272277) (lf 3375389) (lf 136350046027806))) (node (node (node (lf 7379454317793767399556) (lf 112162400469046) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 8120508441) (lf 1392682) (lf 8120508441) (lf 8120508441)) (lf 16040911015) (lf 3482023)) (node (node (lf 1220629) (lf 9371954894725486215220) (lf 1220629) (lf 1220629)) (lf 1663051) (lf 132507192058063) (lf 109960827043856)) (node (node (lf 104464276177038) (lf 7822347334334842257472) (lf 104464276177038) (lf 104464276177038)) (lf 123709085573321) (lf 16712007896) (lf 7084369463003828371480)) (node (node (lf 7583703081) (lf 114358605185036) (lf 7583703081) (lf 7583703081)) (lf 1007643) (lf 3391789) (lf 112160789856286))))) (node (node (node (node (node (lf 1161938600137375748) (lf 136350046027806) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 62126769446929) (lf 6493992581253686394892) (lf 62126769446929) (lf 62126769446929)) (lf 2056395) (lf 3162431)) (node (node (lf 11476770955) (lf 139650191573046) (lf 11476770955) (lf 11476770955)) (node (lf 2064576) (lf 1441840) (lf 2064576) (lf 2064576)) (lf 66528037642281) (lf 3342709)) (node (node (lf 83418980840614172431630340) (lf 138550679928886) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 59928551710789) (lf 1144046262788374734) (lf 136349106503696)) (node (node (lf 98967322140804) (lf 9371900858127027437632) (lf 98967322140804) (lf 98967322140804)) (lf 123709085556937) (lf 8523833451) (lf 109961363914776))) (node (node (node (lf 10000343173) (lf 9298077834343338311710) (lf 10000343173) (lf 10000343173)) (node (lf 133052988022930) (lf 90169483231246) (lf 133052988022930) (lf 133052988022930)) (lf 16980386013) (lf 3408201)) (node (node (lf 112159850864778) (lf 131954818023496) (lf 112159850864778) (lf 112159850864778)) (node (lf 139650863194270) (lf 8560036937906308562980) (lf 139650863194270) (lf 139650863194270)) (lf 136904835899593) (lf 3473791)) (node (node (lf 2080563219) (lf 9372080996614564446262) (lf 2080563219) (lf 2080563219)) (lf 130306155323533) (lf 132506789224625) (lf 9298275985030361579536)) (node (node (lf 2751782949) (lf 9298167931624653324364) (lf 2751782949) (lf 2751782949)) (lf 118761551593620) (lf 14093884496544902529086) (lf 9150485864056349065240))) (node (node (node (lf 11208417415) (lf 9371765736944066543656) (lf 11208417415) (lf 11208417415)) (node (lf 34638307680295) (lf 8707601874500905631764) (lf 34638307680295) (lf 34638307680295)) (lf 942183) (lf 3408215)) (node (node (lf 927828394254614662) (lf 123159530176596) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1026937276696404100) (lf 96768163708966) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 15906726091) (lf 9371657637358869921808)) (node (node (lf 119307280490633) (lf 131955086458956) (lf 119307280490633) (lf 119307280490633)) (lf 1071971074416656582) (lf 13724918085474065219636) (lf 7084306412609045069848)) (node (node (lf 128104447402121) (lf 90169080578056) (lf 128104447402121) (lf 128104447402121)) (lf 1777753) (lf 3375377) (lf 8855193846986918133790))) (node (node (node (lf 92918464454789) (lf 9298239969427482083368) (lf 92918464454789) (lf 92918464454789)) (node (lf 3691323417) (lf 97867675353126) (lf 3691323417) (lf 3691323417)) (lf 827429) (lf 3539297)) (node (node (lf 792713258540826760) (lf 9371765743541136310324) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 99135754527527676485861384) (lf 129755526299716) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 139104127590605) (lf 7379508356586416799760)) (node (node (lf 1279072873453092876) (lf 138555109113976) (lf 1279072873453092876) (lf 1279072873453092876)) (lf 62128917192781) (lf 17114783927) (lf 136349643374616)) (node (node (lf 2885984269) (lf 6051198665889813790732) (lf 2885984269) (lf 2885984269)) (lf 16711950553) (lf 3522845) (lf 7527082316872943042590)))) (node (node (node (node (lf 1138823) (lf 7527136360068471586846) (lf 1138823) (lf 1138823)) (node (lf 132504104607889) (lf 6494019602851450667020) (lf 132504104607889) (lf 132504104607889)) (lf 1810525) (lf 3350935)) (node (node (lf 11476885643) (lf 1687630) (lf 11476885643) (lf 11476885643)) (node (lf 35738356211743) (lf 1458226) (lf 35738356211743) (lf 35738356211743)) (lf 108807751488355205487820840) (lf 3219847)) (node (node (lf 117108257235077) (lf 7600923349557583544374) (lf 117108257235077) (lf 117108257235077)) (lf 44535388872717) (lf 62129856946281) (lf 7600923328666862616592)) (node (node (lf 125356406513796) (lf 9371864833728054919240) (lf 125356406513796) (lf 125356406513796)) (lf 132506252353737) (lf 17114816755) (lf 131951596797976))) (node (node (node (lf 11074117765) (lf 9298113863140357341214) (lf 11074117765) (lf 11074117765)) (node (lf 434227) (lf 90169885884436) (lf 434227) (lf 434227)) (lf 1843297) (lf 3457357)) (node (node (lf 43432789811215) (lf 113263388508236) (lf 43432789811215) (lf 43432789811215)) (node (lf 12953575601) (lf 7010528450110397169700) (lf 12953575601) (lf 12953575601)) (lf 132506789159081) (lf 6715299469142098378768)) (node (node (lf 10671562903) (lf 138551351017536) (lf 10671562903) (lf 10671562903)) (lf 8707854109071898132676) (lf 1085497268139327664) (lf 6641539518842936737816)) (node (node (lf 3288670245) (lf 9372026965513663807564) (lf 3288670245) (lf 3288670245)) (lf 729111) (lf 140204243271870) (lf 9298077831044803428376))) (node (node (node (lf 22541666230281) (lf 139649252048936) (lf 22541666230281) (lf 22541666230281)) (node (lf 855784546461073558) (lf 6567833605142233874452) (lf 855784546461073558) (lf 855784546461073558)) (lf 1990885) (lf 3539287)) (node (node (lf 44533509398541) (lf 131956428636256) (lf 44533509398541) (lf 44533509398541)) (node (lf 15503843527) (lf 8707655929791062081578) (lf 15503843527) (lf 15503843527)) (lf 15772246187) (lf 7084306408210998558736)) (node (node (lf 972861642219094152) (lf 123159127523406) (lf 972861642219094152) (lf 972861642219094152)) (lf 44535523156041) (lf 8523817079) (lf 8264898033328603856920)) (node (node (lf 792726454291169416) (lf 97865662087176) (lf 792726454291169416) (lf 792726454291169416)) (lf 5973385241) (lf 3391763) (lf 100066161770526))) (node (node (node (lf 110512261177481) (lf 1474612) (lf 110512261177481) (lf 110512261177481)) (node (lf 4362510361) (lf 1359910) (lf 4362510361) (lf 4362510361)) (lf 15906676933) (lf 3178857)) (node (node (lf 936845489248256136) (lf 123157382692916) (lf 936845489248256136) (lf 936845489248256136)) (lf 128106595131529) (lf 1135039063399366860) (lf 100065222246416)) (node (node (lf 1288063580369010702) (lf 7600959383852160712768) (lf 1288063580369010702) (lf 1288063580369010702)) (lf 53331750363153) (lf 8121147497) (lf 7379508360984463310872)) (node (node (lf 7315267621) (lf 8707529812508821061644) (lf 7315267621) (lf 7315267621)) (lf 16711884953) (lf 3490079) (lf 7084369466302363254814)))) (node (node (node (node (lf 1089541) (lf 9298023791147809767454) (lf 1089541) (lf 1089541)) (node (lf 1378164161762459699) (lf 8707655913298387664908) (lf 1378164161762459699) (lf 1378164161762459699)) (lf 794717) (lf 3522881)) (node (node (lf 139277) (lf 2031736) (lf 139277) (lf 139277)) (node (lf 1432213955031851062) (lf 1605700) (lf 1432213955031851062) (lf 1432213955031851062)) (lf 108807751488355205353373736) (lf 3441021)) (node (node (lf 954846693886673028) (lf 9298059833138968330294) (lf 954846693886673028) (lf 954846693886673028)) (lf 100344827885064449117683724) (lf 13577312605488510795824) (lf 8855355968876922372112)) (node (node (lf 100616656707719) (lf 9298239987019668127816) (lf 100616656707719) (lf 100616656707719)) (lf 8855446076609906966728) (lf 16980599021) (lf 7379562404179991855128))) (node (node (node (lf 13221798021) (lf 1376296) (lf 13221798021) (lf 13221798021)) (node (lf 434213) (lf 97866467393556) (lf 434213) (lf 434213)) (lf 193520556802128) (lf 3440975)) (node (node (lf 87420906365063) (lf 136353133035596) (lf 87420906365063) (lf 87420906365063)) (node (lf 11953940561512800755716) (lf 8560081973902582349860) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 8855486620552901755048) (lf 9297843639466133225488)) (node (node (lf 12282159251) (lf 116561655005256) (lf 12282159251) (lf 12282159251)) (lf 8707854107422429315212) (lf 137455464243378) (lf 7379409281792660979736)) (node (node (lf 7046832169) (lf 9372081009808703979598) (lf 7046832169) (lf 7046832169)) (lf 1540295949652901910) (lf 3285391) (lf 9298239960631389061144))) (node (node (node (lf 79790579942186610048679940) (lf 8855301938875533361192) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1107989974220062870) (lf 93469494558756) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 133056612319460) (lf 3490139)) (node (node (lf 97316511015053) (lf 136355548954736) (lf 97316511015053) (lf 97316511015053)) (node (lf 40136939708425) (lf 7231979457584931782704) (lf 40136939708425) (lf 40136939708425)) (lf 7584194637) (lf 1179664)) (node (node (lf 253979) (lf 136353669906516) (lf 253979) (lf 253979)) (lf 53331750412361) (lf 8523800631) (lf 98966247473176)) (node (node (lf 1400970) (lf 1114120) (lf 1400970) (lf 1400970)) (lf 8120901705) (lf 3326229) (lf 116558836432926))) (node (node (node (lf 7379454313395251101828) (lf 139650057355316) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 4362412057) (lf 114360618450986) (lf 4362412057) (lf 4362412057)) (lf 7047274535) (lf 3178861)) (node (node (lf 10109040946669330530323) (lf 139650057355316) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 8560262138234951729288) (lf 69826438291535) (lf 9297978747454954586128)) (node (node (lf 87421510402190) (lf 7600977398250670227520) (lf 87421510402190) (lf 87421510402190)) (lf 123709085573325) (lf 16712122584) (lf 9297969744653746339864)) (node (node (lf 1450033) (lf 96766418878476) (lf 1450033) (lf 1450033)) (lf 761883) (lf 3211559) (lf 9371765731446508404766)))) (node (node (node (node (lf 4630618117) (lf 9298059819944828796958) (lf 4630618117) (lf 4630618117)) (node (lf 133602945163411) (lf 114358605185036) (lf 133602945163411) (lf 133602945163411)) (lf 761933) (lf 3260741)) (node (node (lf 112709673787531) (lf 116561118134336) (lf 112709673787531) (lf 112709673787531)) (node (lf 140200551833759) (lf 1900648) (lf 140200551833759) (lf 140200551833759)) (lf 136904835915945) (lf 3359103)) (node (node (lf 1237015) (lf 9371873831031705026614) (lf 1237015) (lf 1237015)) (lf 130306155323595) (lf 132507192107217) (lf 9298086833846011674640)) (node (node (lf 126455112851590) (lf 8855365009061525962828) (lf 126455112851590) (lf 126455112851590)) (lf 12544200349672429617172) (lf 1720444884832141422) (lf 8855301930079440338968))) (node (node (node (lf 4764852231) (lf 7527091329569755938856) (lf 4764852231) (lf 4764852231)) (node (lf 12148170901) (lf 1212436) (lf 12148170901) (lf 12148170901)) (lf 15101296856) (lf 3424597)) (node (node (lf 113810124955783) (lf 131955220676686) (lf 113810124955783) (lf 113810124955783)) (node (lf 125908377247941) (lf 97867541135396) (lf 125908377247941) (lf 125908377247941)) (lf 7449976939) (lf 86871082516496)) (node (node (lf 1253401) (lf 138551887888456) (lf 1253401) (lf 1253401)) (lf 12322785372643846045710) (lf 8389599285) (lf 9297870665461944008728)) (node (node (lf 92919941079177) (lf 76974940848136) (lf 92919941079177) (lf 92919941079177)) (lf 2023623) (lf 3178761) (lf 7084306415907579953182))) (node (node (node (lf 79791760605869320014209028) (lf 9298077839840896450600) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 8120623157) (lf 129753378816036) (lf 8120623157) (lf 8120623157)) (lf 7047258181) (lf 3440993)) (node (node (lf 97316510998665) (lf 139654889193596) (lf 97316510998665) (lf 97316510998665)) (node (lf 57729796874249) (lf 7674728344649111994430) (lf 57729796874249) (lf 57729796874249)) (lf 139104127639757) (lf 123154966773776)) (node (node (lf 156132396138508) (lf 138553498501216) (lf 156132396138508) (lf 156132396138508)) (lf 62127843434513) (lf 16712130743) (lf 109961363914776)) (node (node (lf 15704875146) (lf 7674728314962298044424) (lf 15704875146) (lf 15704875146)) (lf 14564368585) (lf 3391773) (lf 138549069316126))) (node (node (node (lf 1006739467) (lf 123157516910646) (lf 1006739467) (lf 1006739467)) (node (lf 11511308763640348606488) (lf 97868346441776) (lf 11511308763640348606488) (lf 11511308763640348606488)) (lf 16577781927) (lf 3178869)) (node (node (lf 1677893651) (lf 109963377180726) (lf 1677893651) (lf 1677893651)) (lf 5302231115) (lf 140203907735759) (lf 112159850332176)) (node (node (lf 855771350710796430) (lf 8855365002464456196160) (lf 855771350710796430) (lf 855771350710796430)) (lf 114912858284177) (lf 2056315) (lf 8264961083723387158552)) (node (node (lf 4362477585) (lf 127552744914956) (lf 4362477585) (lf 4362477585)) (lf 1558312547454107674) (lf 3178801) (lf 113260301500446))))) (node (node (node (node (node (lf 1106053) (lf 138549069316126) (lf 1106053) (lf 1106053)) (node (lf 11216124835161333628944) (lf 6567779557548658819084) (lf 11216124835161333628944) (lf 11216124835161333628944)) (lf 1663131) (lf 3244351)) (node (node (lf 13624254603) (lf 1572928) (lf 13624254603) (lf 13624254603)) (node (lf 2064564) (lf 114361155321906) (lf 2064564) (lf 2064564)) (lf 62129453998121) (lf 3252619)) (node (node (lf 99516071190675) (lf 139650191573046) (lf 99516071190675) (lf 99516071190675)) (lf 42336231399437) (lf 1144046262788341966) (lf 138548129792016)) (node (node (lf 125356406538405) (lf 9298239982621621616704) (lf 125356406538405) (lf 125356406538405)) (lf 132506252353741) (lf 17114833147) (lf 112160387203096))) (node (node (node (lf 11074084997) (lf 9371864810638310735902) (lf 11074084997) (lf 11074084997)) (node (lf 1482805) (lf 91268994875406) (lf 1482805) (lf 1482805)) (lf 14832804045) (lf 3424585)) (node (node (lf 112159649513604) (lf 136352864600136) (lf 112159649513604) (lf 112159649513604)) (node (lf 139650796011678) (lf 91270471270436) (lf 139650796011678) (lf 139650796011678)) (lf 136904835899561) (lf 3506559)) (node (node (lf 2080563207) (lf 109964048269376) (lf 2080563207) (lf 2080563207)) (lf 121509793800333) (lf 1085498367919587504) (lf 9372080975723843518480)) (node (node (lf 3288670247) (lf 9371954907919625748556) (lf 3288670247) (lf 3288670247)) (lf 120960574849172) (lf 140204511772910) (lf 9298059816646293913624))) (node (node (node (lf 13356032135) (lf 112161460944936) (lf 13356032135) (lf 13356032135)) (node (lf 105015642841255) (lf 6494019607249497178132) (lf 105015642841255) (lf 105015642841255)) (lf 1594336947366314084) (lf 3424599)) (node (node (lf 1187857) (lf 131955623329876) (lf 1187857) (lf 1187857)) (node (lf 1630279) (lf 104464745218086) (lf 1630279) (lf 1630279)) (lf 15906726059) (lf 6641584550441164013584)) (node (node (lf 84122707067016) (lf 136353133035596) (lf 84122707067016) (lf 84122707067016)) (lf 936862535504150670) (lf 13724936099872574701620) (lf 7379454317788934766616)) (node (node (lf 97318121808009) (lf 91268592222216) (lf 97318121808009) (lf 97318121808009)) (lf 6510288981) (lf 3408145) (lf 9150341752166807830558))) (node (node (node (lf 92919001325701) (lf 9298275998224501112872) (lf 92919001325701) (lf 92919001325701)) (node (lf 8120623145) (lf 114360350015526) (lf 8120623145) (lf 8120623145)) (lf 15906709733) (lf 3162467)) (node (node (lf 936828446616682632) (lf 105565196386356) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 128106595147973) (lf 129756331606096) (lf 128106595147973) (lf 128106595147973)) (lf 1135039063399416036) (lf 8855247882485865283600)) (node (node (lf 156136825323532) (lf 139654620758136) (lf 156136825323532) (lf 156136825323532)) (lf 53331750395921) (lf 16577781943) (lf 138548666662936)) (node (node (lf 7315218469) (lf 6272559594774731063308) (lf 7315218469) (lf 7315218469)) (lf 15101272217) (lf 3359007) (lf 9297969747952281223198)))) (node (node (node (node (lf 1204359) (lf 7600923336363444011038) (lf 1204359) (lf 1204359)) (node (lf 105564995911824) (lf 8707628891700623392780) (lf 105564995911824) (lf 105564995911824)) (lf 6510321749) (lf 3375425)) (node (node (lf 13624500363) (lf 1736788) (lf 13624500363) (lf 13624500363)) (node (lf 69823350956087) (lf 129755123646526) (lf 69823350956087) (lf 69823350956087)) (lf 108807456308923179341512744) (lf 3375485)) (node (node (lf 117110136316053) (lf 7822284278442500816950) (lf 117110136316053) (lf 117110136316053)) (lf 59928551661581) (lf 62129722695761) (lf 9298023783451228373008)) (node (node (lf 1324114369164148775) (lf 9150512912042392404040) (lf 1324114369164148775) (lf 1324114369164148775)) (lf 123709085524113) (lf 17114816747) (lf 136349643374616))) (node (node (node (lf 13221601413) (lf 9150666011339979096094) (lf 13221601413) (lf 13221601413)) (node (lf 3557187621) (lf 91269397528596) (lf 3557187621) (lf 3557187621)) (lf 1585320401323098192) (lf 3490125)) (node (node (lf 9961593089371192508422) (lf 116561923440716) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 12953567408) (lf 8707628904894762926116) (lf 12953567408) (lf 12953567408)) (lf 136904835670185) (lf 83572547584016)) (node (node (lf 10268893319) (lf 139650862661696) (lf 10268893319) (lf 10268893319)) (lf 8117504253868195217548) (lf 942131) (lf 6715326495137909162008)) (node (node (lf 2751766537) (lf 9372081008709192351820) (lf 2751766537) (lf 2751766537)) (lf 974919) (lf 1148555360443678910) (lf 9371864807339775852568))) (node (node (node (lf 40133852274697) (lf 7379562412976084877352) (lf 40133852274697) (lf 40133852274697)) (node (lf 1107989974220161190) (lf 8707655917696434176020) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 1925351) (lf 3359067)) (node (node (lf 10035389090457605750796) (lf 136354475212896) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 13893165191) (lf 8707664936990316838954) (lf 13893165191) (lf 13893165191)) (lf 1941613) (lf 9297915697060171284496)) (node (node (lf 118757524684936) (lf 131955220676686) (lf 118757524684936) (lf 118757524684936)) (lf 53331750412365) (lf 8121147447) (lf 8855193843688383250456)) (node (node (lf 1044931881915957384) (lf 114358336749576) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 6510288969) (lf 3178773) (lf 1294366))) (node (node (node (lf 110512261243017) (lf 105565196386356) (lf 110512261243017) (lf 110512261243017)) (node (lf 8120705077) (lf 96768432144426) (lf 8120705077) (lf 8120705077)) (lf 15906676901) (lf 3211625)) (node (node (lf 936845489248239752) (lf 131953475846196) (lf 936845489248239752) (lf 936845489248239752)) (lf 128107132035209) (lf 1957999) (lf 7084369458605781860368)) (node (node (lf 1288063580368977934) (lf 7822320312737077985344) (lf 1288063580368977934) (lf 1288063580368977934)) (lf 62127843385361) (lf 991337) (lf 7822230218754297856024)) (node (node (lf 7315267597) (lf 90169349013516) (lf 7315267597) (lf 7315267597)) (lf 9150593986187708924056) (lf 3522847) (lf 7822239229252087496734)))) (node (node (node (node (lf 872488965) (lf 9371810767442782191646) (lf 872488965) (lf 872488965)) (node (lf 11289920813158069854226) (lf 96766418878476) (lf 11289920813158069854226) (lf 11289920813158069854226)) (lf 6241820749) (lf 3547567)) (node (node (lf 5167521805) (lf 2064508) (lf 5167521805) (lf 5167521805)) (node (lf 106115691372703) (lf 127557308317776) (lf 106115691372703) (lf 106115691372703)) (lf 136905372803303) (lf 3473789)) (node (node (lf 954862087250813074) (lf 9371846809433940754486) (lf 954862087250813074) (lf 954862087250813074)) (lf 100344827939109294114947084) (lf 13577312605488242360368) (lf 9150503874056812068880)) (node (node (lf 127005875314855) (lf 9298276015816687157320) (lf 127005875314855) (lf 127005875314855)) (lf 8855378520966094717072) (lf 16980484317) (lf 7527136356769936703512))) (node (node (node (lf 1006706695) (lf 8264952085320225423400) (lf 1006706695) (lf 1006706695)) (node (lf 434197) (lf 114359142055956) (lf 434197) (lf 434197)) (lf 193520556769360) (lf 3457359)) (node (node (lf 113809185431687) (lf 138552156323916) (lf 113809185431687) (lf 113809185431687)) (node (lf 11953940565910847266820) (lf 8707655926492527198244) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 9150634525732254580904) (lf 9371630615761105649680)) (node (node (lf 10671546503) (lf 123158724870216) (lf 10671546503) (lf 10671546503)) (lf 8707854109071898083468) (lf 8121114709) (lf 7526983234382605828120)) (node (node (lf 57727649128457) (lf 9372081019704308629600) (lf 57727649128457) (lf 57727649128457)) (lf 1777863) (lf 3293443) (lf 9372080980121890029592))) (node (node (node (lf 79791760605864921497911300) (lf 9298023796645367906344) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 4362526773) (lf 96768029491236) (lf 4362526773) (lf 4362526773)) (lf 1876069) (lf 3318163)) (node (node (lf 114908697059469) (lf 138554572243056) (lf 114908697059469) (lf 114908697059469)) (node (lf 57729796874309) (lf 8707718983484380266544) (lf 57729796874309) (lf 57729796874309)) (lf 8389501005) (lf 109960827043856)) (node (node (lf 10671579283) (lf 139652204838996) (lf 10671579283) (lf 10671579283)) (lf 62127843434569) (lf 16712130803) (lf 100065759117336)) (node (node (lf 1917099) (lf 90169080578056) (lf 1917099) (lf 1917099)) (lf 5973286937) (lf 3408153) (lf 123155906297886))) (node (node (node (lf 7379454317793297612932) (lf 1490998) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 8120705065) (lf 127554758180906) (lf 8120705065) (lf 8120705065)) (lf 16040927463) (lf 3285391)) (node (node (lf 10403094675) (lf 9150539922645040398388) (lf 10403094675) (lf 10403094675)) (lf 8560262142083443769480) (lf 140203907735787) (lf 9371765723749927010320)) (node (node (lf 104464276209814) (lf 8855355995265201438784) (lf 104464276209814) (lf 104464276209814)) (lf 132505178595533) (lf 136905708339416) (lf 9371756720948718764056)) (node (node (lf 4362477609) (lf 97865930522636) (lf 4362477609) (lf 4362477609)) (lf 1007691) (lf 3326247) (lf 105563719991326)))) (node (node (node (node (lf 2483200005) (lf 9371846796239801221150) (lf 2483200005) (lf 2483200005)) (node (lf 100067639189650) (lf 127552744914956) (lf 100067639189650) (lf 100067639189650)) (lf 1024093) (lf 3293509)) (node (node (lf 112709673787525) (lf 136352327729216) (lf 112709673787525) (lf 112709673787525)) (node (lf 105565935550622) (lf 1933420) (lf 105565935550622) (lf 105565935550622)) (lf 136905372803301) (lf 3383707)) (node (node (lf 2080579607) (lf 9150593966940080570422) (lf 2080579607) (lf 2080579607)) (lf 114912724033677) (lf 132507192074449) (lf 9298113855443775946768)) (node (node (lf 1035927981128999046) (lf 9150512914241415659596) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 120960776315076) (lf 1720444884832141374) (lf 9298023787849274884120))) (node (node (node (lf 9597689991) (lf 8264961092519480180776) (lf 9597689991) (lf 9597689991)) (node (lf 12148056213) (lf 6272631656766815633428) (lf 12148056213) (lf 12148056213)) (lf 15101296848) (lf 3473749)) (node (node (lf 927820697673220230) (lf 136353267253326) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1026937276964864197) (lf 8707718976887310499876) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 7315742763) (lf 7084261372214724771856)) (node (node (lf 1677910025) (lf 139651399532616) (lf 1677910025) (lf 1677910025)) (lf 12322920481182758551566) (lf 8120868917) (lf 9371657641756916432920)) (node (node (lf 128104447402149) (lf 7674476113383164837896) (lf 128104447402149) (lf 128104447402149)) (lf 1630359) (lf 3293449) (lf 7379454321087469649950))) (node (node (node (lf 84122371432583) (lf 9371864816135868874792) (lf 84122371432583) (lf 84122371432583)) (node (lf 4362526761) (lf 1343524) (lf 4362526761) (lf 4362526761)) (lf 893029) (lf 3473761)) (node (node (lf 114908697043081) (lf 100067638165556) (lf 114908697043081) (lf 114908697043081)) (node (lf 99135754527527676485877828) (lf 107764890763326) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 139104396091621) (lf 136349106503696)) (node (node (lf 1279072873453092876) (lf 139653010145376) (lf 1279072873453092876) (lf 1279072873453092876)) (lf 53331750395977) (lf 17114783987) (lf 112160387203096)) (node (node (lf 3288686629) (lf 114358336749576) (lf 3288686629) (lf 3288686629)) (lf 16711885013) (lf 3440925) (lf 139648580960286))) (node (node (node (lf 2885804043) (lf 131953610063926) (lf 2885804043) (lf 2885804043)) (node (lf 16980123829) (lf 114361021104176) (lf 16980123829) (lf 16980123829)) (lf 15503777959) (lf 3195253)) (node (node (lf 3556974613) (lf 112162400469046) (lf 3556974613) (lf 3556974613)) (lf 13893214411) (lf 140203773485263) (lf 113259361976336)) (node (node (lf 3557105701) (lf 9298086860234290741312) (lf 3557105701) (lf 3557105701)) (lf 132506252353743) (lf 8523849851) (lf 9297978751853001097240)) (node (node (lf 7583834161) (lf 129751768203276) (lf 7583834161) (lf 7583834161)) (lf 1810635) (lf 3162419) (lf 116558836432926))))))
set_option maxRecDepth 524288 in
private def p17709 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19dc2e844478d16111a2d8c68b0b6118163458604888f199c22346538cd6111a328c669088d0ff632983fc8c9f19541fe464d8c9e0ff2324c65107f90ed632483b48c9719341da46478c8e0ed2322c64b0769173632283b481eb173407a4bfd83ae114c0ea801104490aee1ee842705752fee09681769633008458c4bf982622bea5e0c58717812ede14c8bb6870b0f8c1c24bf78aea15cc2b8855717292fd62c68b450ae52fce0b483f906790df6165837d05ed04260a5814f0212017a1c6c38d08812fc60aa8b8697df1a64317c6630c5d18961648b0305c21894315463b8c760b7a058c0b1016a004a5f6c10f17692fae08f816a97d30d545ed4bab86d6145a2c5c58b0b121152313c6890c4d185e26f8baa8bcb185c2f24be7884a2e7a5d5c4db08a91a762128baa8d0f1a7c34e859e8c031a1c3004b4d969a0eb41d58af897cb15742bc4bbf87c22efa5f1c29d16592f8604f801297bf025c0b14bdd80a203425edc2c905c52dde1ef8b7697b30fb42ba45b78ab215d2002c0050cae16da2f7c41502aa17ba5ebc0fb02c12f561498af097a70fac03580ef01da0204053802f00560bc45e8c3bf02912f1e20e8bc68b97185c2e546318d3e18c25e7c02301412f362128bcb87ce10f25e4c3fb07e6058233cc67b0cf12f1e04b8166978b0eec1e08574978710ac27185988ae3156c24b8570978315642d44bbf88522e725dec12d02ea053c0a580b1020e017a5ddc10102c12d9624182e2849f104c2bf8b64849b09341e0824e9773178c331869895f32be40b54bb78aca2e9a5dac13117670f840a54bb187c22dfa5b7c40316dd2ebe035849480bf018c02f80128c871a7c32183b4975b157c2b1845496bb0fec5ae4bab871a0f8c21c46158c2e185231bc67b0c6d2ea6271838b06652bbe57783f902c52e9e2c385a8970f0a4c5c34ba5812e27fa5d1c3d1174310542194b658b3e2d942194b9f872610fa5cec10f074510be1e7836b085d2e6e2ae8574973315fc5ae4b9788460e1c21c4b95893e2e3c22a4b9381fe05825c8c04f02852e3e26d858b0b312e362358186970f15fc5c38af097170f3c1b6843096ef10a41d14661882a2d6a2f3c60f0c261a7c33185e70cc22ddc0b545ef96b6047c332816b0c2e17ba5c4c423071210ea2ecc6890bb12e1e0a88b5c8d231a4c3488592970b183c309869f0cc6179c330816b07ea10ca5c1c29b02ee10242d44b7396e6179a5c0c58f0b1a11525b5c02b0226004405345ed8bda2dac1554b7f884e0e8a15dc2bb073d2df61bc82ff065d2dee331866096f303e410f45d78bba175a03dc155023e2cdc0b5407980f2001c03d4b45893e2d125bbc3ad086513e6240857889ef13dc27c845496eb0fb40a54b738d3e19625b8c29716df04e40bb4b4d8866196434f85e70d3a2d325a1c3ed16852db60ac80b102e92dae331861296d30fa4254857896cf15fc5798b5d16cb19645b1c69f0d392d862aa828f0b3d2d7e32c8af296bb1554149859e96b70f4c2194b5987be2d5e210843c96ab1a4c3484b538cb62bca5a8c2e50c7718ec312c6930c492d3e1f68b468c7b1a2431e4b4d960205aa5a5c3e516792d2631e86890bbe05825a3c12d02952c165828690968b156424b84550b1e13dc2d34b438262052a5a0c6630bd92cfe58381608bbb1a4c2ee4b3d884a10f259dc1310aca094259cc15515ee2cde0b08b358bce1a7c2ed4b338ab22cc61ef8574965f05640bb447f810a141a23ec47f08fa0f0a596c5650b512cae01580a68c13119c25941db81aa0282054c08503b502960528009015117e630486770bf12ca626381d6838711e40e18b14964f10841d14b258aba2c8e1f484af0aed2c8618782b88c3f195c30f4b1f81f22c7601581128d0b02140ea45bb87360ada2bdc5bb0d0915ce2b983b90af52c6e02181a08b6316c4002467f8cfe1a343374b1988c60e6c15c4683806208fc0c645ff8d1617fa17cc2f90d05011e02383c28d0318742dac6770d0116ce079852f0c3218742d985b50bfe174434082170a8a09a40824b17805a061258ac043033917ce0078118898b1a2c2f944c38986131420546038bfe1a2c3014b13806a11c416145d388e20b122dcc3df07490be62dc85d2800706a412182f90006085a19bc3bb04a90cc619b83ff066117c601a84710311133634385f0811f133404781da89db10841ed843a89d713ac22584ec962300ec0c8482f8d3e179a40cc46d0b31030e1da85eb0d12191a060c0c1001a030a3e3c03908ea06423e2c45509f613a20eec4c703b9122624487bf1036121440c44bb87c60e3c21d448989121f1c24187c48913121c244882e897312ec22484b885d70f9421e42e785d60b9c1e14b0f89960762586c15900250be623a819285e70be41db82f296170fac0a6449587d6053a249c6930c75110e24a844309252c2631e86890bbd2c1e2ee8b058d26196a581c2fd06252bfe1f1837b15fe0ffc21c4b018766167a1b9c2cb05fe0dcc1a34aff85960dec1a34385870a108c21c4afd8a660892283c4c903b91416283844f0a092bee1f6814e95f3167c0a8c5ed0cc61a9a0a3c1510776051a272c08d03b5137626e84e508a92bde0aa8af5851a2bc2579c3c7081e10ca578c12902d52bbe208836706252bb6208836707a610ba575c083010e102a574c44b00620632111c0f90445) (ReplayFast.packedGroup 6 0x11e40ce4cf382a21692678c291051e1faa677c415079e31e23fbc2930fed33b60e0804108f606720c9c039032533ae0aa841502bd31de1e38c7699d3123c673c60d0bed092e1e085a70b5211ec12581a082e705cc1574ab1846608ac5584ce5947a08cc52f4ce387be13ee214839e859b13ec1668344865b0af419642c387da043c5bf82c3074930ee1e7835508611a9607b808900250ea61e7843685db0d6c27982ed0b3a0eac1d7843118760cea176c6a50d4e18dc5bd833b075210c2161c55d026215dc0a68029805211a417682c299c300b4053491f84b6247a66fc6790cbd337606a80e1068d0456003800f0229091612288769993172c3324c8f8136025437e4ba7991e17a2569c0950e0920662148819073d2b3e2ee815c95832c1c0b1486b9572282c0f78ac084e321ac5698acf04fe2edc46f8271107121ae569827f176e21ac5698acf19922e9c1dc83c1176e0abc66e81c7029e09cc3ab4cdd8452297a264c08f09921396272840a95a72b4c66dc27f10d9336626481d680c3019c030801295a70974567cbc111292aee0e381849487290c5678ad303be2aea567c1e303ce2ac2564c0110231290e5678ac903da2aaa508c235046e290a503ccd9140e077c5084cc9976e09fc6648a8c99b307940f08ab0963711bc0c343f5805604620b2c41d013605920b3c47b163505760ae83f502cd335e1e8843299ab01940774cd3882210c2668c29b0161333e0528a0095df196c31585dd082a2bba1a1c52d0686149a57cc031074d153e094854f07a20a4c57c8c7998f210ca5abc3db16ad33361fb833a8c5f0bf427983170c5e1672665c20113e9332611085330a6216a2058c13301612c3631b83b4816302c409bc13302f605e409b8b0c975b2eb42d64cc7810202fa662c3bb077e0bd2661c32d080a2f0a639cc7315e10b3e16780b7068d2ab60f68aac85e701b41794cc18aaa093a099c157026605da65fc39101dd32f600881d89977196c3304cb9820628f25ffc4050b551a261b082fd05921a22286c36105fa14345ff4caf884632ba65bc381087d30b6616843d196b0ee41dd8b82985b100c200829b185a32ce14d85a8992b108c64a438f87c60e3c2204cb1820228f25f5c15517d532be1c4843e871b0f8c1c64cad85662a52655c2c901852c861648b2089d3114c2744ca984022a12653c4d70b250bce256839105e532961dd843c99470a4c3e74ca187e610ca645cc8b0861327e237818c993b02e40ba4c9b85660e7264cc00903b1325e1bf843e95f30fd41f98af8992b0e1c21f4c9386e210d262ac41518a932460988494991f17740b14c8d8aba2da2645c6870cb12d4e24b8572823717745a941178236002c08b4bf58ab22fd42d44c8988f20682643c41915e6196c2ee8c5481d30e2c0744c8587ca2e6a641c3c917fd32060808419052601ea63fc3e50b6d31f601680a098f7119c2b94b3f820210640aa8b3f0cc131e65ae865898ef103c2184c7589fa0d12639cb7315e531c62378c35805a063219fc0ad186a0cfa637c0ad02d1140628084ff08a931b61d1839f0b32043423682c28177056405d817497ab05545ea4c6b8bb60582634c15502d50b4616883c28c5f18bc3534c5d8c4e191c171811d18b9319e0948b990aaa191c3514c658bb620bc3188c37986e05a2631cb7b08653186097807498bf02040504c5d8096053a62dc131029d31665b6810889bb13742c5859898af0fdc18b4c5582aa0582629c4e3071614b2017c02f058131461e0814a989f0b243464c4d87da312e2558578972b103c1e3835f05662e52199c4ab0ae50b16162846d06653126336848c988f01a40a34c458ab2169a621c069029d2f461db8bd0988315545c94c3f87da053261ec3c1029d30ee31b865e987304b40a74c3787620cf261ac3f902d130ce26084e886930ef41a44c31853a05da5a8c2b3082e2d441ce4c2f805e0b0a322c1230aaa1914353859c985b0f040bb4c2b859202b45f9862705c530a631382e085cb0f5c1d382b10ade0b92613c317184b18b42f04c2387f20c4a610c02b0141086e2b0821b0a69307e1fb859c983b0fec2cf4b5d905e2d8c5ae8bd498370fe418c4c198afe305e2a6859c982b00940394c138022044a283c08b0a0d2fce2f5863517e530462a6859e981f15341274c0d891a19443374c0b80520b02604c081014d301e1f28440826b04ec09a4c05823e05540b44c03882a10cc0aa8659105e05a2600c06d07d212bc1be4bff85660e74188862d0c7d2e561ce84930cb610c231dc417056618ec1ce4b6585922d925c9c57f0b3d2c8632186388ca711ec0d0417d851605f2002c0050ca51f1e23482c28a1b143419d47c589060b9234fc03508e20632349c5870b4d1a3617e833a8cc717743314111873e0e8c08882c28d1700cc161431d863a102a344c4f3067519ee23482be8743009401483a08cef03ec1d24135826a004a339c35109a20c4419d86310c5119ae24b8b9482130f84084466989821f12333c3ed0b6d16ce11685b28cc7107c5c9465788c22c8232ac1ab0f8d193e331864e8c8b198c32245e38cc6178a328c68d0ca1186e346861a8c5b19ec31645c98cf61722323c6890c8d1926349864881eb1a4c07a462b8d2618aa2fdc6930bf5193634f864c8c1b183433946218c1a18822e1c6570b8516fe32b85be8ba3)) (q (ReplayFast.packedGroup 6 0x2f4a630c469096d1a4606d815702e918ce14b813917f6055c6e18d3507722c5412884510449151e268841f0afe1a243488632877f0e041df414b829631840a342f981e60e6c297810505f2151a2e8c1050ba20ae207bc0f702b5269620e841f1349372e2ee865b0869372603581469b8f33240674193898a17fc0c98445042d37161f68dc3829e052c01f80250d49062e013846b0315052662380690d060732086c3e1021a05226e0c4290b310ec622c847505ba143c24742e388ba195415a861b0be904fe1eb83b1027e0b8a5cec3e117391a1e2bf829102aa17b415583b30d0d0b4623e82d08997132c0eb4dbf81fe01ea61bc631105e30da208c41106ce10d221dc0f702250efe05c843b07fe100c1a383bf02e936f6096817a9b77005c22c830f1b730b6c15a4db7851a04a40aa85ec9b6b0e4c6034bbd977a055c6854c4d8ab2313257ecafd0b5136ce07d814105c936c60528ba4827704ec12844a5820201ea0b7c29102dd126e252849b170105be5b1882f02dd0cfe318882f067d36be20984349b5b347467844ad872212b264dc3c9193531761ea8c5c98db10a46364d0f8826343a312c34d0c4914361a8850c86930d242d64dab87be2e6a6d4c4131b35369e2a089549b4b02b445f4d5d9aba19926d1cb5d1b452c0624f857682df05b40b783fb16010ea61b683a8994312a42b94b8589c214b2343c6870c1d168e4178b630b42168c1fd8d048c270a443078613170a2d8c5bd8ca11601121e2438d0c9b47196421a4b7396e610d26afcd5f031924462bf859290ab244413288549b430f7c5bf47c585661f126cfc4d7062d367658588889b372c142c945d18ba218726ccc4d30b250e861b683a08683186c337433f815a0cfc1d883408a33080428c4c758aca0a642d64c37815a30da61dc2ff06ee31d25d4c42b175130a61aa8c29187505c62418d0c82a305440b84d9787c2316a61ec3b918793656048815c9b27040462a4d7b812235ea6c8caeb014d363e1d183a707ba2c4a2afc55f0b513636005844d0449362e14888d89b1307fc1554d8386d6360a6c3c36b086d36160e781cd094606326c1c65907512eae2418baa9b0309dc41a4c6398c6184a6bfc031030934ce69987869afb0a444424bd797ae0e8a6bdc0e501de02ac1a5833c9af30a3443b4d1d852234726bbc15502d935d615d87869ae7161c5e14d6f809635ba6b8cb8712150b86164834d05c132460358c909adf03ec0a34c259a6e35a461283f29a6f107c6b744ad877a0ee42568d369adf135c6b48bb99772164a6b6c44f09cd253e6b6836b06aa253a6b6c93306b624e26b5c2991a4d34f634c8b7b085d1c7e08f81290efd0cbe38f871305661c62162c2c5065d19f669e86e080cf019c085814687130e242764447888e19f26b4c41d0136058a460c8c1015a1b826b0cd61112d35961c583309ac335846b28d529acf14ec4ab4d659a962fb46b1c53b111d358613188769abf0af41d34a9d8ade2a72613c3e7184d357630a82aa9ab7043c5934d5989ae026c4ff4d5783fa0aaa68ac09502c50c4668a83108bdb17b40b54c97992e13f41bf83ff08020d141de85a69aab134420f809706d2058c62bc5e10bca18b434d8c569aa709e43ac4c4f869a313a6a8c3d11a9d30a6614865c9a9f104c2194d4d851a220a6a5c2a90505352620d859307ee0c426a3c6790d2d319605682fd18ca058a613c3930881233604b8c2717bd22ee46684fd1175351610288cc9a870a7c2d44b0b826201bc5854ca78836329a6a0c4d513fd34fe5f7831885e3112428142cb87c60b2c1bd82f09a7b081446b44b188ce12c269dc2fd00b934e6148828d12452fae0ff88cc96830a442bf859f0d4e2d045f54d3780da0bda69ac255049a15841124cbf80d632fa586c68905922c32699c2b30f1134c602789d487fb0bf4164864707f934be0188c9e9a5b03e41124b2787b62c9a274c44d09d10c6e26a8a9e862b0c541f8831a8f8f0ba43e343bb87720eec1284d2587760ee4692825293a7274c23c8a9a965b0a6459649d3947605044e94ad983f62b62695c11f18dd34a62b285ac88db11b41d34cd3869e334a693c20d055d34960ca80129a471a3c5b18b989a4323f402786ec866f0ee419b4d1f817205e21d0c04f05c905261d081489a3b0a344834cf199e2202262bc59307e70fcc62b4d1b89aa135c4b04d198896113c25b4c5187723142684c1311a12053a02ec4170c91016e0878c468003016c000805c9a2f04c46214ca582f205ec2018ca488770e0421d83b707760d1c20381749937105c64d4d158562341a689c41518f12f7e20e8bde96a30f245a847f7851e1fda688c57f16c1092e022824a99c302146704abb804e2aea045c08b03a930c609c8c308caf007432b4c878206321a687c57f05222d32686c42f06d6197c33c85188abf158c2af8b8109ee16aa19dc35505920cea339c2fd083619ca685c12d029e2db402f4d098772094a317c3510c5d341e1ed8421073d33160e38188892b331424a4d05876605aa681c40f158231da680c3ed173518ee0e48cfa8a1b0b2420e83d7056604041ce863b0c7218c42864cff84021456269851499fb001c00480c499f711ac0168188843314bc10c447988d6072c0138188833f071423c8041033d21e6148829310f133e6012807499ef01040cc4cf58082) (ReplayFast.packedGroup 6 0x150c33f84428007187430f85b50ce2150c269844280030004539846103120b4c6628a5500da000c0c281870062009c2358a311392125453b8237037205043a0406d83460004539846103120b4c6628a55099e000c0368603157606ec53b89c914c215bc23a83410922116c4f9866f146200b42a2406d998a29540008a7308c2062416980030346133c6f48a6f1bc200b461a846b14ee14442b784430cde186c0db8a31056e2724036806f1bd60aec08b41b7804216ea001c327047e0084518400183120b4c6628a5508e200d42f8818d0346089c00089c908f22a4c0de8a7714de298422c851108ea123c336823b098a17fc538852f000500066628a55006a11c42f881a303120b4c26781b714c206ec0df8de914de29dc6f085110ade110c3418671146216fc00c8141000106de6628a55006a11c40c682270be2068c0c482d3007206dc5188019028201642de8457047629c222bc0f31ba106de6628a5508e21a0a0c4ccc514aa195c4e481b70312068c0e481bb14ee298422b8a7308e21a0c01a8471031a15bc5188141047629c40798dfa88af06dc6628a550312072453b81bb14c211d432b84590346272416d801b05620c9c2e9856f0062115c24889f30cde151630d82b6864f08fc2a28a30831306dc32b89c9198a29542f88a7308c2006c2bd8a7708d6180c67d818913e600c41878a31064e2c622bdccc514aa15ec2eac031047e06122bdc6571392331452a85f114e60b6c00d8461146215ec4f98dbb064e174e51889c9028e050411b876c864f0e6c193457b8be229cc230802d030a15161cd85bb064f08ec2d98a70836f195c4e48cc514aa133c6f48a6f1bc200b41938cfb0be2061453b8a73047e0b6c0db8a31028e05043a34327998a29542678de91bc200b4537845f0cae27240d183270d0608fc235847114ee29cc16d8511056e187c338856f08850ade00d82db056e36e41cc83030232004459543278346331452a84cf1bd23784016845f0cae27245188019145229cc58985d3064e0e646af8227047629c4079852f028204142e785d51ba215ec5308545037e37ca514c0190346331452a84cf1bd23784016845f073628a431085c1028216cc0008a7105b608ec53b846b186928a600c8cc514aa133c6f48de1005a117c2dd8b1905b6135c53b846b031a089c11d814105f229c232bccc514aa133c013847914ee116432b8de914de37842888a75034606f453084750ade123433684c5162228a46fbc0d318bd29d60138de91bc211e453b85f1030a29cc113823b047e29c4518852f00420e6c2b785b31bb22c6416b830314ea037c6f54657998a295423c8a7708b2009c55d8a93038e11c45398df713e608ec11f86569bef03746fb4dfb848606026fcc00d014137de10b80a09beb0c0c15a4ce78606029210cc0f30431076e04081da800301640008037018e317c5144cc583ce29ea306c61b0c1a0ad426a848e8caf28c4538839b003a16cc32b4a93804e331222bc683047e115c2378a929537339c24846b3813602543594a938c06005c0188df5030a068c0dd834103d22a6c5498df714d611d401c84910cde19c430d85bf056a026402b434194f229dc5398a611b760b6c23a83409be302546f84df795360b6c5494df59bee1a0c235846f1be937de0f4868308d637ca6fac56f153537ce2b78a769be3026c38b4def9bde27cc0ef89ee9bdf07ac0f08a549bdb02945008a8503c229ea6f5cde9014a37826f4cde903de07a45374de994f207845414de193ea27fc0f189f295f701a457d4d7b8be20e922d1c2910b45070e0e185729607378464d4af9806a2be2308c56504a9183e16482fd1af62c0a2cfc20900d203921d9c1550bda0aac1d9860f0c222d8c2ee8bc90b3d379e2c4821a983f307c19d4c65882a02540fe8c649bcb04041ce4de3852217ba090c0370242050a6f0c6390c62313a5f7cbef0b25371e6b483fb194d2ffe07d8da086932ffc1a44d0f883204040af4bdd8ab22c8a172c2e501f6050c2b7813e82db055468740c9883e0a440aa86870d22032411b8b3702d92ef61f68bbc8d23055414881630bb620bc5b18c6907662e4a272c57317b2120427241f983f22f7202fc12d16da1a4402f4c659b8e10d21a9c155012e0d4c6324ddf80d205326e2c3e90af10bde1f482f68bcf04b42f34db988ba36e20c0c22d03012d461118533081513966288c3d01f6012c5a844c7811e131c2724da79b4e25926e1cd790f9d36f66de8a56955307a45544d6d889235b26deca6f03ca27d2325c5e50c952bf61f38d168d1b132c66c85a68c0707245c6433f8532159457e8b3a84fb0d7419f418184fa180c0c0445b8032116c16d839b056e0d061a08490875f18c45b1868d075e16726ccc3d3049d318e20f8d9897f32d0c5fc8025023130be1dc8dc2983b37140bd4c0f87a2303a309cc630555111e13684470a89179e1f38dbd1b8605da1d5c60f0c26179c5b183ab183930a61e782c9185111b62ac85ac87bb11b41d383a306520f74617468188c61a026eec30b05b20ad26edc3e708811a061cd85bb0d0215226ecc39b0b761a042a24dd781c202926eac5230c11374e4f182f913ed1196050808302e9085e006800900e901c6006800900e106062978216803f119411c801f0301374612181929b9f2a441568a849b9b0a4403d4bd3841a))) (q (q (ReplayFast.packedGroup 6 0xe046ed419389820bc4619419187ae013c615418f88322eea0c4c41d012e05545d38af48303011c168416b818e36c20a5c4ed164e341c23480330f8e0ba41c384b4828b055462a8b3502d504de5838bde820b055402ccbd500b217a2079c25301e3071467a40e38bae050a00ac42919c62ddc2b98b3108d200cc2ad8557087611542c5801481bb11442b3822504a1035621483df17ed028e2508b8480ff0a6412a40738ab20fa424d857880db00ac2f940598bba2f7a02ac2b30c4900ee01982c08073107c6df403787222f4a01ac17b02f20f042048cb280432be40c2401b8832129200cc41d06a5005626185988007119c28d84e68003331452f8003152a00040f18cc5150a00d4238818d047617c40d1868303d22a4c0e481bb002a008400d89bd13fa278c4fb801913e1008654b8a8713be28dc5338019848615bc0a080f3030100562f881bb039211c45498035031a08ec11381a30d0612fc00a8a39151227445348141003203cc22f84570072090c33a85bd0b9e01540c08059020a0dbc1b1853b09b100562f881bb08e22a4c01a818d0476089c0d186830a1e00541a0856f145e299416e84430cda17fc10c40158a1e11640d18475002a27342b7806d1891005600a83b08037038418f80a4802b19b426286548007331452f80150036000c230800103d2078c01b8a8113fa00b40108683047e113458b81a3037629a46968a89045a090c01d811716d6044c1cc830301e20ae40c98618807729a45448243045a012c15884951a12238416c8a9701c2029405083230022010408c40218036012c1588a39028e050411b839b00762a2411d8a9d004100ee1cd8461007500de00a801b08c200040f481e3099e11ac34180731bc2278c3018141044e08ec4fb839b1ba603cc01b407388d61a0c00d846119f630d40e48227047628cc53e8141073600ee07982f9006f135c2e84015800600040f481e3091600544e589bd0c76274200ac479150227f455d80dd047e08ec51c807f1511000e23082b1000207a425f81e3198a000c16982db05ae00540518a5713de271452d8037005602940508c5f064600340088217144a01cc0d183410076051423a81910bea19441cf852f023208f452c40a3806208fc05189f5139629fc06f80a501420c8c006801100e604640a2839e814708fc0188abb137a273c01b80a501420c8c0088119022601061f0839e802b000c16d82d3000207a40f18cc5002a28b44e189e31466071c0138abb01ba01e403a814b04763144020812f07da28d42b78a2f04a606a4121884080db13140d1834108ea090c0c74015998a297c00182d705b61184158800103d2078c2678015073601b44fa89cb14fe2c5c06f856f046e068c0de8deb14c60c0c23a8b190c3a187c2da86710a92134c246406d89022aec4de80370ade08dc036857311ed01b61d38427014900863b985b90edd00561cd823b044e008400182d705b60b4c230800103d2005403689bd13f627dc0e380e30b6601e415c813d09ae374a036c56f073600b401b807f139a071c03a8079029601040978b7507c201b4532407f8736008423085b319ce0ae201bc0dd01c2273a00ac39b0042000c16b82db08c200040f481e3099e27d44e58a7f14fa037c2d98deb06060ae2001c00103d2078c66280150006295c4fa8b17044e08fc03f8a3280070054000848b03d2000c05181851576061c00389bd0892067401b89f08147089c11f807f13c5000e0168b17044e08fc11d80a301ba000a051c2270902083c1568a9d0ae6317c05286df114e028c09b83731b4a1f6a001c56f0312270c51a852f0005028e511807f8ade062201bc1ab036d0056230800103d233140d18037002a006c03f834108ea03544f789c501ba317c0518a2481ab01fc1a08475034611840f481e3038e06fc051cb110ade2a6a03fc1a308c207a40f18a57139606f40ed8a630ade11d454d8b10806f00040f481e3198a028c2228475006e295c4fa8a63005a06f44e58003044e08dc1168c35146629f422680f90446092408c811307c2053a01bc0a308ea111400081e9198a0c9c1a08037037627c40168003044e08dc1168c35145e299422680f9044604646cb8112806f331400081e303d2028c06a8475068200dc03f8445034611844f781b9056a37741818dd714b506e630c86210b6217040788059027a0504516802b0226089c00140d581aa297c23a81bb13e206e451340d588ea111452b89f51456076c531802d0102010c0df8003046e08b45198a7d01f2004a051c1a308c200040f481e3198a0b8c0518a5713ea076c01681bf0ade116c2488a330cde08fc2a240a385c60adc0d18461000207a424581bb0ade27c45138491005a020406a866f0146186c6fa448b998a297a171c1a305c6118400081e9198a2c44245866f0ce2186c2df82b50606123c1a0803700ae031c28881bb014a27ba288c0a513e1123e00081e31509122e0d184610ade12421a0c327138e06ec4e243278382071c52942e388c217d430685f6856f068c0db800103d2078c66281bf03b6071c4f78a250046037462f41db94ae27d451580271bed06fe4e289cb137a27040dcc02d03b506de23a82db00361184171865509aa33a20c4c02108c206dc3408dd90c3e134c2228671091501b60d48860800715bc230801b0372000c15a84d709aa) (ReplayFast.packedGroup 6 0x40c32d85dd178d0d866b7836083cb0c3455b8acd03ca28520c0c18104a516e615682708b6b37a46f045b39a0e1a2c59345ad86fe301a2d1cb091935163652f8a0103ca29ea259c00113fe29e40f28a5c839311ac0e484b28a9311bc3414545882a372c0ae431787f20fec5f783168a870a6c68f432d880a1004196453d84e6233a27bc36b1b6513662c6858f09ee2eb2217cc5f000e331a1dac5451975096e0048c12848b096c122889284b7150c436825b0a7a225212dc25b0b1a15641ef8b450af1096e43685430a82223a122c86d04b631fc44882450a86321c12d81550cce156420f8073166224d43c483b5085d09162c3828304b6163420484d9053611b46188035152208840b38a8d048a29b226cc54304b6150459987fe874734f43fc425b8a86152412d892b0a7a239a12dc86d0a86096c29e895b0a822d5c4aa425b88120e8c29e878f01fe198432d85dd18aa096c4028c3112050e8e2c3840908020e241d1841f0afa164c29e8da709a220141f0894702aa151415d865b085e24ea1d1c6990bc614f44028c8718aa255407d83a2867f0cfc63a439f88d20e7a19fc4d9067e2cec15780f90b3b33b40a3457b877a16b2022c47d008915262c38d4a87470f841d14545883e10042ee8bd68a87161c44b452f852234145c9451b8a4a15e2186c30d03d607bc0f08aae861b0c3450481df141d0c360f181ed14050c2e1858ae7061a2882185c30b061e2872288cd450db910de6d484368a1f37bc6de44b582023732067c201019d0eae14883aa86c30d8425a4505883e244201ac29b006913660988610898b0f346f244c18aca1a32001c4c10005130e20a89a4897f16446b044b587961f12252c3e118d912862138d5e8937106c6cf4495882e320a023c3cf1b0d01160d08045008d124654281b30922067c4ea4491950a069c536448f883a123c1fc83f717722f7a247c41d012e0c5c466862d07f61a5c2c9448d82aa34520d8c02318bd06a60d881a5034e06a455a41b1891a06b40d88ac2891b2a8c0da8aa4891710ac1434475830e06142258c9882f3022c0bc4471845a27aa0bcc17902b20752233c1391a6911865478a8b048a29aa22ec3ed1871042608c8013025e042222dc13107c2310a22cc425087d115e1dc8692819f025406742d18c6a1a8c1684455852615546798bd4864f0f3c6278631064d111622e8c0c888713cc2aa859c887713cc60f44078cb6040456743c58afe366a1dac6630cb50ec620a8bba87130a6c5fd4387825a2eba1b9c1e114010d5604a8ac086a71424293434d8536349a1a0c22d14210c9e32c8cd2829f13cc0a743238ab2350a18ac3e5172d0ad61478cc083970f8415a418b8396062a189c3cf17d1064608f819083a70a542fc81d2829f0b2415986728173053c44980b9055a32a436a421985fa193410c41bf852e21dc14d88990aaa053c44980b90daa0a2c5ab888f037e2cf4220843d112e0d2c20684230afe2e4c44586a109a2025c315862f062a2234159837b111106fe1f383e506461d620a7c0b9052e06fc1c686d510ee22240a78759009e0c4c1f2832384d22252189cc9511162d5c4478417071a222415983c908820dfc04b86251119053e64a888b16ae223c20b838d11120acc1e4812d1bb60f9c1bf814f012e2234025862485bb18b418941bf837e224444a829b113202e414586d5082a335c32c865b16c6177460883fb1a2909660878bb2837f224405c82ad0daa10540df889701aa09fc447886d020602540ae85dd0cb62e2c6508888837f02e436a829710ee0a6c44c8555051636646208a850eb21a843538b4f0bba2dec07d815d019a36ba05cc259112202e414b829b077e0b741918327024606fc46c88d5117a15545ac88c7071e32bc1e68101114a22cc5908c9a837f08346da8393071a325446d88bf16ae110445388b50aaa23241e281be864f21fc6da8880864702e414b831f84d221da16ec29710ee0efc16e80b905360a2c134831f071e222218fc12307ae0c7c08083231186143465788b88647155462086a10d46124c3238c9b059232bc456431f863e223c5ac8389117e151c45a431f91b62d6446542dd8172096414d82dd11a623741df8b3d17ce230c1f183db11b232bc45588cb0a1a22e20dfc34d0592105c15985cd0c860ed431586230c6e06fa16ec2590536224444b83bf17ce2234282889309e62a8205cc0b90eb1096605c875905ba096417cc25b10d90b7612c80b905360a2c13f88970eb20b7444c42e38516330216ec3d31981096614b887681730a5c43b825901720b8c14582dd081e0f1c17c8555191615fc13f889685f30a6c12c82f905c6236c29d827f11b90b7616e889085f32ef412cc29705f20b6443b886d04b220d217cc2e305e3225429f886c85c7223c170c12d18b10b7609683e7029e017c6ed40b985ba04b45d780b911120d5444640b9869604b405c8175080e055c1a383b71a150b76448834b1bb50b6e0d68ac483a3073464481d085b304b457d42d789e60eba168c2c906ae13cc6668c168487157412142c18012063209bc13708210ae604b8411056f2c1c0ae42b5821e0e92128c5a316bd00ce01987c68493043c6d0424387ca312a111c3af0d1d0866314831683b7045c51e41c5814a27e20dfc2e10096183a0dec3d7172106e601d8c0b028d06de2118bca8357)) (q (ReplayFast.packedGroup 6 0x8b411a8abc801f0834004827f002234bc26d800f0b2a12942f181d91656143a008c20d001209fc623802509c6165c2ca8b1b002201b40318d9103ce336a008c02509b60024106827f006202a40088c4704fe2c6c66d8037188e2c6c053805f03be08e4526405f96362962018c0250012311c13f8b1b19b600c41a04037846208bc5164031804a0024623820d04fe2c6c23d850e804b0024623820d04fe00c4293802508fe11d40f54025841a0094004827f188e17d401b4031804a0024623820d04fe2e34018806d006f051c06f81e48063083400480250a3e0abc0a38c5100be03ca012c009188e003c106852d00ca035c01b8025096e113413f8b8d028e314407880310262094c112807703c900c65c68221006100de13f8b8d168604ac018c19719b500962158c611985003e004820d197e003c13f8391014630d404784e308c9003e01b80098062336c004827f001e08340128117018a2dac1c584e31786019419680b6818b2de41168a06804b336c004827f004a003c10681ed00220d02018c009041a0094287803109c6009466d827f001e2dac03b821f0c05029e5558239149100c6004827f004a003c10681e5001a290c008c221043e1624008800b1786029a006c22d19b5002613f8025041a00340048b1b0b69002613f869f05e600340078be7004a083407b80070012009c01880ef01ca0e0c2da8521039e15cc30683ef018a06840b9847c81ef09fc0068025041a327c2da400d84fe003c106802d162e30d4638846b0a4e14b462980df014e00343298d8481e71a4c153408b81e6022c0cf81a505b503ce55c81b3034e275c0cf8aa6811706bc0d689d8804b09fc007847b011e083466c808b01e60094670852703160392079c27f0466336a076c7470e960c9c3a4408f841a0e2c271808f0a5211fc5d440d78a52141c23f80ea816734cc3c240658a5211dc2964023813622c2007cbb7041a09fc007802304960094059806508f2063429685270892112c1c185088167009407680e5070630d4224844b08d60d4a012cc71033a327a011c0251a4e083413f800f052e336c05985970b2a138c26d8b2901ae2dac1a082470046073206bc0eb03ce0e0c12d80f70602102a059ccdb04fe02cc5fe823281670094106827f03ca02045b58c530946126405b408199ca336a012c20d04fe003c66d802501da03941c58b6b19c901de008800b014d00961068cdb00ee09fc23284e30a1e2dac011c5970b2a138c0f38aeb0046029a007cd27052e009467e81950116083466d8081018a003c08980f303ca035c059852881e7165c2ca84e31812079a040c08104b607b2059cd27052e009467e819501162edc10680f303ca035c05940f389c6113a059c52d03ca11dc604850909162e3a012cd27032a022c106802509be1192012c383004a02cc60482ff059a162c5e140b782ce045a059c025041a336c05980b70706349c0ca808b03ca03bc2cb859509c608740f38d2d026a185c334856701e614aa0f3c4c703c900961068cdb1a4e065404581e701a600940f6c1e50b2e165426341e7841a349c0ca838319b603bc015c02b19c9065e1148a43046a08ac0f64195852e2edc106827f0a6a06541c18197186a33540c6419788d611bc1a1419599fa063464f846b0a6a149c29680db039e06540cb80c503ce142229acb1b171a061c29383430892112c284444f9812143a10ec5610026087429a424b962e06140cec02701c901de34281d5011603ac072800d00120e4403b41678b1637020a4c1d503ae0034008844f08a60674112824c80db0834648808b1652336434281d70a4e167c6808d18808b2edc2c3827f188e01a40a48c3d04961a4c02281670ca60f84036859e810b0214009461187c213ea2f9cd3504aa03e462845d18ba217ca2fac1850baa018a1ddc3bb16fd119600085f508ca2a0a2fac00114f111960ef8a5c861b1a140f5c1eb0bea295a0d8c023036211920f2c30d03c902360ea808b011a05d2307c4790ae513ee34f84fa8c1b10a41d34603846e08b452441e383c607840f48a4e83c727a40f189ec8583075c0ea81e788960b020f2c1e503ce07c455441e7940a079c50645f38be62aca2fcc4e3014907b60f681e3148917de69680f90a6637041fa42338682045c12d842903ba2c3c2cc42298bee08cc1148a4c8bef2ac452040a18022002c05045f595b607c450b45f395ae079c56545e380122b222ebc0851655131e11a82371482279426381e1147d174e23586828ba3174455f81df15a117460f18aac8b9f3404095447b8442087c2298cbc83db292c52381ed147d07ae0fa886b03da07ac51044578ab237120acc457167904ee126847b027501c601f80c1017e05645fd80708b4b219424188588a631a642f1815c8277066c0ce856502750376099813902f6119c06e8b148a5f156412285a880c7018c0a343eb883e1a1c1f586910bd22d540f7850487d70554297437d825a30745fd4347970e218a191c245064507461f5837c829301a41048149039a11ac0e74151868a0d1c27780ab02a21692097c88317822212095c2210a622f6208ccafd07ce01a46218209188e04bc09581d100622d5c11f81188b9b0da426883168b8302e469341f9812a07e2030c061028d05f620a8d151aae31940a9817c8b7f340443b417d815605f22ddc36718ee) (ReplayFast.packedGroup 6 0x1742069c0d907da2e6c15482a10ae6034c09a80a5064e286404d86d881b30fb45cd85730dc6034e09682a9187211e4150808d02f6034c06c850e82eb04740028241025a2f2c2018175071a36d41f68b4f1872094601f833319f1090608e829d1122225c579865916c634442df4229862613d42228c28824f10945fb411d800a04746da8127190a07b619982310ef1049e64280051942001418a812683cb168c0ae4127800a0ccc0808261024e079404b815d0bbe18f464d82751075079613a86c8824f09d441e411d800a04740938758816710641cc878701661e141af8d690136308a0c0caf30cb6177432c8b6301ee1de43c38b6107f635a2093c41902022244579865b0bba124c26282b1024e0404579865b0bba057404d888a824f10ac2718127178505be0ab82a902e60a020abc261120d03de5e18589085603da011c1390aba04040b98b690046177c31e8943193624da011c02302b904e61308900824f10146ca8334824b02446b2411d8eb200ec00288991122047444b841915e6196c24984c5056217740808b55078e14141d8815d061e054c0928139024e07bc3094127851605da092c091099e23fc6b2809505e50476120833f03da098468886a716f62bcc3c540f184c2097c3a9400583ca224c07880050076047409282290f9d049643987d717d60b6a08ec87511a6321c3ef40f1800a0474096839911222bcc32d86650bba185409280f105d90496436825710ed03c609683ed1a1606040ab8c9c800b047401d889106020aa41528af30cb6124c2ee8659105e0f1c20c88990622157409880f101f61f3c1ce8ceb02aa0a445a6825102de31a4231801d00fa16142c184f1024e049400243118f9e31e443b4301823a04b44488af30cca185432d85dd177a0bb636a837102f904763ac811d11222cfc3e7411d8eb20bb408e8891083204e408083430da9047601d83110eb20bb4376811d11210bb601d80bb06222264448887708322bcc32d8493098a0ac42ee8101179205840ae827507f2024441a82ed164a22344448301172a222a1a1cc930cb6177402f81610516054c0bb434188561372188c24100760984188433f84c21e4a08ecaf30cba176432d85dd078e031c1028419062209843098101076209d41458153107204740bb432d95ee241a193c28f0dd90c463c5877915e6199430a8793051e3622180c42b16f90bf61f28574823b04741e0814316463482179c6af04c21bb216dc29102060eca166c0950a62318a15ac6f317e21b0214fc7c904be1fca0c0c12d07da15745de8b4317f20e1c07c818083db07b43c8429d80762262141c93f172a252a13ecb491935030e2aa8bd50252030a129c2610e79092e39d873f0e7a0ad4397424787720f046ef423d82aa201201dc03b112908e60ae81010f1d08ce13582570f7100ee3338c7f007503b613a87b8807700ec1198399022e0aa46588245188a13f4277855916d21d541358283066635cc076874c845f08bc3be4233807608cc11c8573092e127c5a28b81043508e6154829f17e908ce01d8233053a2fd2119c03b066608c43bc8275107108c6130825f0e8508be12f874c8457097c12b88368077199c01d4229990e21b2110cc550f9d07e62018174807731fc3ac803b03f222440808399147a2cfc08a85b707d21af460a8d310ff1087613e8c6a83f3065405e41ed84c224120f3c94f12b2253c49b894f06ae253201dc03b03cb2d2c05dc2a9050900ee01d8759017602f6130887681771d6444886610cb617741d88153186102d613087ea80cf1df412b8770807700ec3ac80b500ce0f945c487d280cf02d43eb86610cb6177403340b5967e31fc448403b8eb202d45e0828b003604045e0830305520e6451e829f17360fa401d8a9505661fe205ac0b50f9e1d640aa8419020205842ef863d193609d463f884917ba24da05ac3c71742196c2ee80b506ca1f646c98762816b0f1c5d0865b0bba02d439587d901761f7205ac3c71742196c5aa862b0bba364c3b180b50ecd02ee08084d1179210da05ac4d118aa0e6c6a440678eb2364c3e74013817602f400940499a2e0edc623806902622db40338107016234940098247016a01220e7c36f05a2189c0c5c3d9009e2d92031c10b00c501fe0988565053201fc59d8d29067e062c15741cd86f611020e1c4d106d2123a0dfcb550bba371a0d7c1bf194906b65f8887e83530254500417982f200020d2c4d90abd06866318d4719fd06765aa8c62832f132c622414d98f6139a078c3ed0aee05340788254832b30c42048be2819b033421a418d882a324a037c06f028d017e02f8c92831708f42ce41738856379c07b416789de13e428b413588562fda07bc66b0ae503ce1b681f881bf196c5d040d782c2054c5b840c5813a2f8205bcd1501530fec63140a7812a0572051c139052e157412a817b03860aba047c1fb1a1901b60bb83c10a360aba032c4d3153d017e1028d5c808b15fc13c841307a6353c12786590cb615442a98b6316aa1684488845f097a111a01bc5a510cd00c6279857f0836134417e83af0c520c42008c4d515b1003e04581a8801b01dc1fa40098012023c106801118a6174c271827f03ca17dc0068a4280130044106800f001211942eb81ea80130834004800f002209fc2e986830bea2ba4296852708920e0c0228508804b)))) (q (q (q (ReplayFast.packedGroup 6 0x55c6d5802280531984395402382ae02f40148b3301e2043c12484c30366083c011806b03a2241412f886919de21620e8c16d120e097c41a406b853e07443f5402380d612a45e880228437135c04d8d37194e0fe469f41d18fbe34442aa825f051e1a9c12787c116f60f3c21a87bf069e01ac25481d10f85083e59981b304922004261895d02aa083c49189190afe0fac34886a10d4e2d5428283090c9d083e0aa825f068d06ce08783df0366377a078c157017a00a4599800504ea083c0b0827d01e2086c11540f182da03c43c08d1d0bdd09f62568b3082c303b410d87b70efe33bc3d340ed82da03b40b0420f841e094e12987f2841f09f45998283041e1fd4022872e85072ccc678427d96662cc4256824b04fa09843f9427d96662cc4256824b07a6152c13e8261049e1fd2125c735079e092a13ecb331b5909d605e8157166602cc0e5c1cb0a962cc20e5c1cb02aa09d44918b410ef909d61308b870f6502ce059873a846708cc3e542439702350a120c27d110508e615483228463238c5f888fa845f23b412b887c834723e412b89208053352c0ab8145112210540ab80bd005236ac0d1818104361edc3da877f051e0eac6c4421b9bc617bc1468924830336ac0b6879302da10541ef866104c2196c0c085dd12362ffc62a41a39b5602d2014c89702ae02f444881a307be2f94118855900521d62073c435008e0d946ba87848053055420a83d3023e19842f783b51806196c145821b0b5e02ac2ee8c5502c603ec0488b7f074a11a4014850101ce0ba41ca41a38462068c3c6823905761d7c20a8365045e1de211cc77915ee20bc6c18784834735e42f7419f833e068c43f8af7105e097c32c874f17422f741e787a28347067c20a83df0eae068c3af8bff1671067e1ef83d304c2198443f865b0bba18ac5aa8c55033e03ec5bf887a84631f7439887d90cc2196c5aa862b0bba0f4c1ef819f0fa62ffc11040b5816a1cc20e5c7b104c2248209cc1390ec105165e281ca81bf31540a285dd075a037a117cb7315ed02f605e800516b2223a0fbc2a10bcd05be1cf857282970f941998571029615ca05ec1f7000a05bc1178891017a223c36a8ce3056204b41f682310aba0f0c2bb80d5058e12041738893082a0dc4649865d1112189c1e782de84632efc43b828f04ae105402f80d511dd02f6448888f1b560bcc05e8261051e105402f878d066608c2117c16f03ee00144478891045e1b541ef8275048108be4478239045e09066d58876845f0f7c11782428473223c11c824105861b4a120cdab048108e6447822f047109d613a827d84ae23ca13ac28f02ea330412b88eb079e0aec47440bd817a1de2121c2610f220984147817519821e1c1e782bb0f09090611c86f50d5a0c9c022423984c21aba117c12d039505d615c8175012e2bbc20841cb821e072c1248c3f005215ca114cbff134d080e04b85cd1aa907de00281f7111e0b843ac41f7800a223c6d580bc83db100c0a98bd683670f0459841818f02249443f866106ca196c2ee862b16aa06020d1c365086a196c2ee862b16aa1d9c0c0c4d10302164a0cfc36509a210dc0c0cd49179205d6158867682e72ccc447416f800a223c599889882c310543308433079e1ea20abc005111d054620c827c826b17745698238824f13cc5814005800a225207bc2fb01a70dfc0a8403b990e340446f402380d60e4417b40058046340401d800501a6008c07b81350552049c0ab8315194236d4151816f02e605842b982910732127c15f825f0dea2454101836305662b542928adc82e70a4434381b3034e15cc4ed819f158d05be00280d3004603dc09a812702ae05546da831502de0ccc367884300b221720b7c0f7000a034c011815706662fc441c412787da049a0abcd0102dd04d60118d01004603dc069800500760e6415482a31b5a05cc09a815702ea2f642b98b530aae12a424f8341057e060441c81f715be0e6c1d9418182aa2bdc2f485dd1ad2097c42341759b5a24140aa8c7312b9055e07b816d02ad05ce069800502df1fac199825f0f75058618a88b682af2fc443e40f7804600ec00280d301ee36d44048d01062a241c4a581890e1103de01d80d3004603dc6808dad12be0554639890681ef00ec069880881db1964417832c816709843f84023800a034c01d839901da2d2c01180f70aba2da43c58af30cb6177431580b302e6045c65c876a81ef03dc0118b4b03020ccc11740f7804605840aa8b4b12be15cc07b84a90f5e1ea41af809b1a05008e0b08b4b04da055c6f1802311d9055e0808b4b12be055c0b7855d16d20a0a0b0c73106660582076c1ed0aba0bf4076829d034605d43c541ed800a03b414e81ed0347106425a40ed81a61cc406980ed02c309d43dd40ed879a040401d800501a603b4404855d0a1610640d1824316d2200457986590cb6197431885dd09262d54313839d100e1fe4158853912222e540b0815d099e1fec1fc8091066235941bb86bd0ffa013c19d84bd045103b60698005066603b2115c77f04be1d42076c0ed041f098412f872881db03b439741fd82da378c3bf417582da1d9a08ec09703c9034e01d8005023a034c0ba41358666001206cc22b107e09ac47140d387da034c06382a90ae62e6c19981fd012a0a84107889901b20a3c43b40d99426029467d868509c6) (ReplayFast.packedGroup 6 0xe04097868f0c6209ca111c9850afe088a13cc41b1936125431e83f70d2a164a018c7a10f3e1e5c3cc803104f1049e4c4898312e625fc093897884472614457822312f509e63d0879f0f2e1e543cd814f0f31088e279822304c109de43c87f70fd90986268826084eb0b241e48c6684e725444a386891275015620b805484df0f9c61c4075895612a403a4007800e37e2016c02d0142044c250426d856e198202bc4cb0b55005e00b805684d700fc06d8074839b0f8c0e640c9825a0322131c81d056620b2130c41b122102ce3fc80b30d79097e26984d71359095e000846084a7001420e841f12f1091e6b8897883a3000451d40e987ce2d1a033c929125614ec4964015802a0a1c66d80e8802b019c09e80ff03b600545ab8dab0a7a019a00ac06701fe04f40ed8067048e04f4143801503a1092e10482ae84932d2c143424781fe04f45ab81da8487336c14342418206223a033c89100ce0a1c66d8bcd16ae223c08b8cb88473026c6a04233846a282a118c53f12c908be11787b509ae1eaa117c4d309aa1eb2114c0f907e9019e1148066845725c4159897684532f34144422189ae2882107c095199d08160aa80ad019e17142e38c370bba0fc468a40458136135c022831702c907fe59b8c0483fb0d8464d41f98e1e04744b941f58a8e24320e8c273123d013602686cd00a61c2a026c04f009a213a0e5c0fb020206ce6d0888e8347040408e419f8e4e0efc6da838f136a26ec286899a83232d8c22141898afe259a0bac3d702e9060e002889c8303001437c403186a200c20bec3d70afe0014279854705921914485417589e60b24322416b8a9a120c16882c918b9059e14b837c81d3001443740bd800a227a05dc005110d01be00288a080d300143e840678eb600160378004809314ec5ce888e800b02f4033865f0cf2196c2ee800500921d640b3815502d602ec0ba822101f6091c034828b1b860a445858899111205b42c385af1ae613bc44981ff175501a605e806900ce199430a8d89112501a605e816700ce196c2ee81550cb220bc6bb80ab082a058c048875902d605d403486650c2a0aac0fa80e882eb059c0aa80bd00ce196c2ee841502e7345436a40e981d205b66b4888a82d73604002416780921f3a0b0c183094611ca0abc0ad117501263ac80bd000a055c13b826302c21b5441a804910ed0586002826304ee019c33286150cb61774096883510ee02540be815d06da03ec6ce4157800a09bc4364139911e04de29d893c817b02f4448412f8afe318a06ac419083a22ba05ec0bd01a903c62ee80a681db2b840178a1c81cf04040a840d98a76033206ac897019a14ec00240cd96ae223a064c1f9179502f65e68d53000902d640c85b28167013c028874280f717546bd406f84f20012035c4190989019e5d1800480bf0f541724047860605aa022c41b18ad00e61ac8190806f107c2464023890a00da002c89502ae2d5c011800501aa055a002c023017a001401c8045111e2ddc07d8b3311221f3c0238d8b01bd011e5bb80fb07be15742bb841500be315406f85dd0522196c1358435008e0d94033885f0576216a033c4af1155017e5bb80fb00ce23d2022c0bd0046001401c888f045e01145bb80fb00be019e14880de80bf10545998b7701f6017c43f88e518aa177432d826b031a10d402388450dee0d6c48b8c011239017e20a8b7701f62ce201cc05f007205cc4478bbf00ce2ddc07d841500d617bc037807b167221fa03dc5ef177e1de45df841516ba1964073406f882a2ce43c0406b8b220a2c1468291025d019e3f58bbf04c21caa01cc039118a2efc09c4023800a008c02fcdab111d00e66d588c48047008c05e800500d6017c01c8067047201bc03d824102da2212037c06f04ae03b2037c6eb02da1ba201cc0670072068c03780f10462032415a406f989a0362033c0390fae223c05987eb00ce01bc1f682570fd20a3c0ba8cc10fca0f3c15d87e2816702cc35d406f989a08ca02fc005017a008c0358039008a02d4066841500de01ec43f8d7d00bd01be03780ed8dee05b437a40cd848a156420a83ed019a01ec43f805f040a324c1b8828b0cbe16bc33c8166819b1b4c037c41515ee095c12f8b39105e1b9c36380fb0cb201bc02386e4816b01ac05e8023008a21f42888db68167095c35c40458f9a095c3e54039911e01145998038808b223c0598b330fe601143fa40b384c2095c396407b882a055457b85e90bba058c4178659019a36da035c0bd0046001405a818100d6166c03d888f016610540fe816d1bc6368c35a816106ce0aec3d640b38b36072a03dc06b04a6011603d83df0b3602cc0768dad008903b62cd80b304961aa415d81750e6d01ee39c82610fdd01ae0cf888f00f6105403580ed124a1c9c59c818901f636844d740ed82aa03b415d81b304c21bdc09b891a83671adc09b87ae80d70f7c154806a80f72ccc4db87b3124634e4390841f031208a403d419f8faa2ccc3fa82610e7d01ae2ac806b0ae2090a05ac005016a06060a2888e816b008c00280b50302055438f867d1a9a17b20c0c88f02720604447819f027102d605e80b481e3248c12b88fa8047008c6a5406b87be2c02033c2570fcd00e601c806702da378c0fe82570ee9019e033877704ae1e02033c26104da239201ccd390346019c01c82308047)) (q (ReplayFast.packedGroup 6 0x17940b24069839e0e3401983e5167a00e405284eb00d2356437e406980660f9459e81cf0e0d01761178a2080b3346c5d24051806600bc1f282eb0806301c05c806c809b19ec2b9402f80662d2c017806e80630544088402f885a005401c8253000a00cc09c802f1ab607dc018804d1bb606ac1c7834b00a2016402e89830446260202ec155000a01a42bf80c30aaa04a4067897100ba25f2061c005121207d443f406992e6261c489897f079215540948b0c80b3053c409405192d625e4485880d115e09d44ba404d806604e401781f7006200e4129812301c60134061815502c6176c2f2882f0d362f54028404d800a205435f8203102500c66ad80391b6a3284018804d00d20164061405d87920ff202cc57f02aa0014066855502520a4c02c8bd504fa17a42f583c91a760174323870d05f60b1c06940cd800a1bbc484809700320acc1b1890d06fe03b2061c155000a1c3c02c8912809b094c002896b12f2242c40683c90afe15545ea812902aa0a4c06185e919560b1c32480f712e900be09c8005006600e4017804d019a1e7c399877b0f2e1e74067cd2304c103360198139005e01340a58005019a041408880ce824700144068155048d041600284bb0842033e141898317e2243a066c139005e001413b80ce809b00141f28039087a2d5c1ff804d07263284066879f0e661dec3cb87950f3615fc0aa8bd5079211542f480c309de34ec16383450f31033600280cd121e0ccc1328852819b00140808105019a320413283330f79033600287ed019a2422082c00512163204406404d96ae001401c838d00620134399877b0d6204143cb4031800a0a0c36d88af020a243a017c139000a00cc01c802f02960efc1c78c0716ae0d2c09180310f39048e002816b024625ec4b789830a8e2602091c16b000a0404093857f0246134413082790d1e24240c8896c82470f34002887f045625c44be855502462c84035416b800a25dc4b5897902fa25d20a5c0050f0600e412980050066052c0b5818102230f9401c842102de04420b5c14b02020454071800502d607940c5827c829700e412980050066052c0a88181915e260c36d8203130105462768d0705d215ca0a5c139006604540718101000a05742f285730d3612bc0a5826110a9052e42b82651225038e00280970df10146130887e805f04e401c8253000a00cc6da814b01d2038c3588797012e0ccc3ca87970d620d8c3cd83c9056601e43a280510c4a1e641bf89bf005e2772071c14b1b6a060c026c03906660014026810102a2038c08e86cd04ca1bba071c00504fa242404b80e282d700140fc4151800a0a3209ccc85006503a66508032817b0324074825104dd00ce21680bd027206dc0c0816b007205445ab803312ca0624139888f01aa0acc10d4273871e26643d2899304e6376a0dbc16b007205445ab80d5111e0e3c01981b682cb026c26b8c1b02c906de04d810112760acc0738c9b07f218fc4b2862d09ae0c620c0c151184e05ac1c780330eca2d5c447893b0202326c31e869501ce0fec653896482d700e401988b482a300cc0db8704817b00cc05e40cd82aa0542019c42d002a00cc13f81b7007205ac14480cd084a12ec5e580050eb6026c080800503ca249a0b5c27f030100ce0198b57111e14ec4b4403396ae223c29d803900662d5c447838f05220f9c6138ddb035606e41a5816b195a24f20b5c98b135605ac4d0429196ae223c1c788b70ece026c08081e512790a26002889a806700e405281b705121b6c6478032851314ec144428f89d6029411786b314410a260db86e0824f049c4c341b796ae06da019c03909da15bc6838b270066287a0dbc039036e031c0528947012e2802107c38d06fe207c00c899083a3031c0e7c039041d06de0db80970072031c66741b7817610b409c81a1807222bc01c853b1291062e20d820312e10456002889b007306dc6578038819f006c3e8403988460bac01c40ad885a005201cc03908460dd421f403980721e3c5ab842d002a02ec447803904fe029e29d87908073029c36f8b57014e02ec01c8c2d111e04041c2823d031e177c2ec81a1131e20a408f81bc814f2d5c05d8039185a223c05380ad04e20a2c00d86bc815b02ec01c80a7111e30b41c2853b07b21c7438986c30592055408f818f0ad6192a053c88f014e14fc66d40a7814e223c0808c2d070a325404a815d0bbe178431385c90a7625841ae818b019e02b440e40398176108c01c811504fe10fc5ab8cdb022e03fc382809513c60c9434281d0835f055408f8288822b2d5c01c870500720e1464a888f020228f408a8c1513aa013c4cb899303120b320d0c23d031e176c4178d2b0fb500e605d842d007204e613f8014807300e45ab80a7911e14ec4a940398daa02ec0538139019a0d6402782c9051e177c31a818f07f20cf405581af0072200c0e788088273029c1c28139127213b41a5893d127e13cc2bf81a082730e1409c40a7870a2e5c1ed888f020204e40278359051e177c053428f87b2189c2b78bda80730b241ac83d9023e02b401c8bf30ada191a071c12301c5053e40688171016203c408814f10290156361882d103a209441583cb01320152071c3cd0202038c0ae428d921609944284289879a063c08080e285070014408427d800a1c2a008c4d500222b8c159885884e7) (ReplayFast.packedGroup 6 0x13544dc4047814a286c15980470dad013611c804d0a761c8a026c09b008e27e426b82b31329012e00c8039116600e436c8015017600bc5e584010072029400c84eb00960ab410885a90b5630f466c81c70965011601c80bb014a0064275802f07ce11041a58015185a01346f8804513fe135c26a8059106101160228822809b02ec00c8039014a13ac00a8c2d009a026c51084d709aa01a4391404d803200e44a280390dfa02ec017801900720f9c22083971796100400a804b055a16a461e82ef1539012e04a80a5199500be5ab802e808b1c5c4d48205133d00be4478039005e011402580510099012e01c8019014a012a028c0d50192040402880ab15fe22a429d88a6808b0114026c02f007202ec052801909d600546168239100501160178019007213ac4478045009a029c3c7404d807200641cb8155014a223c0c785df0c7a0c2c0354045805e00e4052801909d60114025c4eb01360172022c3e302aa00e405d80a5111e006400a801b035e063c145804b0bb6177c31e806b056201142d485ab077a158c17a82af03923364259404582aa00e406a857d0c9a0c141838a20805f02ec4478039002a30b43fd81550f0e06bc0c7804b0bbe18f403582b1005e0b2c02b402f8176223c01c8019002a30b401787fb0f0e06bc06a810100a2013402280cb0e2e09a4378405782aa04040c785df0bb218f40358057065e14ec38b4057823e06f4451404d81760054596840100720064616888f005e1fec0268397087d01361f184390696011602287170a761c62022c205134214ec4cf402f935614ec4d440198032092400c804501360a1c00a8019005e00e45e684590012336c2dc8b5702b21474052888f022e336408181e313cd011601c88b5003200e45ab888f0a7e21c2017c281003301540178057008a013400a8c970f1e309c45f80190e0901664d980190e4900be02a8045005e0054616880480af01145ab888f009a005402b80c918fe0e3449d405780aa01140178b57111e0054616804d047a0e34073881a808b00bc5ab888f04fe013404d801500720e340228057014e309c052853b002a325c61680c104fe23044f04057911e0114616809b00ae309c0dc80a50a76098c4fc40578a761cf2022c045019204da022cc2d192e04040228b9f0726100422083b90b4e13bc29d882b16062072022c399027a15a429d8044805f0a140178005179a1d6a017c04d000a005401c82850b0e1a740178be7111e1be400281a3124d01360268015007231fc4a3404d81b2013202acc7f0029013608a803904fe22da022c73d0d862074419804f00a900ce09d8c748063336402b402f87b602d200ac04505a600cc5ab888f0072301c1a5801500b200bc026806d1b6a13ac01882b31012032406684e50f6d01b6019804516ae223c603834b002a00bc018806d019201bc27286b680df2d5c447804500620acc1698097017901b636281a309ca1cfa022c015008a0e3c49f4045802a1c240228039002a00cc6038059005e083c275804704be13544dd40458066301c1a58015005e00e4413871b131a03a40e689ad040a268a018c06f002b10b400a806d03a2011402c8033007200c4026888f015a32b406140c982aa039a061c155180e0d2c20e809b018603241c0893d0afe135c10c8932819313ac05282210e25030e6da85ad0e261c442bf84d7043102b60198c07069600c44478039008a013403681d100b200bc3fc82b3018602b46da84eb0192033626b8ae48193139439e40ad805e01b402287f9013602b2061c2b3083a040403586390c7e1904318862d0bca030c6da838102ca20c4344882a818710740b286c280db10b400a806d0192030c0e88059006600e4018888f0792301c6428949019a0e042bf88ff18ce2e6416486a1033a2672066c57f0e2a1bc46918c628193011401c8930818700e40e880331b6a1bf2056c03316ae223c1598045015902f65ab8033015b00e402681c480db00e401787fa80b32d2c019404580660f9401c838f01d201146038b4b051e15cc2ba82ef187901161c78033008a301c0e6834b00b202b42bf806d04c21a3c16b86fe80db016403640ad80b200cc5a5838f0e0d01660198b4b008a03a41c78039014a13ac02c406d81d20e3c3814069936200644184045807200bc1c780e900662d2c0e68b5701aa223c080806907ca0112034c7191356268441284f302aa0872028c15503fd011637e81010afe2e6c1668821190221fa017c033008a00bc034806d0ed100be017803316ae223c02280ad017a01441c78101180e0d2c26b827911550146019802f008a02b405e83e5167a00e402880a509d6135c5d286e2817b0bac2018b7116ae223c1f28b3d124a067c080811d1336099443484af0ae502b6022806f807222e2036cc0708ba036c0644045815a01a41df80331b6a00bc1758403071e2dc45ab888f081a301c1a583e5167a00e402684eb008a01b43af875d056608bc572406d871e301c031845d01920b64135404580da04040228101013622a41598c9b01ce18fc1fc82dc80db22dc451857f11fe25140ba894080d3073c034803316ae223c603834b07ca2cf401c806d00de02f436b84e5051d02f60198069039e00e403680bd0d5501be01c81cf0df901b61758b57111e10341f28b3d02021c1c36c86d70566326c31f86410c5a))) (q (q (ReplayFast.packedGroup 6 0x311c6e4884d127e07ec24340398066224c01c812f008e1a643768b7b177a19843bc40398072051444783c705c60df201cc12f0d322dec33087588067104c4b184d3008e1c245de87930cc2196c2ee8b55037e164c4a581cb1791006e0aa8b5b0cb617740c78c5501f606ca00ac413000600cc028857f00ae005401a887e802b000c028805707a200546898802802b000c02880570036153c2098731002a04bc01c8dc90745015e4818bf110090146483896712c6202400d80470f26099c3848049188e2132019c0031126104c00d80330afe00d444a403392ce1e4c09682591ac5006e00d802f8cc22c14097401b920e09a44b34003800a221c01786670005005640186bd008e201a001c887002a000c01987591666223c5fa828b00361f3a019c29b17e9000e0288887002a015c14c8b2d0b1e101463a857308ee000c26080330a0608ec2db83b7055e017c1084057910e0054028805d00d21d6402b884b04ca241202bcb33111e20d403684ef19b2016402b84ff00de134c0a68a9e80df099443f4065881e134c6cd8af280af1564008806503ce16a422b848100ad01b62ac8011188a065c2be8405000201b41a58065068a0edc2ba406d878e10da034c01110921e2c132890080cb01cc0f34059881e0f1c218865b0bba019402c8d93100d016641a81fb00b101966c9880280bb221c00a805100b9017e66e84b280bb0a6c23685591966163c2048cb5055e15e410884770a86140a02dc4d301360d94612405998ee337c28a405780060154000823f13a50156156846480a3006414280151666223c1998573093a129c0288759112e103c5ad865b16aa17746c9880301520ec2028c559170232ca026c12d04b1012e6a8865b0c56104c26b809906ce0fcc018402f912e00bc44a404981f6043c62a811b111d011e20f80468073043c6b1402f802a012c01c802f069a1f3a017c01100921af44008095005e35443fd865b0bba057429d80fb1762223a024c29b071204b40bd8b83055e102461e820b0b5613f40384039802a00e40318cd10022012c01c801500c6012420f880309a614ec447810f00b637243dd8489011e1fe2024ccd1100100e60258015009a012401c404f883e0d546a84039900600e435e404d80222004024c38908060122025c015009601341068d6b1a4e0a2c00c80df150a03ec6238147106a33dc24881b5034e29a2026c50b02aa107c008807f009a2e8c32d85dd02e501360aa8701120200dc09485db105e2bc40b48c6f051602ac0ab83491299012e20f8015009601345d1865b0bba315407d8dc9188e01fc41a804f04ce21fa027c4d304ce07ec0b888fc809b0054008804d120214ec447805b04ce2122026c07f0029012e0aa841f002a012c5d1865b0bba06fc68a80450df9012e00a80110e0225640e18943008b012429d8427111d00f6027836d00bd00e66a8865f0cf2134c1b8856f0a31005600a8758806b134c018cd9b1aa1005600a88968047000454f401f847e08ec1dd4015802a00640118895041a166c00f8d2705320a6c13487ea8047008c44a401f8552007a011c023055a08240188001153e2a746b68608804714ec44782a90b36007c0118195063d007e6a8865f0cf2196c5aa85fb0bba19641e9841f018e089c0aa85ef023e300c62a8163015603f4048809301d60d2c134829504f6181c3058605099a18042e185fd042600d42c985810ade15ac00f81d30c8607cc01e8207015e0ce428940358122133c0f781eb047629f2011cd510cba189c32d81bf16aa177440187fb18c60aec2138bc909ee1fe200ac01500461e3a00ac0150046259436f809b0022233c1b38aed0cb617743158bdf07f2126a011c01500461c1c0088701005f35440df865a8047225c26b801906ce123a00ac0230d5e008c00a87870f1e00e43c880951aa2280432d85dd006e1cc414d8035005e10ba011c01500461bf402286df00960a2c14c829b0bde09a435d404b8e0e0694270853b04f6223c36582bd02c1008e00a80191116225404a804b00460db41d4804f0cb619742ee86270bb20574080888f084e017a011c8a91aa2196c2ee80370ff20a6c011404b812a0aec447810104d900be27e857b1875008e04a853b1aa2223c32d84270bba057407d83a7057a069200cc0111121005600a802f0f1a1c0c46b801911aa025429d8d51111e196c32e82bb084e008a017c015005e1abc3c8841f0072011e0c6865b0bba2d5405b403980221e2a017c02f0e0e00e4017804580221b7201cc6610cb619742ee8b550c4e318c3828bc90a76223c15d842709ee1bea017c201012a00bc20a83d306e210c433285cb0a8a0504068402f805e0254269803906e22a7c5008325153100e62698011119e14ec54f888f1ada0aec2588a9c805f004446840238bba189c0ae893901f60e8200cc01112b100564a484eb014a01940d487148023015400c8015007200bc00884250b0e056465b81930b31004644a8b57111e0064008853b11ad004600c80bb005e0e3c01c8015008a011c08c84b916ae06e46ed84eb111e036411c802301c20042023c4eb16ae223c1c78c2d063614ec3da883101922652022c039116a2d5c0d0402f802a02ec01c802f084a161c2dc8159099237b2017c02f07ce11045ab888f003200e427580a5008a0dec0dc804b009a13ac04d804709ae) (ReplayFast.packedGroup 6 0x5e0178021001e005c0018033003a0a2c1578029046a297a00ecdcf00620b0400e837314f500c6672803904b6075200bc02f0042003c5df803107c2316c01a82af0382005a010c021005d00d614582ad006a1a1401cca5f1b9e077c53d40218006003c2148021006f00cc52f802d82fe20d2014c4fb03760cda00ec02d0149006e52f8a9f03e2280200bc1310be60932009c4270081003e001888f05e2223c01f8c870026223c007803f0b76089c00b8bd90b9e15cc2ad8557000a00943fd846b0681005e447803f0206089c0ed4013912e004c447800f078e1054219865b0bba00da007c00f007a1b52007c00f111e000c00b801d02aa00a400d8271051631cc46f853f1205006e4478003002e006a014c88f002e000c0078bb70035007600287e10a7e201200dc01b046223ca00dc5410089005e0078003048a14bc596828b0cce223c08b801b02aa17bc6398778801f223c01482f11132224c0148013112a003c00b888f078e344c36a8c9110ed005e4478af30cb21974313865b09261b542a68b630c622224241836b087607f429d8063111a222c44b842b06f20bfc1678a97058a12e40628107188d003e447802900262254113800f05a62bcc32c83c71a2619742ec865b0926177441781550eb2040408f8c0504f6343c03585370286048403e8017003a16f42ff85b1042a03d2007c88f005222542a68759001e2222014c88f000600a401c803b190e23d201dc88f078e344c01d40398052000c00287e11a0204ac1168a8c8053000c447811700362bcc32d85dd1b261d6200dc00519621cc2009c7cf000b00144438003002600e400d886d04ba21da00dc033112a1174095860f0049004e01c801b044e010c44780290025010e14b813308ce0f8462d80dd03820aba014c10315e603c432d4013803600e4014829716de059c0968013021a223c29f8704803700e4096829702f62dbc0998b710006119c021801b176a0434352401b882a00e4001801b16e2054c4478af30cb6177402380fb012a057a023c12d052e05ec0998b2f00c218ca00dc0290da1004e0148b71025a0a5c597817b0266004c00d4029852e00a412580dc807302ec01c8759007e105407f86610cb6177406b40458a7623c201fc00310d900f6004802e80731d6400182f910ed00ce001824280632efc308402f80060a1a00fc003157500560848112801f198432e85d90c4e196c249865907a60dac241813f001d000e002800304fe221a007c10100d6190c16a81428007225c0088891000a000c01888a1000600c400f800f12ce354432d81bf008a252a007c01f002a00e400f8d01001e011a00fc03100061e4c0178967097e00c4001800f101200bc4b38d510cb617742098015125e00cc384820d02aa14ec2f781bf02c6223c145894b012209a4483801f006900be0188003001e202400a8003009236ac6468957127e06bc029802e806300f40078031007e15fc5f881551a6e012c481804511fd012e5f6888f0a76225201fc145111e2d9c2df40318afe00c44028145111e0f1c68087eb19463302018c4130062135c02287fa807b003c0258015009a00fc447804f0cc2196c32e85dd037e189c2ec803d006e1b5201ec6bd100a1fec15d8427007a1fe2027c6af0e621e3c0aa804e809b1d64330865b0bba0ccc2b984a900f227540a08c550165012e007804b002a0a143ac86610cb617740df804d0ff605540b6404d841a0e2c20986610cb62d5448884cf0cb22d8c29484ef18322252025c00f002a0a14106804b111e0f7c6d583330ae620d403d808a8097104c579865b0bba124c5aa81bf1222133c3ac8d9300a21fea019c015000600cc4b3853b1aa2012c447865d1296189c2ec8427057600f449f4033812a104c0198049920e0ccc132884c806732346d5893f12ae101c5c5400f801e000c44c402f86662132007c0050066013400784130eb2198432d8b5512222254607828b02f1003e0198015110e0ccc2b984a9001e0514598854b07be2f14209802f07a61984127865b051617740f68176805f1abc3c2805919922e2a007c3df066601ec2b88bc51b560514106800f011a00bc3a1403f95e6196c29d8134806700fc033888f08262bcc01983c4807f005402b805b110e04b422e8049007e06c40bd82ad0069016e02b8015050a223c579865b0cca17742e583330ae612a405180590202057404a86cb04ca1bb202cc7430d5e03cc3c24057802a17041424051820201ac0ae82b10249003e0cd800e809308fc2b98bc508f230fa01cc0390ae612ac2548479042e2f3c024852303aa12ca024c50f03ba07aa01fc45d169e15cc01f810b00e9011e00a820d055e000c153403987da30f42ba40358a1e2ca40f5401b817e010c00d4033817205e2017c4130cc200041e2401b985e095200ac019112e224c0178015003615fc6d58046805f005400d802f0afe01945f6888e805f15fc2098035005e1e3a014c29700c602c200dc01b0006258a00dc015000600a4019801a805300a44b38bed1acd00a6209879312ce1984269865b0cba14ec01885dd037e189c4478bc912960aec21384f7127d005600180150072006c01481ad100500a62bf8029028a011e032888e805300a40178778805304bc3478699105e2dec5ea80288037104c4b1880902aa134c023805b0e12252c00d87930092)) (q (ReplayFast.packedGroup 4 0x5e001822900822c7a00ac00317f9004659480150022163200ac00100062c6c105802f001237b2008c01b005d001e1048006801f009401f400d86420c72002c0050031001e0018007006e2c6c58b84750b69001e003800d0029001e0068cdb0006001c5bc8ce4800f005c2298451001a001c008800f003a34040eb84b31baa2a744ad401d802e114c006800719b6000c672825b03b2163200bc00d19b6000c6968ce4801b001c0018187030a36340064007800e007407c8003002d00760018b17002b009466d40078006006c003809d013e005400bcb170101001e0018b1719b600ac1088003162e005c00e8017000602840038085055a087c0cc82568037000400480a4801b336c00185f105822c6c6bf860d0c06006c44781e9020611c2000c00d00060b040008020803708dc00d402180422a7a00dc22d14a10036019801b004a0084001802f00ee0894299859908520034672401b803600862758cdb09d2000c01082251a5a002c64f8ce48043222c2758cdb0b2e026c012800318e21524010824108e100862a48d8e803b00cc00e800108ca2974105802c803b007434281eb0416052200ec2ad061a015200bc0090bf1003e010801704120abc0178021001e005c22d8209051600cc0018429150a00c41608a7b004607842a483dd1401) (ReplayFast.packedGroup 3 0x2ec0098017001e000c017800700120004008801501ca03bc2878595001a327c044800b000a056a009c00f002600fc00180230b1a34bc11b8a3c8027029400d80170006006434f8c7d0026051a00cc0a50142006c00b803f0006006461083f5010e020c1f0842718b62d44012401b8006028458e8019801e00fc001802318e2339200bc0bb003600fc00882330022007c0138018802300440018c71002d00460088017801e008a008c01106560ca401f8ce5002e009200dc01b0122003c2c6401b804e024400f80198006327c00ac5b5001f005400182c1001d004e12d80130bc5)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17709 : (runProg 6 (evenMask 217) (s17709,get4 s17709 0) p17709).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4377 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  intro h16 h23 h29 h30 h64 h78 h80 h86 h87 h92 h93 h122 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4377 u23 23) u29 29) u87 87) u93 93)
  have u81 := (R (R (R (R Z4378 u23 23) u29 29) u87 87) u93 93)
  have u33 := (R (R (R (R Z4379 u23 23) u29 29) u87 87) u93 93)
  have u97 := (R (R (R (R Z4380 u23 23) u29 29) u87 87) u93 93)
  have u14 := (R (R (R (R (R Z5104 u23 23) u29 29) u78 78) u87 87) u93 93)
  have u22 := (R (R (R (R (R Z5420 u23 23) u29 29) u86 86) u87 87) u93 93)
  have u41 := (R (R (R (R Z6289 u16 16) u64 64) u80 80) u128 128)
  have u105 := (R (R (R (R Z6290 u16 16) u64 64) u80 80) u128 128)
  have u47 := (R (R (R (R Z6291 u16 16) u64 64) u80 80) u128 128)
  have u111 := (R (R (R (R Z6292 u16 16) u64 64) u80 80) u128 128)
  have u28 := (R (R (R (R (R Z7361 u16 16) u64 64) u80 80) u92 92) u128 128)
  have u94 := (R (R (R (R (R Z7369 u16 16) u30 30) u64 64) u80 80) u128 128)
  have u58 := (R (R (R (R (R Z7397 u16 16) u64 64) u80 80) u122 122) u128 128)
  have good : Claims4 f s17709 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5263 u29 29) u93 93),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u22 Z1217 22),(R (R (R (R Z6931 u16 16) u64 64) u80 80) u128 128),(R u22 Z1217 22),(R u22 Z1217 22)⟩,(R u109 Z2316 109),Z3557⟩,⟨⟨(R u65 Z221 65),(R (R Z5529 u23 23) u87 87),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u94 (R (R (R Z1566 u78 78) u86 86) u93 93) 94),(R (R Z7338 u16 16) u80 80),(R u94 (R (R (R Z1566 u78 78) u86 86) u93 93) 94),(R u94 (R (R (R Z1566 u78 78) u86 86) u93 93) 94)⟩,Z2628,Z3847⟩,⟨⟨(R u14 Z472 14),(R (R Z5658 u29 29) u93 93),(R u14 Z472 14),(R u14 Z472 14)⟩,(R Z1939 u97 97),Z2830,(R (R Z4854 u29 29) u93 93)⟩,⟨⟨(R Z907 u17 17),Z5775,(R Z907 u17 17),(R Z907 u17 17)⟩,Z2084,(R u45 Z3113 45),Z5001⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5288,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1302 u81 81) u93 93),(R (R Z7033 u64 64) u128 128),(R (R Z1302 u81 81) u93 93),(R (R Z1302 u81 81) u93 93)⟩,(R u109 Z2356 109),Z3641⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (R Z5550 u23 23) u87 87),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R (R Z1620 u87 87) u93 93),(R (R (R (R Z7396 u16 16) u64 64) u80 80) u128 128),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,Z2666,Z3882⟩,⟨⟨(R u43 Z521 43),Z5700,(R u43 Z521 43),(R u43 Z521 43)⟩,Z1983,Z2878,Z4897⟩,⟨⟨(R (R Z988 u81 81) u87 87),Z5821,(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,(R Z2203 u105 105),(R (R Z3235 u47 47) u64 64),Z5020⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5360,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1360,Z7190,Z1360,Z1360⟩,(R (R (R Z2486 u80 80) u111 111) u128 128),Z3715⟩,⟨⟨(R Z350 u87 87),(R (R Z5570 u23 23) u87 87),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R Z1779 u97 97),(R (R Z7485 u64 64) u128 128),(R Z1779 u97 97),(R Z1779 u97 97)⟩,(R u113 Z2708 113),Z4779⟩,⟨⟨(R u28 Z579 28),(R (R Z5725 u29 29) u93 93),(R u28 Z579 28),(R u28 Z579 28)⟩,(R Z2021 u47 47),(R u58 Z2965 58),Z4939⟩,⟨⟨Z1021,(R (R Z6732 u16 16) u80 80),Z1021,Z1021⟩,(R u107 Z2240 107),Z3359,Z5200⟩⟩,⟨⟨⟨Z175,Z5405,Z175,Z175⟩,⟨(R u28 Z1419 28),(R (R Z7307 u16 16) u80 80),(R u28 Z1419 28),(R u28 Z1419 28)⟩,(R u49 Z2528 49),Z3762⟩,⟨⟨Z395,Z5589,Z395,Z395⟩,⟨Z1859,(R (R Z7822 u64 64) u128 128),Z1859,Z1859⟩,Z2772,(R (R Z4824 u23 23) u87 87)⟩,⟨⟨(R (R (R u14 Z694 14) u16 16) u30 30),(R (R Z5748 u29 29) u93 93),(R (R (R u14 Z694 14) u16 16) u30 30),(R (R (R u14 Z694 14) u16 16) u30 30)⟩,Z2061,(R u107 Z3041 107),(R (R Z4974 u23 23) u87 87)⟩,⟨⟨(R u22 Z1098 22),(R (R Z6885 u16 16) u80 80),(R u22 Z1098 22),(R u22 Z1098 22)⟩,(R u107 Z2272 107),Z3455,(R (R Z5236 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5267 u29 29) u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1244,Z6942,Z1244,Z1244⟩,(R u109 Z2327 109),Z3610⟩,⟨⟨(R u65 Z231 65),(R (R (R (R Z5533 u23 23) u29 29) u87 87) u93 93),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u94 (R (R Z1571 u78 78) u86 86) 94),(R (R Z7348 u16 16) u80 80),(R u94 (R (R Z1571 u78 78) u86 86) 94),(R u94 (R (R Z1571 u78 78) u86 86) 94)⟩,Z2648,Z3861⟩,⟨⟨Z489,Z5663,Z489,Z489⟩,Z1953,(R Z2839 u87 87),(R (R Z4858 u29 29) u93 93)⟩,⟨⟨(R (R Z932 u81 81) u86 86),Z5788,(R (R Z932 u81 81) u86 86),(R (R Z932 u81 81) u86 86)⟩,Z2090,(R u109 Z3137 109),(R (R Z5006 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5295,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u28 Z1309 28),(R (R Z7055 u16 16) u80 80),(R u28 Z1309 28),(R u28 Z1309 28)⟩,(R u109 Z2361 109),Z3671⟩,⟨⟨(R (R Z299 u78 78) u86 86),(R (R Z5557 u23 23) u87 87),(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨Z1625,Z7411,Z1625,Z1625⟩,Z2671,Z4734⟩,⟨⟨(R u43 Z531 43),(R (R Z5711 u29 29) u93 93),(R u43 Z531 43),(R u43 Z531 43)⟩,Z1988,(R Z2890 u128 128),Z4921⟩,⟨⟨(R u28 Z998 28),Z5832,(R u28 Z998 28),(R u28 Z998 28)⟩,(R u43 Z2212 43),(R (R Z3260 u111 111) u128 128),Z5028⟩⟩,⟨⟨⟨Z139,(R (R Z5368 u29 29) u93 93),Z139,Z139⟩,⟨Z1400,Z7216,Z1400,Z1400⟩,(R u113 Z2506 113),Z3721⟩,⟨⟨Z356,(R (R Z5574 u23 23) u87 87),Z356,Z356⟩,⟨(R u43 Z1789 43),Z7567,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2720 113),Z4787⟩,⟨⟨(R Z613 u80 80),(R (R Z5730 u29 29) u93 93),(R Z613 u80 80),(R Z613 u80 80)⟩,(R Z2048 u111 111),(R u58 Z2972 58),Z4944⟩,⟨⟨Z1028,(R (R Z6766 u16 16) u80 80),Z1028,Z1028⟩,(R u43 Z2244 43),Z3395,Z5206⟩⟩,⟨⟨⟨Z184,Z5417,Z184,Z184⟩,⟨(R u28 Z1423 28),(R (R Z7315 u16 16) u80 80),(R u28 Z1423 28),(R u28 Z1423 28)⟩,(R u113 Z2551 113),Z3767⟩,⟨⟨Z402,(R (R Z5599 u29 29) u93 93),Z402,Z402⟩,Z1875,(R Z2783 u86 86),Z4836⟩,⟨⟨(R (R Z746 u16 16) u47 47),(R (R Z5752 u29 29) u93 93),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,Z2065,Z3052,(R (R Z4978 u23 23) u87 87)⟩,⟨⟨(R u22 Z1105 22),Z6905,(R u22 Z1105 22),(R u22 Z1105 22)⟩,(R u107 Z2276 107),Z3462,Z5246⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5271,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1250 u86 86) u87 87),Z6971,(R (R Z1250 u86 86) u87 87),(R (R Z1250 u86 86) u87 87)⟩,(R u45 Z2331 45),Z3615⟩,⟨⟨Z247,(R (R (R (R Z5537 u23 23) u29 29) u87 87) u93 93),Z247,Z247⟩,⟨Z1582,(R (R (R (R Z7376 u16 16) u64 64) u80 80) u128 128),Z1582,Z1582⟩,Z2652,Z3874⟩,⟨⟨Z505,Z5668,Z505,Z505⟩,Z1964,Z2853,Z4869⟩,⟨⟨(R (R Z959 u17 17) u23 23),Z5801,(R (R Z959 u17 17) u23 23),(R (R Z959 u17 17) u23 23)⟩,Z2094,Z3158,(R (R Z5010 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5308,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u58 Z1317 58),(R (R Z7175 u16 16) u80 80),(R u58 Z1317 58),(R u58 Z1317 58)⟩,(R (R Z2457 u16 16) u47 47),Z3680⟩,⟨⟨Z328,(R (R Z5561 u23 23) u87 87),Z328,Z328⟩,⟨Z1731,Z7423,Z1731,Z1731⟩,Z2675,Z4741⟩,⟨⟨(R u107 Z548 107),(R (R Z5717 u29 29) u93 93),(R u107 Z548 107),(R u107 Z548 107)⟩,Z1992,(R u113 Z2934 113),(R (R Z4926 u29 29) u93 93)⟩,⟨⟨(R u28 Z1004 28),Z5848,(R u28 Z1004 28),(R u28 Z1004 28)⟩,(R u43 Z2223 43),Z3317,Z5049⟩⟩,⟨⟨⟨Z160,Z5374,Z160,Z160⟩,⟨(R Z1409 u92 92),Z7244,(R Z1409 u92 92),(R Z1409 u92 92)⟩,(R u113 Z2512 113),Z3735⟩,⟨⟨(R Z379 u16 16),(R (R Z5579 u23 23) u87 87),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R Z1833 u97 97),Z7608,(R Z1833 u97 97),(R Z1833 u97 97)⟩,Z2748,(R (R Z4813 u23 23) u87 87)⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R (R Z5735 u29 29) u93 93),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,Z2052,(R u43 Z3011 43),Z4950⟩,⟨⟨(R Z1041 u92 92),(R (R Z6774 u16 16) u80 80),(R Z1041 u92 92),(R Z1041 u92 92)⟩,(R u43 Z2248 43),Z3417,(R (R Z5225 u23 23) u87 87)⟩⟩,⟨⟨⟨Z188,(R (R Z5513 u23 23) u87 87),Z188,Z188⟩,⟨(R u28 Z1428 28),(R (R Z7321 u16 16) u80 80),(R u28 Z1428 28),(R u28 Z1428 28)⟩,(R u113 Z2558 113),Z3799⟩,⟨⟨Z406,(R (R Z5605 u29 29) u93 93),Z406,Z406⟩,Z1885,Z2792,Z4841⟩,⟨⟨(R Z750 u47 47),Z5757,(R Z750 u47 47),(R Z750 u47 47)⟩,Z2069,(R (R Z3099 u122 122) u128 128),Z4986⟩,⟨⟨(R u22 Z1114 22),(R (R Z6918 u16 16) u80 80),(R u22 Z1114 22),(R u22 Z1114 22)⟩,(R u45 Z2299 45),Z3491,Z5253⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5281,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1279 u17 17) u29 29),(R (R Z7015 u64 64) u128 128),(R (R Z1279 u17 17) u29 29),(R (R Z1279 u17 17) u29 29)⟩,(R u45 (R u14 Z2336 14) 45),Z3632⟩,⟨⟨(R u22 Z263 22),(R (R (R (R Z5541 u23 23) u29 29) u87 87) u93 93),(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1605,(R (R (R (R Z7387 u16 16) u64 64) u80 80) u128 128),Z1605,Z1605⟩,Z2661,Z3878⟩,⟨⟨(R Z510 u78 78),Z5682,(R Z510 u78 78),(R Z510 u78 78)⟩,Z1968,(R Z2866 u64 64),Z4881⟩,⟨⟨(R (R Z983 u81 81) u87 87),Z5815,(R (R Z983 u81 81) u87 87),(R (R Z983 u81 81) u87 87)⟩,Z2155,(R (R Z3205 u122 122) u128 128),Z5014⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5352 u29 29) u93 93),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u58 Z1327 58),(R (R Z7183 u16 16) u80 80),(R u58 Z1327 58),(R u58 Z1327 58)⟩,(R (R Z2482 u111 111) u128 128),Z3707⟩,⟨⟨Z335,(R (R Z5565 u23 23) u87 87),Z335,Z335⟩,⟨(R Z1756 u33 33),(R (R Z7433 u64 64) u128 128),(R Z1756 u33 33),(R Z1756 u33 33)⟩,Z2679,Z4771⟩,⟨⟨(R u107 Z557 107),(R (R Z5721 u29 29) u93 93),(R u107 Z557 107),(R u107 Z557 107)⟩,Z2015,(R u58 Z2952 58),Z4931⟩,⟨⟨(R u28 Z1009 28),Z5869,(R u28 Z1009 28),(R u28 Z1009 28)⟩,(R u107 Z2229 107),Z3326,Z5196⟩⟩,⟨⟨⟨Z165,Z5388,Z165,Z165⟩,⟨(R u28 Z1415 28),(R (R Z7296 u16 16) u80 80),(R u28 Z1415 28),(R u28 Z1415 28)⟩,(R u49 Z2523 49),Z3758⟩,⟨⟨Z385,(R (R Z5583 u23 23) u87 87),Z385,Z385⟩,⟨Z1850,Z7678,Z1850,Z1850⟩,Z2755,(R (R Z4818 u23 23) u87 87)⟩,⟨⟨(R u109 Z659 109),(R (R Z5743 u29 29) u93 93),(R u109 Z659 109),(R u109 Z659 109)⟩,Z2056,(R u107 Z3031 107),(R (R (R (R Z4968 u23 23) u29 29) u87 87) u93 93)⟩,⟨⟨(R (R (R Z1091 u81 81) u86 86) u87 87),(R (R Z6828 u64 64) u128 128),(R (R (R Z1091 u81 81) u86 86) u87 87),(R (R (R Z1091 u81 81) u86 86) u87 87)⟩,(R u43 Z2252 43),Z3434,(R (R Z5231 u23 23) u87 87)⟩⟩,⟨⟨⟨Z192,(R (R Z5522 u23 23) u87 87),Z192,Z192⟩,⟨(R u28 Z1432 28),(R (R Z7328 u16 16) u80 80),(R u28 Z1432 28),(R u28 Z1432 28)⟩,(R u113 Z2605 113),Z3829⟩,⟨⟨(R u65 Z440 65),Z5645,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1889,Z2818,(R (R Z4849 u29 29) u93 93)⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z5766,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,Z2079,(R (R Z3103 u92 92) u128 128),(R (R Z4991 u29 29) u93 93)⟩,⟨⟨(R u22 Z1213 22),(R (R Z6925 u16 16) u80 80),(R u22 Z1213 22),(R u22 Z1213 22)⟩,(R u45 Z2310 45),Z3522,(R (R Z5259 u29 29) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5264 u29 29) u93 93),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1218,Z6933,Z1218,Z1218⟩,(R u109 Z2317 109),Z3581⟩,⟨⟨(R u65 Z225 65),(R (R Z5530 u23 23) u87 87),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u94 (R (R Z1568 u78 78) u93 93) 94),(R (R Z7339 u16 16) u80 80),(R u94 (R (R Z1568 u78 78) u93 93) 94),(R u94 (R (R Z1568 u78 78) u93 93) 94)⟩,Z2645,Z3848⟩,⟨⟨(R u14 Z478 14),(R (R Z5660 u29 29) u93 93),(R u14 Z478 14),(R u14 Z478 14)⟩,Z1943,(R Z2836 u87 87),(R (R Z4855 u29 29) u93 93)⟩,⟨⟨Z924,Z5777,Z924,Z924⟩,Z2085,(R u45 Z3117 45),(R (R Z5002 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5289,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1304 u81 81),(R (R Z7037 u16 16) u80 80),(R Z1304 u81 81),(R Z1304 u81 81)⟩,(R u109 Z2357 109),Z3652⟩,⟨⟨(R Z296 u86 86),(R (R Z5551 u23 23) u87 87),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R Z1621 u93 93),Z7399,(R Z1621 u93 93),(R Z1621 u93 93)⟩,Z2667,Z3883⟩,⟨⟨(R u43 Z522 43),Z5701,(R u43 Z522 43),(R u43 Z522 43)⟩,Z1984,Z2879,Z4899⟩,⟨⟨Z989,Z5822,Z989,Z989⟩,(R (R Z2204 u105 105) u122 122),(R (R Z3236 u47 47) u64 64),Z5025⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5361,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u28 Z1362 28),Z7191,(R u28 Z1362 28),(R u28 Z1362 28)⟩,(R u49 Z2490 49),Z3716⟩,⟨⟨(R Z351 u87 87),(R (R Z5571 u23 23) u87 87),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R Z1780 u97 97),Z7507,(R Z1780 u97 97),(R Z1780 u97 97)⟩,(R u113 Z2712 113),Z4782⟩,⟨⟨(R Z587 u16 16),(R (R Z5727 u29 29) u93 93),(R Z587 u16 16),(R Z587 u16 16)⟩,Z2032,(R u58 Z2968 58),(R (R Z4941 u29 29) u93 93)⟩,⟨⟨Z1022,(R (R Z6748 u16 16) u80 80),Z1022,Z1022⟩,(R (R u107 (R Z2241 u105 105) 107) u111 111),Z3388,Z5201⟩⟩,⟨⟨⟨Z178,Z5411,Z178,Z178⟩,⟨(R u28 Z1420 28),(R (R Z7308 u16 16) u80 80),(R u28 Z1420 28),(R u28 Z1420 28)⟩,(R u58 (R u49 Z2530 49) 58),Z3763⟩,⟨⟨Z398,Z5593,Z398,Z398⟩,⟨Z1862,Z7823,Z1862,Z1862⟩,Z2774,(R (R Z4825 u23 23) u87 87)⟩,⟨⟨(R (R (R u14 Z695 14) u16 16) u30 30),(R (R Z5749 u29 29) u93 93),(R (R (R u14 Z695 14) u16 16) u30 30),(R (R (R u14 Z695 14) u16 16) u30 30)⟩,Z2062,(R u107 Z3042 107),(R (R Z4975 u23 23) u87 87)⟩,⟨⟨(R u22 Z1099 22),(R (R Z6901 u16 16) u80 80),(R u22 Z1099 22),(R u22 Z1099 22)⟩,(R u107 Z2273 107),Z3456,Z5238⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5268,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1245,(R (R Z6945 u64 64) u128 128),Z1245,Z1245⟩,(R (R u109 (R Z2328 u105 105) 109) u111 111),Z3611⟩,⟨⟨(R u65 Z232 65),(R (R (R (R Z5534 u23 23) u29 29) u87 87) u93 93),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1572,(R (R Z7349 u16 16) u80 80),Z1572,Z1572⟩,Z2649,Z3866⟩,⟨⟨Z499,Z5664,Z499,Z499⟩,Z1955,Z2840,Z4859⟩,⟨⟨(R Z933 u81 81),Z5794,(R Z933 u81 81),(R Z933 u81 81)⟩,Z2091,(R u109 Z3139 109),(R (R Z5007 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5296,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u28 Z1310 28),(R (R Z7056 u16 16) u80 80),(R u28 Z1310 28),(R u28 Z1310 28)⟩,(R u109 Z2363 109),Z3672⟩,⟨⟨Z300,(R (R Z5558 u23 23) u87 87),Z300,Z300⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z7412,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,Z2672,(R (R Z4737 u23 23) u87 87)⟩,⟨⟨(R u107 Z542 107),(R (R Z5714 u29 29) u93 93),(R u107 Z542 107),(R u107 Z542 107)⟩,Z1989,(R Z2891 u128 128),(R (R Z4923 u23 23) u87 87)⟩,⟨⟨Z999,Z5833,Z999,Z999⟩,(R u43 Z2213 43),(R (R Z3261 u111 111) u128 128),Z5032⟩⟩,⟨⟨⟨Z141,(R (R Z5371 u29 29) u93 93),Z141,Z141⟩,⟨Z1403,Z7223,Z1403,Z1403⟩,(R u113 Z2507 113),Z3722⟩,⟨⟨Z360,(R (R Z5576 u23 23) u87 87),Z360,Z360⟩,⟨(R u107 Z1815 107),Z7570,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2725 113),(R (R Z4788 u29 29) u93 93)⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R (R Z5731 u29 29) u93 93),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,Z2049,Z2999,Z4945⟩,⟨⟨Z1031,(R (R Z6767 u16 16) u80 80),Z1031,Z1031⟩,(R u43 Z2245 43),Z3399,(R (R Z5222 u23 23) u87 87)⟩⟩,⟨⟨⟨Z185,(R (R Z5509 u23 23) u87 87),Z185,Z185⟩,⟨(R u28 Z1424 28),(R (R Z7316 u16 16) u80 80),(R u28 Z1424 28),(R u28 Z1424 28)⟩,(R u113 Z2552 113),Z3773⟩,⟨⟨(R Z403 u80 80),(R (R Z5600 u29 29) u93 93),(R Z403 u80 80),(R Z403 u80 80)⟩,Z1877,(R Z2784 u86 86),Z4837⟩,⟨⟨(R (R Z747 u16 16) u47 47),Z5753,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,Z2066,(R u58 (R u28 Z3056 28) 58),(R (R Z4980 u29 29) u93 93)⟩,⟨⟨(R u22 Z1107 22),Z6906,(R u22 Z1107 22),(R u22 Z1107 22)⟩,(R u107 Z2277 107),Z3463,(R (R Z5247 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z5273,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R (R Z1275 u17 17) u29 29),Z6974,(R (R Z1275 u17 17) u29 29),(R (R Z1275 u17 17) u29 29)⟩,(R u45 Z2332 45),Z3618⟩,⟨⟨(R u22 (R u14 Z255 14) 22),(R (R (R (R Z5538 u23 23) u29 29) u87 87) u93 93),(R u22 (R u14 Z255 14) 22),(R u22 (R u14 Z255 14) 22)⟩,⟨Z1591,(R (R Z7379 u16 16) u80 80),Z1591,Z1591⟩,Z2653,Z3875⟩,⟨⟨(R Z506 u78 78),Z5670,(R Z506 u78 78),(R Z506 u78 78)⟩,Z1965,(R Z2861 u64 64),Z4874⟩,⟨⟨(R Z960 u17 17),Z5811,(R Z960 u17 17),(R Z960 u17 17)⟩,Z2095,(R (R Z3182 u30 30) u64 64),(R (R Z5011 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5310,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u28 Z1321 28),(R (R Z7176 u16 16) u80 80),(R u28 Z1321 28),(R u28 Z1321 28)⟩,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3682⟩,⟨⟨Z330,(R (R Z5562 u23 23) u87 87),Z330,Z330⟩,⟨Z1742,Z7426,Z1742,Z1742⟩,Z2676,Z4743⟩,⟨⟨(R u107 Z551 107),(R (R Z5718 u29 29) u93 93),(R u107 Z551 107),(R u107 Z551 107)⟩,Z1993,(R u113 Z2937 113),Z4927⟩,⟨⟨(R u28 Z1006 28),Z5850,(R u28 Z1006 28),(R u28 Z1006 28)⟩,(R u43 Z2224 43),Z3318,Z5050⟩⟩,⟨⟨⟨Z161,Z5376,Z161,Z161⟩,⟨(R Z1410 u92 92),(R (R Z7293 u16 16) u80 80),(R Z1410 u92 92),(R Z1410 u92 92)⟩,(R u113 Z2515 113),Z3737⟩,⟨⟨Z380,(R (R Z5580 u23 23) u87 87),Z380,Z380⟩,⟨Z1837,Z7639,Z1837,Z1837⟩,(R u22 Z2749 22),(R (R Z4814 u23 23) u87 87)⟩,⟨⟨Z618,(R (R Z5736 u29 29) u93 93),Z618,Z618⟩,Z2053,(R u43 Z3016 43),Z4951⟩,⟨⟨(R (R (R Z1068 u17 17) u23 23) u29 29),(R (R Z6775 u16 16) u80 80),(R (R (R Z1068 u17 17) u23 23) u29 29),(R (R (R Z1068 u17 17) u23 23) u29 29)⟩,(R u43 Z2249 43),Z3418,(R (R Z5227 u23 23) u87 87)⟩⟩,⟨⟨⟨Z189,(R (R Z5516 u23 23) u87 87),Z189,Z189⟩,⟨(R u28 Z1429 28),(R (R Z7325 u16 16) u80 80),(R u28 Z1429 28),(R u28 Z1429 28)⟩,(R Z2574 u122 122),Z3800⟩,⟨⟨(R u1 Z414 1),(R (R Z5606 u29 29) u93 93),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1886,Z2795,Z4844⟩,⟨⟨Z767,Z5759,Z767,Z767⟩,Z2076,(R (R (R Z3100 u92 92) u122 122) u128 128),Z4988⟩,⟨⟨(R (R u22 Z1117 22) u30 30),(R (R Z6919 u16 16) u80 80),(R (R u22 Z1117 22) u30 30),(R (R u22 Z1117 22) u30 30)⟩,(R u45 Z2300 45),Z3498,Z5256⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5282,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1284,Z7018,Z1284,Z1284⟩,(R u45 Z2337 45),Z3633⟩,⟨⟨(R u22 (R u14 Z267 14) 22),(R (R Z5543 u23 23) u87 87),(R u22 (R u14 Z267 14) 22),(R u22 (R u14 Z267 14) 22)⟩,⟨Z1608,(R (R Z7388 u16 16) u80 80),Z1608,Z1608⟩,Z2662,Z3879⟩,⟨⟨(R Z511 u78 78),Z5686,(R Z511 u78 78),(R Z511 u78 78)⟩,Z1969,Z2867,Z4882⟩,⟨⟨(R (R Z984 u81 81) u87 87),Z5816,(R (R Z984 u81 81) u87 87),(R (R Z984 u81 81) u87 87)⟩,(R u58 Z2175 58),Z3211,Z5015⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5354,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u94 Z1338 94),(R (R Z7184 u16 16) u80 80),(R u94 Z1338 94),(R u94 Z1338 94)⟩,(R (R Z2483 u80 80) u111 111),Z3708⟩,⟨⟨Z341,(R (R Z5567 u23 23) u87 87),Z341,Z341⟩,⟨Z1768,Z7440,Z1768,Z1768⟩,Z2680,Z4772⟩,⟨⟨(R u107 Z558 107),(R (R Z5722 u29 29) u93 93),(R u107 Z558 107),(R u107 Z558 107)⟩,(R Z2017 u47 47),(R u58 Z2958 58),Z4932⟩,⟨⟨Z1016,Z5871,Z1016,Z1016⟩,(R u107 Z2230 107),Z3328,(R (R Z5197 u29 29) u93 93)⟩⟩,⟨⟨⟨Z166,Z5389,Z166,Z166⟩,⟨(R u28 Z1416 28),(R (R Z7301 u16 16) u80 80),(R u28 Z1416 28),(R u28 Z1416 28)⟩,(R u58 (R u49 Z2524 49) 58),Z3759⟩,⟨⟨Z386,(R (R Z5585 u23 23) u87 87),Z386,Z386⟩,⟨Z1853,(R (R Z7684 u64 64) u128 128),Z1853,Z1853⟩,Z2762,(R (R Z4820 u23 23) u87 87)⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R Z5744 u29 29) u93 93),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,Z2057,(R u107 Z3033 107),(R (R Z4969 u23 23) u87 87)⟩,⟨⟨(R (R (R Z1093 u81 81) u86 86) u93 93),(R (R Z6862 u64 64) u128 128),(R (R (R Z1093 u81 81) u86 86) u93 93),(R (R (R Z1093 u81 81) u86 86) u93 93)⟩,(R u107 Z2269 107),Z3451,(R (R Z5232 u23 23) u87 87)⟩⟩,⟨⟨⟨Z193,(R (R Z5524 u23 23) u87 87),Z193,Z193⟩,⟨(R u28 Z1433 28),(R (R (R (R Z7331 u16 16) u64 64) u80 80) u128 128),(R u28 Z1433 28),(R u28 Z1433 28)⟩,(R u113 Z2614 113),Z3830⟩,⟨⟨Z459,Z5646,Z459,Z459⟩,Z1890,Z2819,(R (R Z4850 u29 29) u93 93)⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z5768,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,Z2080,(R (R (R Z3104 u92 92) u122 122) u128 128),Z4992⟩,⟨⟨(R u22 Z1214 22),(R (R Z6926 u16 16) u80 80),(R u22 Z1214 22),(R u22 Z1214 22)⟩,(R u45 Z2311 45),Z3528,(R (R Z5260 u29 29) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z5265 u29 29) u93 93),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1221,Z6934,Z1221,Z1221⟩,(R u109 Z2325 109),Z3606⟩,⟨⟨(R u65 Z226 65),(R (R Z5531 u23 23) u87 87),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u94 (R (R (R Z1569 u78 78) u86 86) u93 93) 94),(R (R (R (R Z7342 u16 16) u64 64) u80 80) u128 128),(R u94 (R (R (R Z1569 u78 78) u86 86) u93 93) 94),(R u94 (R (R (R Z1569 u78 78) u86 86) u93 93) 94)⟩,Z2646,Z3849⟩,⟨⟨Z483,(R (R Z5661 u29 29) u93 93),Z483,Z483⟩,Z1949,(R Z2837 u87 87),(R (R Z4856 u29 29) u93 93)⟩,⟨⟨(R (R Z930 u81 81) u86 86),Z5778,(R (R Z930 u81 81) u86 86),(R (R Z930 u81 81) u86 86)⟩,Z2086,(R u45 Z3119 45),(R (R Z5003 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5290,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1305 u81 81) u93 93),(R (R Z7053 u16 16) u80 80),(R (R Z1305 u81 81) u93 93),(R (R Z1305 u81 81) u93 93)⟩,(R u109 Z2358 109),Z3653⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R (R Z5555 u23 23) u87 87),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R (R Z1622 u87 87) u93 93),Z7406,(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,Z2668,Z3884⟩,⟨⟨(R u43 Z525 43),Z5707,(R u43 Z525 43),(R u43 Z525 43)⟩,Z1985,Z2885,Z4901⟩,⟨⟨(R u28 Z991 28),Z5830,(R u28 Z991 28),(R u28 Z991 28)⟩,(R (R Z2205 u105 105) u122 122),(R Z3237 u47 47),Z5026⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5362,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1371,Z7198,Z1371,Z1371⟩,(R u49 Z2496 49),Z3718⟩,⟨⟨(R Z352 u87 87),(R (R Z5572 u23 23) u87 87),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R Z1781 u97 97),(R (R Z7511 u64 64) u128 128),(R Z1781 u97 97),(R Z1781 u97 97)⟩,(R u113 Z2713 113),Z4783⟩,⟨⟨Z606,(R (R Z5728 u29 29) u93 93),Z606,Z606⟩,(R Z2043 u111 111),(R u58 Z2970 58),Z4942⟩,⟨⟨Z1025,(R (R Z6764 u16 16) u80 80),Z1025,Z1025⟩,Z2242,Z3392,Z5204⟩⟩,⟨⟨⟨Z179,Z5413,Z179,Z179⟩,⟨(R u28 Z1421 28),(R (R Z7309 u16 16) u80 80),(R u28 Z1421 28),(R u28 Z1421 28)⟩,(R u58 (R u49 Z2531 49) 58),Z3764⟩,⟨⟨(R Z400 u80 80),Z5597,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1863,(R (R Z7829 u64 64) u128 128),Z1863,Z1863⟩,Z2777,Z4829⟩,⟨⟨(R (R u14 Z696 14) u30 30),(R (R Z5750 u29 29) u93 93),(R (R u14 Z696 14) u30 30),(R (R u14 Z696 14) u30 30)⟩,Z2063,(R u107 Z3044 107),(R (R Z4976 u23 23) u87 87)⟩,⟨⟨(R u22 Z1101 22),Z6902,(R u22 Z1101 22),(R u22 Z1101 22)⟩,(R u107 Z2274 107),Z3458,Z5239⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5269,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1247,Z6959,Z1247,Z1247⟩,Z2329,Z3613⟩,⟨⟨(R u65 Z237 65),(R (R (R (R Z5535 u23 23) u29 29) u87 87) u93 93),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1578,(R (R (R (R Z7352 u16 16) u64 64) u80 80) u128 128),Z1578,Z1578⟩,Z2650,Z3868⟩,⟨⟨Z500,Z5665,Z500,Z500⟩,Z1956,Z2841,Z4861⟩,⟨⟨(R (R Z934 u81 81) u86 86),Z5795,(R (R Z934 u81 81) u86 86),(R (R Z934 u81 81) u86 86)⟩,Z2092,(R u109 Z3143 109),(R (R Z5008 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5301,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u58 (R u28 Z1311 28) 58),(R (R Z7173 u16 16) u80 80),(R u58 (R u28 Z1311 28) 58),(R u58 (R u28 Z1311 28) 58)⟩,Z2435,Z3675⟩,⟨⟨Z309,(R (R Z5559 u23 23) u87 87),Z309,Z309⟩,⟨(R u94 Z1653 94),Z7415,(R u94 Z1653 94),(R u94 Z1653 94)⟩,Z2673,Z4739⟩,⟨⟨(R u107 Z545 107),(R (R Z5715 u29 29) u93 93),(R u107 Z545 107),(R u107 Z545 107)⟩,Z1990,(R Z2892 u128 128),Z4924⟩,⟨⟨(R u28 Z1000 28),Z5834,(R u28 Z1000 28),(R u28 Z1000 28)⟩,(R u43 Z2214 43),(R (R Z3262 u111 111) u128 128),Z5034⟩⟩,⟨⟨⟨Z158,(R (R Z5372 u29 29) u93 93),Z158,Z158⟩,⟨(R Z1407 u92 92),Z7227,(R Z1407 u92 92),(R Z1407 u92 92)⟩,(R u113 Z2508 113),Z3724⟩,⟨⟨Z369,(R (R Z5577 u23 23) u87 87),Z369,Z369⟩,⟨(R u107 Z1827 107),Z7574,(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u113 Z2726 113),Z4789⟩,⟨⟨(R Z615 u92 92),(R (R Z5733 u29 29) u93 93),(R Z615 u92 92),(R Z615 u92 92)⟩,Z2050,(R u43 Z3005 43),Z4947⟩,⟨⟨(R Z1036 u92 92),(R (R Z6768 u16 16) u80 80),(R Z1036 u92 92),(R Z1036 u92 92)⟩,(R u43 Z2246 43),Z3403,(R (R Z5223 u23 23) u87 87)⟩⟩,⟨⟨⟨Z186,(R (R (R (R Z5510 u23 23) u29 29) u87 87) u93 93),Z186,Z186⟩,⟨(R u28 Z1425 28),(R (R (R (R Z7319 u16 16) u64 64) u80 80) u128 128),(R u28 Z1425 28),(R u28 Z1425 28)⟩,(R u113 Z2554 113),Z3793⟩,⟨⟨(R Z404 u80 80),(R (R Z5603 u29 29) u93 93),(R Z404 u80 80),(R Z404 u80 80)⟩,Z1879,(R Z2786 u86 86),(R (R Z4838 u29 29) u93 93)⟩,⟨⟨(R (R Z748 u16 16) u47 47),Z5754,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,Z2067,(R u28 Z3061 28),Z4982⟩,⟨⟨(R u22 Z1108 22),Z6913,(R u22 Z1108 22),(R u22 Z1108 22)⟩,(R u107 Z2278 107),Z3465,Z5248⟩⟩⟩,⟨⟨⟨⟨Z35,Z5275,Z35,Z35⟩,⟨(R (R Z1276 u17 17) u29 29),Z6978,(R (R Z1276 u17 17) u29 29),(R (R Z1276 u17 17) u29 29)⟩,(R u45 (R u14 Z2333 14) 45),Z3619⟩,⟨⟨(R u22 (R u14 Z261 14) 22),(R (R (R (R Z5539 u23 23) u29 29) u87 87) u93 93),(R u22 (R u14 Z261 14) 22),(R u22 (R u14 Z261 14) 22)⟩,⟨(R (R Z1594 u23 23) u29 29),(R (R (R (R Z7382 u16 16) u64 64) u80 80) u128 128),(R (R Z1594 u23 23) u29 29),(R (R Z1594 u23 23) u29 29)⟩,Z2654,Z3876⟩,⟨⟨(R Z507 u78 78),Z5678,(R Z507 u78 78),(R Z507 u78 78)⟩,Z1966,(R Z2864 u64 64),Z4879⟩,⟨⟨Z970,Z5812,Z970,Z970⟩,Z2096,(R u94 Z3193 94),Z5012⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R (R Z5329 u23 23) u29 29) u87 87) u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u58 (R u28 Z1322 28) 58),(R (R Z7177 u16 16) u80 80),(R u58 (R u28 Z1322 28) 58),(R u58 (R u28 Z1322 28) 58)⟩,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3683⟩,⟨⟨Z331,(R (R Z5563 u23 23) u87 87),Z331,Z331⟩,⟨(R Z1754 u33 33),Z7429,(R Z1754 u33 33),(R Z1754 u33 33)⟩,Z2677,Z4749⟩,⟨⟨(R u107 Z554 107),(R (R Z5719 u29 29) u93 93),(R u107 Z554 107),(R u107 Z554 107)⟩,Z1994,(R (R Z2942 u105 105) u122 122),Z4928⟩,⟨⟨(R u28 Z1007 28),Z5852,(R u28 Z1007 28),(R u28 Z1007 28)⟩,(R (R u43 (R Z2225 u41 41) 43) u47 47),Z3324,Z5052⟩⟩,⟨⟨⟨Z162,Z5378,Z162,Z162⟩,⟨(R Z1411 u92 92),(R (R Z7294 u16 16) u80 80),(R Z1411 u92 92),(R Z1411 u92 92)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3739⟩,⟨⟨Z382,(R (R Z5581 u23 23) u87 87),Z382,Z382⟩,⟨Z1841,Z7660,Z1841,Z1841⟩,(R u22 Z2750 22),(R (R (R (R Z4815 u23 23) u29 29) u87 87) u93 93)⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(R (R Z5740 u29 29) u93 93),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,Z2054,(R u43 Z3018 43),(R (R Z4966 u23 23) u87 87)⟩,⟨⟨(R (R (R (R Z1089 u81 81) u86 86) u87 87) u93 93),(R (R (R (R Z6778 u16 16) u64 64) u80 80) u128 128),(R (R (R (R Z1089 u81 81) u86 86) u87 87) u93 93),(R (R (R (R Z1089 u81 81) u86 86) u87 87) u93 93)⟩,(R u43 Z2250 43),Z3420,(R (R Z5229 u23 23) u87 87)⟩⟩,⟨⟨⟨Z190,(R (R Z5520 u23 23) u87 87),Z190,Z190⟩,⟨(R u28 Z1430 28),(R (R Z7326 u16 16) u80 80),(R u28 Z1430 28),(R u28 Z1430 28)⟩,(R u49 Z2579 49),Z3810⟩,⟨⟨(R Z429 u41 41),(R (R Z5607 u29 29) u93 93),(R Z429 u41 41),(R Z429 u41 41)⟩,Z1887,Z2804,Z4847⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z5761,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,Z2077,(R (R (R Z3101 u92 92) u122 122) u128 128),Z4989⟩,⟨⟨Z1201,(R (R Z6920 u16 16) u80 80),Z1201,Z1201⟩,(R u45 Z2301 45),Z3500,Z5257⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z5283,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1296,(R (R Z7026 u64 64) u128 128),Z1296,Z1296⟩,(R u45 (R u14 Z2338 14) 45),Z3637⟩,⟨⟨Z277,(R (R Z5545 u23 23) u87 87),Z277,Z277⟩,⟨Z1617,(R (R (R (R Z7391 u16 16) u64 64) u80 80) u128 128),Z1617,Z1617⟩,Z2663,Z3880⟩,⟨⟨Z512,Z5692,Z512,Z512⟩,Z1972,Z2869,Z4887⟩,⟨⟨(R (R Z985 u81 81) u87 87),Z5819,(R (R Z985 u81 81) u87 87),(R (R Z985 u81 81) u87 87)⟩,(R Z2177 u41 41),(R (R Z3232 u47 47) u64 64),Z5017⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5355,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u94 Z1339 94),(R (R (R (R Z7187 u16 16) u64 64) u80 80) u128 128),(R u94 Z1339 94),(R u94 Z1339 94)⟩,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3710⟩,⟨⟨Z344,(R (R Z5568 u23 23) u87 87),Z344,Z344⟩,⟨Z1774,(R (R Z7443 u64 64) u128 128),Z1774,Z1774⟩,(R u49 Z2682 49),(R (R Z4773 u29 29) u93 93)⟩,⟨⟨Z565,(R (R Z5723 u29 29) u93 93),Z565,Z565⟩,(R Z2018 u47 47),(R u58 Z2959 58),Z4935⟩,⟨⟨Z1018,(R (R Z6715 u16 16) u80 80),Z1018,Z1018⟩,(R u107 Z2238 107),Z3351,Z5198⟩⟩,⟨⟨⟨Z167,Z5395,Z167,Z167⟩,⟨(R u28 Z1417 28),(R (R Z7303 u16 16) u80 80),(R u28 Z1417 28),(R u28 Z1417 28)⟩,(R u49 Z2525 49),Z3760⟩,⟨⟨Z391,(R (R Z5586 u23 23) u87 87),Z391,Z391⟩,⟨Z1856,Z7797,Z1856,Z1856⟩,Z2768,(R (R Z4821 u23 23) u87 87)⟩,⟨⟨(R (R (R u14 Z692 14) u16 16) u30 30),(R (R Z5745 u29 29) u93 93),(R (R (R u14 Z692 14) u16 16) u30 30),(R (R (R u14 Z692 14) u16 16) u30 30)⟩,Z2059,(R u107 Z3035 107),(R (R Z4970 u23 23) u87 87)⟩,⟨⟨(R (R (R Z1094 u81 81) u87 87) u93 93),Z6863,(R (R (R Z1094 u81 81) u87 87) u93 93),(R (R (R Z1094 u81 81) u87 87) u93 93)⟩,(R u107 Z2270 107),Z3452,(R (R Z5233 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5527 u23 23) u87 87),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u28 Z1437 28),(R (R Z7332 u16 16) u80 80),(R u28 Z1437 28),(R u28 Z1437 28)⟩,(R u113 Z2616 113),Z3842⟩,⟨⟨(R u14 Z460 14),(R (R Z5654 u29 29) u93 93),(R u14 Z460 14),(R u14 Z460 14)⟩,(R u45 Z1892 45),Z2821,(R (R Z4851 u29 29) u93 93)⟩,⟨⟨(R Z776 u111 111),Z5770,(R Z776 u111 111),(R Z776 u111 111)⟩,Z2082,Z3105,Z4997⟩,⟨⟨(R u22 Z1215 22),(R (R Z6927 u16 16) u80 80),(R u22 Z1215 22),(R u22 Z1215 22)⟩,(R (R u45 (R Z2312 u41 41) 45) u47 47),Z3545,(R (R Z5261 u29 29) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5266 u29 29) u93 93),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1226 u23 23),Z6935,(R Z1226 u23 23),(R Z1226 u23 23)⟩,(R u109 Z2326 109),Z3609⟩,⟨⟨(R u65 Z227 65),(R (R (R (R Z5532 u23 23) u29 29) u87 87) u93 93),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u94 (R (R (R Z1570 u78 78) u86 86) u93 93) 94),(R (R Z7347 u16 16) u80 80),(R u94 (R (R (R Z1570 u78 78) u86 86) u93 93) 94),(R u94 (R (R (R Z1570 u78 78) u86 86) u93 93) 94)⟩,Z2647,Z3854⟩,⟨⟨Z488,(R (R Z5662 u29 29) u93 93),Z488,Z488⟩,Z1950,(R Z2838 u87 87),(R (R Z4857 u29 29) u93 93)⟩,⟨⟨(R (R Z931 u81 81) u86 86),Z5784,(R (R Z931 u81 81) u86 86),(R (R Z931 u81 81) u86 86)⟩,Z2089,(R u109 Z3134 109),(R (R Z5004 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5291,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1307,(R (R Z7054 u16 16) u80 80),Z1307,Z1307⟩,(R u109 Z2360 109),Z3654⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R (R Z5556 u23 23) u87 87),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R (R Z1624 u87 87) u93 93),(R (R Z7410 u64 64) u128 128),(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,Z2669,Z3885⟩,⟨⟨(R u43 Z530 43),(R (R Z5708 u29 29) u93 93),(R u43 Z530 43),(R u43 Z530 43)⟩,Z1987,(R Z2888 u128 128),Z4903⟩,⟨⟨(R u28 Z994 28),Z5831,(R u28 Z994 28),(R u28 Z994 28)⟩,(R (R Z2206 u105 105) u122 122),(R (R Z3258 u111 111) u128 128),Z5027⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5365 u29 29) u93 93),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1397,Z7215,Z1397,Z1397⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3719⟩,⟨⟨Z353,(R (R Z5573 u23 23) u87 87),Z353,Z353⟩,⟨Z1784,(R (R Z7545 u64 64) u128 128),Z1784,Z1784⟩,(R u113 Z2714 113),Z4786⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (R Z5729 u29 29) u93 93),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,(R Z2044 u111 111),(R u58 Z2971 58),Z4943⟩,⟨⟨Z1027,(R (R Z6765 u16 16) u80 80),Z1027,Z1027⟩,(R u43 Z2243 43),Z3393,Z5205⟩⟩,⟨⟨⟨Z181,Z5415,Z181,Z181⟩,⟨(R u28 Z1422 28),(R (R Z7314 u16 16) u80 80),(R u28 Z1422 28),(R u28 Z1422 28)⟩,(R u113 Z2549 113),Z3765⟩,⟨⟨(R Z401 u80 80),(R (R Z5598 u29 29) u93 93),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1866,(R (R Z7839 u64 64) u128 128),Z1866,Z1866⟩,(R Z2782 u86 86),Z4834⟩,⟨⟨(R (R (R u14 Z697 14) u16 16) u30 30),(R (R Z5751 u29 29) u93 93),(R (R (R u14 Z697 14) u16 16) u30 30),(R (R (R u14 Z697 14) u16 16) u30 30)⟩,Z2064,(R u107 Z3045 107),(R (R Z4977 u23 23) u87 87)⟩,⟨⟨(R u22 Z1102 22),Z6904,(R u22 Z1102 22),(R u22 Z1102 22)⟩,(R u107 Z2275 107),Z3460,Z5245⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5270,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1248 u86 86) u87 87),Z6967,(R (R Z1248 u86 86) u87 87),(R (R Z1248 u86 86) u87 87)⟩,(R u45 Z2330 45),Z3614⟩,⟨⟨(R u65 Z239 65),(R (R (R (R Z5536 u23 23) u29 29) u87 87) u93 93),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1579,(R (R Z7373 u16 16) u80 80),Z1579,Z1579⟩,Z2651,Z3873⟩,⟨⟨Z501,Z5666,Z501,Z501⟩,Z1962,Z2852,Z4866⟩,⟨⟨(R (R Z958 u17 17) u23 23),Z5799,(R (R Z958 u17 17) u23 23),(R (R Z958 u17 17) u23 23)⟩,Z2093,(R u109 Z3145 109),(R (R Z5009 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5307,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u58 Z1316 58),(R (R Z7174 u16 16) u80 80),(R u58 Z1316 58),(R u58 Z1316 58)⟩,(R (R Z2456 u47 47) u64 64),Z3677⟩,⟨⟨(R Z323 u23 23),(R (R Z5560 u23 23) u87 87),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R (R (R Z1676 u80 80) u92 92) u128 128),Z7419,(R (R (R Z1676 u80 80) u92 92) u128 128),(R (R (R Z1676 u80 80) u92 92) u128 128)⟩,Z2674,(R (R Z4740 u29 29) u93 93)⟩,⟨⟨(R u107 Z547 107),(R (R Z5716 u29 29) u93 93),(R u107 Z547 107),(R u107 Z547 107)⟩,Z1991,(R u58 (R u49 Z2902 49) 58),Z4925⟩,⟨⟨(R u28 Z1003 28),Z5837,(R u28 Z1003 28),(R u28 Z1003 28)⟩,(R u43 Z2222 43),(R Z3263 u111 111),Z5035⟩⟩,⟨⟨⟨Z159,Z5373,Z159,Z159⟩,⟨(R Z1408 u92 92),Z7234,(R Z1408 u92 92),(R Z1408 u92 92)⟩,(R u113 Z2511 113),Z3733⟩,⟨⟨(R Z377 u16 16),(R (R Z5578 u23 23) u87 87),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u107 Z1828 107),Z7584,(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2734,Z4797⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R (R Z5734 u29 29) u93 93),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,Z2051,(R u43 Z3009 43),Z4948⟩,⟨⟨(R Z1040 u92 92),(R (R Z6773 u16 16) u80 80),(R Z1040 u92 92),(R Z1040 u92 92)⟩,(R u43 Z2247 43),Z3412,(R (R (R (R Z5224 u23 23) u29 29) u87 87) u93 93)⟩⟩,⟨⟨⟨Z187,(R (R Z5511 u23 23) u87 87),Z187,Z187⟩,⟨(R u28 Z1426 28),(R (R Z7320 u16 16) u80 80),(R u28 Z1426 28),(R u28 Z1426 28)⟩,(R u113 Z2555 113),Z3794⟩,⟨⟨(R Z405 u80 80),(R (R Z5604 u29 29) u93 93),(R Z405 u80 80),(R Z405 u80 80)⟩,Z1882,Z2787,Z4839⟩,⟨⟨(R (R Z749 u16 16) u47 47),Z5755,(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,Z2068,(R u58 (R u28 Z3067 28) 58),Z4985⟩,⟨⟨(R u22 Z1111 22),(R (R Z6917 u16 16) u80 80),(R u22 Z1111 22),(R u22 Z1111 22)⟩,Z2294,Z3467,Z5252⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5276,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1278 u17 17),(R (R Z6981 u64 64) u128 128),(R Z1278 u17 17),(R Z1278 u17 17)⟩,(R u45 Z2334 45),Z3620⟩,⟨⟨(R u14 Z262 14),(R (R (R (R Z5540 u23 23) u29 29) u87 87) u93 93),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1604,(R (R Z7383 u16 16) u80 80),Z1604,Z1604⟩,Z2659,Z3877⟩,⟨⟨(R Z508 u78 78),Z5679,(R Z508 u78 78),(R Z508 u78 78)⟩,Z1967,(R Z2865 u64 64),Z4880⟩,⟨⟨Z971,Z5814,Z971,Z971⟩,Z2098,(R u94 Z3204 94),Z5013⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5347,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u58 (R u28 Z1323 28) 58),(R (R Z7182 u16 16) u80 80),(R u58 (R u28 Z1323 28) 58),(R u58 (R u28 Z1323 28) 58)⟩,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3684⟩,⟨⟨Z333,(R (R Z5564 u23 23) u87 87),Z333,Z333⟩,⟨(R Z1755 u33 33),Z7430,(R Z1755 u33 33),(R Z1755 u33 33)⟩,Z2678,Z4750⟩,⟨⟨(R u107 Z556 107),(R (R Z5720 u29 29) u93 93),(R u107 Z556 107),(R u107 Z556 107)⟩,Z1995,(R u58 Z2949 58),Z4929⟩,⟨⟨Z1008,Z5868,Z1008,Z1008⟩,(R u107 Z2228 107),Z3325,Z5056⟩⟩,⟨⟨⟨Z164,Z5380,Z164,Z164⟩,⟨(R u28 Z1414 28),(R (R Z7295 u16 16) u80 80),(R u28 Z1414 28),(R u28 Z1414 28)⟩,Z2522,Z3756⟩,⟨⟨Z383,(R (R Z5582 u23 23) u87 87),Z383,Z383⟩,⟨Z1849,Z7663,Z1849,Z1849⟩,(R u22 Z2754 22),(R (R Z4817 u23 23) u87 87)⟩,⟨⟨(R u109 Z657 109),(R (R Z5742 u29 29) u93 93),(R u109 Z657 109),(R u109 Z657 109)⟩,Z2055,(R u107 Z3028 107),(R (R Z4967 u23 23) u87 87)⟩,⟨⟨(R (R (R (R Z1090 u81 81) u86 86) u87 87) u93 93),(R (R Z6792 u64 64) u128 128),(R (R (R (R Z1090 u81 81) u86 86) u87 87) u93 93),(R (R (R (R Z1090 u81 81) u86 86) u87 87) u93 93)⟩,(R u43 Z2251 43),Z3433,(R (R Z5230 u23 23) u87 87)⟩⟩,⟨⟨⟨Z191,(R (R (R (R Z5521 u23 23) u29 29) u87 87) u93 93),Z191,Z191⟩,⟨(R u28 Z1431 28),(R (R Z7327 u16 16) u80 80),(R u28 Z1431 28),(R u28 Z1431 28)⟩,(R u113 Z2602 113),Z3823⟩,⟨⟨(R u65 Z437 65),Z5640,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1888,Z2815,Z4848⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z5764,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,Z2078,(R (R Z3102 u92 92) u122 122),Z4990⟩,⟨⟨(R u22 Z1212 22),(R (R Z6921 u16 16) u80 80),(R u22 Z1212 22),(R u22 Z1212 22)⟩,(R u45 Z2309 45),Z3506,(R (R Z5258 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z5284,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1301 u81 81) u93 93),(R (R Z7030 u64 64) u128 128),(R (R Z1301 u81 81) u93 93),(R (R Z1301 u81 81) u93 93)⟩,(R u45 (R u14 Z2339 14) 45),Z3639⟩,⟨⟨Z286,(R (R Z5548 u23 23) u87 87),Z286,Z286⟩,⟨(R (R Z1619 u87 87) u93 93),(R (R (R (R Z7394 u16 16) u64 64) u80 80) u128 128),(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,Z2665,Z3881⟩,⟨⟨(R u43 Z519 43),Z5699,(R u43 Z519 43),(R u43 Z519 43)⟩,Z1982,Z2872,Z4892⟩,⟨⟨(R Z986 u81 81),Z5820,(R Z986 u81 81),(R Z986 u81 81)⟩,(R (R Z2202 u105 105) u122 122),(R (R Z3234 u47 47) u64 64),Z5019⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5358,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u94 Z1350 94),Z7189,(R u94 Z1350 94),(R u94 Z1350 94)⟩,(R (R (R Z2485 u80 80) u111 111) u128 128),Z3712⟩,⟨⟨(R Z349 u87 87),(R (R Z5569 u23 23) u87 87),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R Z1778 u97 97),Z7464,(R Z1778 u97 97),(R Z1778 u97 97)⟩,(R u49 Z2688 49),Z4774⟩,⟨⟨(R u28 Z573 28),(R (R Z5724 u29 29) u93 93),(R u28 Z573 28),(R u28 Z573 28)⟩,(R Z2020 u47 47),(R u58 Z2962 58),Z4936⟩,⟨⟨Z1019,Z6725,Z1019,Z1019⟩,(R u107 Z2239 107),Z3357,Z5199⟩⟩,⟨⟨⟨Z172,Z5396,Z172,Z172⟩,⟨(R u28 Z1418 28),(R (R (R (R Z7306 u16 16) u64 64) u80 80) u128 128),(R u28 Z1418 28),(R u28 Z1418 28)⟩,(R u58 (R u49 Z2527 49) 58),Z3761⟩,⟨⟨Z392,(R (R Z5587 u29 29) u93 93),Z392,Z392⟩,⟨Z1858,(R (R Z7802 u64 64) u128 128),Z1858,Z1858⟩,Z2771,(R (R Z4823 u23 23) u87 87)⟩,⟨⟨(R (R u14 Z693 14) u16 16),(R (R Z5746 u29 29) u93 93),(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,Z2060,(R u107 Z3037 107),(R (R Z4971 u23 23) u87 87)⟩,⟨⟨(R u22 Z1096 22),(R (R Z6873 u64 64) u128 128),(R u22 Z1096 22),(R u22 Z1096 22)⟩,(R u107 Z2271 107),Z3454,(R (R Z5234 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z5528 u23 23) u87 87),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u94 Z1558 94),(R (R Z7337 u16 16) u80 80),(R u94 Z1558 94),(R u94 Z1558 94)⟩,(R u113 Z2617 113),Z3843⟩,⟨⟨(R u14 Z471 14),(R (R Z5655 u29 29) u93 93),(R u14 Z471 14),(R u14 Z471 14)⟩,(R u109 Z1918 109),Z2827,(R (R Z4852 u29 29) u93 93)⟩,⟨⟨(R u22 Z894 22),Z5772,(R u22 Z894 22),(R u22 Z894 22)⟩,Z2083,(R u45 Z3108 45),Z5000⟩,⟨⟨(R u22 Z1216 22),(R (R Z6928 u16 16) u80 80),(R u22 Z1216 22),(R u22 Z1216 22)⟩,(R u109 Z2315 109),Z3553,(R (R Z5262 u29 29) u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17709 ok17709)
