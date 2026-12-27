import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s30719 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107212987285534) (lf 57349) (lf 57349)) (node (lf 15906218149) (lf 6863008537417445982238) (lf 15906218149) (lf 15906218149)) (node (lf 8781650092016033906830) (lf 14161526846) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129856913489) (lf 134155988795496) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1417355) (lf 109964249628744) (lf 1417355) (lf 1417355)) (node (lf 102816619585683) (lf 11274911784) (lf 102816619585683) (lf 102816619585683)) (node (lf 2023635) (lf 116012436029500) (lf 2023635) (lf 2023635)) (node (lf 1693419988130267224) (lf 9003074047650059616292) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1261056275853262856) (lf 9150359758868735950864) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 137451705688242) (lf 16107044910) (lf 137451705688242) (lf 137451705688242)) (node (lf 1892581) (lf 1062950676256882696) (lf 1892581) (lf 1892581)) (node (lf 3375385) (lf 828760199782613040) (lf 3375385) (lf 3375385))) (node (node (lf 57727649128487) (lf 837753097467314200) (lf 57727649128487) (lf 57727649128487)) (node (lf 15503843527) (lf 8855392028460266979400) (lf 15503843527) (lf 15503843527)) (node (lf 136905372803301) (lf 129753513033766) (lf 136905372803301) (lf 136905372803301)) (node (lf 3539285) (lf 17181376572) (lf 3539285) (lf 3539285)))) (node (node (node (lf 4630814725) (lf 1008913530189774888) (lf 4630814725) (lf 4630814725)) (node (lf 61026049810447) (lf 1008893184392658974) (lf 61026049810447) (lf 61026049810447)) (node (lf 53331750395921) (lf 1004399484933111844) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507192074417) (lf 7231889378995314442276) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 711647915559436422) (lf 1080977171206242382) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 11437512784544503578646) (lf 11543101484) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8120901705) (lf 1071984268823871592) (lf 8120901705) (lf 8120901705)) (node (lf 9445854497302812360888) (lf 882796790993616934) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1302559) (lf 7379562399781945344016) (lf 1302559) (lf 1302559)) (node (lf 34638576148511) (lf 131953610063926) (lf 34638576148511) (lf 34638576148511)) (node (lf 1876069) (lf 1153049057083326472) (lf 1876069) (lf 1876069)) (node (lf 3211559) (lf 1071953475719888944) (lf 3211559) (lf 3211559))) (node (node (lf 101716705222821) (lf 8265006119719660945432) (lf 101716705222821) (lf 101716705222821)) (node (lf 128107132035271) (lf 16643981388) (lf 128107132035271) (lf 128107132035271)) (node (lf 1925227) (lf 107763951239216) (lf 1925227) (lf 1925227)) (node (lf 3211625) (lf 1099008063799459948) (lf 3211625) (lf 3211625)))) (node (node (node (lf 13745036271623) (lf 123158389325870) (lf 13745036271623) (lf 13745036271623)) (node (lf 26941055115281) (lf 900812289283047464) (lf 26941055115281) (lf 26941055115281)) (node (lf 132506252353681) (lf 122607895887910) (lf 132506252353681) (lf 132506252353681)) (node (lf 8892402629997261095088) (lf 7010564478907416199204) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 11879456911) (lf 16644333688) (lf 11879456911) (lf 11879456911)) (node (lf 9076653869361651925158) (lf 131952938975276) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 614427) (lf 114358336749576) (lf 614427) (lf 614427)) (node (lf 17181917428) (lf 9002803834970951778346) (lf 17181917428) (lf 17181917428))) (node (node (lf 1400995) (lf 1116971880478769168) (lf 1400995) (lf 1400995)) (node (lf 1441187619047702576) (lf 131953878499386) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16443547845) (lf 738668408241160206) (lf 16443547845) (lf 16443547845)) (node (lf 3195197) (lf 1153049059767681072) (lf 3195197) (lf 3195197))) (node (node (lf 32438747504683) (lf 116558433779736) (lf 32438747504683) (lf 32438747504683)) (node (lf 8560262142083443769480) (lf 950349690455752712) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 62129722662989) (lf 12752191550) (lf 62129722662989) (lf 62129722662989)) (node (lf 3408249) (lf 1062977062656868412) (lf 3408249) (lf 3408249)))) (node (node (node (lf 110512261177481) (lf 954870335869190202) (lf 110512261177481) (lf 110512261177481)) (node (lf 132503030833321) (lf 9150422822457658785832) (lf 132503030833321) (lf 132503030833321)) (node (lf 16443449557) (lf 950363986791481392) (lf 16443449557) (lf 16443449557)) (node (lf 1117027414004498644) (lf 1098968476816998436) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1237015) (lf 8264852992934283558928) (lf 1237015) (lf 1237015)) (node (lf 1116998273120780456) (lf 1116998268757737518) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1826975) (lf 8560036922513145774088) (lf 1826975) (lf 1826975)) (node (lf 3187075) (lf 140748897353770) (lf 3187075) (lf 3187075))) (node (node (lf 88859811120682653817520134) (lf 7379409281792660979736) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1630403) (lf 113262583201856) (lf 1630403) (lf 1630403)) (node (lf 9076870068535266164902) (lf 12349374500) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3457353) (lf 8781505960878864318514) (lf 3457353) (lf 3457353))) (node (node (lf 59926672416811) (lf 92369580261406) (lf 59926672416811) (lf 59926672416811)) (node (lf 1695823) (lf 122607895691278) (lf 1695823) (lf 1695823)) (node (lf 13503521126143666995246) (lf 107764890763326) (lf 13503521126143666995246) (lf 13503521126143666995246)) (node (lf 1008913528579162128) (lf 8707800059272789360708) (lf 1008913528579162128) (lf 1008913528579162128))))) (node (node (node (node (lf 1138823) (lf 878307491057238046) (lf 1138823) (lf 1138823)) (node (lf 61026184060971) (lf 7084387480700872769566) (lf 61026184060971) (lf 61026184060971)) (node (lf 62127843434573) (lf 15839420524) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129722695729) (lf 17181802604) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 17043571204103) (lf 13423108168) (lf 17043571204103) (lf 17043571204103)) (node (lf 1089971177395601554) (lf 8855392010868080934952) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 2023623) (lf 134155384815676) (lf 2023623) (lf 2023623)) (node (lf 141303956300009) (lf 765703200144965670) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 153937533673480) (lf 79169937850384) (lf 153937533673480) (lf 153937533673480)) (node (lf 35738222026797) (lf 7822257256844736544822) (lf 35738222026797) (lf 35738222026797)) (node (lf 1876131) (lf 936823494652952584) (lf 1876131) (lf 1876131)) (node (lf 3490073) (lf 1153019372953288752) (lf 3490073) (lf 3490073))) (node (node (lf 57727112224777) (lf 1080947480969199640) (lf 57727112224777) (lf 57727112224777)) (node (lf 1646665) (lf 123158724870216) (lf 1646665) (lf 1646665)) (node (lf 136904835899561) (lf 96768432144426) (lf 136904835899561) (lf 136904835899561)) (node (lf 3359067) (lf 1098982775032021054) (lf 3359067) (lf 3359067)))) (node (node (node (lf 2617368583) (lf 837764099630121004) (lf 2617368583) (lf 2617368583)) (node (lf 1450033) (lf 8855364983772758523934) (lf 1450033) (lf 1450033)) (node (lf 62127843385361) (lf 116009483075620) (lf 62127843385361) (lf 62127843385361)) (node (lf 141303419347177) (lf 1153014974101405732) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 927828394321764486) (lf 1008922877850550356) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 101717107957911) (lf 102266124582956) (lf 101717107957911) (lf 101717107957911)) (node (lf 14564368585) (lf 140753462091886) (lf 14564368585) (lf 14564368585)) (node (lf 9445854496202495295672) (lf 8560145025396877279270) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 10551960982613777367054) (lf 8855301925681393827856) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 106115691405471) (lf 8855337977568157040698) (lf 106115691405471) (lf 106115691405471)) (node (lf 7852630117) (lf 96766553096206) (lf 7852630117) (lf 7852630117)) (node (lf 3522857) (lf 8560145030894435418160) (lf 3522857) (lf 3522857))) (node (node (lf 128105521160357) (lf 9150485864056349065240) (lf 128105521160357) (lf 128105521160357)) (node (lf 128107132035269) (lf 8855446074954330406990) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040960235) (lf 130853695766576) (lf 16040960235) (lf 16040960235)) (node (lf 3195245) (lf 1062953972912341052) (lf 3195245) (lf 3195245)))) (node (node (node (lf 40134926016521) (lf 878307492667850806) (lf 40134926016521) (lf 40134926016521)) (node (lf 62125695672337) (lf 1008898681950552104) (lf 62125695672337) (lf 62125695672337)) (node (lf 1080987069898670224) (lf 1071979318001647654) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16577896691) (lf 855785095276511268) (lf 16577896691) (lf 16577896691))) (node (node (lf 11879456905) (lf 684626311284719632) (lf 11879456905) (lf 11879456905)) (node (lf 9076653868811560468630) (lf 954863182198259758) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728715) (lf 17180983304) (lf 1728715) (lf 1728715)) (node (lf 17249018097) (lf 1153019372550635562) (lf 17249018097) (lf 17249018097))) (node (node (lf 88255274378863047984037892) (lf 9150512881256066826256) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 175926223011888) (lf 7822320312737077985344) (lf 175926223011888) (lf 175926223011888)) (node (lf 7449944167) (lf 7010555459613533536270) (lf 7449944167) (lf 7449944167)) (node (lf 3408193) (lf 1153052358302613552) (lf 3408193) (lf 3408193))) (node (node (lf 90068884532266470469812234) (lf 131951596797976) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 7181279307) (lf 122607895642120) (lf 7181279307) (lf 7181279307)) (node (lf 13429734148749316948012) (lf 15839199340) (lf 13429734148749316948012) (lf 13429734148749316948012)) (node (lf 3506553) (lf 1099008059235991612) (lf 3506553) (lf 3506553)))) (node (node (node (lf 900812294115631238) (lf 12483584058) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 106114751733905) (lf 8265006128515753967656) (lf 106114751733905) (lf 106114751733905)) (node (lf 974937) (lf 950373882396278832) (lf 974937) (lf 974937)) (node (lf 8121147447) (lf 9002866882067200196644) (lf 8121147447) (lf 8121147447))) (node (node (lf 10268893331) (lf 6862945479326081286160) (lf 10268893331) (lf 10268893331)) (node (lf 1116998273120665752) (lf 113254932774958) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 1585320401457348696) (lf 7231889363602151653384) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3350935) (lf 7674728333653995716650) (lf 3350935) (lf 3350935))) (node (node (lf 127004935774343) (lf 86871619387416) (lf 127004935774343) (lf 127004935774343)) (node (lf 97926681079912863791333380) (lf 123158187999296) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66528037642281) (lf 127554355527716) (lf 66528037642281) (lf 66528037642281)) (node (lf 3457357) (lf 1153035865762168882) (lf 3457357) (lf 3457357))) (node (node (lf 33538393350181) (lf 7600833264370896437278) (lf 33538393350181) (lf 33538393350181)) (node (lf 100949364644900102929465358) (lf 140752454795278) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507192090831) (lf 130854635290686) (lf 132507192090831) (lf 132507192090831)) (node (lf 13087408144) (lf 8707908152260916215888) (lf 13087408144) (lf 13087408144))))) (node (node (node (node (lf 1204363) (lf 1008913529518686238) (lf 1204363) (lf 1204363)) (node (lf 34637904994319) (lf 7600923336363444011038) (lf 34637904994319) (lf 34637904994319)) (node (lf 44535523123217) (lf 16376389748) (lf 44535523123217) (lf 44535523123217)) (node (lf 13577312605488242360368) (lf 6494001601647080685604) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 43433863667727) (lf 116561319460940) (lf 43433863667727) (lf 43433863667727)) (node (lf 7852236851) (lf 9150593959243499175976) (lf 7852236851) (lf 7852236851)) (node (lf 1777753) (lf 1044951124778221630) (lf 1777753) (lf 1777753)) (node (lf 141303956283609) (lf 8560081975002093977638) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 12416393353) (lf 1116971880478523408) (lf 12416393353) (lf 12416393353)) (node (lf 1564735) (lf 109963377180726) (lf 1564735) (lf 1564735)) (node (lf 1892515) (lf 140746615652360) (lf 1892515) (lf 1892515)) (node (lf 3473695) (lf 1044936280431722544) (lf 3473695) (lf 3473695))) (node (node (lf 101716168335525) (lf 100065759117336) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729796874249) (lf 1080977167783411788) (lf 57729796874249) (lf 57729796874249)) (node (lf 132506789159081) (lf 104465013653546) (lf 132506789159081) (lf 132506789159081)) (node (lf 3408225) (lf 1044949475108126800) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13355786375) (lf 1008913530458210348) (lf 13355786375) (lf 13355786375)) (node (lf 62125695688749) (lf 116558836432926) (lf 62125695688749) (lf 62125695688749)) (node (lf 132505178595529) (lf 1044957720103157796) (lf 132505178595529) (lf 132505178595529)) (node (lf 141303419347121) (lf 7010555471708161441828) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 44531361898505) (lf 14228676692) (lf 44531361898505) (lf 44531361898505)) (node (lf 135802505339063) (lf 1008900880974053420) (lf 135802505339063) (lf 135802505339063)) (node (lf 16711950553) (lf 90169080578056) (lf 16711950553) (lf 16711950553)) (node (lf 2056379) (lf 1153052357631524902) (lf 2056379) (lf 2056379))) (node (node (lf 122058542669966) (lf 7600959357463881646096) (lf 122058542669966) (lf 122058542669966)) (node (lf 105565935583414) (lf 1080966172667117626) (lf 105565935583414) (lf 105565935583414)) (node (lf 6778560549) (lf 104463134605326) (lf 6778560549) (lf 6778560549)) (node (lf 3326251) (lf 7674728336952530599984) (lf 3326251) (lf 3326251))) (node (node (lf 128104984289417) (lf 1080947480969445400) (lf 128104984289417) (lf 128104984289417)) (node (lf 128107668971721) (lf 8855446078252865290324) (lf 128107668971721) (lf 128107668971721)) (node (lf 16846282987) (lf 11945869362) (lf 16846282987) (lf 16846282987)) (node (lf 3211631) (lf 936856480001851452) (lf 3211631) (lf 3211631)))) (node (node (node (lf 84122371432583) (lf 12215148598) (lf 84122371432583) (lf 84122371432583)) (node (lf 62126769446929) (lf 7822239234749645635624) (lf 62126769446929) (lf 62126769446929)) (node (lf 1745107) (lf 1004417077522071594) (lf 1745107) (lf 1745107)) (node (lf 9224480056519836713138) (lf 1098979475154960420) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1204243) (lf 8855121781696298680336) (lf 1204243) (lf 1204243)) (node (lf 101717107875993) (lf 954865381221548078) (lf 101717107875993) (lf 101717107875993)) (node (lf 6510321749) (lf 828752500516749320) (lf 6510321749) (lf 6510321749)) (node (lf 17248952513) (lf 140749837778986) (lf 17248952513) (lf 17248952513))) (node (node (lf 1026915284316102818) (lf 8855446040869469945872) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 141300197695665) (lf 927847081589702720) (lf 141300197695665) (lf 141300197695665)) (node (lf 16577798375) (lf 1062927584633257998) (lf 16577798375) (lf 16577798375)) (node (lf 3522881) (lf 1062950679075455026) (lf 3522881) (lf 3522881))) (node (node (lf 837764100167843978) (lf 7084306415907579953182) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1053955576127045770) (lf 1044957718224109576) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16175177957) (lf 12751192124) (lf 16175177957) (lf 16175177957)) (node (lf 3416479) (lf 8560226103384309628990) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1171595) (lf 954870336271843392) (lf 1171595) (lf 1171595)) (node (lf 864788446778294416) (lf 900812289551695912) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 974871) (lf 1071979318672736304) (lf 974871) (lf 974871)) (node (lf 16577880247) (lf 8707745998485074772004) (lf 16577880247) (lf 16577880247))) (node (node (lf 10671546515) (lf 8264898028930557345808) (lf 10671546515) (lf 10671546515)) (node (lf 67624193466427) (lf 1080977167783411758) (lf 67624193466427) (lf 67624193466427)) (node (lf 1153045214564909264) (lf 828759097586614280) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3293449) (lf 8560226092389193351210) (lf 3293449) (lf 3293449))) (node (node (lf 1035920284480454790) (lf 7379454317788934766616) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 125357748953282) (lf 927851479636213832) (lf 125357748953282) (lf 125357748953282)) (node (lf 108807751488355205487820840) (lf 93469628776486) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3457359) (lf 1153055656971763762) (lf 3457359) (lf 3457359))) (node (node (lf 97318390292645) (lf 94568603549726) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912858267791) (lf 14966669354) (lf 114912858267791) (lf 114912858267791)) (node (lf 1080995317913796814) (lf 17181474884) (lf 1080995317913796814) (lf 1080995317913796814)) (node (lf 1008913529116033048) (lf 9003074071839315427408) (lf 1008913529116033048) (lf 1008913529116033048))))) (node (node (node (node (lf 1597587) (lf 13087522846) (lf 1597587) (lf 1597587)) (node (lf 25841409253391) (lf 105563719991326) (lf 25841409253391) (lf 25841409253391)) (node (lf 53331750395977) (lf 2097375) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192107217) (lf 1153012775078117412) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 113809185431687) (lf 136352529055820) (lf 113809185431687) (lf 113809185431687)) (node (lf 1499191) (lf 819749693805674540) (lf 1499191) (lf 1499191)) (node (lf 5973385241) (lf 1004417079266902084) (lf 5973385241) (lf 5973385241)) (node (lf 136905641107641) (lf 1044936279760633894) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 972878684850667656) (lf 100065222246416) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 35738356211759) (lf 113261912113206) (lf 35738356211759) (lf 35738356211759)) (node (lf 1990851) (lf 1153029265873731592) (lf 1990851) (lf 1990851)) (node (lf 3195173) (lf 882802288551755824) (lf 3195173) (lf 3195173))) (node (node (lf 128104984289447) (lf 102264782405656) (lf 128104984289447) (lf 128104984289447)) (node (lf 99135754527527676485861384) (lf 1080987063388209228) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 8855486620552901755048) (lf 97868346441776) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3514795) (lf 1062977067757174888) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11208417415) (lf 102265520603182) (lf 11208417415) (lf 11208417415)) (node (lf 35737416622097) (lf 131951999451166) (lf 35737416622097) (lf 35737416622097)) (node (lf 132505178595473) (lf 140752454975524) (lf 132505178595473) (lf 132505178595473)) (node (lf 132506789224625) (lf 9002803831672416895012) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1225023082331250702) (lf 15033720928) (lf 1225023082331250702) (lf 1225023082331250702)) (node (lf 105015642841239) (lf 113261241024556) (lf 105015642841239) (lf 105015642841239)) (node (lf 16711884953) (lf 12349145096) (lf 16711884953) (lf 16711884953)) (node (lf 17249034477) (lf 7010555475006696325162) (lf 17249034477) (lf 17249034477))) (node (node (lf 352291) (lf 109960827043856) (lf 352291) (lf 352291)) (node (lf 105015844192414) (lf 116560715481146) (lf 105015844192414) (lf 105015844192414)) (node (lf 15638241445) (lf 129751902421006) (lf 15638241445) (lf 15638241445)) (node (lf 3359031) (lf 9002947953457562779696) (lf 3359031) (lf 3359031))) (node (node (lf 8560081976655523119240) (lf 113259898847256) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8560262142083443769540) (lf 9150666047623862812768) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15772246187) (lf 129754318340146) (lf 15772246187) (lf 15772246187)) (node (lf 3482023) (lf 1044949469739221052) (lf 3482023) (lf 3482023)))) (node (node (node (lf 110511187370119) (lf 900827140340645946) (lf 110511187370119) (lf 110511187370119)) (node (lf 91882494649641645491159056) (lf 7379535391378320605224) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1744981) (lf 140752455024682) (lf 1744981) (lf 1744981)) (node (lf 16443662549) (lf 936838887815741476) (lf 16443662549) (lf 16443662549))) (node (node (lf 1253523) (lf 6715326490739862650896) (lf 1253523) (lf 1253523)) (node (lf 136902151184553) (lf 927847081589604398) (lf 136902151184553) (lf 136902151184553)) (node (lf 778319) (lf 8707601867903835865096) (lf 778319) (lf 778319)) (node (lf 141303956119745) (lf 1044928579018129450) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 30239724216359) (lf 131951059927056) (lf 30239724216359) (lf 30239724216359)) (node (lf 140750441922736) (lf 7822347334334842257472) (lf 140750441922736) (lf 140750441922736)) (node (lf 16040911047) (lf 91270471270436) (lf 16040911047) (lf 16040911047)) (node (lf 3342661) (lf 855781789896507442) (lf 3342661) (lf 3342661))) (node (node (lf 1053944578863022218) (lf 7822176178857304195102) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12249052440094493458500) (lf 14966439950) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 1080994218402152620) (lf 15838576700) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 878301992559493136) (lf 9003056047545201262654) (lf 878301992559493136) (lf 878301992559493136)))) (node (node (node (lf 13624270987) (lf 1116998271643877440) (lf 13624270987) (lf 13624270987)) (node (lf 1080969475564830864) (lf 109962437656616) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 1777863) (lf 122609506648144) (lf 1777863) (lf 1777863)) (node (lf 13872496543863466164312) (lf 8707908128071660404772) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12282159239) (lf 774698303832293392) (lf 12282159239) (lf 12282159239)) (node (lf 94905178124558541550600218) (lf 1080987063388209198) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1153045214564909264) (lf 101164197052424) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3440913) (lf 1153049059365027882) (lf 3440913) (lf 3440913))) (node (node (lf 26940786663461) (lf 92369177608216) (lf 26940786663461) (lf 26940786663461)) (node (lf 5302198343) (lf 13422395464) (lf 5302198343) (lf 5302198343)) (node (lf 132506789404841) (lf 11140562982) (lf 132506789404841) (lf 132506789404841)) (node (lf 3375445) (lf 127555697705020) (lf 3375445) (lf 3375445))) (node (node (lf 130303739125925) (lf 1008893184392413214) (lf 130303739125925) (lf 130303739125925)) (node (lf 8781650092566125297862) (lf 1728696) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1974385) (lf 134154378182736) (lf 1974385) (lf 1974385)) (node (lf 10939990040) (lf 1153051262549065832) (lf 10939990040) (lf 10939990040)))))) (node (node (node (node (node (lf 90117) (lf 819744752982736926) (lf 90117) (lf 90117)) (node (lf 1062946280693907620) (lf 7084369466302363254814) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1712209) (lf 14966833214) (lf 1712209) (lf 1712209)) (node (lf 62129856913457) (lf 17181769832) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1417361) (lf 927851487487967304) (lf 1417361) (lf 1417361)) (node (lf 133603213631667) (lf 8265069178910537269288) (lf 133603213631667) (lf 133603213631667)) (node (lf 1728663) (lf 122609505796156) (lf 1728663) (lf 1728663)) (node (lf 141303956300021) (lf 1153051257985663012) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 153937533673494) (lf 94567664025616) (lf 153937533673494) (lf 153937533673494)) (node (lf 137451705688234) (lf 16643981358) (lf 137451705688234) (lf 137451705688234)) (node (lf 1925349) (lf 140749837500424) (lf 1925349) (lf 1925349)) (node (lf 3408153) (lf 801737494722134064) (lf 3408153) (lf 3408153))) (node (node (lf 57727112241161) (lf 900803493190025240) (lf 57727112241161) (lf 57727112241161)) (node (lf 13893165191) (lf 9150539933640156676168) (lf 13893165191) (lf 13893165191)) (node (lf 132506789388489) (lf 130853024677926) (lf 132506789388489) (lf 132506789388489)) (node (lf 3408215) (lf 936853188446388286) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1105927) (lf 11275624488) (lf 1105927) (lf 1105927)) (node (lf 61027123585063) (lf 1080950779504328734) (lf 61027123585063) (lf 61027123585063)) (node (lf 62127843418129) (lf 1004400584444756004) (lf 62127843418129) (lf 62127843418129)) (node (lf 141303419363537) (lf 7674611236765148987428) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 7600770206283894702214) (lf 1117005965339246627) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11437512784544503480342) (lf 819749695282135084) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 5973286937) (lf 140753059340392) (lf 5973286937) (lf 5973286937)) (node (lf 9445854497302812229816) (lf 936839987327369254) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10551960965571011592206) (lf 864770298393133072) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 34638576082975) (lf 136351656640566) (lf 34638576082975) (lf 34638576082975)) (node (lf 7315726437) (lf 90169483231246) (lf 7315726437) (lf 7315726437)) (node (lf 3227943) (lf 1098975073886765104) (lf 3227943) (lf 3227943))) (node (node (lf 97318121808009) (lf 9150449835259330035736) (lf 97318121808009) (lf 97318121808009)) (node (lf 114912455614601) (lf 8855392031758801862734) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449976939) (lf 114361021104176) (lf 7449976939) (lf 7449976939)) (node (lf 3309929) (lf 140753327554668) (lf 3309929) (lf 3309929)))) (node (node (node (lf 13745036271621) (lf 131954482479150) (lf 13745036271621) (lf 13745036271621)) (node (lf 62125695672361) (lf 92364077383720) (lf 62125695672361) (lf 62125695672361)) (node (lf 1080987069898670280) (lf 1004407181648838694) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 9445818464107209818288) (lf 8707664933691781955620) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 14026940559) (lf 16644595832) (lf 14026940559) (lf 14026940559)) (node (lf 9076653869361651925142) (lf 136350985551916) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104576584825608356753915930) (lf 127552476479496) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17181917420) (lf 1153018273038991402) (lf 17181917420) (lf 17181917420))) (node (node (lf 1466531) (lf 9664299024) (lf 1466531) (lf 1466531)) (node (lf 175926223028284) (lf 136351925076026) (lf 175926223028284) (lf 175926223028284)) (node (lf 16443547813) (lf 8560027918612425900046) (lf 16443547813) (lf 16443547813)) (node (lf 3277117) (lf 8781713125362212110384) (lf 3277117) (lf 3277117))) (node (node (lf 90067113590792198824411146) (lf 8855446045267516456984) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8560262142083443753096) (lf 1004392885984198664) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 62129722466349) (lf 13154844740) (lf 62129722466349) (lf 62129722466349)) (node (lf 3424633) (lf 1071984262045827132) (lf 3424633) (lf 3424633)))) (node (node (node (lf 110512261243017) (lf 1008908582051905594) (lf 110512261243017) (lf 110512261243017)) (node (lf 106114751766673) (lf 102265856147496) (lf 106114751766673) (lf 106114751766673)) (node (lf 16443416773) (lf 1004407182319927344) (lf 16443416773) (lf 16443416773)) (node (lf 2023543) (lf 140748494700580) (lf 2023543) (lf 2023543))) (node (node (lf 2080579607) (lf 9150296708473952649232) (lf 2080579607) (lf 2080579607)) (node (lf 1116998273120780440) (lf 12885426222) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1843297) (lf 1153012773199069192) (lf 1843297) (lf 1843297)) (node (lf 3219847) (lf 8560145027595900534826) (lf 3219847) (lf 3219847))) (node (node (lf 88859811120685952352403462) (lf 7600770210677578252312) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1663171) (lf 8265096213702441074752) (lf 1663171) (lf 1663171)) (node (lf 1908841) (lf 11006345252) (lf 1908841) (lf 1908841)) (node (lf 3375437) (lf 9002866889763781591090) (lf 3375437) (lf 3375437))) (node (node (lf 33538124898341) (lf 774706000413687838) (lf 33538124898341) (lf 33538124898341)) (node (lf 61028331806735) (lf 1004407180038225934) (lf 61028331806735) (lf 61028331806735)) (node (lf 110620845065368920025317422) (lf 114361960628286) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 1080971122617221136) (lf 1153035866970128452) (lf 1080971122617221136) (lf 1080971122617221136))))) (node (node (node (node (lf 1204359) (lf 900827138461597726) (lf 1204359) (lf 1204359)) (node (lf 34637904994343) (lf 8264979101420431556638) (lf 34637904994343) (lf 34637904994343)) (node (lf 44535523155985) (lf 15839518828) (lf 44535523155985) (lf 44535523155985)) (node (lf 62129722499121) (lf 17181818990) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 25840603766799) (lf 13423370312) (lf 25840603766799) (lf 25840603766799)) (node (lf 1089973376418857106) (lf 9150539916047970631720) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1630359) (lf 17181597756) (lf 1630359) (lf 1630359)) (node (lf 141303956299961) (lf 828759099599880230) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 10268893321) (lf 927820693310390288) (lf 10268893321) (lf 10268893321)) (node (lf 4094124077) (lf 102266795671606) (lf 4094124077) (lf 4094124077)) (node (lf 1925351) (lf 1044909887320457224) (lf 1925351) (lf 1925351)) (node (lf 3522841) (lf 101166881407024) (lf 3522841) (lf 3522841))) (node (node (lf 57727649128457) (lf 10200924184) (lf 57727649128457) (lf 57727649128457)) (node (lf 57729796874309) (lf 131954818023496) (lf 57729796874309) (lf 57729796874309)) (node (lf 128108474212521) (lf 97867943788586) (lf 128108474212521) (lf 128108474212521)) (node (lf 3391835) (lf 140750240546878) (lf 3391835) (lf 3391835)))) (node (node (node (lf 9597689991) (lf 900814494413422636) (lf 9597689991) (lf 9597689991)) (node (lf 26941189365801) (lf 113260301500446) (lf 26941189365801) (lf 26941189365801)) (node (lf 62128917192721) (lf 122606552842276) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507057856721) (lf 6567833613938326896676) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 927828394254614662) (lf 1080980469741125716) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 135802102669491) (lf 105564659515436) (lf 135802102669491) (lf 135802102669491)) (node (lf 16711885013) (lf 78074452492296) (lf 16711885013) (lf 16711885013)) (node (lf 2056315) (lf 1153035864956862502) (lf 2056315) (lf 2056315))) (node (node (lf 105014031999119) (lf 9150449830861283524624) (lf 105014031999119) (lf 105014031999119)) (node (lf 106115691372703) (lf 9150485882748046737466) (lf 106115691372703) (lf 106115691372703)) (node (lf 7315693637) (lf 97866064740366) (lf 7315693637) (lf 7315693637)) (node (lf 3162411) (lf 8707718983484380266544) (lf 3162411) (lf 3162411))) (node (node (lf 128104447385737) (lf 109961363914776) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912455598217) (lf 9150666037728258162766) (lf 114912455598217) (lf 114912455598217)) (node (lf 16846266603) (lf 134152230699056) (lf 16846266603) (lf 16846266603)) (node (lf 3244397) (lf 1071961172301299772) (lf 3244397) (lf 3244397)))) (node (node (node (lf 40134926082057) (lf 900819991971561526) (lf 40134926082057) (lf 40134926082057)) (node (lf 35737416572945) (lf 1080956277062221864) (lf 35737416572945) (lf 35737416572945)) (node (lf 8855446076609906933904) (lf 1004399485335765034) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16443662515) (lf 1044936279626416164) (lf 16443662515) (lf 16443662515))) (node (node (lf 14026940553) (lf 6862873421732043227152) (lf 14026940553) (lf 14026940553)) (node (lf 106115288719529) (lf 12214255662) (lf 106115288719529) (lf 106115288719529)) (node (lf 2056403) (lf 6125057697579801018376) (lf 2056403) (lf 2056403)) (node (lf 17249018081) (lf 101166478753834) (lf 17249018081) (lf 17249018081))) (node (node (lf 125905692598437) (lf 113259361976336) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115691389105) (lf 8265042170506912530496) (lf 106115691389105) (lf 106115691389105)) (node (lf 7047274535) (lf 855785093800116238) (lf 7047274535) (lf 7047274535)) (node (lf 3440961) (lf 101167015624754) (lf 3440961) (lf 3440961))) (node (node (lf 90068884532267569981440010) (lf 136349643374616) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5167996939) (lf 116007604027400) (lf 5167996939) (lf 5167996939)) (node (lf 13429720636300764741676) (lf 15973417070) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3539321) (lf 140753326932028) (lf 3539321) (lf 3539321)))) (node (node (node (lf 900812294652502150) (lf 13087752250) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 132504104607913) (lf 8855301938875533361192) (lf 132504104607913) (lf 132504104607913)) (node (lf 729111) (lf 1044951123838697520) (lf 729111) (lf 729111)) (node (lf 16712130803) (lf 1153025969217847332) (lf 16712130803) (lf 16712130803))) (node (node (lf 10671562903) (lf 7084306408210998558736) (lf 10671562903) (lf 10671562903)) (node (lf 1531963) (lf 123151745384494) (lf 1531963) (lf 1531963)) (node (lf 1585320401457348688) (lf 7674611221371986198536) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3482023) (lf 8560172049193664806954) (lf 3482023) (lf 3482023))) (node (node (lf 127005875298439) (lf 756688303369289752) (lf 127005875298439) (lf 127005875298439)) (node (lf 97926681115941660810297348) (lf 9150666030031676768320) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 62129453998121) (lf 129753378816036) (lf 62129453998121) (lf 62129453998121)) (node (lf 3490125) (lf 1153049059901898802) (lf 3490125) (lf 3490125))) (node (node (lf 59926672416805) (lf 8264916051025648255006) (lf 59926672416805) (lf 59926672416805)) (node (lf 100949364644900102929432590) (lf 14161313828) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507192058063) (lf 17181425726) (lf 132507192058063) (lf 132507192058063)) (node (lf 878288798956634136) (lf 8781695128555888640080) (lf 878288798956634136) (lf 878288798956634136))))) (node (node (node (node (lf 1335435) (lf 1080971123556745246) (lf 1335435) (lf 1335435)) (node (lf 61027123601455) (lf 7822284265248361283614) (lf 61027123601455) (lf 61027123601455)) (node (lf 62128917192783) (lf 2097235) (lf 62128917192783) (lf 62128917192783)) (node (lf 13577312604388730732592) (lf 828753601907441700) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 87420906365067) (lf 123156241842252) (lf 87420906365067) (lf 87420906365067)) (node (lf 7852154917) (lf 123156577386536) (lf 7852154917) (lf 7852154917)) (node (lf 6510288981) (lf 1062965523287736382) (lf 6510288981) (lf 6510288981)) (node (lf 141303956283577) (lf 1153018272770555942) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14563877001) (lf 9664053264) (lf 14563877001) (lf 14563877001)) (node (lf 35738356244535) (lf 1008906378532192310) (lf 35738356244535) (lf 35738356244535)) (node (lf 1990891) (lf 8560145008904202862600) (lf 1990891) (lf 1990891)) (node (lf 3490079) (lf 1062950678941237296) (lf 3490079) (lf 3490079))) (node (node (lf 92919941079177) (lf 8264979098121896673304) (lf 92919941079177) (lf 92919941079177)) (node (lf 99135754527527676485877828) (lf 13825065036) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 136904835670185) (lf 114360618450986) (lf 136904835670185) (lf 136904835670185)) (node (lf 3440993) (lf 1062963873617641552) (lf 3440993) (lf 3440993)))) (node (node (node (lf 10134610055) (lf 11544059948) (lf 10134610055) (lf 10134610055)) (node (lf 35737416622121) (lf 9150593953745941037086) (lf 35737416622121) (lf 35737416622121)) (node (lf 114912858284177) (lf 1062965521542905892) (lf 114912858284177) (lf 114912858284177)) (node (lf 132507057660081) (lf 7674638258362913259556) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 44533509398543) (lf 1080987066810892384) (lf 44533509398543) (lf 44533509398543)) (node (lf 101717107859607) (lf 1080958476085723180) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101272217) (lf 91268592222216) (lf 15101272217) (lf 15101272217)) (node (lf 16846315707) (lf 6567833617236861780010) (lf 16846315707) (lf 16846315707))) (node (node (lf 999903581552427150) (lf 8265042144118633463824) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 864796144299327646) (lf 12482871354) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 15906709733) (lf 107761669537806) (lf 15906709733) (lf 15906709733)) (node (lf 3178801) (lf 8560226095687728234544) (lf 3178801) (lf 3178801))) (node (node (lf 128105521160329) (lf 1116976278525280280) (lf 128105521160329) (lf 128105521160329)) (node (lf 119311039013001) (lf 123159530176596) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040943819) (lf 104465550524466) (lf 16040943819) (lf 16040943819)) (node (lf 3285391) (lf 1044942872669356092) (lf 3285391) (lf 3285391)))) (node (node (node (lf 92918464454791) (lf 13087719478) (lf 92918464454791) (lf 92918464454791)) (node (lf 91880723694654925561987088) (lf 8264961092519480180776) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1728707) (lf 1062965521945559082) (lf 1728707) (lf 1728707)) (node (lf 2007157) (lf 140749837729828) (lf 2007157) (lf 2007157))) (node (node (lf 1237139) (lf 9150269686876188377104) (lf 1237139) (lf 1237139)) (node (lf 136901614297257) (lf 1008908577555300398) (lf 136901614297257) (lf 136901614297257)) (node (lf 6510321741) (lf 738665109706276872) (lf 6510321741) (lf 6510321741)) (node (lf 17248821441) (lf 855777391849996330) (lf 17248821441) (lf 17248821441))) (node (node (lf 125355601207458) (lf 9150593946049359642640) (lf 125355601207458) (lf 125355601207458)) (node (lf 106115624272048) (lf 1008911876090331200) (lf 106115624272048) (lf 106115624272048)) (node (lf 15638257863) (lf 140747018305550) (lf 15638257863) (lf 15638257863)) (node (lf 3547567) (lf 1071957878330212402) (lf 3547567) (lf 3547567))) (node (node (lf 1053944578930204834) (lf 7379454321087469649950) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 59928551710789) (lf 140751649439752) (lf 59928551710789) (lf 59928551710789)) (node (lf 132507057823917) (lf 13153894460) (lf 132507057823917) (lf 132507057823917)) (node (lf 3383707) (lf 8707800055974254477374) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1400971) (lf 1008911880586788928) (lf 1400971) (lf 1400971)) (node (lf 1080969475564863656) (lf 7822320299542938452008) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 103367511432038938879508502) (lf 1098994319367241776) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16577781943) (lf 8560226089090658467876) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282159251) (lf 8855193839290336739344) (lf 12282159251) (lf 12282159251)) (node (lf 33539064487979) (lf 13825065006) (lf 33539064487979) (lf 33539064487979)) (node (lf 123709958062288) (lf 792708305234821128) (lf 123709958062288) (lf 123709958062288)) (node (lf 3326217) (lf 8707800044979138199594) (lf 3326217) (lf 3326217))) (node (node (lf 8486322021408760414342) (lf 756688305382555672) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1026937276696404162) (lf 954873077803089992) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 108807456308923179341512744) (lf 96768163708966) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3490127) (lf 104465953177660) (lf 3490127) (lf 3490127))) (node (node (lf 11879686315) (lf 837756396002197534) (lf 11879686315) (lf 11879686315)) (node (lf 131405666967695) (lf 14161412144) (lf 131405666967695) (lf 131405666967695)) (node (lf 131957436268750) (lf 127557308317776) (lf 131957436268750) (lf 131957436268750)) (node (lf 1080953530968047640) (lf 1153051260938453072) (lf 1080953530968047640) (lf 1080953530968047640))))) (node (node (node (node (lf 873787397950750854) (lf 878301994170105896) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 61026049810471) (lf 8855337962174994251806) (lf 61026049810471) (lf 61026049810471)) (node (lf 62127843418185) (lf 1004393987374891044) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192107185) (lf 6567806592340562624548) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 113810124972175) (lf 1335372) (lf 113810124972175) (lf 113810124972175)) (node (lf 34638307680295) (lf 837764092583591980) (lf 34638307680295) (lf 34638307680295)) (node (lf 6510288969) (lf 1071979320820219984) (lf 6510288969) (lf 6510288969)) (node (lf 141303956185273) (lf 1071957877524906022) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 2080595987) (lf 8264979093723850162192) (lf 2080595987) (lf 2080595987)) (node (lf 35738356211743) (lf 116560447045686) (lf 35738356211743) (lf 35738356211743)) (node (lf 1990819) (lf 8707800026287440527368) (lf 1990819) (lf 1990819)) (node (lf 3260709) (lf 936845484885508144) (lf 3260709) (lf 3260709))) (node (node (lf 101716168335497) (lf 864774696439644184) (lf 101716168335497) (lf 101716168335497)) (node (lf 114912455614661) (lf 15033172044) (lf 114912455614661) (lf 114912455614661)) (node (lf 9150634525732254580904) (lf 12349472816) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3539297) (lf 1099005864776204392) (lf 3539297) (lf 3539297)))) (node (node (node (lf 13356032135) (lf 107214866432046) (lf 13356032135) (lf 13356032135)) (node (lf 62126769446959) (lf 136350046027806) (lf 62126769446959) (lf 62126769446959)) (node (lf 132506252353737) (lf 1004396186532397094) (lf 132506252353737) (lf 132506252353737)) (node (lf 141303419117745) (lf 1153018272636338212) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10035389090457605750792) (lf 15033983072) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 135802505322675) (lf 8855392013067104190508) (lf 135802505322675) (lf 135802505322675)) (node (lf 761931) (lf 9127297032) (lf 761931) (lf 761931)) (node (lf 16846332141) (lf 7231916403891613597738) (lf 16846332141) (lf 16846332141))) (node (node (lf 417827) (lf 927820693310636048) (lf 417827) (lf 417827)) (node (lf 1581121) (lf 9150593969139103825978) (lf 1581121) (lf 1581121)) (node (lf 16443613413) (lf 130851414065166) (lf 16443613413) (lf 16443613413)) (node (lf 3408183) (lf 1153035865627951152) (lf 3408183) (lf 3408183))) (node (node (lf 8560118005452542083208) (lf 8265096191712208519192) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 7969930299079227113608) (lf 131956428636256) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9224444023324234301610) (lf 134152364916786) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3506545) (lf 1062963868517138492) (lf 3506545) (lf 3506545)))) (node (node (node (lf 110512261111943) (lf 102265520750650) (lf 110512261111943) (lf 110512261111943)) (node (lf 91882494649641645356941328) (lf 7822257249148155150376) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 102762974726248130400632900) (lf 950357389721616432) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16712114405) (lf 1044925280483246116) (lf 16712114405) (lf 16712114405))) (node (node (lf 1745043) (lf 7084261372214724771856) (lf 1745043) (lf 1745043)) (node (lf 136902151184537) (lf 954868679756480558) (lf 136902151184537) (lf 136902151184537)) (node (lf 778271) (lf 1153011673687425032) (lf 778271) (lf 778271)) (node (lf 141303419248833) (lf 1062942977796046890) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 88858040197222780681601030) (lf 136349106503696) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 140750441873584) (lf 8265069192104676802624) (lf 140750441873584) (lf 140750441873584)) (node (lf 16040911015) (lf 93469494558756) (lf 16040911015) (lf 16040911015)) (node (lf 3375433) (lf 1062947375842558002) (lf 3375433) (lf 3375433))) (node (node (lf 1417261) (lf 8264898036627138740254) (lf 1417261) (lf 1417261)) (node (lf 12249124497688531386436) (lf 1004393985898496014) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1957999) (lf 15972810812) (lf 1957999) (lf 1957999)) (node (lf 878307490117713936) (lf 9003074061943710777406) (lf 878307490117713936) (lf 878307490117713936)))) (node (node (node (lf 13624500363) (lf 1116999922857476160) (lf 13624500363) (lf 13624500363)) (node (lf 8855301943827363070096) (lf 927833887450169384) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 2023641) (lf 127558315606120) (lf 2023641) (lf 2023641)) (node (lf 1693419988264583272) (lf 8781695104366632828964) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 6715326495144419672198) (lf 774698305845559312) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015911276715) (lf 1117015860944044078) (lf 105015911276715) (lf 105015911276715)) (node (lf 876647) (lf 882806691161735176) (lf 876647) (lf 876647)) (node (lf 3457297) (lf 8781713122063677227050) (lf 3457297) (lf 3457297))) (node (node (lf 22542605918217) (lf 7822194189957278826520) (lf 22542605918217) (lf 22542605918217)) (node (lf 13893181639) (lf 8265069196502723313736) (lf 13893181639) (lf 13893181639)) (node (lf 136904835915977) (lf 104464745218086) (lf 136904835915977) (lf 136904835915977)) (node (lf 3391829) (lf 129754720993340) (lf 3391829) (lf 3391829))) (node (node (lf 15906218155) (lf 1080950779504082974) (lf 15906218155) (lf 15906218155)) (node (lf 8191291231262545068174) (lf 1827000) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129856946281) (lf 17181573200) (lf 62129856946281) (lf 62129856946281)) (node (lf 10201096216) (lf 1153052362060709992) (lf 10201096216) (lf 10201096216)))))) (node (node (node (node (node (lf 90119) (lf 878301993499017246) (lf 90119) (lf 90119)) (node (lf 26941189349415) (lf 8264961087021922041886) (lf 26941189349415) (lf 26941189349415)) (node (lf 44535523156041) (lf 14161674320) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129856716849) (lf 130857722298476) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 11543904394) (lf 1008916280780783688) (lf 11543904394) (lf 11543904394)) (node (lf 837769598262853778) (lf 113260972589096) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1827015) (lf 129756532932668) (lf 1827015) (lf 1827015)) (node (lf 136905775554793) (lf 1153055656032239652) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1261056275853262856) (lf 864770297587679248) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 137451504287914) (lf 7084387493895012302902) (lf 137451504287914) (lf 137451504287914)) (node (lf 1990885) (lf 855758700152324104) (lf 1990885) (lf 1990885)) (node (lf 3424537) (lf 7010564485504485965872) (lf 3424537) (lf 3424537))) (node (node (lf 26940786647049) (lf 954846689523777560) (lf 26940786647049) (lf 26940786647049)) (node (lf 15503777927) (lf 116561655005256) (lf 15503777927) (lf 15503777927)) (node (lf 132506789388457) (lf 134151559610406) (lf 132506789388457) (lf 132506789388457)) (node (lf 3473751) (lf 1044939579503476798) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1006706695) (lf 13087604776) (lf 1006706695) (lf 1006706695)) (node (lf 61026049777679) (lf 1116979577060163614) (lf 61026049777679) (lf 61026049777679)) (node (lf 62128917192777) (lf 116010826104868) (lf 62128917192777) (lf 62128917192777)) (node (lf 141303419363505) (lf 8560054952304818077732) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 927820697673220230) (lf 13826023502) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 105015777091763) (lf 100067101294636) (lf 105015777091763) (lf 105015777091763)) (node (lf 8120901657) (lf 140753059438696) (lf 8120901657) (lf 8120901657)) (node (lf 9187586568371679461560) (lf 1044926379994873894) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10551960982613777399830) (lf 7600923328666862616592) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 34638307647519) (lf 8265006138411358617658) (lf 34638307647519) (lf 34638307647519)) (node (lf 7047258181) (lf 91268994875406) (lf 7047258181) (lf 7047258181)) (node (lf 3326247) (lf 140749300006960) (lf 3326247) (lf 3326247))) (node (node (lf 128104984289445) (lf 105563317338136) (lf 128104984289445) (lf 128104984289445)) (node (lf 128106595147913) (lf 9150539936938691559502) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315742763) (lf 127555160834096) (lf 7315742763) (lf 7315742763)) (node (lf 3342697) (lf 140753864425588) (lf 3342697) (lf 3342697)))) (node (node (node (lf 22541666230281) (lf 1335342) (lf 22541666230281) (lf 22541666230281)) (node (lf 35737416605713) (lf 927833887449923624) (lf 35737416605713) (lf 35737416605713)) (node (lf 1008921229322158224) (lf 1004417077253636134) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 9445818464106941382832) (lf 1153019372147982372) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 97316511015049) (lf 5829855753602429288464) (lf 97316511015049) (lf 97316511015049)) (node (lf 9076626847213796245654) (lf 837769590141796398) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827019) (lf 129751499767816) (lf 1827019) (lf 1827019)) (node (lf 16779215084) (lf 801734196187250730) (lf 16779215084) (lf 16779215084))) (node (node (lf 1351717) (lf 8265069165716397735952) (lf 1351717) (lf 1351717)) (node (lf 1441187619047702576) (lf 900825483691229248) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15369543845) (lf 765690006005432334) (lf 15369543845) (lf 15369543845)) (node (lf 3350935) (lf 9003074054247129382960) (lf 3350935) (lf 3350935))) (node (node (lf 90068884532267570048622626) (lf 9150593950447406153752) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1663051) (lf 950356287525617672) (lf 1663051) (lf 1663051)) (node (lf 13429734148749317144620) (lf 13960151120) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3449251) (lf 140753058463804) (lf 3449251) (lf 3449251)))) (node (node (node (lf 756688309946753158) (lf 1008913531397734458) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 132504104607917) (lf 864783492532666408) (lf 132504104607917) (lf 132504104607917)) (node (lf 1098997070630109380) (lf 950367285326413872) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 8121147507) (lf 8560145024297365651492) (lf 8121147507) (lf 8121147507))) (node (node (lf 3691192343) (lf 86871082516496) (lf 3691192343) (lf 3691192343)) (node (lf 1116994424628641944) (lf 1080973869248479278) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 12986944728738600517712) (lf 6494019600652427411464) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3252619) (lf 8707718980185845383210) (lf 3252619) (lf 3252619))) (node (node (lf 100616656707719) (lf 8264852997332330070040) (lf 100616656707719) (lf 100616656707719)) (node (lf 1613893) (lf 116561118134336) (lf 1613893) (lf 1613893)) (node (lf 66527500755017) (lf 104464611000356) (lf 66527500755017) (lf 66527500755017)) (node (lf 3391821) (lf 1153025970157371442) (lf 3391821) (lf 3391821))) (node (node (lf 59926403964965) (lf 6715389548831227346974) (lf 59926403964965) (lf 59926403964965)) (node (lf 100949364644900102929465414) (lf 1004417075643023374) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13503521126143666798638) (lf 127556100358206) (lf 13503521126143666798638) (lf 13503521126143666798638)) (node (lf 1116999919636250640) (lf 8707908145663846449220) (lf 1116999919636250640) (lf 1116999919636250640))))) (node (node (node (node (lf 1335431) (lf 107212987531294) (lf 1335431) (lf 1335431)) (node (lf 26941189316623) (lf 102265185058846) (lf 26941189316623) (lf 26941189316623)) (node (lf 53331750412361) (lf 15973736558) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129454063665) (lf 17181868148) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 43432789811215) (lf 113262784528460) (lf 43432789811215) (lf 43432789811215)) (node (lf 8929061901273685835922) (lf 116559507521576) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 2023575) (lf 17181696060) (lf 2023575) (lf 2023575)) (node (lf 136905775456441) (lf 792724797909237798) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12416393367) (lf 1008885487811018768) (lf 12416393367) (lf 12416393367)) (node (lf 4362575917) (lf 105565330604086) (lf 4362575917) (lf 4362575917)) (node (lf 1990887) (lf 1062924286098374664) (lf 1990887) (lf 1990887)) (node (lf 3359007) (lf 882806693846089776) (lf 3359007) (lf 3359007))) (node (node (lf 10920940892388331929608) (lf 8264961083723387158552) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 44535120437257) (lf 136352864600136) (lf 44535120437257) (lf 44535120437257)) (node (lf 136905372803273) (lf 12349423658) (lf 136905372803273) (lf 136905372803273)) (node (lf 3318163) (lf 936856486981271620) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10134560903) (lf 94568939356204) (lf 10134560903) (lf 10134560903)) (node (lf 35737416622125) (lf 8265096195010743402526) (lf 35737416622125) (lf 35737416622125)) (node (lf 101553901283135817486237712) (lf 1004417077119418404) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132507057856689) (lf 828759099465662500) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1187857) (lf 1080980471888609364) (lf 1187857) (lf 1187857)) (node (lf 105015777091751) (lf 8855337969871575646252) (lf 105015777091751) (lf 105015777091751)) (node (lf 14564368537) (lf 639585917903945736) (lf 14564368537) (lf 14564368537)) (node (lf 2056435) (lf 1153049059096592422) (lf 2056435) (lf 2056435))) (node (node (lf 122056462221454) (lf 105562780467216) (lf 122056462221454) (lf 122056462221454)) (node (lf 105015911309471) (lf 109963645616186) (lf 105015911309471) (lf 105015911309471)) (node (lf 7315693605) (lf 12349194254) (lf 7315693605) (lf 7315693605)) (node (lf 3195179) (lf 8781505959779352690736) (lf 3195179) (lf 3195179))) (node (node (lf 101716705222793) (lf 927825091357147160) (lf 101716705222793) (lf 101716705222793)) (node (lf 128107668906181) (lf 131955220676686) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906726091) (lf 17181311024) (lf 15906726091) (lf 15906726091)) (node (lf 3342701) (lf 1098982770468175932) (lf 3342701) (lf 3342701)))) (node (node (node (lf 79791760533807327459983364) (lf 954870335600754742) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 62126769446953) (lf 11274666024) (lf 62126769446953) (lf 62126769446953)) (node (lf 1080987069898621072) (lf 122607895920682) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 16577880243) (lf 1062950678135930916) (lf 16577880243) (lf 16577880243))) (node (node (lf 14027202705) (lf 684626313297985552) (lf 14027202705) (lf 14027202705)) (node (lf 106115288719513) (lf 864793387331960878) (lf 106115288719513) (lf 106115288719513)) (node (lf 2056395) (lf 6272631650169745866760) (lf 2056395) (lf 2056395)) (node (lf 17249018049) (lf 1044936280029069354) (lf 17249018049) (lf 17249018049))) (node (node (lf 94569275629730) (lf 8855391997673941401616) (lf 94569275629730) (lf 94569275629730)) (node (lf 141300197744825) (lf 8855337980866691924032) (lf 141300197744825) (lf 141300197744825)) (node (lf 7449927719) (lf 882783596854083598) (lf 7449927719) (lf 7449927719)) (node (lf 3473729) (lf 855785096216035378) (lf 3473729) (lf 3473729))) (node (node (lf 102815948431499) (lf 756691601904173086) (lf 102815948431499) (lf 102815948431499)) (node (lf 15772278987) (lf 122604673794056) (lf 15772278987) (lf 15772278987)) (node (lf 16175177963) (lf 16376070260) (lf 16175177963) (lf 16175177963)) (node (lf 3187075) (lf 140753461166140) (lf 3187075) (lf 3187075)))) (node (node (node (lf 900812294652559497) (lf 900827140743299136) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 132503030800529) (lf 9150449844055423057960) (lf 132503030800529) (lf 132503030800529)) (node (lf 974919) (lf 1044957720908464176) (lf 974919) (lf 974919)) (node (lf 16712130791) (lf 7674728330355460833316) (lf 16712130791) (lf 16712130791))) (node (node (lf 10268893319) (lf 7379454313390888255504) (lf 10268893319) (lf 10268893319)) (node (lf 34638710399027) (lf 131948912148526) (lf 34638710399027) (lf 34638710399027)) (node (lf 1585320401457315920) (lf 8560054936911655288840) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3514795) (lf 8707746001783609655338) (lf 3514795) (lf 3514795))) (node (node (lf 819747502366670982) (lf 6862945483724127797272) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 125908377215173) (lf 131954281152576) (lf 125908377215173) (lf 125908377215173)) (node (lf 66527500509225) (lf 134151425392676) (lf 66527500509225) (lf 66527500509225)) (node (lf 3359055) (lf 9003074055346641010738) (lf 3359055) (lf 3359055))) (node (node (lf 59927477755949) (lf 8855211861385427648542) (lf 59927477755949) (lf 59927477755949)) (node (lf 131405666967755) (lf 14966620196) (lf 131405666967755) (lf 131405666967755)) (node (lf 1080995317913796814) (lf 114362363281476) (lf 1080995317913796814) (lf 1080995317913796814)) (node (lf 837759151089598488) (lf 1153049061915164752) (lf 837759151089598488) (lf 837759151089598488))))) (node (node (node (node (lf 1597579) (lf 1116999920575774750) (lf 1597579) (lf 1597579)) (node (lf 61026184060943) (lf 8265006123018195828766) (lf 61026184060943) (lf 61026184060943)) (node (lf 53331750412305) (lf 2097363) (lf 53331750412305) (lf 53331750412305)) (node (lf 132507192107241) (lf 747687702123823140) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 113809185431691) (lf 123158389325900) (lf 113809185431691) (lf 113809185431691)) (node (lf 7852236837) (lf 131952670539816) (lf 7852236837) (lf 7852236837)) (node (lf 5973385289) (lf 1071972722542493758) (lf 5973385289) (lf 5973385289)) (node (lf 136905641238745) (lf 828760199111524390) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 14564139161) (lf 6863008529720864587792) (lf 14564139161) (lf 14564139161)) (node (lf 35738356244527) (lf 12214435894) (lf 35738356244527) (lf 35738356244527)) (node (lf 1925315) (lf 8560172030501967134728) (lf 1925315) (lf 1925315)) (node (lf 3522847) (lf 1098979475960266800) (lf 3522847) (lf 3522847))) (node (node (lf 101716705222823) (lf 8855274908481676066840) (lf 101716705222823) (lf 101716705222823)) (node (lf 99135164195684672269221896) (lf 1080980466318344268) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 9150666052579048063176) (lf 129753781469226) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3473761) (lf 1071971072872398928) (lf 3473761) (lf 3473761)))) (node (node (node (lf 11208351879) (lf 13087637548) (lf 11208351879) (lf 11208351879)) (node (lf 26941189333009) (lf 123155906297886) (lf 26941189333009) (lf 26941189333009)) (node (lf 132506252353743) (lf 1099000915631702052) (lf 132506252353743) (lf 132506252353743)) (node (lf 141303419314385) (lf 8560081973902582349860) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 44533509398537) (lf 1080987068958376032) (lf 44533509398537) (lf 44533509398537)) (node (lf 135802102669479) (lf 11543347244) (lf 135802102669479) (lf 135802102669479)) (node (lf 16711885001) (lf 96766150443016) (lf 16711885001) (lf 16711885001)) (node (lf 16846250171) (lf 828759099868315690) (lf 16846250171) (lf 16846250171))) (node (node (lf 303139) (lf 8855337954478412857360) (lf 303139) (lf 303139)) (node (lf 105565935583390) (lf 113262180548666) (lf 105565935583390) (lf 105565935583390)) (node (lf 16443580645) (lf 114358739402766) (lf 16443580645) (lf 16443580645)) (node (lf 3211569) (lf 8707800048277673082928) (lf 3211569) (lf 3211569))) (node (node (lf 6789194545579406164104) (lf 10201169944) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 128107132035209) (lf 131955623329876) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040943787) (lf 114361155321906) (lf 16040943787) (lf 16040943787)) (node (lf 3342703) (lf 1071964470836232252) (lf 3342703) (lf 3342703)))) (node (node (node (lf 110510650499207) (lf 864793393975787578) (lf 110510650499207) (lf 110510650499207)) (node (lf 91882494649641645491191848) (lf 9150404808059149271080) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 1990867) (lf 1062972119015325738) (lf 1990867) (lf 1990867)) (node (lf 8121131093) (lf 855774093315112996) (lf 8121131093) (lf 8121131093))) (node (node (lf 1466515) (lf 83572547584016) (lf 1466515) (lf 1466515)) (node (lf 136901614297241) (lf 1116994970222805038) (lf 136901614297241) (lf 136901614297241)) (node (lf 6241820749) (lf 7231862342004387381256) (lf 6241820749) (lf 6241820749)) (node (lf 141303956250849) (lf 882798990016872490) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 125355869642914) (lf 123154966773776) (lf 125355869642914) (lf 125355869642914)) (node (lf 1153027620231119024) (lf 1080969471202000960) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15638257831) (lf 7674728318260832927758) (lf 15638257831) (lf 15638257831)) (node (lf 3195205) (lf 1098979476094484530) (lf 3195205) (lf 3195205))) (node (node (lf 1053936882281627786) (lf 756691603917439006) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 59928820162629) (lf 140752454746120) (lf 59928820162629) (lf 59928820162629)) (node (lf 16175177901) (lf 13959299132) (lf 16175177901) (lf 16175177901)) (node (lf 878288798419763216) (lf 8781587032269226901566) (lf 878288798419763216) (lf 878288798419763216)))) (node (node (node (lf 1663115) (lf 1008913531800387648) (lf 1663115) (lf 1663115)) (node (lf 1080961228892078224) (lf 8265042157312772997160) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1777875) (lf 122607492366386) (lf 1777875) (lf 1777875)) (node (lf 1117028513516142774) (lf 8707800041680603316260) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 10671546503) (lf 9150341744470226436112) (lf 10671546503) (lf 10671546503)) (node (lf 34638576115755) (lf 1080980466318344238) (lf 34638576115755) (lf 34638576115755)) (node (lf 140752589668568) (lf 8560081958509419560968) (lf 140752589668568) (lf 140752589668568)) (node (lf 3375377) (lf 1153035865225297962) (lf 3375377) (lf 3375377))) (node (node (lf 1035927981061849222) (lf 8264898033328603856920) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 125358554259650) (lf 1008916274136842312) (lf 125358554259650) (lf 125358554259650)) (node (lf 136905372803303) (lf 97867675353126) (lf 136905372803303) (lf 136905372803303)) (node (lf 3539279) (lf 107764488110140) (lf 3539279) (lf 3539279))) (node (node (lf 130304007577771) (lf 864777994169073694) (lf 130304007577771) (lf 130304007577771)) (node (lf 113813078204559) (lf 14966718512) (lf 113813078204559) (lf 113813078204559)) (node (lf 131957436235982) (lf 129756331606096) (lf 131957436235982) (lf 131957436235982)) (node (lf 1080971123154092056) (lf 9003083079038570184784) (lf 1080971123154092056) (lf 1080971123154092056))))) (node (node (node (node (lf 2483101701) (lf 92369916100648) (lf 2483101701) (lf 2483101701)) (node (lf 34637770743823) (lf 9150485867354883948574) (lf 34637770743823) (lf 34637770743823)) (node (lf 44535388905489) (lf 950352990869733412) (lf 44535388905489) (lf 44535388905489)) (node (lf 141303419363561) (lf 765702100633337892) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 113810124955787) (lf 1597516) (lf 113810124955787) (lf 113810124955787)) (node (lf 11437260579116744491030) (lf 927836086473179180) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 8120967257) (lf 140751650029648) (lf 8120967257) (lf 8120967257)) (node (lf 136904835801273) (lf 140749837746214) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 2080595979) (lf 8855274904083629555728) (lf 2080595979) (lf 2080595979)) (node (lf 35738356146207) (lf 9150593966940080570422) (lf 35738356146207) (lf 35738356146207)) (node (lf 1597603) (lf 1153035862943596552) (lf 1597603) (lf 1597603)) (node (lf 3326245) (lf 1044931877553012784) (lf 3326245) (lf 3326245))) (node (node (lf 128105521160359) (lf 7600923333064909127704) (lf 128105521160359) (lf 128105521160359)) (node (lf 128106595147973) (lf 1117024657037197388) (lf 128106595147973) (lf 128106595147973)) (node (lf 9150666052579047833768) (lf 11811651632) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3195235) (lf 140753059119208) (lf 3195235) (lf 3195235)))) (node (node (node (lf 7305658333200028598407) (lf 107215269134382) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 62125695688721) (lf 94569274638376) (lf 62125695688721) (lf 62125695688721)) (node (lf 123709085524113) (lf 950356289538883622) (lf 123709085524113) (lf 123709085524113)) (node (lf 9445818464107210014928) (lf 828760198977306660) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1225023082331250696) (lf 16107462768) (lf 1225023082331250696) (lf 1225023082331250696)) (node (lf 135802505322663) (lf 116559775957036) (lf 135802505322663) (lf 135802505322663)) (node (lf 1007709) (lf 104462731952136) (lf 1007709) (lf 1007709)) (node (lf 17248985325) (lf 7674638261661448142890) (lf 17248985325) (lf 17248985325))) (node (node (lf 1351843) (lf 1008885487811264528) (lf 1351843) (lf 1351843)) (node (lf 35738356260913) (lf 123157785346106) (lf 35738356260913) (lf 35738356260913)) (node (lf 15906676933) (lf 134149948997646) (lf 15906676933) (lf 15906676933)) (node (lf 3506487) (lf 8707908134668730171440) (lf 3506487) (lf 3506487))) (node (node (lf 8560118009301034123400) (lf 8855392002071987912728) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8560226109437932765320) (lf 136354475212896) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1941613) (lf 17181327410) (lf 1941613) (lf 1941613)) (node (lf 3252619) (lf 1071971067906097212) (lf 3252619) (lf 3252619)))) (node (node (node (lf 92919001391241) (lf 107214866579514) (lf 92919001391241) (lf 92919001391241)) (node (lf 106114751766697) (lf 8264979106917989695528) (lf 106114751766697) (lf 106114751766697)) (node (lf 12544200349672429731908) (lf 122607895969840) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 16712114389) (lf 1062939679261163556) (lf 16712114389) (lf 16712114389))) (node (node (lf 1745049) (lf 7379409277394614468624) (lf 1745049) (lf 1745049)) (node (lf 136901614182553) (lf 1008911876090232878) (lf 136901614182553) (lf 136901614182553)) (node (lf 1843423) (lf 6494001586253917896712) (lf 1843423) (lf 1843423)) (node (lf 1157561459784024256) (lf 1071950177185005610) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 88859811120685952419553314) (lf 6198817661073102192664) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 565315) (lf 8855365002464456196160) (lf 565315) (lf 565315)) (node (lf 16577781927) (lf 96768029491236) (lf 16577781927) (lf 16577781927)) (node (lf 3408201) (lf 140749434224690) (lf 3408201) (lf 3408201))) (node (node (lf 26941055131685) (lf 8855193846986918133790) (lf 26941055131685) (lf 26941055131685)) (node (lf 12249124504285802504266) (lf 1004396184921784334) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 62129856700463) (lf 16375513148) (lf 62129856700463) (lf 62129856700463)) (node (lf 107212048007184) (lf 9003083069142965534782) (lf 107212048007184) (lf 107212048007184)))) (node (node (node (lf 1187979) (lf 12886237248) (lf 1187979) (lf 1187979)) (node (lf 1466419) (lf 1008898681950797864) (lf 1466419) (lf 1466419)) (node (lf 1777815) (lf 130856850489454) (lf 1777815) (lf 1777815)) (node (lf 1693419988264583256) (lf 1153049058962374692) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1253401) (lf 7600833256674315042832) (lf 1253401) (lf 1253401)) (node (lf 138001528610987) (lf 15033172014) (lf 138001528610987) (lf 138001528610987)) (node (lf 843843) (lf 936849886690279432) (lf 843843) (lf 843843)) (node (lf 3490065) (lf 9003074050948594499626) (lf 3490065) (lf 3490065))) (node (node (lf 57727112241189) (lf 8855211858086892765208) (lf 57727112241189) (lf 57727112241189)) (node (lf 15503794375) (lf 8855365006862502707272) (lf 15503794375) (lf 15503794375)) (node (lf 136904835915945) (lf 114360350015526) (lf 136904835915945) (lf 136904835915945)) (node (lf 3424597) (lf 130854232637500) (lf 3424597) (lf 3424597))) (node (node (lf 11879686309) (lf 1116979577059917854) (lf 11879686309) (lf 11879686309)) (node (lf 8781650092566125297806) (lf 1728572) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129856946257) (lf 129757942218856) (lf 62129856946257) (lf 62129856946257)) (node (lf 13087473688) (lf 1153055660595642472) (lf 13087473688) (lf 13087473688)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 878304192522305566) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941189349391) (lf 100066161770526) (lf 26941189349391) (lf 26941189349391)) (node (lf 53331750412365) (lf 14966980688) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129722695761) (lf 134156257230956) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1171471) (lf 1080973874818842696) (lf 1171471) (lf 1171471)) (node (lf 1089973376620322978) (lf 8265096200508301541416) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1826967) (lf 129757338239036) (lf 1826967) (lf 1826967)) (node (lf 136905775554745) (lf 6494019617145101828134) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1261056275853262856) (lf 900799095143514128) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 4362575931) (lf 837769591349788726) (lf 4362575931) (lf 4362575931)) (node (lf 1876163) (lf 882780298319200264) (lf 1876163) (lf 1876163)) (node (lf 3473689) (lf 8707664940288851722288) (lf 3473689) (lf 3473689))) (node (node (lf 57727649128485) (lf 1008889885857529880) (lf 57727649128485) (lf 57727649128485)) (node (lf 8486430125394151096454) (lf 8855446071655795523656) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835899593) (lf 17181229094) (lf 136904835899593) (lf 136904835899593)) (node (lf 3539287) (lf 1062953978012991550) (lf 3539287) (lf 3539287)))) (node (node (node (lf 2617319431) (lf 819749701120606252) (lf 2617319431) (lf 2617319431)) (node (lf 61027123585039) (lf 10603823134) (lf 61027123585039) (lf 61027123585039)) (node (lf 53331750363153) (lf 122607895871524) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507191877809) (lf 9002776810074652622884) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 927828394321764490) (lf 1008922875703066708) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 101717107957927) (lf 8264979109117012951084) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101272277) (lf 1071986467847127148) (lf 15101272277) (lf 15101272277)) (node (lf 9445854497302006923448) (lf 140748628918310) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 10551960982613777399822) (lf 8265006115321614434320) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 106115691405495) (lf 105565599039546) (lf 106115691405495) (lf 106115691405495)) (node (lf 7047258149) (lf 93468018163726) (lf 7047258149) (lf 7047258149)) (node (lf 3424553) (lf 7674701315354766327856) (lf 3424553) (lf 3424553))) (node (node (lf 101716168319113) (lf 8855337958876459368472) (lf 101716168319113) (lf 101716168319113)) (node (lf 119311039013061) (lf 116562057658446) (lf 119311039013061) (lf 119311039013061)) (node (lf 7449960491) (lf 129754184122416) (lf 7449960491) (lf 7449960491)) (node (lf 3178861) (lf 1044939574134423612) (lf 3178861) (lf 3178861)))) (node (node (node (lf 40133852274697) (lf 1597486) (lf 40133852274697) (lf 40133852274697)) (node (lf 62126769446957) (lf 954855485616799784) (lf 62126769446957) (lf 62126769446957)) (node (lf 1080978823360086160) (lf 1044957720237375526) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 9445818463007429755056) (lf 101166076100644) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 114910844559503) (lf 6346364587667236257808) (lf 114910844559503) (lf 114910844559503)) (node (lf 9076653869361651826838) (lf 864791188308672558) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2056415) (lf 134149546344456) (lf 2056415) (lf 2056415)) (node (lf 17181868268) (lf 8707664936990316838954) (lf 17181868268) (lf 17181868268))) (node (node (lf 3020234789) (lf 8855364976076177129488) (lf 3020234789) (lf 3020234789)) (node (lf 175926223028272) (lf 7600959383852160712768) (lf 175926223028272) (lf 175926223028272)) (node (lf 1892455) (lf 792711603769704462) (lf 1892455) (lf 1892455)) (node (lf 3375425) (lf 1153051258790969392) (lf 3375425) (lf 3375425))) (node (node (lf 90068884478223274941366282) (lf 123155503644696) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5302231115) (lf 1004399483054063624) (lf 5302231115) (lf 5302231115)) (node (lf 110016382146554406048989228) (lf 15570763880) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3473785) (lf 1071986461069115452) (lf 3473785) (lf 3473785)))) (node (node (node (lf 900803498022609030) (lf 1116994973108994106) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 132503030833297) (lf 7822284270745919422504) (lf 132503030833297) (lf 132503030833297)) (node (lf 729159) (lf 1004410480854859824) (lf 729159) (lf 729159)) (node (lf 8121147495) (lf 8707718976887310499876) (lf 8121147495) (lf 8121147495))) (node (node (lf 3691241495) (lf 756683905322778640) (lf 3691241495) (lf 3691241495)) (node (lf 9150449853405433495704) (lf 13422362670) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 12986944728738600517712) (lf 765686707470549000) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3326211) (lf 1153025969620500522) (lf 3326211) (lf 3326211))) (node (node (lf 127005875314855) (lf 9150296712871999160344) (lf 127005875314855) (lf 127005875314855)) (node (lf 46734412161093) (lf 9150593972437638709312) (lf 46734412161093) (lf 46734412161093)) (node (lf 66528037642313) (lf 114360215797796) (lf 66528037642313) (lf 66528037642313)) (node (lf 3440973) (lf 1153029268692303922) (lf 3440973) (lf 3440973))) (node (node (lf 59927477723179) (lf 7379472335485979164702) (lf 59927477723179) (lf 59927477723179)) (node (lf 100948774286038799349235726) (lf 1071979316391034894) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13503516619794991923246) (lf 129755123646526) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 10939924496) (lf 1153049061109858372) (lf 10939924496) (lf 10939924496))))) (node (node (node (node (lf 1597575) (lf 954870333990141982) (lf 1597575) (lf 1597575)) (node (lf 61026184060967) (lf 864777994974527518) (lf 61026184060967) (lf 61026184060967)) (node (lf 62127843434569) (lf 16376291444) (lf 62127843434569) (lf 62127843434569)) (node (lf 13577312605488510795824) (lf 6272640672762163413028) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 43433863553039) (lf 116559171977292) (lf 43433863553039) (lf 43433863553039)) (node (lf 4094058533) (lf 8855446054063609479208) (lf 4094058533) (lf 4094058533)) (node (lf 9076798002143725928598) (lf 1004417078864248894) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 141303956283625) (lf 7010555472807673069606) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 101715094462601) (lf 1080943082922688528) (lf 101715094462601) (lf 101715094462601)) (node (lf 1423172670715281452) (lf 8855337975369133785142) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 1892547) (lf 1071931485487333384) (lf 1892547) (lf 1892547)) (node (lf 3440927) (lf 936849889374634032) (lf 3440927) (lf 3440927))) (node (node (lf 97318121824421) (lf 8855256894083166552088) (lf 97318121824421) (lf 97318121824421)) (node (lf 57729259970569) (lf 1008919572671742028) (lf 57729259970569) (lf 57729259970569)) (node (lf 136905372803241) (lf 11408998442) (lf 136905372803241) (lf 136905372803241)) (node (lf 3375457) (lf 140750643200068) (lf 3375457) (lf 3375457)))) (node (node (node (lf 11208302727) (lf 1008900885470511148) (lf 11208302727) (lf 11208302727)) (node (lf 26941189365777) (lf 8855392005370522796062) (lf 26941189365777) (lf 26941189365777)) (node (lf 123709085573321) (lf 1044951123033391140) (lf 123709085573321) (lf 123709085573321)) (node (lf 141303419347153) (lf 792723698397610020) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 26939175854089) (lf 14228414548) (lf 26939175854089) (lf 26939175854089)) (node (lf 105015777091735) (lf 109962706092076) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101272265) (lf 8559928836122088685576) (lf 15101272265) (lf 15101272265)) (node (lf 2056427) (lf 9003074048749571244070) (lf 2056427) (lf 2056427))) (node (node (lf 122058542669974) (lf 900799095412162576) (lf 122058542669974) (lf 122058542669974)) (node (lf 864796144299327646) (lf 1008908577555447866) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 7852564549) (lf 9529950222) (lf 7852564549) (lf 7852564549)) (node (lf 3244331) (lf 9002866888664269963312) (lf 3244331) (lf 3244331))) (node (node (lf 128105521225897) (lf 1008889885857775640) (lf 128105521225897) (lf 128105521225897)) (node (lf 128106595131529) (lf 136353267253326) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726059) (lf 12349489202) (lf 15906726059) (lf 15906726059)) (node (lf 3162479) (lf 140750239547452) (lf 3162479) (lf 3162479)))) (node (node (node (lf 79791760605864921497911300) (lf 1008913531129298998) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 62125695639569) (lf 6863008542915004121128) (lf 62125695639569) (lf 62125695639569)) (node (lf 696403) (lf 122606955495466) (lf 696403) (lf 696403)) (node (lf 16846315699) (lf 1071957877390688292) (lf 16846315699) (lf 16846315699))) (node (node (lf 936845489248256136) (lf 8264825971336519286800) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 136902151184567) (lf 900822184887795758) (lf 136902151184567) (lf 136902151184567)) (node (lf 137453853360330) (lf 6493992579054663139336) (lf 137453853360330) (lf 137453853360330)) (node (lf 17248952545) (lf 1062950678538584106) (lf 17248952545) (lf 17248952545))) (node (node (lf 1026915284316102818) (lf 116557896908816) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 141300197744817) (lf 109964048269376) (lf 141300197744817) (lf 141300197744817)) (node (lf 16040927463) (lf 936826793187835918) (lf 16040927463) (lf 16040927463)) (node (lf 3506497) (lf 936849889508851762) (lf 3506497) (lf 3506497))) (node (node (lf 129205167038635) (lf 6862945487022662680606) (lf 129205167038635) (lf 129205167038635)) (node (lf 13893197963) (lf 1044951121154342920) (lf 13893197963) (lf 13893197963)) (node (lf 15906726061) (lf 2097336) (lf 15906726061) (lf 15906726061)) (node (lf 3219847) (lf 140753863868476) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2885804043) (lf 107215269232704) (lf 2885804043) (lf 2885804043)) (node (lf 132504104607889) (lf 105564391079976) (lf 132504104607889) (lf 132504104607889)) (node (lf 581655) (lf 1062965522348212272) (lf 581655) (lf 581655)) (node (lf 16712130743) (lf 8560172045895129923620) (lf 16712130743) (lf 16712130743))) (node (node (lf 12282175639) (lf 756683907336044560) (lf 12282175639) (lf 12282175639)) (node (lf 34638710399019) (lf 622638) (lf 34638710399019) (lf 34638710399019)) (node (lf 141302345441489) (lf 8707628889501600137224) (lf 141302345441489) (lf 141302345441489)) (node (lf 3547567) (lf 1153029268155433002) (lf 3547567) (lf 3547567))) (node (node (lf 1035927981128999074) (lf 7084306412609045069848) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 116561655931074) (lf 136352327729216) (lf 116561655931074) (lf 116561655931074)) (node (lf 108807751488355205487820872) (lf 17181212708) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3440975) (lf 1153051258925187122) (lf 3440975) (lf 3440975))) (node (node (lf 59927477723173) (lf 9150359766565317345310) (lf 59927477723173) (lf 59927477723173)) (node (lf 114912858300559) (lf 14161362986) (lf 114912858300559) (lf 114912858300559)) (node (lf 131957436268774) (lf 127556503011396) (lf 131957436268774) (lf 131957436268774)) (node (lf 107212584878104) (lf 8781713142954398154832) (lf 107212584878104) (lf 107212584878104))))) (node (node (node (node (lf 1335443) (lf 10940039198) (lf 1335443) (lf 1335443)) (node (lf 34637770743847) (lf 9150449838557864919070) (lf 34637770743847) (lf 34637770743847)) (node (lf 62127843434513) (lf 2097247) (lf 62127843434513) (lf 62127843434513)) (node (lf 141303419363565) (lf 8560036937906308562980) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 87420906365063) (lf 131954482479180) (lf 87420906365063) (lf 87420906365063)) (node (lf 169332575715364) (lf 136350717116456) (lf 169332575715364) (lf 169332575715364)) (node (lf 8120901717) (lf 1071979319612260414) (lf 8120901717) (lf 8120901717)) (node (lf 136905641238713) (lf 101166210318374) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 119309428007049) (lf 8264961079325340647440) (lf 119309428007049) (lf 119309428007049)) (node (lf 35738356244511) (lf 8265069186607118663734) (lf 35738356244511) (lf 35738356244511)) (node (lf 1925283) (lf 8707745983091911983112) (lf 1925283) (lf 1925283)) (node (lf 3178789) (lf 855780690384879664) (lf 3178789) (lf 3178789))) (node (node (lf 97318121824393) (lf 9150422813661565763608) (lf 97318121824393) (lf 97318121824393)) (node (lf 99135754527527676485877768) (lf 14227767372) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 9150666052579048063144) (lf 17181261866) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3490145) (lf 140751448506448) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13355835527) (lf 107214597963822) (lf 13355835527) (lf 13355835527)) (node (lf 62125695688745) (lf 9150666011339979096094) (lf 62125695688745) (lf 62125695688745)) (node (lf 123709085573265) (lf 140751649669156) (lf 123709085573265) (lf 123709085573265)) (node (lf 141303419314353) (lf 8707655926492527198244) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1225023080250851336) (lf 1117015865977405536) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 105015642841255) (lf 8265069181109560524844) (lf 105015642841255) (lf 105015642841255)) (node (lf 14564270233) (lf 97865662087176) (lf 14564270233) (lf 14564270233)) (node (lf 17249034485) (lf 792726996932493354) (lf 17249034485) (lf 17249034485))) (node (node (lf 319523) (lf 9150485859658302554128) (lf 319523) (lf 319523)) (node (lf 105565935550622) (lf 8855392020763685584954) (lf 105565935550622) (lf 105565935550622)) (node (lf 15638241477) (lf 127552879132686) (lf 15638241477) (lf 15638241477)) (node (lf 3391797) (lf 8781587024572645507120) (lf 3391797) (lf 3391797))) (node (node (lf 8560118009301034123428) (lf 9150512885654113337368) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 128107668906121) (lf 136353669906516) (lf 128107668906121) (lf 128107668906121)) (node (lf 16846250155) (lf 127555295051826) (lf 16846250155) (lf 16846250155)) (node (lf 3457393) (lf 140750642249788) (lf 3457393) (lf 3457393)))) (node (node (node (lf 92919001325703) (lf 900822190994817082) (lf 92919001325703) (lf 92919001325703)) (node (lf 91882494582086001678942224) (lf 100066832859176) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1728659) (lf 1071979318270083114) (lf 1728659) (lf 1728659)) (node (lf 16712114419) (lf 882795691481989156) (lf 16712114419) (lf 16712114419))) (node (node (lf 12013723795) (lf 6198817656675055681552) (lf 12013723795) (lf 12013723795)) (node (lf 106115288604825) (lf 12482723886) (lf 106115288604825) (lf 106115288604825)) (node (lf 794719) (lf 8560027915313891016712) (lf 794719) (lf 794719)) (node (lf 141303956250817) (lf 936842186350624810) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 1368103) (lf 9150666003643397701648) (lf 1368103) (lf 1368103)) (node (lf 140750441922744) (lf 12885524544) (lf 140750441922744) (lf 140750441922744)) (node (lf 16577847527) (lf 8781587005880947834894) (lf 16577847527) (lf 16577847527)) (node (lf 3227973) (lf 140749837844530) (lf 3227973) (lf 3227973))) (node (node (lf 8633913990596238000266) (lf 7600815249972386922526) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 100344827939109294114947140) (lf 14161133582) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906676909) (lf 15570108476) (lf 15906676909) (lf 15906676909)) (node (lf 107212047761424) (lf 8781695118660283990078) (lf 107212047761424) (lf 107212047761424)))) (node (node (node (lf 11476787339) (lf 1080971125838446656) (lf 11476787339) (lf 11476787339)) (node (lf 1080969475564863632) (lf 8855337967672552390696) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1827033) (lf 1099000916571226162) (lf 1827033) (lf 1827033)) (node (lf 2039929) (lf 1153035864822644772) (lf 2039929) (lf 2039929))) (node (node (lf 12282224791) (lf 92368640737296) (lf 12282224791) (lf 12282224791)) (node (lf 94905178124558541550665754) (lf 14227767342) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 140752589668560) (lf 1153018270757289992) (lf 140752589668560) (lf 140752589668560)) (node (lf 3408145) (lf 8707908131370195288106) (lf 3408145) (lf 3408145))) (node (node (lf 1384489) (lf 8855193843688383250456) (lf 1384489) (lf 1384489)) (node (lf 1630279) (lf 1080973869248512072) (lf 1630279) (lf 1630279)) (node (lf 132506789404873) (lf 12349390886) (lf 132506789404873) (lf 132506789404873)) (node (lf 3244369) (lf 114361557975100) (lf 3244369) (lf 3244369))) (node (node (lf 11611234469) (lf 954849988058660894) (lf 11611234469) (lf 11611234469)) (node (lf 131405532717199) (lf 14966734898) (lf 131405532717199) (lf 131405532717199)) (node (lf 131407344877774) (lf 130855843250256) (lf 131407344877774) (lf 131407344877774)) (node (lf 10200834072) (lf 8781713156148537688168) (lf 10200834072) (lf 10200834072))))) (node (node (node (node (lf 4630585349) (lf 1008898686447255592) (lf 4630585349) (lf 4630585349)) (node (lf 61027123585067) (lf 109961766567966) (lf 61027123585067) (lf 61027123585067)) (node (lf 62128917192781) (lf 950356289404665892) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192074449) (lf 7010528450110397169700) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 113810124955783) (lf 1008919579315667022) (lf 113810124955783) (lf 113810124955783)) (node (lf 11437512784544503578662) (lf 1008900880973807660) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6510288921) (lf 1062977069569114216) (lf 6510288921) (lf 6510288921)) (node (lf 9445854497302812360920) (lf 855775192826740774) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 3959676955) (lf 102264245534736) (lf 3959676955) (lf 3959676955)) (node (lf 34638576148527) (lf 123157516910646) (lf 34638576148527) (lf 34638576148527)) (node (lf 8929278100447367282850) (lf 8707908112678497615880) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162407) (lf 1062946276330930224) (lf 3162407) (lf 3162407))) (node (node (lf 128104447402121) (lf 7822284261949826400280) (lf 128104447402121) (lf 128104447402121)) (node (lf 110514274869385) (lf 16107044940) (lf 110514274869385) (lf 110514274869385)) (node (lf 9150666052578913616040) (lf 104465416306736) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3178857) (lf 1071986466035187820) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1122313) (lf 123156241842222) (lf 1122313) (lf 1122313)) (node (lf 35737416605737) (lf 864783491727212584) (lf 35737416605737) (lf 35737416605737)) (node (lf 132505178546321) (lf 1004399485067329574) (lf 132505178546321) (lf 132505178546321)) (node (lf 9445818464107210014896) (lf 801730897652367396) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 9731956873) (lf 16107724912) (lf 9731956873) (lf 9731956873)) (node (lf 7010591510958326464662) (lf 123156845821996) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 761883) (lf 107761266884616) (lf 761883) (lf 761883)) (node (lf 140754267570412) (lf 8560081977201117233194) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 1368227) (lf 1080943082922934288) (lf 1368227) (lf 1368227)) (node (lf 1441187619047702576) (lf 9150666026733141884986) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15906676901) (lf 17181032462) (lf 15906676901) (lf 15906676901)) (node (lf 3359035) (lf 8781695110963702595632) (lf 3359035) (lf 3359035))) (node (node (lf 8560118009301034107016) (lf 9150539907251877609496) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8560262138234951729288) (lf 136355548954736) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 62129722712141) (lf 1507388) (lf 62129722712141) (lf 62129722712141)) (node (lf 3375481) (lf 140751447654460) (lf 3375481) (lf 3375481)))) (node (node (node (lf 110511187435657) (lf 954865386523361338) (lf 110511187435657) (lf 110511187435657)) (node (lf 97318390276241) (lf 8855274917277769089064) (lf 97318390276241) (lf 97318390276241)) (node (lf 12544308438262711230546) (lf 116010288382000) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 16443547861) (lf 1071946878650122276) (lf 16443547861) (lf 16443547861))) (node (node (lf 14228324498) (lf 711647911062257680) (lf 14228324498) (lf 14228324498)) (node (lf 864792845495894168) (lf 1080969471201902638) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1827023) (lf 747672308961034248) (lf 1827023) (lf 1827023)) (node (lf 3162371) (lf 1098971775351881770) (lf 3162371) (lf 3162371))) (node (node (lf 88859811084653856798556166) (lf 7084261376612771282968) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1614019) (lf 9150512907644345892928) (lf 1614019) (lf 1614019)) (node (lf 15503777959) (lf 97867541135396) (lf 15503777959) (lf 15503777959)) (node (lf 3424585) (lf 8707718984583891894322) (lf 3424585) (lf 3424585))) (node (node (lf 33538393350187) (lf 9150341752166807830558) (lf 33538393350187) (lf 33538393350187)) (node (lf 12249124504285802504260) (lf 1004399483456716814) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 13503521126143666995278) (lf 2097212) (lf 13503521126143666995278) (lf 13503521126143666995278)) (node (lf 1008895936393117712) (lf 1153055657777070142) (lf 1008895936393117712) (lf 1008895936393117712)))) (node (node (node (lf 11611021451) (lf 13087801408) (lf 11611021451) (lf 11611021451)) (node (lf 3959873587) (lf 1080956277062467624) (lf 3959873587) (lf 3959873587)) (node (lf 1728711) (lf 17181696184) (lf 1728711) (lf 1728711)) (node (lf 1693419988264484952) (lf 8781713118765142343716) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 153933305790472) (lf 8855211853688846254096) (lf 153933305790472) (lf 153933305790472)) (node (lf 104466155454634) (lf 1117024657037197358) (lf 104466155454634) (lf 104466155454634)) (node (lf 106994141370981130044981282) (lf 1044936277747367944) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522833) (lf 1153051258388316202) (lf 3522833) (lf 3522833))) (node (node (lf 26940786663433) (lf 94568200896536) (lf 26940786663433) (lf 26940786663433)) (node (lf 13490512007) (lf 113263120072776) (lf 13490512007) (lf 13490512007)) (node (lf 128108608430249) (lf 127554489745446) (lf 128108608430249) (lf 128108608430249)) (node (lf 3473749) (lf 134152767569980) (lf 3473749) (lf 3473749))) (node (node (lf 15906250925) (lf 10603577374) (lf 15906250925) (lf 15906250925)) (node (lf 8781650092566125265038) (lf 1826876) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129856946225) (lf 130857453863016) (lf 62129856946225) (lf 62129856946225)) (node (lf 878294296917508126) (lf 1153052362329145452) (lf 878294296917508126) (lf 878294296917508126)))))))
set_option maxRecDepth 524288 in
private def p30719 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12941605171a2be19f28b7c4e101ee04ca8b6c6530d8d1e5e24e87968583040c865867c857f0afc24682c0a2d7038c86f50f389c243ca8b4c12522cf433c1a3516587e6029a8b1c05f2079458626e86db2291457e81c87c0a2bb1b448adc26f06b5024e270812d012e024c87647398fa61ce2882c4e101d612cc097812d09ea0d3488250e7889e1344808865521cd456687c8346a2af194c33e44f189ba10ec25784f0a2ab0a3c6b0515389a2195487147518ea61d423cbd0110f2e1e643e491518caa19f28a7c239068d1dc63dc8770a29b011c083514b8cd2405a8a4c44109ed451e36984f4a28b12842b3867ea2870c9c1a9514188aa133a89fc047198144f6804801aa277014489cc07d21d944de35686c0a26b19bc35151338b9a1abc35f513189c20ca409747158ea61c52897c2951c8944b6081912b8f261c163e28704a25319b4335851ea1a3434409251278d621b02892c7470e9e1f4c3cc870d0f2e049425f84e8a2471c040815121847236b288fc0e506424472880c4d7023e139c3c787d301c60c8c8805103a2061c3288ec49f09ae047c8898124a1ef0fcc2f847138e2643dc1a2511b8e9e435c093511988a2119288bc7990f2d445606a8284a22740ac081511181c64392887c0f5221b0dfc247510b84760d1a884c27f1eb1441e27084b905b603ac0969105823201c401590eca2071f4c3c751018e1a0492878c4e1065643c204bc0f5012d43fe049812ca1bf126422790dea1fb404487dc34321f31e5c87bc7990e9d43d625a858d0d4d1b6626e84b10db143ce19690f181ee04ba877c31f1ec943b606c801aa1d7137427a50db89ba436a874c37b0781438622784d121c1439e81d845ea1cb136c18b811f02491b6636c84f48ef70e643bd875d8fa21d723bec7c50ef9438e227849321c3117c81d9010a1bf117c08190dd8ef61f4438150db8962435286cc6570cb6147a86bc7990e25435636584f4a1a71e5c3cc87c8a1a30d0c867c70d0fa61d1a831c4dd20c505260108148a19b1294083455f8abe157424750b58b6a17ba84dc13f0abe426a354c13f0d520ad4247855f21691aa609f816f05c219b435450cb8f921c263cc8708a19314cc2cb50c78a6a165a862c5330bb1430e2d7807303f6075a848d0910e311cbe2aa872ea18312d424750bf8b5e074a3d6c1430f5942f62d3822100de071a3d9c5550332424a3a1c7b30e8542ee0378219038d42e633790b7896a164c35250b5807605c2859c72b0e2d42c60a1864b051142be38f8716a15b0df41e050ab83e601cc0e850a9842e0bbc0e281c309f600140b145cb8b4a172a853c34b04f142960f981d6a13f17ec84f50a386fe006a850c14300160a22802c5a72009427e2d185c4a13b12a4247509b807605ca354c55f091d1a86350847b0d511cbe01a81748dcb1cbc37290608dbf1b7c00347bd8b6e133a3d5c7bd0f55096639982588e17041c377c6ef0e15054e09e853902a5426629f9097827a054a1bac35f06e9425601d848ea12700d40b850918f9e1cd2847c16d02de002428581d8a11b150c0a7c13d029d1eb606a906c8dd31ba43d6471f8f9a1c7a845c13d0a8a054a391c54f0d1e165a370c71f0dc21e9c2e246e58dca1c8a844c5a50389421e2d585ad099d421632786c4a1070954399c71f0f9a1cca840c51f003605ac28f801b0ce641fe07c82c68dc71cd43718741061d41d6390872d8f9e1cb20a8c18f027a0544280850320e941f62d781d482ab04f40aa507b86be15141b8507986be15141b95077827a14e40a7472b8f9a1caa83ac17100120752839c47d058d41c625b83c0a0df1ef43ab506d8c960a2a835c1a1029b04f40a65069827a15140a850678b6a0752832c72b0f9a1e9a831c4a709e5418609c80290432057a82fc6f501531f4c38640a7814e0024054505d8c96198282cc2a505c524c6498905d20b2106c20289469263417c82c8935081224c282fd05f16ee102c5be505f8846105c5b8505d885210742088b90a0b7106c2b38fe8a0b324ec49f840f125d415e013854b02bd41560de81b50a721652829c07b099d28761a389dd8f861f143a5476183be0bcc54d46ed93ba274c50e856914351bae3e387c90dd61bb43b08709072e41462378104946f1ee43b049df89ba12bc21e84f2812f025c09649dd946e277c2b389dc946f15ac2b68a368b3f18d42cec59f0a021672827c63b04f1413626e8451094e123a825c18102f2335a818c4dd09621b5427a4c6789be40c2632cc6718ca123a824c5b703a9411e823860d0c163e62823cf110c0e3c4a822c30507871ad4359851e877b0f0c23c83bca0870d7c231854106e9410609e854502a916c62d985b1099d40fe1e684cf0b62100281ec4b7023140ee3c890398fa21dea81bc3c707b140d61e784008ee71bb43b9503389ba10bc818c37b07fd40be35886c48beb16d40ec45f38bea142c2f9502d820e40ae38687d30e0140a616a902789720462812c1d50b6e16e426750238a92169c2f150218a6a165280fc3070685407628585012037020c2ec50198b9e175c28f501784fe0a8280ac063077d404e252867ca01f0c6c807501189ae124c26884e8a01f039c092500d89ae10ac24f84eca017134c26b842109cb127c272500980ea133a803c5170a060552802c139043e0bbc0e2500381aa0a22800c1350291) (ReplayFast.packedGroup 6 0x1344249841906ce47b204cc0990035493601a8174a4970de447f5249a206139a923c2830ca149162a28374a48703ac09652419be635f40be8d66a47f123408c523d8ee21e5291dc0eb023148e623783e6a46f101c1f251b3a366117a91ac321023e4752919c0ed21d948c61bd8448a45f0c848a5512589264492049c0eb012548b62d485d8a45700bc0db522986ca194c88c477b86ce13543bd845ca44f45c422f52258c9e400a900c7052401488e04f812ca44301c4042521f895e13ca828d051072948760b386730ac1486e07184a5011a444c09145898b2616241b852198d62485290bc0e311ff023447f47118ee21c42886c0332219485636186c1099e14ec2d685d8a427127c89252118206483e238867ca41b4024042520b894e13e2904c3cd0bd20fe2903c78d0f4148168fb90cb233d480e03b9066a4031c3c3b788fe820312ac32e911902020d942378394a3ff02148fec00900cd47ee2d883f707a1355e0478d56a3f345e48d486c0a3ef0394083502586f20f9a07cc0f9204947d625886d509f147ce054878f09d140ee81d845aa3e302a409451ef88ba40e43c884e8a24b134489251e9812e030c03e91e8a3db117481c879109cd47ae3b987baa3d304b48f3c0f10035479624f84eca3c711f409651e18a820dc28efd15f08b547762ee83eaa3b712c42795091a002424412d51d9878e0f9a8ebc4c107cd47262939000a24b139c3c8910fa072427a880c4e72076117a871c55b02e9437629b8370a0ff059483f4679a1ba19e285dc1070e0a42ea86ec46d072542fe2b38680a1771e4c27650a981521e3c27650a58d620c021f2c3c707c9427e32a845ea11f437422e50898cba446282bc66f0d49412e1bd83b8a07f00c4247502581e6006a47fc4d923911196228846489af135c89247d3826e42a2375c4a30dd51f460a090248f9f127c88047cd89a2438a3e2c4df207d1f0e11f88fe829314c40a447b989c2443a3dac141211d1ebe291909e8f53050485f47a5828242923cec13721751e660bf904a8ea7060c82b413982724222093c4db024d056e09b815a89db135c276415f826e057a0b1c13702c5057609b815c838f04e40e341c38272070a0e4c1390391071609c81c4839704e40e5436986ba0da21b5c35d06d50f9e26c83e688bf113c22f445b889e116a275c4d709d5048e26d81228253136c09443eb89b20faa1f2c4d907c90fa626c83e88e531d4c39446fd8f321bf227fc7cf09fd1d563e787548e831f3c3a047198f9e1c623c6c7cf0f511da63dc87688df71ee437d47278f8a1c9a3c5c7c50f851e163e887848ecb1f443b247378fa21cda261c7d309851cfe3e9873e8e8b1d143da47898e8a1e923acc7450eb11bc63c686f08dbf1f3436f47878f9a1eba27fc79d09fd130e3c484c28f0b1e2c26144738f0a11ca3c1c78708e51b9e3c18472800f1b9c0034161826e05828eac0e7024b136c09251d3893e139e26b84e681af192c06b82a905114746075812ea01f136c80751a18972468288ac1432229451e26e91468e5f04fc39750bd827242f285cc2d32171424e09f9092812f138404b505d8a864172836c14320d941260a09048a06b137c81a45f5828217d21b9c35f06e5194622a865082e704fc0b94175827e05d20e8c14103a113de26e84f689e713742794171827e05c20b7c13f02dd05b609f816c87a30d8c1e8436f86be0dba1b8c35f06e10fee26f83fa89f3137427c438786c20e1a0ecc14103b1074e0a081d283af05040eb41d5828207521fec4df07f90fe626f83f887ff137c1ff440189be1002145c14305150a360a1828c8513050c144428582860a12143c143050d400e0a19002a05303bc814412d89c204b2098c4e1026145be196916ea187050486147b3827e1eca0a8c1f102a1473e26e84410d9e13da099c4e1026504be270812ea39b0df424751cb89c2025c03e80bf003603c409651c9824613041f351c78016037a8e2c0e509cb127c26b810722561392385c70b0f354476071911ca38712d4364858d0d3d47062ce8dc6a37f14342cb42a381ca0a8a8bbc4510cbe45da8dec0db237701f400d51b989be0dec24750ff89c243fa1d2c3a5091d46de07290dea36b093c30847ab8b8e1d5e3d587568ed71e643b5475d86f240dc1ca875d0ec946ce8af8680a3630ef41dd85350aa6165a274c4d709d146be252804b0ada041c865867ea35b136c0718124a1ab137486a51ab88d61c328d4c6af0d5a147a3afc7c50ebd469e89580fea34b17442e6851e89eb137436784f4a347434c33f51a18cde0b54353514989ba45228cfc6690cfd1d6e3b6875a88bb113c22e519d89c212cc27a446588ca0db42ec519ba3020d228ccc65521bd45a626d91688e1b136c1a387470e961f4c3e2870d0f860494238867ea32f0d9c7f351958eda1bd28c9c24d068d46463538553091d463e1b38392a0cf0504833518d81c6040a8c5c1791b35462618e8aa0a30f01140835185946e1c1a8bdd17b0f8d41f62ce8e028dff1d4c37f46f981fe1c1437c476d8fa61db247fc24d049623fa084c14120f903fe084846b01fd460e36784f0a303040c8bfc7050e9545f63cd8751069145ee30887b78f721eda8bcc66d0aea1a7a8bbc36d08c945d639c878ea1a3136c8685173862e038c872c343219e439288dc4db0472022c88d83448583)) (q (ReplayFast.packedGroup 6 0x17ac1c083f8a4d7102c935534b893613b29a4c46708de139c8818124a68f01cc0ec53458a6e0ebe1d783709f273e4c78786091f214d0e2b4856714e937fe7028da90c1237fa9a0c2650bdd3ace3db879499bb09bc1ac4ccf8a7a15043634ccb999e061c0c0818b1995333e667818902fa3372667ceb3199d3afe75f8ed91cb6077478e4ebf9d7e077c0f48e249d7f38d40f18ebea67f330c6bf817b1ad14cf606080cd07f54cee77c81e31cf94ce630a90c8a5273ae471881e31e2d3b9e77392931cce07b472a529383d207ac7d44ee79c623cac0f78f16912f0bcc7734887916a225c443841f1101225e2128419112d22d645a8885081e227a880c4932201434e05e8e818dfe1e6a414c4932525209e413827f105138e64b382e49c4f389c74081e11c713dbe0e08d969e0f434c33f4eb383063842721c1a3029938ae7848e4503d63dba70dce1b1c563c1c0ee8e429c5707840f28e2a9c373b1c75981eb1c354cde29f814ea49b156c9265335894e43aa999c5510ce923464688421085626c2468c8d1083e2332998c4d309cd4cbe35b84cea65b134c20f84e6a657025c8de5329813e027400d5327815e34fa1b5c7932015001e003836aa64b191c1f9863ea64704fc09e81b8a53b1c14990518589524a721ccc4a50ace011c0839185073149ee252927aa6431294081531fa0321b0a98ec55f02e903d624580f507f64c6e1e7801aa63316b41e8531789520f026c1c20d1b054c56285859488e70f9c3b88472a44b0c0c91282fea627014c00d531180e20292987d04103714c3624f84e8a6171414143530980c2033a983c7890e394c162c88644a60736646ce82f31b114c0623e848b077d49f693e91d4a5ff149c80090af02bd4bf61348358a5cf144c33052a380c24b9a933d26706d1452e0ee8f028f4703c409746f181ca4a8c8a5404f8ae6013c37887a2a5f70fcc22452f9880e4bde1e383e8a5eb175436152eba45e4bac91a51e781ea479a979c5dd15ed4bc63c5867ea5df0d9c6f85171a2e2116a917c0e7245d4bb628985d8a5d7435c39e52e9815e34f2973c591087e0ef296ec1dd03d607a476d52d183c6079478f52c981a603ea952c50d0cc131d62a1815492cf0b5c63a92a512ce1b4c1ac825d04d245ae4dd808495ab2c8c88f8ad5064227f288fc325063e28324ddc01101bd259e16b92c905b20b2c4dd8bbd16462edc249896725ba4a444cb49bb85ae4b2416589bb05964b2416b849d25ce447c9688b1b140e13448b5511f893a19a4967911ea5234a4408152e78caa447e58d8b391462447c4e049bb93764b9632a8bb293772cf458f89bb064228d2971c5d504054b86071911323594b7e13f830b1b61259e07380e512cd4b7651d911f139526ee4dd8a3517662cf4073914b0e7640e496d8b9a9377125c25289baa5b7135422f52d987620e8424745538aa6154424752cb89a2117a945c41b0ef5472e96b86c30d8e1ab48afc5430cc144be26a8fcfa2be117a7b8c53525153a160f181e91d8531de63b8e85225e3d72742c2910526398a63bce851ee23f3a615cc2b18ed31d616b80df00220b2c16c834d0696002c00b801925961ab496486af03b20ce48e586bb222a31d2962c5d5010931d61a68311258a36f41488e0c985730ac1488c74a5af14fc96b51cb8d8e198428085430a6a05d410181b923960212965c2d701be0b2c964911505b24b2a96bc20102a94b2e1a686c30d8214ec330800b0a1a05d496552d589c20ce2969c66912314b4695989c1259f134491352cd81ca452a965d0c306960d3418892c51b2e36b46de8d8703be0bcc1028a9b04020a3c6b74ddda25a402a6ddc0e5020531de6ee8c771b754b2616b82d925571ac495592c781aa037a955c301069a4aaa962cdd1069a377a961c4972583195495fc4d5244d4af624b92bb89aa19543349226a5730d9c22e52b78cd22c6a95ac67d21a7434c27352b38cd22642958c669163d4abe252878b0e0a19fc23881029adb19348014d5f8c96400a644c6b10d864ab41824c77851e35b263ac2951abd30ae6158db0986b10d427b4c2b8526358a611cc23191230ac1498c74984730d463b8295184530d6148828f18694ab60fd8108a557037c06a92ab0d621b0c0fd8304a557037c06a801125561ac418281d50a2616bc33086bea557140c0ea92a98d620c127b8c28f1ee14a9e0e7851ea54b04bc07880dea5471cf43848102a54312bc875529f871e37c2396c72d0e694a761bd843107814a6e21584eaa5330c6c07384d706854a5e03182d101de40f294ac37507714a4e881927ea5231c143c99010a51f12d42c683b8a26b0b3c89a40078eb2001a946c05b00350d561938354a51714cc363528980e60752943c02f00c94a16165826b06a94a0e02480baa5031e6c37f80baa4ff1344273527da206404293dc0470ace481293cc325011604a293bc321023e1e3c05491d4831b15a41278045031949d6267830324e716e403d81d4a4e30c8c093526f8a7e05522c5c57f0b16147a936c04524aa1f243848106a4d7023405b5269811a048a8e2c0452389499e3ac871ca4cb14f41b85263813a04b21c3c387091d49860469024a47348e4091525fa22e13a292ec5d106e1496e24483c0a4b303bc08c525786f60fe292ac5690d01130e1e384c2a4a715041b952518972163c16e86a6a49f) (ReplayFast.packedGroup 6 0x13448f6513181d644c29ddc4b3228d45de2549176a6371c4c09343ff87fe0ff41c1931aa13b114484e535388a24a1e26791fb80f247ea80dc3c726a53fce6e0833d1b3520de1908323106d094e36993348157457428e836300320d84283808320364f1c0aa80ab04a61b1c1ad80df267a197463e88871f7e3fcc73b81ef1069094e055915d0a3a1b349e8825318fb0d7c1b0850f0a0e12a49df4253a2ba02ac9dd8083278e31f428a801503ae406c44392868157141c04193c702aa31f428a801503ae457480d851d015a0d8c1b0850f01960334061835b27a24ee4366833b06be0d8c28a845306c2143c28385ed088612a41df91190b2e1adc2678177274602ac12953d18032037a9e3c6d309ee03341ad53bb86c614541b0850f27754a1e6c98dd51bea079c41a4c7da2ba1ac4041901b0d8631f428a8015069e07541814c7d8a2a146400c801522860a24943451d8a32141c06e915d0a3a1ac480d86c50d861b34330451d81ba145428c851d0a1e141c9e3866109721b341ad835718fa032408c80eb06714f3e7d08f7b052a39329e6c47b05894f2e28785070b36332c2cb53c78a0e4f1c0ed81550a3200649e4c28b18554f1e0418834a78b12ac88c53c3894e44629e0c35f06c2143c28384af087a4efe1dc83bb00c2165a9dec4df24993fae7f48f330bfe3faa9ddc5ef07f14ee62f78400a0371454283901a9c2f22fc67ac5dd108d33861af836308a64cbc88c4ccb887e38d23cccccb19ea1e6470b818519c14ede1af8361096e0efa9dac26306b54dbe02284e4908309ac1ad483190ca208400c8015001e20c49d5830b028e210470e535ba68e080a947c6b10d85452e8a58e3ea02b12dc1af83610b224052926c36308a6223635884ce91072234203841911052236446840d11010fa625d83e89d230d8c22984ce9c6b0d7c1b0805f096e0eea67acccb19ea38d40bd8e90a0970d7c1b0928e9ea7069483b4c7d89720b6c3378c7d064e03bc8d090290f5a0b140cf93869c9f12e422983610cde03bc2474c7d859e1a8a414c829024931c60468d2a989b09fc6d84c4b9ea6393c1478f7c908307044204c4182aa097484b489f908220441b18361002a003c3f080a10116100469d85dd113d2fc644e888b06ce22c23d2c0730f492ade04a83cf07f52a76218904a91f323e454e808b11f923e604888f893d7137c26e84e113d62adc0488a9e97c32fc463e820f041208546208c4d26b62f825f8cbf117c2081c1068c4d26de31025f8d24d188208149018c4c91f3023447c4bdfa15204a2129cbf517b22fc4606806f04a502ae0558c4b18e208845ef4b4b8a7a0dd2493c92716a610745a54c2d985a31440f18c8298b331640f18c8ca767247c1908918a763137c26e8448a75f00fc05e52ad98aa0c0a605cbff181607bc5f6528783aa0c12643c14302820c1262ac0732559313e62a8c4f03ca321a62ac1e303de31523a9c1370ea53086064928697872f0c61053a1898e13849d08300a75b135c1a353ab8282075c28a801aa753140c0a753a5a74a2fb29d3c07303a14e965fa81dd17e145f68be9010a7472fb460581eb17e94e861568336a73f15540b7539d866e0c029cdc555055a05ba9c7d0af02b531ee08f91ac9863067c9c74bc9984e2f240c48c7a97a3142c2ec4bc397862f440c28c309787061c5e153998aaa4e5e31490c8a72b31746138185179131b61da8068984330845e3818918d94dc636093710d894e4e18b891ea72302345ec538f8aaa00bc0b9538d95e2138450c8323164d2f0e0c58bc2a703156c0b75359806a05b2578d38126b127ee26f84e1121e27ec0468af095b32b640468904a6d3168c2e3535995ae138418b89fe992f4d646138c5d02ee05e40c28c4118362f2262bc02f02e1311e017816c815702ac62b4c1b805e2f9e2aa817097c72f8c5f38c1b030e311a5f3c18102f230c25f1cc2118da05f461f4a85898e4bd24ebc9d71499084e109936893af137c2ee8a84844f27841928a568427137c270808f0116275a108c21117c6084c1134be397c6318a108cbe7192e0844638538b8a32006a5a4c49b16914e262708336a70f05c4007851ea6e705ac1624c43804e4dca113c22704462f7c9ad8c3e97c708541078be326b6310a9c2c197005e4e0e2ad8170a703138418e831514194dfe013816098af315c1038be6a6ef137c2709376a6fb02b4053537b89be17ca9b5c4df09c202b405a936a9877180c5eec5490ae502ae26f84e10412083c10a8c3b17ba00d403880aaa6f300a41129372a6ef02fc0535375805e006a9b9c54d02bd094e2d38252a6e3175436e536f89be4d9e2da9366a6db188c2f945f580ee17d29b5c0a717c949fe249927ea6d3137c27089cd011a29129b3c55b0bed4d960af93638ae64d863c487248e5b00ac05142538e5a094a9afc5f90be54d762ad9092a16742cc0e3535b89be138403b803501554d6663d8c5d030e309a9abc4b321d53e6e25c86a6853f39447cd81871e290a7614f847105394b260c3818919e1042e08592c8a6ab007480050f78b52156c30c90f68e670eac83d472d8e5a071a12bc0290a96083412b873302bd4d4e1bc840d07cd4d462ee841307d1223e448888f00352df65be8b77081a2e425b8c41f16e14d3e204840f16e92dc6209842516e12df6203841916f942262559088a69b))) (q (q (ReplayFast.packedGroup 6 0xa648959115133209fc36880831eba0c2c4bf512b81ce31748959320a05740ac4e3511398aa0c12815c7f30132039c33492bb01321cde0738b3d246a40ac9904099a226508c4c887f32226508c04c84d30e6d2c3e27487930f16455a39bc327093a1b4458786b1250a194c361830112f2175413e84e912fe1e440a382978e6e0a5a5c0c07301090266a11809905961274269899912f22e04368826f010625fc185942f13150266269849d22ba2e0204ac0950131516e0e68302a227271c3f9911301c6516a95dd2bb0581516e2528b1f064e1b4458786b102064a1432986c306021c0c54985d504fa1cdc55f8147052d444ea2d9112a8c31ab4a2f51f18a86425a889c0e3094a5114889891b15a6040c04591f10e01517e1458c76a227038c252911318f533763688cdca8b72cf4368915d19ba0ce4165808328be26eca2d545f829a20c445c945b28bb00248de545b95fa2afc0e88f6ea88b511459e47098e124632a2cc32515f9515e7708ec303d238a2a2ac70527ad514e10186af268d514626f837b2139513e20e944d86f25012a25cf5b176551262b684d506ce477aa23c165003551161918afca887134c274543f86720d4aa1ec49d09a613a43c780a9287a48d4465543da4f248d44c0542f84563c92915d22b037d2e8e24e84d31745455e8ab8b0ea84b0c8c63d52bb8ca62c3a5c0d1f3170141ce23d9072a45748ac0334b8193322e04191898a97632ec448f4b5d862231ec5ae8128976331ec1918912970323544cc942f13152d760458ad6961f1b4489347f3a84a1fcc5b690f1131e19a406e8bb101ba127495d47f3a84a1fcc5b648a1880e2d723f9c8a1177622fc587898f176a12745c087f31bba510a5c0cb0f131e2ed44e4849d1bba50fa587d0f108b2493c5c08b0e9747195481d48a1977622843298ba3131e1274a1e8bb5095244641af9443917a50fe9958958a87b27246eec0e51bb92e8e32a88a0931f43c459048ada87e04ba450c49d09a619dca1e898f0cd219f43e491172662100c210840712b2025c03e88ad18fa46f428885171142026c2f78c66915b22ac4568ba323ce510604d812ca87f04c403891e6931f43c44c79211893a13a43c9878b0e0a4842a1ec49d09a643c4a1dc45f20721f0433e92c18cd22c82918c3bf24620ef255bc37b156d2e06334849d25822e02a19c6690cf940ee20c83672076139a53bc8f3008e29daa12d433284950e62109330a5772c8495d8bb4a79701f425b916300be122c076923327da4f2c09f813d019a06d2a1bc6c525ce0752a1ac419126950ce06e8bbb09a6127427487912072427c5da5431859a0374358832722860c0c180807303e60a0c62a81d50d8a140c3304bb1a5862ec2a17c11f0116049aa16cbb5285719a43cb5425a84a28e2a14c37f27d90be60e082f8a84f01541e0542593922eeca11c4a528433174a0fc7930e0a4632232c4a908c93176269930c97c32f8462e541da00642c428285130bb21b12a0dd12b2619506632986c489cb109c02384d309c9505e11d83150bba0d0430887b70e99505659c8b2d27cf19549f354138ace15a4476541186360c5c58553d9a7b22832a07c08b084608ec18e940d868e502e3a686fb01714f762ee92f723d6183a7add3dd08e23d6a97bc5dd25ed5026257842f21d1459e045831d22ce04a28d5c11f062e46ac94654078f86091451e5405878e0234091871107cd500e1268247147950061839172a6370c341228348a51b047c18b9168a3330a2c1644f5b89aa46627a8c0db00351706257842f06f64a341e044ff8b8216fc27f4edb862e038c63d902b21991eee08f831706124c6a3b5c4230b860f7c309876b0f75248620d842312413b3e7bd8ecf05e63d42653c6691619327e6378c9f0c06329a763cec71dca3d7c1798fa89d8f3d6c76d82ed1d8d3d6e17a82ef1eb54ffe1b08453091d4ff628485110b2a4c8a8efc49723bd3d16864853317a13b0612385c31e79389e7138ec103d6077477e4ec19e8a079476053fb8a06142c2cd53f981da00f29e5d3cb00be44e49fbc5090a220dd42cb93009fcf0d9c2b68fe6a7eb050c09f82c4a7e70a2c16253cd81de4f3408c53f19e263c341ea8f0ea7df0dfc01e53cb80be4f2c9db53d9862e4f629f6c3c1077614de29b8374a7d700ac03448a781ba229c45490eca7d33bd47b482f31f7d454624b9150928b108c20f8409128919ee97b91eb0c2111a633d84690d011dee20d85670ef54f9e26a849727cd45ee32a8497049a15a48bd9254a7cf159c1b391dfa3be1a029f2cb8b16422ed43349170a17f195426a849708be4b0481c86690f8242fc58853e381de0174402c2d10231200e4018805003545c625084d506ce19548b852e78a064b9a9f0c309048e0d029efc4af085e13ca9eec4a525814c2621f9308a7b710dc8f1d1e309e54ae626a92b892e315a42b38970a7b30c4c503538786ca4f0a823c13f270d095e0c082569f27411c7c953d7894a461a945c49525154f562529254a40b1294902477b892a1dea9e9c49b217d446e18e911aa6d702bc9b549d793ae2a529e3d38d15c52df65b88b7ca69f104c9a747238a6a1c8a880c4d122014b460ee92d0a4f3039c93c53bf894a467a99cc4a523ed30860cb8c208293153c99c410b805a042a09ac135029142ae0a090aa83eb07d43d451ed8926) (ReplayFast.packedGroup 6 0x48404c80db17c222e41d78e2b0d8a1ab41458ef906721abc040889f1ea203e47674ef98cee425c8bb948c9d9f052c0b291a90ce60b12715d2d7075f040c3298be101020ebc36286af28dd0ebe09083530672040c329833b024202640298be10b9e175c45c808101b60d4c2fc84510cee227c7a883af1c5612a41bf8bfb057230aa715c5f90cee4d0c8e043af9c56511c0b29119036a0ebc0db489f8bf2143c2f7889e97c30cec0908099157e170c5f0926f1b912f86081865306b60cec090809900a62afc2e1845113d61ae49e740538676048404c85f917c2020c055835302423b3c09e814d02aa46f4029853928993b3e1a981211d9e0ce2724c5f90cee1ae47a28e489d9f040c329835b01b602ac1a9833b0242026477c8f7b0d8a2a9c35686af0516074ca438ece9ef717e433b86b91e8a392451e8a9f0ad208dc7884ef98bf25254a4c91bd105e170c9e7410384a6040a1aacc7520f64f0a14fc16d02de00e42af41038676048404c85f901b60a7c1aa81031df13c56a1e83029df31ac4331941d216238de89386c5069a07ec181410386aa0b2c19d81210132040c4e346638d620c141808c55069a1b0a081c4a501c6040c3778a930f964f521aac29f01b60cec09080990bf21ac463c8355287a0c141818327069e42c489343558676048404c85f9053e31e406d835525623dea1aac6b10676048404c832706aa0c0418181431c6e07344e384a501c60b0433188bb12aa006c936907f152538de4aa8abf291e092435e8f1498f31ac4228808300fa2f8463c834f18fe485263cc45106062fec3e84be180fa020c35880db08a2450ca0e830503aa1f4462a900727462f84550429f8676048404c829f1c6e31e41658ef89e270d2c6f54ee7869a37446b2828f1b6531e614f8e370676048404c8c791b9a1eb432f8ee718823d5c7c0828f1ca53b9e35e8dc90b862afc12e8ef89c6f4ac4160898c98f30d6c6e6833b0242026414f8e371dce410c23087ad0cbe196435b8c791e2647c27bdc2c1138d3c4e09e808101b637245fd85f908a2133c670801b01f2059416286730a3e16c41e68449128a4fc42ff8f9498f302042fc8451040651bc2dc84cf09be11244a28c789dcf2afc2e18fa108a231d435b89eb8bf202145c0920d00e2137c9d289eb089225145f24e379c6e0d6a735c07b03b139361bf909c9c6f1af46e64e2b82860a2c15b850d0a3251d2654c6bd18551d8628292ec853f0a7c3b08351069609a4131814d288a39ac7d78fdf0f5a0a3c7b24761853e0cec09080990cee1d8488a82e51952020c71b834d0d8e31d455f85c31c5651e47e54e37a7de3b9c63a81a91fb63cbc3048fd8995319dc17293ef0242020c93792fd069a1af47b18fad051e39a23b0c29f0676048404c82cb0ec22f8e041814d1c6d20c60f48e828ec3020c16590990bf219dc7a28e4d10621d842ec91770cbe4d0c7fe476186b20a9415782ad059617e428b85a90b5e46f43b08be313ae32a2726c6b90d7a2afc724d0990bf2114486193a51d7e133c9a185ad08c90a7e19d812101320a7c7898e4d27de44547bd826904c60d3c0a68e491ee60a3c7a64f7b8676048404c829f1e263934a1f4f138d8e0d6c82180cd1f463e3c1ea8f969c9b511419d812101320a7ca4880831c9a0d3ca438f869c9b053455f85c31ef63c4c0f48e4ca9230cec0908099053e02ac134808301b6524436286ad0d5e0a2c0e9807d288e446482094991c4e20bc8de549198ea1964a4c8c750cee01f47a88517292152660298165036952462fc9499292220bc1858862a92346f40299490a93317e47bd8f0b0b86182c4178f770196524214fc0db0bf20484a4c86bd053e4fbc19c8f889ca30a3c728429fa88a0a7aa4cc5f90cee0d6c9da82691e8a4cdc0fa8f9d1ca63b447c0856903c628f214fc6770d7a526484c8f7f1f1239441a78f1503d2020c7a2829f14795266055826906a6020ca4a549789524462a4ac07d25ae524ca2391190a7a0dc42ec80610a2e06d40b291bca927050c15b91bd00a606d2a46c5f9291952460df858b20410f7e0a1828121010f6e1ed84bb07bd3c7e9758b1e9c6f3c7c553caa714ba170c0a382431c6d3c7e55f8a930b860c2c78f4ee7a7de3b9c55f53ef967a0c8458f4ef9938e038c252895524da2a4a3b0c35905620ab49f793431ed63f147a08ef91d5a3fec1078760a7df11442548055221a4fba97ec2cb06724bf2a47c5c31b915236226859d1f2526364c992eb1319522e1a79489a88a3702810c1bf036a155481054878b862afaa42c0451985520e2b48a72a9030ea486e47098e121f22a3fc0d5060151f6045823d017151ee1f784cea8f30a3c74154778b5e0762993ccc9264e36b2a3ac01b036a06dc02d8594a8e709941ad547188f611f4161546f83b2080aa23c47d08f60b149fa9446a8db27044bc8fe713550b0607182c0a8d7137480484cf010a10dc1e85469811a0f9aa33c02b00c951964e083671355518e7ad8bb49f3319a452b4d019f3239340c48d00a89b06f40b283389f3f3c4c7cc86031f3d50f60f98b80a577106c95d542f8a820dd215cc2bb0572123aa11c477099d4aee21189329e3f090c78f5157823e5132815c37f07812c3e84e86710a3d02663f980992056455c269849d0cd22c3a8abc7f3013240ac8ab912b28794a162039330a2af)) (q (ReplayFast.packedGroup 6 0x458c453c2750102229a442c6770b3a4d0ca1894451f091c261349297288a074622692bb1f05040e02980d906761b443f98709155a040c95881d1110a016455d86b11c860204039941d06092aee0818ae4910b19dc9a1859d1109074628e80512276004c7214103955a1c24029833b0da21fcc0e88059114e02040a680730205229e55d88a7092e135422f8be1a0721f0492a8a9283a3450c384833b0da21fcc33b93430b3a0742556cbe10e12014c06e86d10cee2ab481e8483090e03b49fb8ae50d62493480490ec955b2f84384805301b2037419d86d10fe619dc9a1859d155a2214358808300fa50741828c55286d2ab61a98aad17c319dc368870900a603bc81e859d06761fcc9a1914303a32214041807d03a1221622692bb1f2107460a681d11d7e2afa3bdd2b101da390a384c70900a6036419d86d10fe62f8401f806300ae308c358877b060a050ca0e900301024e2a3bdc0d9028201cc00d88a70ef622125f0c70900a61b4433b8be118461ac436292d7037e06d42aa853302ea1654076903c9c872aec4538e2b892e4afa611c3530e122ab25f0c0d90da21adc8588ae5060a2bd40df81b5204215fc81e80ed02e92bd60fb8c7495cb2ab41a9470980a60374972870895771954453470980a62b9406e929701b20cec36887f30cee2bd41a99297228603bc368811908f22f8455d93cd089a059c38486c5099a1abc2f783f9128a3fd47f885ff1e711c2623b84750d724b5c3849009288d2f8614582b70a1a4152572c0dd0da203648a1906d252e0cec3f9867715ca2bd601f8bb30ef62e22572d29701b240849e693fd18ea150c0b280812716198255dc51d00fa511c9f14aad82420ce254fc497244d29de200862307f51dae038876a94e7516458f497783fa390a4b8d2b1129b4b0c5d9476b805602821d7c2c7057e19c4145405380a60ebc4a689770da6451c25785f90cee29cc3b5897120f91dae3699147095e259c4c48aa7045226ac2b388d5138213541b3876b12fd29ce3699147095e0dcc2fc8677132a1674a36499592ce09a4553498992ce09741ad497d809234524bbc94d12ee451c36984af12fa259c03689891df23b3a4c4c6770bf216747678e2b127125f62fc9147095e1b4c23a84dd0cee2a9c4be859d1c06159c2b48f5b14e525f61b985f904ba48648558d9712fa4bbc5968aaf03822b9a4becb3915ee070455e49779576277c252894d0bf219dc3698aa706de259c2ce897d12ee2a7c53c497d8cee17e42ce8b850ace3d04546823715ed25de2b39196929b137433b8c23129a25dc8a386d308ea12bc1b98a77137a269c1b38ee704ba25f490c898921563bbc4ca4a7784ca45aa4bbc67704de277c13489bd134e25dc2ce86d306e63f9a4a6cc2309ba451c3698475095e0dcc5568abb00da2b944a68ef914ee33224a6c94d126a39244794ae586e613dc31986c30d622f8255dc6d3019a13da556c37304d6097490c90ab15762ca45568f6f15c92aee6f88d9706ce2cdc57a81c115753bbe0e08eee9847308c78a91470da62a9c257896706e601b44bc88d528ca26ac0248d189e2b19dc8b089df137a269c3698aa706e6259c773c9770b3a3f9a611c677154e259c61191470da64aac257806d06e6259c5f0c4f708062f8461a8ecf1dce392449c8ef9808a3322773c0e31672253c5d3915717093b3e47b8a791d6b011c6644e4986ce012c68c4e2b8ada323e0258d2098f301b46644c23954e259c8b089df0da60dcc5f0c6770b3a2a545c58fe717690dce6678372954f1b4c1ad4a9f8caa27ae8979254931b140c2858596913f0e0c00d47378d620c9ca3f80de875f271c029944a83eb0ed42ce4103957e2bf41188eb51e16078c716405384a6014a04cc0d50515014e19d8121013217e4081865300a607d4358912706a20d3c63c8f1483eb014c081865303ea1b1c1a8948a83eb014c081865301b61cdc0fa835105961b0484c946083eb014c0ff8053157e49bca44834f03ea394c76881e31f01014e081865300a6227c39b898d0206194c36286ad0d8e036c14586af00a60d341d7833b024202642fc82cb13d62a9c84b850122ee14e4a2285ef153d2a9ea2986c493d72afc0a68b810b863b1c553498d93d61cde4c68737163d27ae081865300a60b2c84c89eb069a0a9463b49eb8206194c1d788b90676048404c80db00a60b2c84c870913d602047a880f90b9e175c5f0835897c719cc338901897c30b2ca228ee70bf2114433b828b055614342cb85ef153e12a472691b9276225146474a9f8bf211349a18fd11fae181479449eba132036c2fc8abf0ec23924a2f43af80a6040c32983af113f1ac489386c5069a4ab21d7c0530206194c19d812101320ebc9f7889f0d8e1b141a686af010601f455f81d70b863b9479581df1f51227e1d781030ca60cec090809925ae22e445d91bd001244546118c770d72020c55f85f908a2074426785ad0bb245dc2998ebf0ace2e221d7c0530206194c19d812101320b2c5f18083075d1c2628c93c8875f036c2fc876105160b2c84c9445075e0d3463b43af8cee17e47a283591c9228f454f8569046e3ca2029c1030ca60cec090809908a2014c1d791430d62036c95886c518aa271c96b8305094a27ac0a18289010214647a887090cfe158c2b48a932456016c0df43af80a60d4c08186530676) (q (ReplayFast.packedGroup 6 0x4c6c4bf460f862e407c3a3860f13713b067608eef9392503c4c54ec18d9e10d4905459586f610bc2578f390772150479386c486ab014c7218f8302463bbc46a89df024626ac0918ff52066048c7fa8567239e277c26e867708a2418c83f80830d6249342678355019a032ca3585030a16144c2d685b90b2a0c0c1828ec120064164a4982b70f3228f283fcff50836159c4cc89b9060e505c4c54eef82463bbc46a505f8ea2407a82ac41b231d3bbe0918ff513be26ac7779033a7ce27027fad1cf13913e0e0298e43146f048c4d247c1840616f41ee467988b61dfc81c8a370f8219e250ec56908d1248650e867c91ff16e41e84707881640da381c2390171183e3b682c089f31e2c90743d7863a262a1c9c40b07cd0b0620e83c724c10aa6154848e824713e449083931fea1ac407190551c920b0432986c51f0616f4128842301c6392426e84512786133c1b283c526421c04381870701521d943db83d70c1e12fc2ed81232436021c8198af28583248482a80e31c920b047c145c1895e0dec21783ba858313e435884dd08a2133c1c984a51242038c7fa905524da108c7248c87249a293406d932105821c04377846d01521db43e588ff08d22bcc2b185c0a0ab24841c98ff513be038c489831d04762c941a34ff58726460c4ef892101c625647e8ce4916013d6e1b090a287330914550439392423fd41c980e31c923e0c07184231c920e6457343939fea13e4358892101c60e4c7e8808301be3d6c06a824726420c047c8c70506223f621c9cff509f2038c25293210e0e1bbc51b87cb20aa3e4404189390ace106c8a2868108da194c9c383929f231ac433b8903155e3e442b385bd28321a0282ac92101c64c84382874b2043091c18683489feb13e44908ff501c639247c180e326421c043b680a901c63924358902120aa3ff4580505595822abc367841d2496482c21a8ab8a0431c143a5931a9feb13e4358892120423fd482f90551fa2473ca3150558d6240847fa80e306aa4c84382874b20a6415282fc67705c6393282ac6b120423fd426e924d20aa0c0c1828311068e0a9422884dd045208fc90694931499415635884dd08a240847675053863a08b41a35021810625647fec6cf25e93fd656091cf12053d6e7ad8abc9fa33d6c4a74f839eb62bda794c423047a4f72490cf8309f224847e889df125a108c22884dd0d62133c1e28c87249a038c06d93210e021c0c05487651fea194c9e186c506ca16f41eb84bf1e513fd607193210dde1f2c380876d0152129493682c10d0229bc2368563242e2d842e0c3cf0b813f46490918316d924864908f839eb62d92490cf830cee13e47e8892101c63fd41cc8b4e9feb13e47c18677125a3f4635884dd01062aac2e18f9101be115c06a8f9f9d9e0c127c8c0830bf21ac426e845120c6133c066946b0a06142c2d685b90b661654182830320b23e7a7c1cf83125a3d6c5b284a501c62db45a786cf083a011c9058107086a1c045b080a90eda0de490b4f83a39e2db2794c12301162b8a27cc4f91f063ca44ef8f90955b46a45564f299fa23ca4071891f08462cb41cc94149e533f440718f289fe31efc8a24f29894a2cb4a0a85670836418c21b8b3526420de438386ef146e1f2c1c98f290d013f467e88f9181c63e4448f4fd1a39e2d027c1d40109f13ce6217837b095e4a52793c53d0a660ee227ccb27023e038c33b8ff1125a3d6c5b284a709f22db42118399169e486c5b0842f1e722b8c0908323047a0cd47c18f271fa206bc1744f39894a158c0719409007e041c38080a91e7113e68c186cf169e13e4a27843516c13fc625289df239e2db47f884a720c6100c21b8b61169e0de42b38fdf0ede2b745714ff1969e4f9c5b24fdf8f161d7c340922907253f663a583469f430c7456b4f95810203e27c8ce4915ad3e1e21185c307b93dee82f80b89e7331ec78ac32315c50e661cc8f151e530d9432993c29e2b129402385671df3041c86584689ddf10dc8314ee783ba398a767d0530fa139361868dbe9c87271c55d80e3094a2bf47218abf1c92020c4aa4e498472459a721c31d01c60c348c0834298470c7457e4b25894a4602572c5670836184256ec40901224bda569d401138d2aee0298b68955b1b0c3608659203129ce03083c08ee31dc43bf48a7914e0c7418b8ad2914f2c941918adc820703e4726405380a64eec08148858abe05ca3bdc50f0a3219d49ff472f8a0e143c2ca4709836a1cbc0df42758a1e0d8428a83632771040e02980dd12e2040c029833b0cee0b3407780dd06b609d438487f3110a29cc3bd903c910b19dc9a1859d1f391c26029810304ea0b341ad8677286209940a68f811ca60a541478fa50f5a3d5a13ac2cd06b60cec1358269252e1fcc22692bb1f2d040e0298103059a03744b841d18a1214442cb41038da2014c06c8103069e1c240e886b106060c040f9941c83a3014c06e870903a2040c1a7833b0da21fcc33b8a9327de221453982750ef701644534275a07a1dec040827494e714749e5488586761fcc2b486770b3a3e120e8c70902060d3c02980dd06761b443f9825d04d229cc45d81d1096e018c81e8483090e122c3bd93ed002611241e7920d00e21ab435784010b1617bc980850106e91c2633b805328620364081834f01de0ebc368833b0fe61c24442903d005e) (ReplayFast.packedGroup 6 0x393451e49eba39e27aa354d12f0d51414e073831b025129ce87c90108d531aa435890530cee020c06e80d900fa321c5b98a7300a6485455884b71eb60c349f6843f019a2e6436e82471e4929ce82986a916e61ac4643807d01b20374041867714e612dc7ad93ed087e1f2636e8c190f912dce3588c87022244ec5fd924c94e7414c06e849d14e640445b984e894e7020c3cd875114e62aee1868aae94e7483c1a147c78cd21f1c91746a9a0a61aa459e8abb1d811aa6829921721ce0c5c33b84b700be048435483331bd637046018c010dba0b84665843f22ce16441368a73221a4c8c89c46a9a1ce037425b805f01de4a5c8b18317023e12740908335197a300c60086a91af60c1c760859521a219543a58471151a1e2c913522984660d1a873c0dd093a439c59c5227830619fa90dc74f097e497a5b9c4d316e5485e8298b2d01ba3b0432a8b848c233acc3084acf862e2b3a90ac05316e9414e8979052a41f0c745734fa1862e3e82897c9df09c6014c5bc5053a25e414c8c751df8b221b72829d12f094a014c041918d15622bac382874b20a547063028dc4a32f1964923518f80a626ba8c0c17f188545c6a008b2ea25f44bc041916ba2d612743a7911709d2134c4da516b87ae0d0c186897e8f93305490c473d893a0c6c94c87c905221cf28b3c26d261144be24e912ea2af050c0a082fea25f46343828793261a317425f92e1063a2bba86bc31d22152b3e18e8ace872b0de42028394a19717741f54a73891211ec2c88a72a17f52640b281550b0a06f2855cf5b284d428e015801aa0ff08fc1268ab2839708840e550598636039c8b4503380e607dc9d481d49feb0cd46f54f7b9ef6049a7f8c50700353f7e3a883448f871f0ca03940311e53be6025856d1df13f468bf83489e7340241e84713806a0282092c71302493c9e7938b770ada29fa793c5690ace29c2081c1031ea11cf633480e705421cf488b90d71e4d1f26a1987bf0f9202a488b8f27a01e12fc2744eef893a4ad2721c6551d81329e32a846887d718448f583ea97c311ac9074b4d88e24bc2594c43f0c8d29666d68cc9030a35ba27cc46b09f11e0618e914e8ee7159c250878b1fbe11b48a246798ee61d3a2cac317203d1106125834686ab101c8ec405386aa0374029859508822d922cac44106aa014c0908b290cf2165406e92b70f0227ac5da8b1b167248bc39c8ff1170927ae04186b101b250749ce478188820d5406e8b290f0116561aa80dd0b2a110459489df0f032ed4220894f0882503c57b467986aa165425980ef0cf20374594844109ba1e0416893e30232015c5da89eb170a159c52c894e93d71ac49268c8721da2fe4804478186aa1654259867901ba2ca422084f326ae014c33b859f176a1e044f584b309e6020ca018b19819a369252cc25123562ce24f5c78104f2253c1288da48f03159ca41467986aa2ca42ca89df27be4a5c06e83550b2a110425984f308062a344a78ba7176a092c2b4808d25e619ea220c0530f02110465392c288831e041aa8595096613cc02986550cf224b421e93e308822d3c9f38a588cf319540298781092e0d542ca84b309e6100c58c8b6d0cf22d3c94b89eb14dd2c6621d8435169e2d841b382c10ee2116a3c0c3550b2a12cc2798781088210f45a68459217e4f923c0c655169a0d542ca84b309e6100c3c084f5163219e45f08b10963311649f247819c8616549ef8b4d09aa125c3c092d3244d1e0626a849706aa165425984f3080609445f08b19011a117c05c86ff0f01390e2ca9183169a135424b943a969b19541aa8595096613cc5a68441087a4f8c21b84031c8619e45bf8a7922f617745734e439716512454a4b4d8caa390c5a683550b2a12cc27984030cf224e47218b4d06aa165425984f308064a5c9ef894b11ee45ec2ee89129c8719545a683550b2a12cc27984030cf2503c57383550b2a4f7c94b8b4d04a2503c0298b29024209e40538af3011a34a25a6cb2912b22ca432a84d5092e489c2388fd096530d542ca86cf26ad29665a6944914d519e626a83670ace19e22f3c3c7072516fe52c8569165113fe2df84ff0f62179a22dc49709aa116a5f0c6691c5516561aa859515770374972497b8ce647322cac595157625ec2358be092f70d5406e8bb325b61e043a88abb0b2a25ec11c8afc97c3392457e4a3783ee2e024c2c239049629224bdcc23068d25c60ed920c8cf3128433c47c78e723fd2340c37b08664fb22cac9550b2a0d5406e8bb3092e135432a8681177625c422f929717c11a061aa80dd117222ec2ca805f096e10fc9f6837f227116561aa80dd0b29183e01a81b88b2b2ecc5c4865506ce45c42ca92b105a20dbc6e145c1866637aa2cac4d506ce2a4c2b691de86ab014c72183550c1e28dc09185951356460c77745959dde2614793898512f63ce44d589990d6216542b189c11392125c26a86550846094434091df0f8e0d9437d93af0b813fd63df91509e73460c4d5497b930a10744cc86b11dde0e2436784351ffa0dcc7df8fe3061a0d9c4bd4985823e0c1c760911b0caa2612760c11f062e0c1c760846b21a1183e091860f1356460c79c4f83878e02341c94f3982463bbc51b460f946e048c77781230c1e28da760c317023e0c1c80f90d109f21d2a307cec10c1e3c9e4dc899905821ac43ba8ffd0ea2))))) (q (q (q (ReplayFast.packedGroup 6 0x2bc657893c68e47187439145b98b7239aa07ac0f101e9492e24b92ce8ebb10143ae47118af61a7a25dc08d15e5119e0468415249613b425f84bb08ce049c38894689fbf3f7c3cd525d882a463a92ac4272695492e20a84eb231e1e3a91fc31b063a2b2a91cd12d09d948de2c786a6a45f0b4c352522b8cda1a9a913d279220613aa90dd12d2019485e29c8154a42b15ec353520f98ea49bc36243df85060f7a8f9c45708aa0a228ebc6530f9946b6380870501521e4c98684bf235946ae2c683bca13f124c84f519f801e00541b080a107f516062c086a0a31f1db4054808d0252049c23791d6a2e3038c094516b88563e3a7e7c49d1f9d459e18e85c89f1f43e42764ab79f1e0e3c7ce470381161c0a2c1c433156d15de2c18576a28312748c64b0586462c1289ec4d323e62ac22bbc5770a3d44be18d8346a1cf038c09250d1861208b41a250bf870246a285dc42b09d9427e32992ca8be315642f84fc99f923b7c0f08f22a0ff141c28c8660a04311543304ff58caa50ca7e7c4d1213d3e8607193209e3f12a41dc4ef98b220ee2721c427008e42ea698d47d1595329e5778b331563047c558426b84d64c125cac4df269a2e525d1c08b15dd2c6e20a84d309ce1e3c054876d16352e5628f83c322812dce25f84e696370f1c046923895a71e3c8e94ab1811649c2544c57707791ec624180ed227914a612b8b570a52014a340c381091d14a612b8b5709c614a412b8ad317462d92294c2570a522ac412b8b5715a61ec402f84b704ae1a045b28a8916c12b4e06e87b09563095c5a74a1d893a134432a8fcf1439228620f88a09513101c8924a5f88f648fa52dc569233d1ec612b89a504ae12945ab941f0f611f26268865524211aa60298b568bc307946c7452980a62d4a250cd6f02f2361a12bc5290f92095c33b81210bc2014c25080830d521b7455889eb861a377a354c4b327c627aa250c5e100a61f2412b86a914be159c2508a5b1665297e0298a5e8bc314a43e482570d5219dc27186dd1b9e0b442f04a5f96623b0432a80dd17291f2612b86a901061f2412b86770bca25fc271830d114f1b746ef47c989424634382874b0f261ec45cf902115691ec662e80528acb159c25085650f4f4abc3c945c581aa50722b2c42509d9095e8e78ef90aca095c29486a90b8a178606e873d162a493c58d45c585a203bc9f1847b27ea11dc02e826d0106493406c807d217e006a2b2c52904ae473c2e285650bbf3c7c59e45c58a52095c35481210b8a0ccca08805d197a0e242ef84391bc60e3406e85e08bbf017465e838901ba177c1c785e186de37822efc0831bd612846f287b10c6a0c346f1840d1571171612b85290acb0b440908fa10b89095e8e78ef904ae14a413686a9094219dc1718d9b1b7e0cf42e4873d1321095e29491cf0d52095c77c85650942020c8b585c9a5c2463425f941a8acb1ac41368311063a020c03e83031542075462a830d200e16e49d18bfd099d095e8e7825715a62cf212bc5c902423e842e286a90aca14a413685f902420cd46f58d9f04ae378c9a586230c5e1e3c3cd8de91bce02a43b687510b460d0c18687af0f4e1e1c2f085df042a406c09480e31369095e1368d9f0bf20e24056838b0722378465e819b034e49746bd8d651bce07ac12b80bf1a6117268e785c900a645c44d745c98d5204842e48dcf1b8e18d46e284190b8a1c3618b8b328b930a64294826d024217246d2870d066a3792386c33d1bad17262948121036606742e48fa11fe9172629485f902ee1aa425081210c6a18743148fa10e1a0cd42e447b18686486c3d845c99af632f46f18de71bd21534107802702b610342d185df0b2b1d1439245298d52229c2e485290b2a1f241c48b19096613cc33b859d0106014c0668a3d14fe3c9c1238da48f93138c33b80830f91165645385c90a521aa42ca80531501296e08f8317194d1656544934b0f261e6c3c587510b2a4f4c5b9831701ba195452d45958b2a297a5b9c79b0ea20d1c04194029513109452f80dd1c862a22453c6a90a5217244534b4d86f24d2c3c7876d246d2c660298a7c914f473c54980dd151a493c54047b1969a0d0a2e4c6a9071219dc2e4859d0ada14a470186dd096613cc271808300a641fc58c45c98d52473c3d88ef90cee0b842e447b18d5214a43d891cf1df22dcc2b684a10e1a08fc4534b73a39e2dcc77cc05317352dce188856d071219dc2e486b116e6020c03e830306020534153933f27f60752453c08301ba2af49278ab48f63473c354856d0a521ec44538ef923562cf277cd1cf047e020c55f48a78ada1284453870d8e1a486c1a34e4da4be1d3a453c23f114d329e183901f169b43445a6874a914f03740418aa91c862af23d8c529239e1aa42b68317114e037459c878da0221e343c943eb86f2103c1f5478d8f16329a2f2c053136914a629485e512f114a62f2852902462a022f2c6a9071219dc29491cf0b3a15b41748dc68a531aa41c486770a521b742ce8e030ace15b454a45298d5219dc29482e91c9a463c2e4cdcf0bf215b46e386350c6e18743148dc51b36372c6e4840d083208cc11f85a30b921e9c3c385e48b8b0cd46e045298d5219dc1748e4d1b9e038c2fc84a10ada46bc77c8dc70cce18dc30e86291b36372c6e4823f0466168c29485e10b8a1e343d84e4d8106) (ReplayFast.packedGroup 6 0x2e541e791e7213a4dc4099927506020c0c9a985d50c9a15dca1e8640a6e3103c4a183e9136a2bbc11c8311065a0d1c5928b14881f020c55a830d07d219dc19d8aef26e22e6c8b189df239e2e4c5bc8b9f0be6103c2b385dd282e2ccc87982e31ef94dc644d889d012e0fa44da87c9264346f45cb43e9913a226c1f48b9b2642024c4a15321a3a20c448bdcaef04720d1c3a7911720221efe06e8b9687d312cc279840309ea2e7c075889d113604b406e8771010e2e5c2178aef092e19545c985dd22f62a04a3282d1162a19a4a1987bf153e1db41f4531b812e46ea8eec7930e0a1f245cb91dd16f2011c07f51dd895211443cd87510f261c143c58b5709c6129433b889d11363e849908dbb17c2289c0708b150ca64c6c270897b22322ad41b691a926e1435686a8942a237446c5774b2581ca2c928b9c0e52539435611c8aee8ee72d5c86a87731741435625390d48ee70c1c253831122e6289c83184f508062e7c1a187470e961db4382877326422de4070846f27be04b45c9808723ba2bba17cc30905f1528606e836ea5eb1b4497a549f808e104405b549da3ce123aa4cc4b92931526e3a88346a9330b7408c5495825a003c00a80a487270f1c1c94771a84e12cc04984f501d604b42239223013a43b21c9c771072532862ff860919412f865f09320a2ff45fc07f54938b2651e2a48c6d309ed523e12580baa91b0e241b3841d06de37b2a45c5530b31522674084eaa90f0cfc86791108b6716cc1e84f919f2203fa7ecc7051fb11bf637e874ea37312d48dc5483897201f4a3f805121d951fe9198118a8f312d41e0547587e617ca774ca63064627823cec143027e0afa0e3c54d0b4e086c0e344fb8e3e1cac83084fb0f3915c60af93610ae133ae774838f19d539b61c78e6ca8df36246ce81e31ab951b62ea86c9251d51ae8f9900328d3193c267546580c640f2911c0ed2445434618a90d0a8c7469c27451b58ad246d2009c00d00260292946c0e72519518622a828aa8bf0c1c33cc67924d9432e04790ca95ff24ac5b5823d15c1244611d8251122123ae57f823912ad08fe11f8a4a8f87248c1278b5484831f0c555824114d6092447542418482090c494545d81864c4233cc679068127ce46d8053124501e603c80a48eb3020c9d546f386260c644f9404d8eb21bcc026545b8ad624da79cc0ed207d2b3679c84ce958f2b344fa8321158d0a6e17a821705362b122f8c5b10be11ec607487b0a7c718ec13b52dd85fa3b3a968c4b327c543062cc85970cde4302816c0c10259397672e92dd25a23ada72ece2f1cba078470e4c7b808a12648168c7a9c7b0a5471e545985223942a29ce4705263d2aa27c0d520060c9c145537fa8b6006a857c01d26fe42bc800544d841e178a889c6b12225512e20f84eaa8931b341ab54478d9a1ac494791270cae400c889543b8cd6400a0d8c35703620d6a726ce4d068950de24f90fb09d150c601d8170a16f0b7485b50e5860e4392a13c4b309e5507e19691d0a83b0cc48e85419a81e43b2a0ac6c10d421a8c2a891a8a8231b3416d8f80a81f03b402c903ca80f3f2c73181e51dc13e3e24f8f8f0685500e29986a08987101c99884c30f1d3fce7f98dbe8dcb1b943ce53fd8aaa424a9fdc3d5071a0da29fbc1db0bb14fc6153816e885b17f41f1842c8c7318e496c859ca7db4fac6e882ed05ea363a9f5c2ed05e6364284dc555213605cc01c848e921702cc1f1890a9b074fac6d48d831a754fae9f58215044a35ca9f5cd29041e34929b4c5fd26d1045e08b83b700d91a7634e83b10b391c963928731038f057c00281c6a7cb1b4494791270d6233741938d5f22254536251914c98f302b40238c78a7bb1b6c61a53db80564c429ecc45906ce0dbc65f53d58d9e30d22e5c1e50b954f4e1528284921f243c918844ca79b34441c78fb6a7970df41df53c9802a02129e3c0130109243e25a84b108992416482824b049e2b7a482c90f049a24129dcc00b002202927ffc6030c123ffa783c4d31e0d4ebe09e813f05ae06d29d4c2030d8a40bc35781d89e0f127478353a3a116425c29c83bea5db4b3c740ce810171070e9768d6082bb070c83a815ca73b0054009945c9fe304f47f89096a717192c14353878a46152c1c886070ae54d36292875306d21d5439053439ac607746c7533f80ee07627bfc02b00cd0e5e235846f072d3d562db81d69ca33d547288f7ea647301460384ce9d2313847484e9582b209fc74a530d861609fc0a38e3e836306c419c5309893a13b2982d22102591606336866b0a3e43642c052fda0ce00240b852f789721a8a979c029041a057a978ce2d1c96060470952ed9b36061c6e343878abe0e1a972c5b703a54b3e269842109d5130e26c84d309854b2ea3289b4a57f0cec294510b8632442a924c421249249e295dc3291159458e04d93da843f0b348b141c58b4e087c0e252b980de070a420c2d910814ad616d8f9a83630b6c25c80ef205219bc8d091350f5a06c460d82c493c7278c956c0f7025d4aae0728b25068549d63589274a53304641a9802f032e05c294ac0ef0cde0b549fa50f584a20c1c1a24b738d9243d2094c129024e11ac5b9528384964a0a938c41508cf463c3c78466a15342a463d4e399c720b8a936c40925ed4986a0893d8a48f19c4923525f892a4ae2735c0bf27d5)) (q (ReplayFast.packedGroup 6 0x103c1f58abf154a2ad4554849d01ee43c4a21812f15561e6c188905e881f0a64419883501260fac04b867707ca46f44568e3906620cec8ae87f315650fae04b84e10d62493464391bb115a115c06a92dd06090f963c183eb239e2b0486d94a322c6103c3698aab15860f94550440f89ee20cc41a91e887cb103c1f28ab887d70fac3c1847321b61374a518389229a12cc075877b10661dc2239c3eb0f0623e42398aab228e11f49824473a33a436c19d89e5118e240487580e50cd2129423e812d010e11cc875847d025e11d426e9219066111ce99a894f089e13dc20194a327aa23f447d84d906f20f1c23949e5a9462a8418c823913ca041e072810693cb46744bf48f987d62a920aec54b02b9041e02384a31fb2041a3c1c3eb0f0627c4a5294a309c614a436993bb266a23e4073897f0cd246bc6e78967147923e60298aa28f070fac3c18903154a27c425984f527762aac86d94a315862b043348251228a2774897478387d625fc48194a30712436c251804711f227bc4f280e52672481433486ef13ce1b3c9ea8c1718261e0c4f448f9a29a3dfc9ea80a711f234fa7bfd4a321b63dfa8a6d0db29461b3c7bfcac3154a240c4bf927b15810faea5284e307d62aac87894b113e10fae4198835294a2a84a5989f101ee4ab409694a30622021c1c483eb0ee22a84481823929460e244bf8047072e2b043678f7f19910faea5191cf22c62b0455c823b0ace45341f554b389c652c60298ab4a95f038c72452378cde0b4c91b54ad81ee04b2a55d4751c15405e0729016a95319c414182c2a4b3092c1a451eb859a4962572c4b30db643aa1f2c379080a08ec2ee8ae523d60f92a53c7930e0a36ea91bc4b10daa48daa52d0db1585528e55794a5095e528c4ef92a127be13cc55c8aab120609442fc8aa126da09dc8a68da8a94b460c56054a3955e48062579146a29b177456049ed811a10441bc80e3240245324f3c9ed13de159c4f35095827e04f40db4387a12a0e1aa37c58d09723e6c24486a10772197432d8374a87b0ed42265417a89e357c33592f6a6e30b140cf8c1aa6cb03bc16283270f594d8e33685750d4d45566d791551b7d4d86286867324930a2c1614e9989a6492207dc00f003203ec9ff4e8b9d32061c745475d86ce1d729a9cd59030e35fa9a6c1851ab14d0e22b845101bd4c861569380a55703948a6529186fa044482183bea41335741478d98a3f3127c0729186a3bb422432e8ccf23f147169ac81309a2b0d9c68a510988424712846d337211a1b1a835c31322111e0e1bc8782a0834cd44b345e18b52186c2ec42198bc208642de8de88433086483581e703b641046e94885891e0ad4442404d8a960132830c5490ae61e7c38f821b0ea501362b9936120c10096012801f0a560e349fd80b1009945de0c19176a2cf18ec6b74219a0d607840f385e10b7a076c6f48d9d22ce05dc0d181a5031e32ec6eb8d7922ee08646978071018202128bbc54b071e007c295934d0ea6170c9b151678b7a17848708de8a0d717840ed8d5b1b1a363c0f6906b1b11446e0ed9040a1c3076c0a64161804e152c0c18160a1af00b40878064a1ab05f42a5802926c943160668276a0cb076c63a4de99ab635ac0f38d6297af137436e4ba3974617860f785e0974736540f18dd8972b18b486245718a9615c25c9c1ad02220ba2592c4890d3d1dce3b987bf8f7e51bc0ef9342961f2fcc0ee8bea91370e2403347bf8ee636246ad87bb83d2363a3b9d2d704f709ec3b98d9503be37623b9c1ed03c2363a13dcd891b4e079c6ce41c984f607245cd427b8bf209ec07b812d15de026c11d8b930be6104c2ee8df7018e36a22e5c05d293109ee58a889d1136025c99080bb174209ec86d8b9a84f709ec4da849901ca4a4213dc89d1136024a0e4c0bb21b62e8205dc40f128602ec5138ba304f62e6c26e81c9156a103c4a182450176289c3dd8b330d620214906807117ad09ee2bb8b9f03922ad42078943048a02ec51386770676138c24e90bb08561b743cd91dd1bf636b43a889b5089a09ec8979297162915de0e48ab5081e250c05d8a270aee2ccc08f8309223515de4a186b1010a01c403a85770b96483423f8bd714ee02345c945cb89be4e445c945779832305490641c9839215dc1838b328aef2bbc2bb8b9f081e250c05d8a2721ae39243a5847101c61e2c4da91510f7d15de35880bb144e17547fe902f1736194c24e90e1172e037457791671369072620780bb144e1dcc2bb811f023a076c6ce943d03fe07f46c78dd91ac616940e4852d20ca172a3b9c40f21a915de20789430176446c513440f81764afc51343e98baa4a3a05dc3e9136a103c4a18aef047202ec8798b15079f0c64592834681770f3c5cd840f12862bbc11c83e9136a0cec59983150aee2de40238397173e1b3c9ea84f71726100c04786f9017503fe38280fe872f011c2148567068e1d2c3af8705072e45322bbcb3315de250c4da918327be2e7c2f98b930bba023c6f48d3b0ee64ee406f43cf95de0fa44da840f12861294270833b113a226c8ee84ed201a49548088403082a2e7c5bc8b97172612a48bb845106f648241e78b33062a0c1c9558b1501ee25ec58743cf881e250c19d83e9136a477492a8b79094a13b420a8b9306f640345cf8403241240445cb845122ee138444e889b0d62) (ReplayFast.packedGroup 6 0xc4c5514257a1d61adc74841c988ce230c0e480dd04ae0f9c45f87fd0aca222a0e4c1c904ae119c443844306be1b745f88fe287cf22ec0e4c25710fe0f9c0e4839788ce230a0e4c8bf08ce1cbc0e48de9106e222c3f488530ffa094418983968393145428380830bb20f9412381c91116170c2b3905b019a3cf21f3c257117e119c461881904ae119c397888b0a52229400a800f0146159c69b808d0fd1095e12b888b239e1b3c1f393570ff90f9e23388a507ce1f9444c8405102922663ee89ed10192056271881500a61f5240ac379158a20623f2c37911321f9440a840515890f9e4528de921d613dc23e8403025a021c1bc8d4b07ce0f1c44e4d4b8ede1c143f492ab10a5095e44588bb1a96229443f84671b66230c24d92850f1e1db480d80870f26095c096924301c24a743fe425784ae20626d9c8bb1a9622943f4849b250a1e3c3b6901b011e211a6a5c87f08ce15dc44c4c519dc23c940f08fca85f30c5417c4c4180ca0eea568c35f06c212bc21d8ef8958b047c07194049483124c81d49fb9ba24fac6d9446788ce0d7c00c908901bd2796287800f02e922d605281309153135445448419bbe365c1798dbc906f03aca4a4467906e119c42088b505b60bac00c851905320a344f281ab04fe231a4f2c83708ce210445a82db05d6006428c8299051a12e4283923b04fe231c620943e918f394471e9452916b0b6c17580190a320a64146868f118d210641b8841091a1b3495a4841906e279423382db05d60a64a4a8339289120de568887e88cf279425c8ad1114a005400784670fb6212472789e71012028c9c8446793ca12e486d82eb114a145400a850f001e20dc6a584671c9e19bc4f38a41014607642fb89fb0896210445a840d082a104c49a49fb80c6164c9db484199362f946288cf5044227ea233c31105b6229428a8019002a143c007884f0fb210544208b2108ce200c07580970bda51940528cf51589210636b88409a970bac42982db0a3200646a54a418dae494241bc2db13ca0bac28c80191e96290441b8d4b81de19bc9244a41802a003c0758a40906f1f644528019002a003c0518803106e02346a54f4b9e96214c36b82db0972143c007866f226a05c49b24f4ba1b622ec4f282eb1e96214c16d85150a32143c28380ef0cde411c1634f4b8622229428a8019002a143c0078f4b16421f6420b84671006025c2f680a519ea023c69d4f4b85b6146400c850f001e03bc337817127e5279656889e510fd203e1af9089101d2b4686d88bb15a2206418b8ab3060e43f2568cad10ffa138419d82eb1c9e50726f4c0f72929355e21f904a982f4a7c7014ad1a8020d7c1b088191566422424c90db117640443c9879b0e0a1d4456888bf0d92305c2c684b5077e279c01f91f710a5305e1af8bf11be12b465688315108d2b469f08835010643d43f44ac58896355a559c35f211222c2454c35f211222a2551c11f24f92a663588e909483029409949efa8ba04b20d5c1ab02a527a65d18de893cf19bc27080f727fd279616d851c9307132c263848e93033a04273490195fa0c5459e48fd96c2177457148fb862e2d023adc66f0db91bc60d391f0812f1bc458088fb0eb623f404b832906560c4406e8afd15962b5c489898b0cd2405c8ba900c91fb23ec581832906561b34255865d21120d7c3608ccf0d8e1ab414388fd235219b434f857b24c923f609e8c7691f723ec3788b0091f71d6c04b832b1596244c57e8af70856124c47d8b0324fe1e4c3c58ff491f70cac565832915ae09fc36691151b791d6e9008ae70eb61b64581475b908e21143ad910513151d6e1958acb0de22c0404b927b12251bc637893dd0de21b6c3ad812d11f311f4875475b812e4ee437886db15ca4cd406f439586f20d9c1e383950eb60f9a41dc83b12d6011c520483b808a01244c146f18de20ca456b46f190761bc4075812d01ba025c194832b09c21b4488a80d900e2472c96286c70d8641fc26586af0d5a198428085090a6a19d400d802b006a00dc04f848f0bee045431f81bb04ca2b2c526930d15411bc641d8afd06560c445658b0313161274378483b812e0ca419586d715fa210441d8acb108a244c526844f222a23ec13f898b238e01140328cb690771b5c04b832906562b1441d883911f22b442689107130226ec962916d236d23ee36b82db06b60994195941711f62a64185941091f71b5c16d88c784fe3d5a373c739202d113e47c835f2111103e2028379089e13541b386e70eca40da04bc329118e0cac422884715ae09fc041840f012e0ddc88a91bd0616259c7a548f989564772207c083081d231e1958aca8cf34c2c84b447399a605fc70a440f86520ddc14c8a4d15ae4454185827f028e053471f43eb81d6172a1bbc3e506ee2afc1f58aa9081e2aac1838473154a03dc550812d28820c540438ab9156a08ec33c4473906a20cc1f58aa9081e2aac1838313012625fc7c7841f1569103e41a883307d62aa487888ad154a445413f8ab523d2107c7a7834d1ed10dde20783e506ee11cc55f8833106a2ad455c809312fe1e0e072849f225a4a12239d44101e2025c419883523750dde552809709c203dc87f812d2882021c1f28abf158620cc41a8ac1156a2ae43378f510d92101c1e38abd24fe1e3c3b6901b07ce2abc1bb84b5087e3274247440f87ca))) (q (q (ReplayFast.packedGroup 6 0x5ec72946d7880e251a355c8d1119e270c21189ae8cff14b49aa45ed9bfe17b42ff86031bf917b66d385fb1b49170e07b83ae84ab1cd412a4577827a1e8c270812f23a211f406f8ce11159119e6bc8d9d041e376a225cde71b72365414d8d8087d7382c6fd85fd1c11075e28291be81470b6c25c923a80d7119c0358121114a005400783eb0896075c2bb8aab249a020c05193910fb515de3688c192499075e1f5846700d6075c2bb81db279115de9f285288a3b1ac47fe444b8676119c035812103ae229400a800f249a14a405193910fd10fae28a850f0bda119c452924d1c2e3032035c06b10322a6443541d79186436c45d88c3114a1454287844b03ae147423383eb0bee43cc287800f02ea134c2038d571116126c4238515002a2d34273878f0eda406c0438221044a360c6b8826703a90fae28e857708ce229428a850f117e17b467a88470a1e138400790f310a605d42e187fd097203ac1f593ff104a056474d868b1d61170e24f910b21f24cb22bbc467114a0f1c2bb88bf10fe44c419481310ffa211c043849f26a248f4996457790fe0ca413786d706b114760358a9910b9075e44e81d7117e229420384d3103213ac3c7876d15ba211a261c2cf064e51220ebc819114a230c2258d571106355c44e888b26961e3c3b681d72035112e46184c30a3a003c00a80a30fd2138c03588a506be0d842bb8445096a16341df803f0896170c33f88068b870d7c84485c30cff1b245f4924c8b87105442e886124fe1e6c37f926a8aef0d7c8448415209615dc0468d5517ca493442e886106ce21622bbc35f101a201c407880b06ce3264926451d914a1fa422584e30892003c00a80a3114a1fa420a806b17ca493443544d9896a0efa261ca9908cd112e046844a88cf01ac4354397808a523a035c06b072d103e19080e71051075e048884683931e64412412b81c631ea035c1d7081e04ac03581c90da2014c233800f0b86452403388810fde3ad43ee44679176075e207806b03922294368849d023e304c0eb92f50d56130c44e41d785d6145428c8019002a075c1458840881f22fc452840f082601ac24e812b26121e4c382918d0ff9103e45d81c90da6119c950872f1c0622fc2b3888a82570724095851d059a037403588b10f8e214a095c12b00d604844528515002a143c00780a30bda1fa40468e171a7504ae03581c9114a04ac20782cd0a3a1fa2207c577093a037426c88b110a61fa433480e719962274207888a8aef2b9445d412b83922b9445d800f00d6048400a80ad0146037408f88a5093a2c6c095808d05d6146400c828b18e20bb4697412b914a105492e878f24fe2242035c819025601aa146ced71d7a07a4711412b83921b4400a90f10a2a0bac0ec80190a320a34420406b8392003c095806b0da6451c27b847d13dd01ae4098467039204ac12988a5002a003c9dd86d30fd64a84405872f0ace01ac4ca87d50146019c0238caf0897023c400406b8da64a84405856727761fac00787ff00d6323a095c8190aee072487884670eb20b940e490f108ce1384373877b08960d4c095880288970724055800f002a029417581c90a2a1e94055835f21e2119c27086e70ef6141c28787590b2e003c03293010896006428c828d114a04c445d834f0cfe4fa23acc1c921e2119c27086e70ef622941af93d122323a4435b86bb0eb2206c3fa8356903707249e886e708ce3a441af91190d761d6435b90f109c21dec452881b06b21fd604b812b0fe9206e00a800f069622d23acc2eb00320054283800f04d2020c3ac815506ee20561858e5c900702ac28a850f0bda229409880970fd222fc04785dd1a751fd63f4808f1a7d1b9e0e4846705d60054007847d025a029437387f512ce02aa3fac2690a2a00540ec80190a3243c41468507010611841bb85d902aa386c71382911cb91b9e87882e5015515de0e490f109c2119c07588370a3a04543bd41c98aee0e5c43f81c90883014c05d41c9839202b43738de910310726373857708820e5c0e48467100622ec9e08de90fa91b9e2bb8441072e072443f8467114a1b9c3fa880380a622549e087e88feb1fd49758b208feb023408f8317082e09447bd46e790a615dc2208397039221fc23386690626200c0568815102620dc3fa84a501ca1b9c891481588ce21fc0e48397088215dc40180ad06261f943a58705103220dc3fe8811894a36ea401c7e9278222ea3f2c251068d19fe20a84130fc515de271844108ce22fc45285150a1e17b436e8cf51c151106452887f03920e5c220867f0fca12743f48577250a1e6c3a88847062a453a3f2c35f19964a8c24e87fd0aee2094942878f0f3602a43a89111103203dc09783112452211a33fc1c9230622ea220c1c910fe110433f9183202a332c42788210fc2092c41b928d102119fe45d85c393be1f92220c397039221fc452844110a6170c33f8415080e1f7233fc49d09da1e4c3828dbb0ff9170e334849d06be00641b08015001e10fc2e1874b0e9e1e2c88b867f20224a142b18f1f111d170e189901e88830e5c0e4887f114a037480a8ccb0882170c3a7911720224c2420a894e8b870c4c1a387e904962092220c0dd00320054007884d10361f642688415049613ac3cd87510b86110418b88028fcb0d7c1b0800f095e2b4421d8c408b874744188949a87cf) (ReplayFast.packedGroup 6 0x38526aacd551ab33a240ee8e8c9aab07a40f18e869a5b0d84522806a9a37511451a45c98b9209bc368835b059635542ea89cfa3e21b1a2e4c5c904de1b441ad82cb19ba0c9c6968d1a8b9309bc368835b05963374156832706560c440ed8d5504de076c9d386d1239e12845268a93139e17247b7896c939f3dbc4e74d5585964232696c26f0da217549da8a850d8e080c167935b25ce16e435788a49a3728f425082ad1b9d310652c8a3c94ff14343399198894312846d64a4588720fea2c0c4b926c643642c092f6875f03541d749d3843229144e98da6948b08646ca49d383ba35aa4e6c49d09cd227e2ba90d8910f09fc7b247d382ba0d4a298c55518ae14c2093c323024d1c8e02389d28e2710ac940900c8b8710ac740900c8a6303bc814903d0b39088e215861282bb088c0ae834f1a31088e11183c384ba089a131d33526ae037a113c21d044e1eb460c4227910e08766df8daf22aa0a448f88dcc842f027481a41c58d6207cc181415d844e057487981f3244905760f98a7f04ba088c2e182271882346c6af82992086370417581db02ba07146ad821d1ab2085c526421d8446170c1138a7f1a36076c12e82eb1b8231048218d5f053205740e28d5b04c6348c10e83c284c7098c04087128787088c2e1822714fe346c0ed825d05d6370462090431abe0a640ae81c504ca292c13188e71486108c6b389cd108e2fb45f580d522ae348c0468a4507860c0c26684010102227a1e1c55b07da22d41e184ce838b36346e181350e2e1c7c39590050fa6372c6bb935d1aaa34b20aecd8f1ac6374c29881350e2e1cac0e28ddb0e46375c0ae8d7926ba34bc6aac21d2571057610b800302b9346e12e91f1188307f460ccdbf1b9a0a546b04a7f844e07cc17f49fb93f623cc20f88ee93f710ac2108a7e910f026428290968f9327ec9f68c4105de362a113c25d044630643e48227110d30661118dc0824f022c08f812722064c222e1c22306ad089e3d180f70266170c9b090928447088c36c822706a20d2c111825d26ae4cd471c914708f611f436086c30bae1984286864b0592471c0b8422786a20d2c111825d04ca098c9ab93351c72133495090eb09ee43c423c847b08fa089a443cee91499089e06f800b01aa221c22382c927061002111cd1b04ba088c16687c92262089a3e4cd711499088e68d835104c6099412e8d551b02089c1678c1518322a544f08979152623dc54b808b01c610ac3e48d3f10362a341118a7921260acc254897a9b0309745264d5584ba293468d834b06a2098c132825d1aaa04c487991c5152a2a4c47b842b0447361c6fd82232955355668d825d1aaa0b3c6b8ca63063e295a6aac25d21e20b926a5c28f1b79346e1a88f129a3307fc9474227844e293267acf11030a392a582c78f259d08fe123823e940717f43028da690433de4788833d1f090c96930882114060c7c1928a0894072c145014ce186e24f0a657c4a30ebe1c148284cab995e02cc05a8caa995f32d40588d2899432b9c18e8a1e993f0fcc2234c998a4e06248004bd18a022f42647c6570ca131ee060931098e312ac24742af855e123a372c54b0dc9314e04c888298834fb46d84c2f9f5e30bc7ae4c3380424242617c2f51dc1307613f90ee981b45cc3c9421f81de087a5f4c6931bbd2f9601a931c979f115ca304bc186322c025bbc50b21251b7e6508c9e89fb13f40c38185179d13f65e0818b185d00a601481370e3e1b7c27e92f296eb0fcc9b64b4d890611d408c4b1b8352054a56ec54b25e52b46293817d0a9615ca563c38900d92b1610791809547044406f4a99855a311a29ac45508a214d434b86609483031c82749ef890611d40648118938718bc226494788a6115c03890a29217242c61981e71839242e0f781e318a523fe23a9422885b02c41ea842c91a315349bc85e38b2a178a467d1f12231231e4478b56916b140428185ee9153109c2158b76914b11442674899801e00540504895855e0ac44c148919122108c20f8932912324bc2158b7487eb137c23f83f5099d223e05d8ba09107220ca298e50910f002c00880a09107516446348818a6a1982430c54d215d056e1c492648273056c83a81388eef19bc19b42fd85fa133a216c80f071a41bc3bb842c90b31b7434786c490a7011c68c484d886a47d2421c6b7278521061c78d1a907b005400780a104e920de04b91d09053021c09947e3a77a01aa3ebc7d710ee20f411e87da8faf1f5c42182390fc51f5e11d82510fad1ebe29185490f5e481c2b948258c4e4bea410d261158d085610a890a9037128c72147a580421e92227c6c9089d204e2699108901f14ac9fd46f386361bca406c4d314811fbe26988a88ed702fc3b541178366045a0cec19d27351bd61b187ee8d671acc37a427584ea01aa405c4c923f5200e0fe8f5280f701ec47f410189460402400c79d21011ffe24f8ddc8cf7102433d45c9893e17223fac08f1e511fbe8cf806a8fd7127c8c646f58ce2465a235c66d0aaa3e6a1a2c42125d904a637a86fb01521e54094412584a204941a2846b22d51f761289059068e12fc3a7911725351f1e35992468f4b14c493381348b8f107421485c6800b0cc404b833880070014001938f20011d665a5931724c91cd629690008e5f1cd439792f08e6b3a2c709472f82f205f478846e79a06)) (q (ReplayFast.packedGroup 6 0x8e458045bb882e159c2dd423384662412743c6cf147127761a189dd20252bfe023804912f11ebe2fd87ae91d723ac57f49e58a9a5132412c17b215d0ffe1fc83fe8dc7155c371442d8da2279200fc01f0859031e06388249d0b060c9c3499584a6265264cc01d1931323e3358c8e901f007c407480b898a202a740c0c722c9397625b929088b31164a464e5187124f6263cc38918f1392e0c190608f6312649704487890e1ec2722c4df28f5048e07e81229c873d6c1e04e3984722b5a468d18913e10f8e1f1822511a11a061e39195293d19ce26f86730d01215e1f8848e878f0f1c71c46bf86c20d8c42b425b8cba1b2489986b104b61afa6eec2511bb938f60228cb88fbb0c6c3ee449b893613a271cc405204938ce503831913fd179e3b685e69c4f0c544894e1ba1f64b3a203c40725f248f42754af996422be40ac8a8e9c2f2bac589815914f938561fd806a872b125420283949c27073c0e6851f003619cc9b942c79bd20b1a6decdbd16160c545654e11849608e45264dbd863236f21ccce1104720e62708c903045a244a707cb1f1526056457e4a9d8b1a2a726ffc47d091a1a7a6fec58d096a2a72076c0ed00a204626f4c48f0abe50c26eec23b122536f61898ad69b670d9c5c54db182ce06da6cac379080a1db48ec48eb922223aa6c1cfd11b7531061308c409ae314f41de4d5b9ae636940c18cb49ab3054c1014d55a3e2080a1c3d2d9070d34b6931809f003531062e985850c8d147628e83e4879f08e41e746f98df202da2ddc37918810f361e685ba99cb03b408c4cdd810e0d12665c6091be5310611e90ca986703bc16684b9205219bc36692b50d461eb49b8482f893a20ba618d27721752b762159226948b0b5433792f6902b205494d4a3d916222bc00d49e584ca0d6211fc22d047d14e629c85430d4917de2da85590bed216e62a861490af1004035484b80da340a417d0bb104f43e43f2481584a23f7a322c5d5205d172603d82fc8b3701ec26744cda5760ca48ab4079806e11fc26783f500f112b6270828923e651a2245c419269510e686c86c681eb026c415843901ea510424580f7148a13340988c87009a0cc2103c49f28c503d604d80f50259013640a86d1009a12b4103915d05ae0b6c2e485d10b36175499b864518ed205602684ad040e457416d82d70b9217442cd850d059a4f9414346458ba21912103c4ad0baa01348ae82d704de1b4499b82cd18aa081a3ddc1dd1dbd081e30a82068dc7192433a44ad84de0134368835922ba0b3416d86e30c8e10e403584ad0c7e1b0c35785f6895b1b4436385010a1a144433084ad251e1b0c19c80eb105d1b8e36886c7009a457416d82d70b923dc42cd864581ba3652135c26b1ead1726026843f0b921b4416d946e8b93013421f821f19961b4404193e5222a05a414685090a3603743308c76851b017c25b913901ba50a2026c083009909ae72982931f49096e2e890892252470c932404d8da201340b4d26f18ea1b1a026c169009a09bc6ae4259841a09620b4c1691b0601346ad41698da209ac2e48169040e01340ef8d6284b3096456e404d84d6360c36885c902d2081c02681dd0f750136135826f1b061b442e48169040e3afc4e985d1051a013412d8645087e0dc4371838f14f11b8e78c81e31d7519161378d830da217241358169040e013412d801d1d7e0a3429389d30ba217e405686450dc6013c9c08d548dc70e241c8838f06e23cc2027c0270a96013a026c6d10b92360c1378ebf051a274c2e885f9019602fc1ad83590c8a4c846aa8d890a4e078c6a38815009a0e241c583711e310a36137817d03123554623825b99e6078c672420784de28f412d828d1e8205f40c48e93040e33da146c26f030e06140bc8d21040e3ab212dc26f1cfa38ec0c5818119b63864103c0cb005e438c322416984de1b441358d830b920cec2fc80ad02ee456c4b38d8127ca0a1c06d816918ee410c1038e291cc638ec722825b05e61b8a103c28d051e3c947e282071f6d0a367848f6b1ece081e2938c3282d31724368915b12ce36049f28287273a4cd41378d830bf2274c75f85d102d206e410380cb00c202fc1b8882b2626209c18581e310ae0a32413c527102a215c6ac882703ba070478c8d4707164352413cec51daa09fc1c5884a82d304fc4f291a502d246f2103c26f1d7e05dc19d85f9015a06e46b880cb00c202fc4159313104e38bc6a08add040e0962413c30b104e215e43188570832216a103cd411c5e081c70e482f8d7646a431f85590aae260a416c47908f61582415c3631a5909ae368826f04d636c41ad426b84d64572413c28d03be38ca40aced703ba3c6a135c26f1b061b441358615a8ae18547738f248c2b3a140ef8e3a84d7205462086150b9a1b442e4826f04d628f42508c3114b109ae1f283f90da23dc44b3826b0af2360428f814327ca209a1fcc36106c60fe40354827904e20ac417882d08323da2620cd830b9209bc36889d3251e33741bb8338902b360c13786d10c56032c1ad8db1102a274c620481584de1b441ad8db106b218ac21c806b1ee2360c2e48579251e1b0c19c91a906ee20544344db1835241da6cac50d0aea19826c5c6b125c9360e04186d127ca1ea2592c47916491ea63d492e50d85190e321854f0c8d360635686590d8135c67078e1103be) (q (ReplayFast.packedGroup 6 0x428278fcf1f13b544ce071912f89a644ba898d41b0fd544be210936ea25b289c40988e4a2472e345db924f174113e627c8792a2130604659510793e6061c0c28cc29d5f3abc4724d4b9bbe35bc8018d4a95bb2efc591895b15ba2c0a881cadd139143fe8ab937e8b7f15b42df46118c2213a287dc9991562262a75dcebb1f0143e612790f88b030b742c045ef8a1e14542f783f8a1f308f451f43a58d120e9287ac6d128e543bea09945a939f4b5c4e750d78bf63cda86ad359025916e633691cc8b6f16dc2dc933f114a4b9a82ac7a90c291c4e022824f0e2517a62f585e908712ca62c68b2896fb174c9ad47578c021d5a562c17f15890e8e0cd83a2910b05f44424afb84da2bea568c1dd15a1125624a90548837106c5be4891815a224271ac457099d2f762918bdc817f02fca334c8f8d5a323a709c1411c2515de1a68576809f060c027428d9c6a0a322c0c6c90b0114c6298939ea0d719b48c84c7981fa31e2203c4d3080d01e624280789b070c1c835486182f62182657ccaf0f252dc624f8d82953710545a84131825a2dc409842f9897e12f417c4243863a2a6a118c231048628fa5a4c49316911ca639487caa1a70c4c1a150cf882a2602865c42708422d12857c2191c11428e02380fea127014c4db508fa11e253a848c5012549365618b94868ec736543b1475d892a1d72847c4a3211d338e0be8ce2a11f13541b3908f2319420e04380b8a1034fd49ba8fcaa0eb02149068071090604b2837d06f001e019a837c06723fa00340158fda8dfb1bf405e45e58bca25a2830c4b32475327e64f85eca0b722d42f646a98d522dba758c503262927ce65a8da503123572495c9f312551bae2148567008e1bac8a245838b063ac2151c66905453a1e18a89fe9a0f500448f4b7181ee0cc2157c2b1055d26a62948e868e0f1354383475d89aa1d72402c0ef10091aa63548a1891a744bc8679052919b233402280491351233649b804b11a5231646688c495ff2bfc53c48ed884223b215acd0716e10ace15982b4a0a31b5c4a8504b881610845ad5047817e4f6a5becb7d170e2e642028ba896e33ee4684838f1f6119468d486512031106e5b8841aa07f03c40964e1586c20d8c70a503d87de01ea81dc2050ea540d600b80de8d3f1a7c2b050258a76500a482ce8d1d6e086c7904473920a11cc7464f6f8842299276ec42317352f9e5f3939e98873dbc7178cf303123c72479cc4311e633ca5f3c55517ce00ec76e501b8ab64bf280bc1db03a935466a881e11a89405617d93d2a027011c65d48f391e63c6a7bccf791b393a1633f93071d0940161c4844c9ffb00b481f46858d0a1a541d28f84920b11cc4828e2e9dbb00e48604e979d463b5c10d8fbc912310a4448427384e6020c13c48db9c8e05ec74b48c99cbe079476e483b9076236c4644fb3806a31ea683cffd1f660e446834ffd87160e346854fc1883a108453a4fbb9ffa3f02686ccd31a1a07946734a4b94963eea800ced31caa07947d44ffd9cb6079476c4c7188a231c2525ced703ca3962494c895066524160bd8cf291e702c46a3454f8a9e42d211ac8f30466241411a892891e723cc5258a6a9fbf12d47ef4ff589c252727efd1f122f13f6e8f3812c9fb3479c0994c43988634240598cac9ef33de46974fd18842402c02290d29f9703e41624fa5a38e01927cdc49909aa011c3ae4f8fa6ae4a840364f8580d201b425c8f389eff168c1f14f7b816a375234fc4790d3d071e39581c6958b2b1410790829ef302bc65d43a3805e032c1d14f6f9ede334c0c58e5a9edf061c0c28d0a88e711cc0c2817919bd3db61f0854d8712111a2a4c5490a9a3a926a7c38906e1310e05a80af1a9d1a3605680a08bc715342f18c42822f045c3464c6d8b6a1d523abc3911c951d560f992888d1b0ed463681f500da1a3479c4369a6d200843ab836882bf01cc3e840018f3e1e8438f875502be00041b44f6b833e05c27b4c02f033e31b27b3c3a920f50966306825895a3061c10288858a4e152c568879f0f421c7c38c815f000240021d9c62b28790ad615a848e8747435c03483a307662212636c0cb18d93d761ea87a4925f24bc454c42111511b5e36b893e9eaf08142a585730f121c922cacac50b2a27925eec5fb17b93d3e0d1908a89f713ec38b81349e97076c937492f925e107ca1a492f927e10944974f3182ee4ff2119c33b046538ce91f8e329e530e242224b7b8932463257dc061254616449874ad995d6014c57d496183b602124aed3cd1f8916de2db933e88374d3c5bd841b171d249620d893c920f014c44747238e462584024895c91b7241c02588e68e470114391409191b62b6404580911249236e46d8a11011e27d278fcb1915213c665cd805317792c76589805316393c4e1b389f69dfb014c49e48cd91a6014c4664ef989324b6a774ca2714620d9c50f4eaf80a6250a3e1c7c314c923ee51c88fb16d91c363868b568f7b16e43de49c5935e259402989c48ae31824291857085373bf47b68fdb05363aba225c21908953b9e0ed902f0d8a3d544e94ebf843237626f4c1db04ed325e64b8de88977022c25d4ebd811e0f1a75dc34d069e3c2a758c0f928a13a6e0b281b893bb0d0c4ee874b08e24a7204dc06b013620ac13a4e8b83b607749378d628b17173c80c858b2795292e11c8a4a9d13) (ReplayFast.packedGroup 6 0x20c04b40d79e3228d204bc09701f6020416d934301ae0b6c32e86990d0e196c06f93d1002e3f6c7fa93b9217e01e206bc09705b203ec87886cd01ae44544e78c76812f03ec04090f109c2035c04b82650da2175497a842d0d8e1abc35683110ca6410c0ec935b1aaa051409e81a9034e052c8af82d7187e18fc23086e305960d843bd83bf01c20b943f88865109e22dc966827f052e1cea172c7e90ffa2274272888a8597132c8d485591fe9025e07d808121e2138406b82cb12ce0b5c12e825301b644541728359012e0dac19085770b9e080461586bb1d2222941e888b926523f6a2bbc0db01021b1c361904308c21abc9ad813d0352069c918844d0bde479c7ed8d2d126233044e3804717110c8607d90f10596259c1728d81064208046a5432181ae03ec165896704ba094c1728359012e0204190436b81b602043f3836b064225521b5c08109c2173c1008c770d763a4445291e71fb634b41e843218d8e1b0c82184610d5e07649ad81a90322069c918892f089a3bd479d82051d550b9606b80fb21e244542bb8ca9069a15dc12e80d704060504456851526b50b2e07d90f105960b92167cf0905e63b0a165c2cb01f643c427080d723a203749dd9243022a044488a834d0696472c9ac8c772086075c2db92310f32113453a8a8f11e2297421493e8859703ec87882e509c603ec87884e101ae474406e924301d604540889115069a0d2c8e58c7725ce410c0eb935b2462175c35d892f089a198403c8c9d0257192424740fb81ae0c8409582650da2175497a8a850d8e1abc16582cf05b21b6434b86990d0e3554323863f01f605042f490d926b63f7c22242cb82560c8406b86ab059630fc1b58a3512d228ec4728a07141a289c805878f0e7227fc88f92cc86d704ac3558c3f06d62ef406b812b0d560b2c61f85df06d71aac165832101ae1c3c1b586ed12b50dae09580d7085a0c448a0911d0e0a247c1b58b328e1f0c844e586ab05960c8406b899925d62642355c12b25ea1b442ea86c70d5e099406b88968ccf134c77744ff89a613445cb412b864213fc16782d90db204ac51a8a0712d244b44f0412b89fe0b6436686d9059e0c8406b812b0cba4224845911518ed103e2e7901922521c42095c667081e4fbc59e89c7152604ac5d9440f8e42103c07186ab14ae44bc58a46ab893e48d438780a90e0a1e3c8fc94391501103e08f86ab1382103c4c8472194c6204c5854667929e25549d98667023e1ec446a4667923a232c4748b31122913fe19080d709fe259c16582530cce28ec51a849d140e25a451c8c0d13e5199e333895b177a1bb65a189cb17422df459146678cce1bb450592eb16391bb63768b210e174bac5a046ed893a42ec3c987050dda30c48a089908ddb26648b98b0a8ccf247c975891889ff0c8427f866704a6451ca4886d3095e1a747c783730dda1c2c3918d208e17235c47188df129e3f9c46e466789fe28d427f88e50642278419d8a3b0cce1fcc511466794c225a227fc3210f4e13fc129914729221b4c257869d1f1e199c57f8cc88ccf0dcc8a286670ada01145c58b9f1ca22ed22b6c9b1137a269c024856d1a29199e2b49485259625f44d544ff86421e9c06b88811e320cec27f89fb152e0cec27f93090f2625e438287ea89ff13fc4e59133174113fe27f86658fe62e7a27fc49d023e10ac12785690e4242ec09384710cce19943c787950e1602a43db87fb0fee26d493491b509fe088a440c33b1416298c4408b3f17b6265a440ca550e4211c438589988f4f0c843d384e304a6451ca4886d3095e1a747c7837311ee3abc4ab88cd12d91e9e190833b110e256c44088f70ad223544a187a718b9221e5db895291031fcc49f432181ae0b3444080d7059a44549dd82d705b60cec190834b06a228745658b1d1a36221a565cacb15aa37aa565cbb916422464503842b024e2b2a5dcd2eb183a27fa190c0d706760b6c16b82cd2776287488a8321163a09fc06e8c491772254c548824f1b3131269588f1914424b0c5164b1d963a28125dbcefd11c10c8619d82db05ae0b349dd8a1d01ba0c845908b23123210ac8928a51256e1c82190cc491476047c190927d176d3126527866928564bac51789d9172e10ac2b48f06949f50ac4a74a1d941603745a18a55188a293c50e8b08988b50ac59c48139332247c4098b32987f1b6c8204b7da4ee402a59dc50302962df2597c6db2669282e59d8b2f14152f6e071870a9663039448f870b893e0114385900c965f014c5974a61a01a1c843c9847128a929563f98b3093e7403499688de92db253c4a0893721de345244bd3471aa9220619c842c8f6b0b6c1668a548e83298416d896c8b7f05dc2df4729912e3d92390c49d0ad2468c85d42219d1e1ed49c093591d723cb41108d4887fb1ca40c640d78106035a1fdceab03063fb20ebc1d7110108564f991071962062c6b4421187f60ff41c090b481af1ac471b8211060607cc06b4211864e0d3494781639abe444a06bc3590fc61ac46438e37060222b406b864b0606073c97a82eb03b60cec36980d520060a64166873705560a9c87f93430cbe1184011851f0a8e19cc1c280a70be611242478211042a058c3908741061e2ffa10acc45187e312410a8bda9c6f1ac471b5145919a33222f2c5e51395166e26e93df0b3544d60b7816d0a1a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27c4a108ab48487090c5558aa907ca0a7462e8ab4853b1a8c87889f10f1e02a4a128aa08487090c554829d060e02b41f2849f073239342698ab4853b2aa4121890306ee27c407190e484870a7418b8242853b0c443518aa9062a278a09dc0af016a2f7a09bc13702760a72351caa507ca127c55a84d3294e13a22c6c58d28f11a6624984d1104e13a234ac49309a213a43c9870516f51a1684f8c768ccb0b6c32984250d9a012c0b4855887cb0f9455f46498d6242c42e286c9224d12f626b919285ef12fc25e82f68c73011c92a8427195d181689d90288c030c1c09243fd84520ff421c45df98a2077c0f68efe8b73501c2dc8e8303ce38a22dcc1e303de3bfa01dc03b056515b60a092a68ad30c0c15292a889cf34840bd8eac899b30e4652818917a9130e2618f331e7a17f479f44c38986181c3008f428987435c79a44399fd618143058ff687fb180c3068fee87f7142c33983d087870f0c0f481ef1b4d0f0e6ae81ed1ad50ebe8eb8c1886573c8c73093a70f750ca66cd818b19710c8e9d389d2852f03bc1d782be84d70734954400581060012132c01901aa3f2a12ec43318f9094e388892f126624944a841b1a71644dc143418d8996131c2a991a882bb46a498f40978e162efa002c0970646001486d86cd06ae06340ae832b1469057604b80050d9a0d6c86d8357031a2bf40ae825d0b720c8c87a81b1065244540ff86c70d86197432d93d1238e037c0b68e9d002e0a5c57c8e172352108c165844d1f2d06c64708965140a01140ac8698831b057404b80050d9a0d6c12e85b921b643d40c684e121e24d0c0ff86c70d86197435793d1238e3e9406f816d002e034c21c82cb20d624bc226869507f634720c6c0050d9a063426183c2831b025c00286cd06ae109419c415d800a012c04b86cd06b609741ab85b921ea109496a911504ca057441b924301d6028c86a81ff1cd609ac3618fa30596132c35786852682312c0c6898f1d2a2d020c6c5fb1f39057604b86cd084a06c2025c4c31865001604b818d000a012c5de8aa70da64a8412e815d00da2334681404ba7762ef2002c18d0096025c87a800507fa1374553914729224eec3698253254209740ae847508f611f431c806d06de38f42b643fd86761c3a002c0970dc60c8c025818d09ce020404b90f5146a43c42668005047a0ff40ae88bb11721c847ed8f0f08924ca406d85de800b20fc423800487fb15a40bb8b1f138e383c1fe93be89cf4eec27390f101ba177e958894d1735139e9dd8a34831b177c26690f10102012c04b90f509ce06345df88c3118208f47ed80870b86272c06e90ed281e448a0c6d0f1099a139c271809721ea0cec0c6866489cf211c4228005800a22b20c6c42b09ce43c404b818d02ba08f46cd418d885615a40c692b31e0e26d2273c49d106e490c06e80eb01b2021c27f84e7224a1e3c45888af172e1db4696926d174d177e1918a3b00960c8c04b90f5147210ac41e89ff047a177c4b4818d02ba366a0c6d00d0f2a1edc3c98727085646d438982250319177e40b809701020374518927f144e1e4481c925f2832287a24ac2911e01012e24a8323012e43d447287e70fd2255488286d304a64a8402586a2899b1f8c26644958646025c87a88e512b21f9c3f4895b21e2127448c8943115a4cb4188877b06521e3c46a891f0e724b32191c3230d9a0f0c212c4c3288d0c8e32487b10646109404b8b03168612545de8aa727761b4c950825d139631e45c644958f4e2ac2212c95b06470c8c029809721ea2e6c39d8b9e86470c8c24e86490f62025c09090f50676125485d84250f1e1e4c05487050dda038c9eb8b5d0bbd12562718664884b192406e8323093a1ec485d878f0f2202a481c842515ee1254526929715ce497c6534495812e19243d88177044d109624e90bb0f1e02a42158ab1224a2ce2191c49d0c921ec404b90f512b20c8c46a8bb101521e3c99689428647025c32489130f62247c191811f21ea25640408121107a03f406e86ab129e24e42689011084a159c3c993490ebe12544a147b1812e0c9c0e291428e77025c371d0f50da6094c95085b913121b8a324c121012e192455386d306ae346419c46498e7619245de47a781522c145d0473b8c92025c87a8ba109a62b72324c09721ea19242718aa70da64a84029825d0b3a3c9c7ce46499e321cec24e809721ea1924590842b09da1e6c37f809721ea34c45904649812e43d419d86650e763c6404b90f508561274984878f0f2602a43c5870524f2296c2ef831123aa12fc408864901ba50ac57b473b8242025c87a87a709c64eec369825325421cea3d3c95b12aa24644a1912b11aa1dee06e8a4e8e77012c462471191521c42391c4b306d643b2390cedd17751c464488b87083a2e62387c7f317311bb646a90fb12d11b8e2b4907c8d5723543f394188d4723543f39104809726242ce809700963e7449b941312691a6674e8c471a051926881898a8bbf025c3e9404b812e16e44c4804b10950f0e04b83c306b516e604b815d06b516de3de81d88aef181c78e4559a22a220a272c57d245510b61b0835f07710e9602d902a86d7015c672432186c20d8c035889914ed0b9646d8cf8852f246c14b891685b312d42dc42cb8cda12d490a42979d2a2432132c4b923e21a8435181ab14bd03ee1d2948a812f) (ReplayFast.packedGroup 6 0x21440a183071899004e00c82f5117209740a081430026205c03381d9a55221a2033c87d04520c1c08f90e70ff24a5422088c08027006443e851b027a005c87980f710d240b40968263060e004c9ef8067284e037452081d908a5019e44487e7001a1fe4033901285eb00640a0814306220bfc43e88691b060c5c42892ad102d097612e8141027a080c00c88730282050c9548863060e0d3435e82f50696028c116883e8697050409e834a869b050409e86151e4a028c1a5d2e3010622cc12887de84eb23fc279425d827a0504101825d04e90bd609e81431e0638bc1498f2284eb04f40a18c2a84bb005c35e82628407080c4e980a283b3146c28490db0cc100660ec8141027a0974114834f0696006212ec0050146050409e89d30c2a04f40a1834d04ad090e3588c8683b307640eec14102860bfc43441d9800a028c0a0813d02860c2c0ec81dd048638fc0f28ec7185e0d4412bc6bd1105090e0ee800501460c2c17a8f7306a23eba0eec00501460c2c0a081431d960d4461741d9800a028c1858141027a050c4e981d91d8a38741498edf0d7a0d620ecc141027a076417a929303ba39520ecc13d0286452a040c081014506d6007914708fa524400291e92609067e04180a2824f013400286b10b8a198a055c7ad210a026204dc00f29050216073831b092612f2035c1bd242e06d200cc0050146394c75d81e31da1005600786c7204a12c4a0a400f80d6003c0268398801f141c035800502aa003c00c87e3002a4eac05185150bb227a2035c87f0fc602ac035809b10ca021442e8053100d026e0ec809b2802206204dc06b1176021604d835f094e095c9e1406b813603743fe833b015601ac0938529010a03d440c4127824e1fa2042c0850156222c2b288be824f1f8c05581270ca607640cf921109a621720cfc35f0136049c32981d90156097444584a9015a14643f18019051603741b0800f060e090c13a9309201a100c1dd842d00ca06cc4ee819f0b220c4415f8b2084eb02ac0ec87930f161c145f0425d8156495427c881a83b3026c06e87fc824f026c06e87fd01360d7ca4b888b24aa011c8d340858136021412e806a81570214461409b813601ac055812703b210d437a41d98156026c41e41278136206405587e30136021446188bb10d61fa409384030de902ae3f1806b06c6145400c8361002a141c00781d9000a028c02680ab275617644b3814f267a274a0ecc08503b214a446141d99032026e04d87e92792001403581d904ea4f541fc88bf010a230c445808500320054007888f27ce28f2229c2d118a50fe6042887b10e221bc43b93e710d907669e487e30a2a005442381d907f2001443f82390fc60214035836306c2448422e86dd14ee219466e885c87f34f24002808508a60fe436e445d84721f8c981851900320a2a229d3c9010a07fc83f86c687f318ec31283f88803472c2dc427580d6460c21785ee824f049c42340858802021413a80c30bdd1006035884d08020214026887e880302146ab888b067601ac04288470136355c26f835f08021ff440c8e4f01ba0c7419b8bf11bc1100604288471056021c04d88bb10320c748b8889d01521fbc20c8ad2810b1fa42008085001e1174033845306be42243648bf110a6222a22ec06b06be37f2229c0850ff9100604287fd21b622fc1cc87d7080222ec559849921761e6c37f842b017a100445d842b1566126426884530bb618442b190bb0f361bfc1af803f121e420c70a4453880222ec559849921761e6c37f842b21061afa200c40106be1f84229849f20221e4c3828b7b1b761f544f387d888a742244a74401810a12ac9e843e583de38ea1ccc00527910dde6b281e31b210c862ef8c511d86079c7a341c99b5e06de6df82911b99028627f84ea810b028404283211079021600a8085000a01ac26f8e4f06c6114c1bb40a1802a021425c806b09be393c1af845300320d840078399153a06dc7f880690142072437a41b780d612e41af8015010a0e6454e935701ba001426f8e4f0a1e003c0ba884705ba163c13081b725ae51b4992833124863fcc3ed8875101221244378b491d31028603584b906be00540428399153a143c00784df1c9e05d4229801906c23fc403480a1039303ac1f2848f0d0e297a050c00f00d201ac1b18361002a028420086270c3e07221f2c51900320a246154399800a01ac26f8e4f06c6114c41e8377a3a222341984219843237646c78e8b1b390bde56b8a0d063a2c9a14ec3171d0d09fe15883308487127418990d304fe1d1c3a7873f222e0bdc27440a3848625fc06e8abd07ca40443c890391f9e0f9414e80a301ba2af43e686b10ca6240c90780d9158630ac1cc8648853b028c48183e5053a0ddc55480dd157a40443c78791015240e491a8aa507323f3c5614399906a20cc3024377848625fa14ec24312fe20d4419809313e1028e0518aab053a02b412183e5106a20cc4bf80dd248603ac55e808701b213442498d2d15720e6486740a3853a090c1f290f1106a20cc4bf8aa501b2037492180eb1a5a2af4823942b01462b0a14ec24312fe2ad41f2829d155e493c06e8abc853b090c4bf80dd157a0f9424984b7156a134c14e8791207227c43e6845d1f9e0d94561866515562344938869915722a74560429d87ca4b3c55a42438d46090c87983e5093e)) (q (ReplayFast.packedGroup 6 0x1abc932840f08c905760ae80a2812b333c32f93c280cf2eec86d8066810702541ff406792b22eec0da804d977e14a4026833b13522db404180a300ce01f426e8013268616e42df830d0fa203549548bb50caa171419592d71f91171663a85c485af10141b384d5206e1d9c3be925e809b14a44ef9335009a0b5c1b78a1b25de288a026d0eb09ee11f402642d7a66a28bc45582d709ed06d65dd86d9177e2eec0da8053173d06d600981b5147117be0ed93a71d6d13e6165857b1cb9026e366833b01ba026c27c8bb481370b5494a809a89f325645b68b01063a08e42f7433b84ee28e45b6827fa4860014012922084ef28e419d809312b2490c04388bd01ba2ed4038821f160200dc11c8277173e09fc1838b4121e614d41a28bba84ff256406c88bd248603ac27c8bad173e102c580823900e2087c01a90470be6474419d827f04f207cca4c8e97177e111c9619297258109fe2f984e118be3c847468f1b043611242238eb7096641843dc85c904fd09de4ac8b0104720cec0518277061a490c07584e1117a317c06c807109f2087c3e885f3160200d448246058026087a2f7d159202117a63588303214a31546af902e8a6b490c009807101b2006c01a8583208e037407584e1284e12cc365906105c214d4446848f207a35b49544535a3e64aa462a902f15ea4b9c29a87550371024e00980928bbf12f435245d9961e2fba2eacee700e6080a2e2c6bd04064b9c0e9416983b605a22e0c1e71d710536002814c838f1c7c0e343c3878637646b181eb1b39003e00787228b7f003c98d45b9801e4caa2ccc00f1f290636007818c8b17003c556415d801e05722b6c00f0ad9103e007840e8b07003c9944581801e43fa2b5c00f0b01159600785e88a73003c8404531801e160a28fc00f0ca1146e0078ff48a33003c7ed4515801e3f62287c00f0b15096e007825a8a0f003c70944f9801e34b2275c00f113d12f60079128890f003c8d24093801e024a23cc00f28fd0256007809488bb003c8f34453801e1dc2220c00f090d040e007810287bf003c1ef4435801e2f8a1d7c00f11590d6e007923286b3003c7a840f9801e03e21a9c00f23790b5e00791e88587003c8d4421f801e43b20eac00f21b105be007880082cb003c82240c3801e4062035c00f0a3d006e007801a80bb458400284dd0da6451c23a9219132a524405180cd029a4152026c0c302590096035800f004a0b5c1348353009a01745a693af000a024c03e833928fe1ac423b85c51f3d01ae01282d704d20174002806b275e0594093c00f22710096009802505b6026a012c005029a4eec06e816f004a2a2c54883af02de009407e800501460b3409387b50e82445496f416f82de037401293bb03aa087c5288a530caa13447cc8a9e83ab03740128a8d004a013454a802514f200949f38a8082df4eec00781d5004a004c0b7809313b50756012816f27762c620b7c6690f2e03740128a8c828f08746af8c18804b00141ad802505b612e40bb8a5f028e01343668358828f14e40a74145828a39e40f18ef6828b07bc0f38e24804b003c0a2801306b60754026817701fa001405180c1019a05346ef8351069e297c03e80dd051a0364a50923321da51fc2ce847908a600f40b782c3013241b43b08147279e334c72c8d41004a395a0b7c16f0a0214343308c52828b05dc002814d03aa0334009828d03aa10d40a2804d000a028c0a3830b0882114c1a88d6e88a707541ad8005064627bc5e4834f24e911062df8b2b0ad62cfa21ac04d02ee16740ea8013019a0a320a2c1d502ee00140518435028a053473e4145828a07bc99d8ff90b5e1d5221ac35b03aa05dc00280a306a2053421a81e303de340462a8ecc886b00140bb814d1ad10d6e06481d486b305dc1ac853106473e7472981891a050756002835b064605dc21a8073009a0b6c4c681d4886b05dc002814d0646044410a435b86460b340268177000a0534101835b17a205ba1adc00502ee0c8c0a6804d05b6080c7a28177064600140a681110f310c8e0bb8005029a0d4c0268177000a0d6c101807303aa140c28584350b2e1cbc0b78327064510d6007814129050d6e026835b0d7a0d4c00288830ec2513a191c0050646028a216c00513d2028a1fcc3890b310e6678a8a1886c7157c162436189721a921afc00f23ce04ba1acc6e71d390d2e00280a305f3377c6b781e31b2d0bd60cc8be685cb0bd417282f9081610545cc42f9a0a20bd64a282f50826105c49e42f5928a24ec2158b8e85cb2ea436b84211721098e2ea80a28033006443e4013803221f412e8263069603f417a8019028204f409f800d060e004c051808325c60984174806505ca208a009c3070282004c1a482290431004e009834b093e1d1c3a7873f222e13a417c884484c70d2c07e826320690d2e1ac881700260974183834b0ff2037487e88ae86b30d641af824301ba1fb21afc35900260bd41af824310be454c433435f8d92090c09e814310be40443c890390d090d6617a82eb062e0d6436482630242006481a92950b81098e17a86c90cba098a1acc8c11d82195445780dd0ff10d3697180a286970c448e887f885eb0974009801909c60c1c09e8143185636fc5f488a684c704f40a18c7684bb090c43441d9860e3652033c0c1019a478a009c0190282050c00981d910fa) (ReplayFast.packedGroup 6 0x45fc1a34571830215c22efc66d0d3d132600985de802b1b2c00a43fb89920fea132c01104c915a635885688efb09843be4259830209622bed347040510e62be84388f6300149c444c3827e130a3bfd0170009049e1558d6c80a30144093464b8286192c035476982ee325a08bc0cb022d1d8e0c08f568dc73b9c371451f88ca147a3aec40b06ce1d740578763206d17ae3bf876906ce1c1a202c367080913e62f584f88f5b1ab42434713890e1be616186c28db70cdc912446f8026490c4dd851885af1b3c99a90eb09ee4d5c23e8403025a021c16b894f08de2704340c0470df111be99a82d723062e1216bd1830d021b6c3d690eb08fa04b43bd82d7127202ec9ab91831356460c61a8b7f09aa43ac23e812d010e124413186c70ca64b6c86f877908de179a340c2d723064cd41b786db0f5a4bbc05d42d7a1d611f4096808723064d5c8378c35266a40c434087b10e26250416b89488f63460c8188b8c8e271c4c75a89b28e27497c3bc876d078e26dc0238e508d03253c4df8b83172e1a045d246db800a1b6c47c87128f5b1eb4367933516c91eb64969183169e1b3c8ce93d5134a2d847cd8b568d772d1c023899c83bf2fbc35d81df03ce31ba35dcc5f03c23212350c32504ed1a161c5839119d2078c66a45c192162fbc64281e51851169e6558da31a6a02bc660453b863a14e6581890713fd1486472812312b513e61c084ed8af248720e5ccb3196a05e4658406f8b4e01bc0e544c380e200d400d4471978e2f142674405880a3f8a163c0ef05aa19bc25c82c688d719bc1b043ed87da16ca21cc2d31b6110b65788c02856f0adc89a44258972037a1fec2a722690ce667a8339031238b21abd38d18c50d0ea5391d28677071c38b4339831633d2193cbbb11422d52185cfb303750b6e24f90a8859b11441ac8519006e146a14bc0dd129d0a0e0cf88e684ff1ac4181427784ee09fc79581df1dc909fe0f685c084ef3ea476981e11e2d08d63098eb309d9086626183fd0c1210e20dac4bd18e1026e2b0806a812f18b431886a0809b03dc09680db00e2413401b801a8097013400281b50096025c06e86b10d7e026c59082cd064e0c0c03980051832058e9739016813750b45df40978096026c19d8163012e2c820b1c04d01ba026c02581b5000a058c11a830b0e5e086211acb3f22a62cda0b1c34f01de0b3406c9361052e001494c9471023302ac34280988137012c0268025000a046406e82cd06ae1cec8e5809b289e1eb489b409b800a31dc63f809b0859046602681b500962c8400280dd1bbe0c2c59f942b166d026e29d86bb0cc211544b8404b809a109436682db00960d5c13f8338809b2db40b182770242026c86d80dd009a23ec5a0830721ca0d0c238874b0f162efc8a88bb4809b13e4009809b21b6013426e86b108d6020408c86b109f2026c26e90db009a11ac14c80dd038a0c041818ff3050631540fb82d102220a9c3628235196a35cc3308d5d0a4222d44308da88233087c07784b309ba14e43d88119001e3ce415d821c8f631ac41588569091e0e0c2e4453997f20b44853823517e513e60b1827702422c84073831b21ca2d0419b85e888d70c345fe89708137004c04d43e78cd619b40edc2c301861b1204dc1db09f2076c04d830d033d026e0b186dd1776076c06e830d07ce40bc04d8b4b0b9e119416e84bd216e11344978f8d176a36cc5cf43e78ca61f345da409b82c61b745dd81db061a0f9c04d902f2132051a1f3c6930d36044481781ff0402085454a41db82c61b7406e82771776026c590831b07cd03b6076812682c74d5c0b181db114d058e0ed8bbb08d613e4893928f177e058c4638a39257e256406e8421224a2ed227cc307168111ae5aa87f316d50f9e87e8bb483b72db45dd846b03b603745908bb516820f9ca0e8a3888d72db44f591270cae4a3c5dd801301864074235892f089a37ea235d1270cae4a3c00984f90185058e879816283b719bc8d082d501de291481480d90f5a14e4162800908d63daa04ac6cb0129074e0ed81d282bf076c0af47a983b6362a3d3c1db218909ae0ed9074814709ac05141c5838a028a2ccc59901451e5e44b80a28b17162c051456d8ada028a3becb3b014516062c080a2800b0014051477b83b648823b8c1db2035147e28f80a28ecf076c57d450f8a1e028a322c64501450fa61f480a28a0f141c051410983b604223b0cd5901451d066aa80a28e7f3104051473b83b61ea2397c1db274d09060ed82408e4f076c846472383b62e52390c1db245917860ed85e08e27076c98247118f82028a387d46d01451c2e0ed8f528deb076c9f146ed83b63d52373c1db25c91b8e9d480a28daf076c93946d383b64f1a35fc1db241d1aae0ed8aba8d47076c767468583b61d82332c1db170110d621a80a28cc7076c83b4651950a028a324c1db2405187e0ed90668c23076c8ff45d783b641a22e9c1db2091030e06180a28b9f173c05145c583b6401a100c201014505560ed815483ef07dc05141fd83fa028a0ffc1ff014507ee0fd80a283f307e405141f183e2028a0f9c1f30145073e0e780a2829f076c0a7427183b609c2133c2670145098613080a288cb175c051414b8296028a207c5d301450cae0ed87d084bf097c051407f80fe028a0e6c1cd01450256253865d2112360404a86c10d8e))) (q (q (ReplayFast.packedGroup 6 0xcd2095c03d0402509c25984f5002603b404080d900361b6c9ab86bd01ba2d2c007810d15461ae402590db09ba4f7c1df9319099e1154061850f0a8e15541708299025608cc87c892c825712042388c65183e31cc61e852f104900f609590db001e03b43fe816b010212cc27a804b284e087c36d86e3007a05bca0e833282df4d5c29a8336807b509c3fe821f0db6080c06c9015021a037425984dd05a20ac415681d7091e00f4a3a86df050504ae86d800f01da1ff406e816b010212cc27a94271636491406c8aa3021a087c36d812b077e40bc3628453125105ae8e8816f0a7603bc0098081096613d4a1384dd049a10d406c821f0db6123c22a80c302d607ec13f8a7e849b47440b7824d0a7717a4192424d8f8612cc27a816f01da093400780d901ba2a8c8e890db05a214ec0558c2b05a2150a29dc4e30d6240bc18081d707fa14ec3cc89e08a874b9c3cb424d82de004c04084b309ea509c10f86db0402509c25984f5001e036406e8aa3163649141df810d23a203b402590db09ba04ac81786c5064a132c01d8c9f27f104ae26e812a82df020400784b309ea436c9ab942709ba05bc09e80dd021a087c3e186db049a1af4095d15f0a8604aa126c00f01ba474407684b309ea012c86d84e3049a0b442f491150fa61d02126d1d101da12cc27a804b21b6138c84c824d10121d0678b8f0505223cba126c24d0e8105be04084b309ea509c009816f043e1b6c007810d01ba474407684b309ea012c86d84dd09c61f0c3e98c611e2e38c4247828f024e3c123e9c2510476253c3e9891100a624223e9c8df11b24af447147c3a1b647443fd416f80264744076800f096613d402590db09c60b440b7824d0e8229b43e1805313a11d0612887d311e905be0779427096613746308f171c620a3c782821f05561b6c24740ed82de03b40ff429b853639a41488e4085370a541478f6282df4d5ca13816f209d00f600980d91546087c36d803c82df509c0b7800f05a206b41b587411d0206bc0d0819502ee12cc27a804b21b64d5c05383371bd20fbc3fd81c524c2200405584dd03e6133c35b881105363d7c1488fa8902320446898fd71d523994771833b0cfd20462fd8fab1fba0a447b04801992232542fd8c928e834d5c29a941c86d7509c01b83f1262105be007801303420b4425984f5284e05bc1b580810db6087a1b5c47f24864d5c26e87d10d6e25c20b7c00f002606540d693f901da020410f40ed896613d46f4400f802605bc06c801b001e12cc27a80ed1bd202020b7c4b30026003c0769357284e0dac827400f896613d486d935709ba037407688010d6e201c040800f03ae4d5c40086b70d7a436c06e92e7096603b406c84f50096137422088070102003c8f88741044e051c2f6821d05f652a445a816e900f19940ef8970849b0934127892c892b125478548019002201c404d02f0155201e96b8c189003220c96b902f044e003c04080730ee51ff609e814104051b6e00583831eb6111a350c3370f4e1b6c35047fb89c61aa23fbce350b0510667e087f1083223c23f9c4b7078212144b847f194ea23b4538452185ae138c29047d99a1a1f640f781e319dd148646a892b0a42223a353c66f09621a9a3e8d02f0d8a0c9419986af03a61f423f7ce590c76398a3eac8c90fa902f621080bd0df61e5496747ed89a2081a3f5d0cb124d1fa673e8e190306336a3d4cf6f14d11bd601286f485071ea462f4233846608ec12882828f53316c1478c1e8e6f15f42dac5b50b52080a36bc02b003519868a9894e8a87132c22a84510a86198434986c28ae30814013857088eb114492284748d9b020400d447588a2115c23f848308ea037c366806328ca06a41df46cd88a2115c06f813d08fe11d487093a30102016410f4351986e30e4267434f984e3094267434b81aa220a137c3bd16961d641bf835284d3335c0f18cec84af4b5c3df421198aa046462a92d70695053626181bc823300943b9800480bb0aec33a40258d9a095c02e8269004a09bc0a6834f06a2001406480cd0182046436b87a918da1cbc3aa8c550422263481785e90e6e410c47f88a523622f2420d89d7193504661a7827f06a20462368c2e50fc1095e1a783510fd209fc08cc0050da2053408c825713d11fa633280048f8330245f581ef17f9112e10f84b906d50afe68f8d0b03ce33b20a6c14d1e9600120a6c14d031e068c1a78351000a419422582bf20e603548f5911b2232037a225c7e9069e001422587c105fd112e1a787e9000a05340c7911508951fa600285c50ea91f8e4fd8bbb14fa108c47847e19b2637540f18d668fbf39cc0f78fe8876b359c6fa81ef1ba907d61da81f50d123e123e8c7d120011f6e52587db03ce07bc71147db9de6078c73a47d9999a079c66c47d785ca4c8a3eacefb1f8e078c73f44bb897628ac04789fe8dcf1b5c17e86e6828b05147dd47d391de014c46b47bd965e00148b08ae50f791b9e36b86e7099d18562d7877e86430c8430a47d18fa2079c0f18e668fa3387c0f78ee48f83055428290028f7b26ec4b04321a5ae0c823ddd28f0e750c2628583088f73062461b47ad8d821eb436347139bbe38240f78d6e8bdf01cc80b43098a261c4a116c07b2632080a0e0c22d061207042f741df8bb24b5c0ef458f84c609842c786c90c7d1ed6269944a8d3f) (ReplayFast.packedGroup 6 0xebc0cf808116f20c4449c851908460944043940c80a3039c4d58093127210ac07a825100a22c440e087dd143d070606e9243170a13fc04384931301039e049893901ea014458881c12019024e0cf808580a22c4444480f5048e024c50f831b03b22e2407389ab067e24e439e807d01ba2e345c2835b0b96021453c433f81ea07640498a1f00a22c443ee8b8883b303d435581d9127203d40498a1f00a22c4418d8247067e1d1c3a480a90eca403c25f84c11f0e2de20ecc093143e151c07a4093800a03d412380511622024c5c4800f21b626ac5c680e5094a466c35580f4812703d4355809283831e6c3a8910b15cd024e07a824700a22c4444483af06222dc44d580930ade24e2028c1c1165a03d40ec90f3143e151c0e08b2d03b243cc50f888901ea2e2495f8b79171a134c02891311355076607a893903b2287c2948b8906d626ac06e8b8519421a621b5c0e306d514a686d893903b2001407a8b8d143e2b9c65094af105e14a20ecc1c121e62cb20e0c1d9038115be07a80dd0d322e120ecc0f503b22e2418b811f0ade180449c456f81ea07645c4831711124afc5c6805113560b6c20f8b7883b303d40e081d904a224e42a3d2bf21b62e320ecc0050382003c4d581d901e9070607a8a1f01ee4ab40968ae70622021c11d81c112721f943a686fb0172108c5bc41c185d640b40e0819e8a532e2400789aa8a4b0c5c16d43cf860e3752198c00506610c862de86c484b707fc6d640f5800a2d3a037c6b101ea17e41758243171a096c364870f06e64a3c89385cd09d607542a3830d191a322c7db8fc50d4614942b78ee106421e7c30d872b1f9a01bc6a980c112e103d65c4867701ea14a449c86d1079e45bc0438ae704720d1444743cf93562c441e78ae68da303748a98b848d7f490c911809d043d1a9e83283c28a5303d45c68b89143e24e444792cf08421e4c3828fa1135603748928b8481eb00145c686a701ea14a2353cb89171a2dfc35390f30126223c588878313551a9e00285298a52287a325c0051bd10146028902881cf039c24f93ac88a718a431584528a73192c0b24173854e42840b944539f6e34441c68fbe87cb0014229842115350b7e00282de86a712a41a942f98c620be21ebc31d1606308c8a98005063a231c2698af7226203741eb4351a50e1462197c2c30d8105a6002832e804b216c1a84005804a05a429c800486a30d441f286a71cc50f961f2883086a33c941f28f46825704ac1a884ce84f7426413d45c580e6171480b46a783d637620b4c005004a05a20a7c14f03a50f960f683e48d433ee477881e31ce51a5e34b8eed03c639c234bc1ef03ce38822ecc4dd099e210c06f435198b20d42095c12b17dd16be1c2848f007215822d6c31105fe0c920a3c2e1028d148634b869b0d8d0966059825889e31ef40078521001e235416b88e509e224e44a19335211d16ae72f8fbd1f863a1468745a996a2248c5078b4513da266a2b8c06d0c220982290c6d50a410bf64ad890711c90006292800080ef01dc17e85b68a2f198c0fb4443a0f649142b8909c8837121426f8c832926106a12bd3a50bb225c211fc6bd20ca216a118c01300d508462e7822b042217346f485af0ee6173a115c5af0b9e020c066825682ab08fc1188adf045629aa095cc3703c6322a041c5ad0b5609d42d685cf0b5216bc2e685030106495c0aa86d10b9a173c2d680830a06055428b828d268616ac03e86a1042216bc47f9087274a032413783bb20861b04095827281074b5c28b85cd0b5216ac2d685030b9e16bc2218e350fc2106c04182528887137426f84430836055461646a1890a38d47ad46759cee3efc0f18ef4883310643f888ef084e29f22b9cd511a8d00062a580010ae517be0aa85030bde1dca1a9c35301b60024855433993d240bc39742059a520814693433386720cca30ac42308422eea2eac0710dad15de06482708a87150c7fd8ff90bfe3d021a1c4d109260d0a2a1cfff1e8e17ec3048f48802b1b2c16985431ee200522b8c47b24b5150e16986a688031004007453b81020d62200c00508020554012853984221c4a200c2110a06001436c8025266a4a3c0e984008a6b39b4660452f8cb2197c035414f8a06053a08cc1190c1615da08ccfb90c123c6a012c11900e600940028615078617143bf450f895648ba272c325065e0b8c6f28d9f1b2235ec6f38cbd0cee15c2259c4df10ad08161028d2488ff05f43724471893e48e2235c5a50ec5026e23f84550135114e8258b52886f34dc69d85fb1a710dae24f921a866733fc9648cd0850719bc84484ab245e422a13bc2d508d509364808b6883bf002c988903e83af06b4138416f88a240820b5c5830a31058e4c989a1062a261a095c59323bd04367868f11071e33c2076c3371abe0c0200ac4b109ca005432b815c807b0bdc1cc83150a71003e007819f0966003c06e807d09ea4d5c0499427086e436c26e80cd007a03b435b86b10dda175487092d10d4103b635f86c502c6080a01ec6b92632133c62a81de801f00f4076935709ba003c08686650405043635c8806801f003c086803d01da436c25990650b8a3d2c87086bf02aa40bc0e982d10d5a140433a898306d6490c192833304ed00f6a1384b309ea004c04080d900361b6c007803d02d607ec095845303ae05bc19941d78ad2)) (q (ReplayFast.packedGroup 6 0x3c248847b048601ac59092c11392039402381050e021bbc39c87cb05460a8433e93bf02ae09f43298563105a147c817406b90224f9c95b86eb1381019e03584e309e2436c4ad80670256003c03a9063129e4f9c408407580d60a5c20080790256137403a80ed205e11940fd8ce1258e4aa2076c0810d62090c6af92a9214a03b428c903d268601da095c06b052e01e420084dd00ea020435893df025640bc6af8233a5524d0c2cd412b83f64c64a3592a880f301ac14b90db09c6205c87982fc80d70a5c03a824300f240bc32285cf08ca07ec0ff8201255209fc06a86cd025616643e382a5057601ac40b878d17f60e1421c8c7101be12e40258277204e503c15c82330766094c634412b80ea0a5c03c902f03f604ac19b827e825701d414b824300f240bc0fd92a901aa1b3404090f30a32027c98c84ac80f301d404082970d62090c11f92a91912073c09586570cb612f4349869103aa2fec12b80ed0a3201e428d9343128e2d3212bc59906c6115c283412b852e1ac409580ed12b604ac11f8075052e42943d880812552194c121851925a6095c4a78e2b249624f212bc45101b6160c2e4412b8ca604aa11fc6531abe04ac14b8d5f047e205c152824300ea166406a86cd0102197438780df0972012c2259027281e09e41198031089a094c5fd8c69057108fe14b8d5f0ca601d413f81c503f64a3c09588170d263fca095c29721e6256c5db866111aa4844269881080eb01d43258257047e1a9a03ac66500ea095c35e829720ca1ac495485c11abe25c42b484c5189e0d3a03ac29704ae4194358928f258a315403a812a84af0a5c3589127205e20cc31886651e96095a419c297205e0a5c10886b127ee199429f864b04ad1f9e1c7800e8f1b449c32285ca8cc30374330440da5ce2b3214bc817123e20f414b830712aa2354419943709a6250a14bc29711ca20f44aa87e701ba474492186bf129e03644a585d500e2006c19880372052256c892878d080610342b19071001d0a5e41e891f12aa205c9c9883f11aa0c1c87e8296907b205c20088d51a0e20f241fd401102d20f63f388e5123e0ebc198840111aa205c86d895b09c613c403387e7075e0c4441e8ddd27be0d1c007874b0ace4aba41ed4ad09c613c403389131296205c6ee80870fce0ebc18890db28be204241bd3df001d20d602d800e9067389c48f483186f6003a417d1b9001d12be257800e90570cc48e843df839e07341ef4827973a1074205800f27be2eaa411c0c90405206e8c1800e83af0bac2be4005800a075a2bbc0050aed1fae00287ea82ab00140aa45a9800a16a22d6c0050b590936002824c89cb00142724163800a058a40cc00521f11f4600287d0807b001401e47a9800a1ea240bc005125903b600280ec8d77001435d4357800a0d5a193c005064d090600282408f4f00143d34399800a0e6217bc00505ed04c600281309027001447e46a9800a1aa2139c00504e5024600280908e1b00143864325800a0c92408c005118d1dde0028776900f001442c475b800a1d6a400c00517ad1fee0028b928fe700144754123800a048a3f8c00527410b8600282e08fa7001453447c3800a21e23e0c00510e509c6002827084f3001413c47bd800a2c323c1c00516ad1dfe0028a648e9f00145a84741800a2d5239ec00516a51cbe0028b5e8ddb00145ac46e5800a2d8236fc00514211b760028b5a8db700145b246d9800a267a36bc00516c51b5600289d08da3001453346ab800a29ba351c0051345193e00289a48c0300144b745ef800a2152174c00505d1172e00286dc866b001419a45c3800a28fa2dcc00515b516360028ade8adf001450b4547800a2852298c005142514a60028a088a2700144fa44a5800a286223ac00512bd0b9e00282e6866f001419b4455800a2dba216c00516cd0ce60028ae2860700145b642e3800a2da2146c005164d0a1600282e284df20b485641d38fb21f6c1c88144828f114423a907880c7410c88d826f22360a146158c19028e074c3588062850b2fb45ff82951821018e88d8c2b01aa051c009900912e2006c7ad843f00aa163403141d3800a049c06a911b0026026414293d3179e144c32781d313d22d2c21689710a622b320a3d11b24ca0ce2031d11b183230ac031809920060a940a3826f88a22d2c3e041478d620c0c3518c551815018e002911b1856193c28984551832004c03187c7054a074c3b989e90c5a2e4c216826f12e1018e0028013028e0b8c2c88063051a1fca1b5c5ef0785017e02f800e83e3001413881f086b70ef400740f59c0637ec1c58df081cf018c007406f92ba18bc15a4051800a2b82007c00f01ce2e24028835b1715003e00280f501ce2e2400789ab00de500459640e780de2cb407a8307000a039c07a806f02420cd45678dd081cf03d40378b2d1112287c1b589390b722e14808879b0ea2039c573436b943e0dac4d580f5093e01bc5968ae704720c541a3874f222e50e45bc436b81ba2e14268849309d21e6c3a880f523a20c44037901f165901be0378051171640c40028b79001e26ac5c6812306b7287c19fd1cf05ad01be07a805100de2e2a123c0810b8607660438514838345648f240e7a1a2067a049c307069102166af880880a3024c49c800501ea01445c4800f13560214a578ae6810b03d40428889143e) (q (ReplayFast.packedGroup 6 0x3040278ddb031e3ec46a68ea10bfa0f8a0e9c34f1bbd063e6ec80c1019a375400f8d2e8307063c0c1806d03a6192c027822d0a66060c07d41d3831e060c3d3806c831f358c0368dd90faa0794770818f019a1bd20c7cdd903ca01b402787d91dc208b476b8637054603043254183809e01b4319862d045901be0bb818f0342069400e8f80809f01bc031804f00da060c1b7924506ea150409887d113be377c2e590b9052d060e027806d0306003c03e91e122361b142e980cd21ba074a0c1c451009e01b46ef89df2236033414b807d045e358c1958ba280df018c325806c809f14f4036804f046618cc3168758809f499429e806d06fe0df41ce837b073608cc3188c7b009e05c46a98fbf1a2209b4058806680db0dac037853d046649945a584a908a2004c96b885b0c5201b431786b90eb20e94242900906b101c61df800e80df0dac038806f01f614fc0afcc550f7d01be038836b00de003c21f8a89235607ac951822d272e0092038c07100ce32ec7bd8d9c80e3019c1b5823f02be060c1b58c5f00e23c9211fc5330c5608ce10893f6830718bc0c1422f883620020f5c22d2546198a0f0ceb1202d057e124822f048a163411681eb17962f34688862f1bb207840af8ce683d702b411680af1bbe18bc6ec81eb0ef615cc51b8d40841f10044e4418380ce3c9468880af0ef6354a038d3b10d7225c2013c25110310076038801d0c7610fc1a7820f03710076038862f0c4618ec0c183c31ac635e465d84671bae0074013418380e2060c21d820f801e41ec65d8dd7071e374a0c1c0710c76019c7bc862f1bb2188c2fc8a370ef6083c1c482331af2119c6eb81831bb507c60f081f0846733cc66f8d0b19ce148c0f0846a841f003c83d8445046608fc1f085a30a9209ac6798ce7041e27943a281e10e4909ae2f1859504363ada0c1c5a30a461b843a94071830601c4116834f037241ec3b3819e83e3148c3b14071830608b403388f300e207c409e907b248a461425493b91c8507c60c181b900da19040dc806700da080c47985f51bb21dec40581f117962f3444641f183e202d49b58c81111907c678e8e8d1e363a1471741838c4a18c4135836304e237641d0838905420d8c1388dd9030635e40f881fd0b5507c60f8812b1cb6007439a81f30e2e071c76c41f19d0a09d20c1c2710bf23a8c7de8fb90a462f7472587a11dae1c640f8867f0fdd013e0c1804f001e3f1468883911f7d060e7e28d1103063a9a027c389045a17e413e80ad04ce09b42eb8fc51cc634440278ea684fb0d8c1388fc51a223a9c7df81fd04fa398c7428dd887430d8c116836f0762482c1d043b1845a0dbc1b194a104e218940f990630832342474b883a874310647df4363845a018c13042a199be342c6878bdd0f3e071c0f98ce684eb148c0fe81f30b561d5c70e404f8a4e0074027426b84da0d3a120ccdf1a1e34247bf8cac841318dc6ef41f59ad2379414782a51b6d058614c8d9b1b3e0a941568d991ae60a3c1488d5d1b562c6c0fb92d70de236946c48da7196a169429186e102c101e665d8cb70522331a013c0270a9605f497f406d869e09f484c80671b3a358c0368f79054232ec7bd801d0c5e09040fd8d8f00f2375c29391c90e2e1c7438f87870f1240ec6bc90f71bb6180c1048c3b1eda408a03cc34f04fa3674033806d19763dec317824103f6363c1508f792132358ca408dd3026a1c5c03c83b1074207d40a493991bb6071c6bc41f597fe2ff43448013221a123c074c0d30d9901e631782750b3d01b61a7827d1b3a2ffc5fe806700da18a403c8d2f016607d46ea40798c5203a4a33406d80f20d3c1b1800f00da094c20089c280f30d3c1b18dd32132358c6eb852704fa367413583890766020409a871d0f1230ec6ed861717fe2ff41a783d107da01e21e8cdd5243e1f8a1d9c27d0cca09ea1b1c27d1b3a019c9328b4b075637540598d2f01ba519a1a7c297033e09ec1a78c5507850d3e870819e84f709ec3df42fd88fa03e484d42b58a560f543d5880e85473b5400f8d44854342642398c4327321a6c67c8e47030a3c2a14bc07d033e09cc5ff8bfd0c620cac75f41d18d36409a07dc19f04564fda074ce6b096e4ddc29980e9272e074435c84410aa503a673584b726ee03ec00980e90ba909f613881fe84eb1b2c22640838a7a067c04193f684d7358c0c38dd684a737546e9838b1bad01be229806e847f343c7da838f1f8508ce66f8ea1071e3a92116c3bd056a003a098c07d033e1384098851906be16fc06084570dce1dca098c141027a050c0cf92a90f7e03040984157a0c64912095c1fd04e2175c06680c9077a003c0958157071a37ba0abc1fd04e203346f9412b83fa09c40648cc2820b080c116807880d701ac86d840100260a140768104821b1adc206410582d20c946e040ed86620eba03cc6b9099d01ae20084dd0d6201ac9ef8079046602046af902f263251aa03cc6b100f101ae35884dd00d601e6135807480d701ac03ac3370bd101ae28e80810d62090c26e851900d6111c1f787f680d7100483780810a3a003c35890db00ce09d4279906306de01ac3f9807500f24c6403d902f1abe4aa203cc081048614642c1828501aa04340f992a880eb020412185191d6216741e88583050a035495481f3146e1c22035c0810486146440583af0622) (ReplayFast.packedGroup 6 0x16c922907b0a8a051c96b813d095203ec00286c5098e0b0c1be90ad213a034c03585cb0c4616bc366406b827a001421e8081020601aa07dc0050cba0f9c35240e9800a07f2066c7af1b95032606e9244818336646ce8083852236aa02dc05b000a528402c80d900261b3202dd04300b620240418c2a812f0aac1544091800a3f4c6f287af1fa9016e932839f07562d2c04193452086306402d801306a5016e009800500b610d413180910b32427202dc013000a098c23285cf050a0b7c030805b012203a40da4083800a0804041409189ba131426384df0fad020e8218f4f20f615143999245028e04f49a280050d8e1b1426382c302ae020c33685570c82172a041c4a9027a3ff429d4005810600140af8083000a0f0a041c5c5000a1dca00fcd6703d2368a002c091019a007c03985d301061b14832800507690246332801e8107007c0398108803f001404b81450136032400f82110e4603ec041853f0345007e0a280c9012e00143ed801f018202420d1c04f0d420ef40078ceb03c614d20a2c271012e00140a287db003e02440d180c1852e003c83d80c0828b09c404b8005028a19d4318864a828b0844391800503460a5c29f8cc1001e41ec11986311fda0e3c7f140c18486013a04bc0970c661e9a04bc7a70c76025c36340919de23fa40f38fb8803f200c3ed4005800a003c00f8067083a109c5cd8403000a003c00f8067083a10a48ed8091111e1d0200fc01f045e030400f8005001e0514299853d0192013c0d281e1071a39bc0f18eea83c309a402741a58d0a013a0a2c09b01f6007a060d2d7003f0014007801f028a41ec38580c9018105160078823009e1f641c68391028a437434b40c1809e08fc15f8241071a079c775401f803e01f42e990650d89007e002800f019203040398c6d009e174c36291e1003e026c2e986c30d1e0782002c403000a019c04d80c9034a08ac14941a58806001403380c9052e013c060807d13be026c0d28c670c3e27a214bc80322360ef2149d3f70e4635c20d2c1a5061a0c9c20984090e79069618683270e9e107c36e4005815a192c2018005034a199417c89e8800b02b4138864b0b22460c20183e500c60c341de80051b7d09f6186804e84eb02b417284e304ea09f4205881084fb2e440298a2884eb108c40841a586f6137c138827503460694221847d21d109d613881a3034a0ef2137c3bd0fcd09b6217800e814f0a6c7d68e5505263d62048c2d700ce10049ea9183001e13d436784a706e609bc0488a311dd228ac4b484d50eba011c6d085711ca10246048826f230613d425386cf06e6003c81882d700ce10049ea8275014e09b44e0427580ce0dcc0078ba713722ebc1b380471db632fc59a91fd12c20fa2048c26f230613d425386cf06e6003c16b806708024f5413a827d0d761bb41b38e5123fa1cb40488d3284fb019c4f680a70db109d6007806708ea14c436f804701220e52137d03123060b5c20093d5111e16a2053c067011a0d9c0538d3284db460c4f6800e841329f492f8a8680df035403786a520ae50ea0c1cd5d196202bc691410b998e4ba46d5406f89561092012c6c9004a197432d8657002601bc0c1865104da09bc29086470c7e159410486c302ba50bc22284cb02150826136806f0d9209bc2908647004a197459480cb001e494c104426f8306067c136818300de1b2401280130cae196c947830902ba1e5c32182cb0b1e1594222426d8d92060c328806f004a004c32b865b0cba026c130942f0d860c240ae84cb097a13ac085800f1f0a08220c1c06f0d92009404bd0650e2501be01280130b9a13ac32d84bd0cae121c13186c90cba4b5ca178c5510b6026c13885e10c6615ac33a806f16e6003c308818280df026c1388067032a00141b1806f061a1faa012c6c90d8e098c2e880250da64b5c3d6885b0aea09c42f08097032a177a012c6c90d8e098c04d92d7004909ae62a827a8217020400984b505b24f2c2cc845d0215099e25b800e8493066c54c4209982e33220f7cdad1bf61834701412b9bea37dc2ff8da28137026c31d86370c4a18c4133826d01820d3c09581ef02821d54281820883df026c318826704da189431b863b01820d3c09585d713d104ae2bb83bd001e07bc00f9033047e04aa0f7c577077a003c0f790330256090e67581e7048507be1de800f0fbe090c0f78534848721047f0401f803e0e441c58cd503de345a00fc24103de39bc73d8cd7003e350a120cd1f071a3f9211fc3910716345c0f38ce884130dc41a983748137082411f827f02620cdc104928f0ba21734316861b224e1ac4121826d047e0c1429c82b70576158404d848507022b3211fc209251e099c117c07d0211082609881eb04ce1cec104833504da1c9c1bb41eb83d60e6417b42098192013a0f5c29d05ed079626c800e83a713448f741998b961974817418f9f123dcc1488f4c83072adc681406f8af609ba036cd9d1976062c6eb404f809e01b40c18803045a0334325806d0306013c401822d019a01bc138418380da060c636818f0c423afc2998720831f01b40c1804f045a0334313864a830701b4027818f045a03340c18c550dea1eea0c7c06d031e0824325418f80da0304066818303a605dc0cc8c551bb2063c1208d0f0bfa34220c7c18300da03340e987550b4231546ec819902ee))))) (q (q (q (ReplayFast.packedGroup 6 0x224146413b826202040ec948881d303a414641338482016c00740e980ae04cc59e8869000a04ec07e80e8827704c419f83af004602041888251102214643f28423010e502a099c057000a2d0c09d8a0d1022015c24f94430f361d44098820f00ae04c424f94430f361bfc21084e3021a2c2c07b83110266021c71c80b8841f38e41a3413b893e138c07183d709ae46b41a390cd027604620e4d08b119d04de20383c70bb6079c31f40579332015c2008b3c80af266402b8136831b490c35f904680af004c13a8056826f266409b818d22a62d0a0c6c0dd1671051631d80ce826f26640a2813701ba19bc16a80ef025e138c009828d004a008c1288b3909c6009401192cf0f2a1edc25c924f0f9a194c1b08563039a06341908222826f04dc271828d021a40a44158a00828b2664271828d021a40a4583413789c6009401180dd02420a34086812f064a1a645844057843e044402b82268187030c32f86c6821b04bc09b810d1686311459e413781ba04da086c13701ba043409b82991055043659e8299028a0094011832504a204320a2cb3d0fba04e60128022826f04dc59e8139133104de4cc8b3d004a2d0c8b98793259e2cca083c23310620902058c2610045022618d8251068e1d1c054917101121ce409b874b0e0a1d243b29059023a046c26084bf020e463434f8499008602c4599800787ba0f64295835d000d04e6056812f800a0462086c34714e628c2056c0050046094421581c10de6008c215825103820c4c18c83111072091a025c005048d008e18180ad16422f0402589c900462eec16b8b01173e08e430a81c0815b051487980ad060604345808315168104360118bbb0096272418182d7038210845cf407ba4461812027c00f0a6e08fa011c20f05ae051401190eb09ee11f42578403025a021c340402380f60514011830305ae03f406f815f01aa0c44615804f03fa0304056c2d71d120c0a03dc07b028a008c18182d701fa13849a180df238e26ec237815f01e20c44821812f021a1adc35e83f51c8a123c2578047015a1a7c6628cbf198208e41ea8aec825f11bc25891db0966029203dc145004611ec24684f3025e0514246812d01fa037c06a807b03921a2c158828480f712042708683021a1adc722402386060b5c07e814509c211442538013075e0c4483180db009e0204166851909122dd42c185d509861b3422e82cf21b6008c15d82d90cbe196482186bd0bb201c403d93330aa6430414c82b102ee36fc6e48d8d1aee372c183821b02710b6688c803d18550aee15d864d0511013e122830d009e00fc34f42d782620512056c0ad113501a60568068859f02b42a642cb815a3ca215fc0ad200901960568064856f02b422440a5815a029213cc0ad158d033e056827880cf033c03342118422019a030c06100cd015602a806680bf017c03340cb8196019a12fc25f00cd01fe03f806680fb01f403340c5818a019a098c13100cd026e04d806685570bec1ef42a985ba112a051c0a31911007e00f8dd4854700143c642a1828214620f8c60903e10a760c48e8483bf04c40ef429b859e3c920e9c49303a50996337850e80bb193402e41c5800a071200bc01704c90a5e0c883fc829f053c0fb4015800a0052149c0050c890a1e00283e8812b113c04a4283800a0d3205dc0bb0f05030e00280c284eb001404040a3800a028a131c00504c509c6002846480d30e24034426987120dba121c3890b39003e1e0800e84830ee4007423f8776003a119c431001d08be1d4800e84570eac00742118866003a0fcc3ad001d07a61cd800e83cf1644007406180c2003a0f1c36d001d07862bd800e83b70edc00741cd8b0e003a0dec3a7001d015602a800e80b3016400741a58952003a0d1c37f001d067e1be800e82cf12d4007415f80260eba08bc1b3022d0576009847882af00141f34147800a05720a2c3030096272451c80051602038c7248119833e019a00ec1771bbe36fc0d3819103520072084c7e909ce0624671410394b218d410a40fb8b26003a064c00f087a019a00ac013002901ae21d800e807b016c002813d0a8a051c922907b019201ac8458b1b007a197414180fb222a323c08481f703222c6c32e8283027a0684002810305b20804040845d09c9042600281da8207001426382010d8903ee0029245007a1974100902e807b01ac92285451636422c064907b0952051c02d8285007a1acc2b4813d000a07e42b681cd251e0df4856921d01f2188c9bd897a807b0014100806b000a0324142924521162c6c83d84a9027a040c07d803d074a14ea07dd24520f612a42a28147027a00142c5859912f500f601e85cb20f60e6c03580c9050a1514845813d0c4613b416180fa8207131c07dd0430d89024608c8dd8807b016c922907b019201ac58d908b02ee068407d8005040250248c184dd09c60a142548389028e04f42cc819f009a123c033839b0be2086419a803d012209d441340fb800a07dc142813d05560ac41d787c901d3138c40885e5141a048c5a1406b80d63d9c2a2907b248a04f4002908b0b1216442bf858b02ae172a035d07b0a8a491409e800500d6162c1be84a901d2051c02d908b037a059c2ae82011b0204f4002928f050e0cc404081f70a3616b47c5406ba08604f42a280e900b601ac96b86c5058615740de909680d7) (ReplayFast.packedGroup 6 0x1e60398141106a006c22b8061030e4ddc3b580a50f460fdc03b4065851e34aa00fc1e70045000600280010076046400f842700ca08e403e40659486116452380dd04f244fc4b5401f803e08e44c28a4320c61164523401f8fa61dfc83184590da10006000803b00da04bc0328203003e08e403c80910133290c2108a4881230f3c00a40798472290c52484211baa359c19e8de305f60a3c6da401f800201943fe803b003e0204097806d0fa61dfc3d492cf1ace37d43cd852d0dfe01e417585c3012202dc043808b0a321b52048c03b00da1ea46ea93550e361d0c1874079807601b43e98001025e007c3bf92cf0f361bfc3c780a90f5201e403282030ffa020400a80911a6a02dc2fa81871bee4ff45628d7c8123021c28c86d51562170a03cc027025d019601d801f000204bc03685bd03f601940118251047a1f4c3bf87a90f6a134c6b38d930f221d9438883db07920f2c859813480cb007c0fd80010505007e000812f007601b400f82450f51000684c80011b92000401d806500f2046433185d703da094a03cc0791b8901f63bf84590da203743008279227d01e6305841d084e10440118a7d27aa29ea032c00100ca054c6e3406d895e13ca032d0990ac6061c032806d023201f430f827a80db42642b18187000201b413d877103da19241228dd51af20964697406d83ee3632032d0990ac6061c000806d1aee4d742ad80e080030004870909703ee1414032406d8b4a07c2032d0030ad20262000d1f1213200046ec8e07052236e2000d1f1000201946fc82911b6901960f68081023204f405a80b300f2019469582911a7900060a9803b213204f46eb80911baa422c8708253045a374c08c808103ee05f41ea80b300ca3494102800080cb02fc015821e80bf364c1798db4807701b40bb808304f61d8401d80c102ee426202ac12b140636a43058e04807701b4041803b040606ac07c403b81d201b40bb909900760154121869b01d901560bb9099007603a402a80f900da03b434d805e807700ec0818d7680bf008c127805f019605dc0a482e9022101560bb80f900da14cc074808304f62fd45f98d9b022e368c0b981db1b5a1a6c2cb85510aa601547fe810f00c9015602f805503b614440f0855300fe0b9a0b9c0e9004605dc041827b08520462088d1c11b9503e665a80e90046093c08840e982ee00ec03680f902a603a207cc177010609ec03680f90c521d82088c08302ee09ec08c40f9807612840d5806c810700ec03681770106145c074c1cb018303040bd817f1ab9030601d934d1ae5020e041806d02ee03a407c81030d360302081d18b1ac103e604180ed80761282074c08300761284036803b1aee1a6c0bb80c182220ba2041c06d02ee145a01dc17700da054c041803b1b3501fe07780f900ca01fa01dc08317e62fd4036855502ee4ff49cf8c5702e2019c01d81030d39020e036855502ee020c06080e198ae019a060cf3100d9020e0368083040614cc0bb827b0aaa04fc7b4862b004643241fc824f0422059c03f8a590d121a6c9ca8bf905fa0e1a033c5a700cd020e0bb808304d60f0a041c08302ee01b49fe85550232315c0c181851971020e0bb806d0aaa4fc4036819d214a020c036819d02ee4ff486183c30232060c7bc8185018232f2041c177183601b60bb81c3010601b410a80ed26a605cc12480e9039200bc09f820300e6006c22b80e12706083a0b9cc5502e505f6017811902f30444032417380da085404180ed26a6070c124806d010603b49a981c9029d03b60c081791ad1030600a82ed01d901b60be81730182070c03681f70492053a036c0c1010601b40bb91f100f2062c1118e0082fb05dc87041738386020c06082190de205cc0be821b04470a446db421b83020a446ba40c18106070c0bb83fd04321bc406081739b0a060470040c182ee070c8458083212e03040b982198432062c88441738a0a14040b942199afe05fc66140c18ca6070c0bb80c082fb35e40c08dd6818303540888aa3278a0ba2041c1c31b4a020c6ad8d7302fa35740bb909902fa357437880c102ee40cc3788d89205e367400a867905de0a946cf408397e62fd40e181770392020c156814f20660854017938318aa083e1d18186810707246cc8d9d02ee311c10a91f1010507260e18177054e0a5c62382148387366c0e18177213205dc6e38181065235dc01781c92706032c0c341c982ee371c19481811aee00bc5fc8bfb00ca01a413381c902ee371c0c08d7718ae0ca20e4c55f01de311a0c3c2190c82008a0a7c7c9021b0bfc00a40ed81da2ddc99f40ed827e03b4017814f218601cc1e1821f00ca0462076cd2b1b3232dc057814f21860f0c08c40e99bca35940c38d9e81c31fc45ff8bf705da005202bc1c9110500560978057002a03840228a6281c300545318057051a092c00980e103d61a7a070cf91075d022624f824b23ca07043c9879b06221c1437f9187072e03844144015966603a400a80fb01da022416980e902ce415c3298b3d084219748808b38802b03a408687050f26122c00a8b3c81130224585410d81da107402b84a3167a50e43c9875f021a0d9c02b804701d2040459c410d8c72015a076c0e9002b022400a8b0a81130a3404480e920620432044c0e90112436c086408981120a642f780ed0a510226097802300ae)) (q (ReplayFast.packedGroup 6 0x2fa062c799028a0422060c177019e18ec05fc323099a029c65187b917a5029e159829e80df046403780a71a9e150414940a7814e01bc01e8d4f0a06103c2be40a780de18ec6678d4e80df0afc0ad811900de15046a7406f80de09a204ac1eb066a029a037c013012a02fa031c06300dd02fe2538d4f0a0a02fc06082cf01b6004c228803d01021b340b58383205e100426e828b18a60a1415781eb014d030631d9334817f09a499a86cf1a9e520482d8022816f00ac05240b587e60ada059c63b0045027e44680148137004c0a3409999fa33fc67d838b06b50246035802280ff0b2c31a807080f301e4086407d8296055a03cc0790e5101ce0a1814122ae0054617807300f30bbc1768ec880e7050c0a09157002a1ca4617403380661a32033c50d00160e14031c097051101869ea802280b7016400d40558bf2033a01dc5430c7e008a000c02f00021074214800d80460094408400180da018c000803b00c2003402a403b8002018c036803b005e008c30a842b11261cf40338251034e35743d2805b1b410186009800103ce018c036803b00ce1b340d380730506098c030809101aa4822039c1a70d9a01cc034c0d51855019e036806300020154040806700f2079c0348831014901a61ad80690eb206440c3873721c643cc346407980da018c0008055010200bc01186150856105c39e8b8f04a220c403c835b1b4a1d643038da680f300ec0d48d5d0f4a36841ac853680ab0154017800b034620d4033803500d21a6c0f381a91002008c21584170c2a021c01d873d171e09442c18bf31aba288457587a5063a234c6d08d9f162607e41574069801e0d6c0dc81a524890006031806d010200ec02a802f000201f403c8a7d082a29ec04c807f00d21a6c408407f80da01f43d4802b00b214644b9807f13a90266418809880f300bc01d806d00fa018c210840b150620c403c8099813214ec0bc804e8133099c0b382e880f301b401d802f0842102c541861500fa1ea400080630102015403c80690056016428c897513b601fea57809880f3002c34d861d1e3e027c1ff406380c601b4017807903ce008c30a842b0e7a09446cd407d903e108440e406380c601e60008d9a80d3068c0058da517ea00bc033835b196a130c01987591ae6110c6d3829d1ab9018e031800b106a0534033406380d24254031853b2489018e034820100c63e4c011406380d20d6c0c990950d9a115c100818703ee052c040805500f2041c12085b3090a4cbc031407988ae11dc23d847d02ce069403c8063836e018a03cd05d21220b140a7816505860d440b44069a12a01b401781bf106a1b340348d691aba1834011834b00e6018414140738a7650ba034d095037e20d43668dbf051e018e06a8dae80ab00bc0318dad000a000409780b5199201a470181ef00fa008c0fd82010e7e365c6b7805515a2361c0cd8dce80d336b405a8cc90366373a031c07300c6026c01180690231018e00281ff1c12001403c8ddf005e07f40f98d6f1b2e16940318cc9056a0a546f890431c19018e002808100f2008c13080631a7e1dac05f807b208d018e704800503e6365c2d281fd1ade14b403c8023005e01fc705863d217a4d143988df10dd2171c031407f8c424e14701847f1b0d01e601785f900e638243038e0304e606bc6e74073800a07fa034c3eb18da42ba031c52d07aa0da202acd4f01e900be6fd802f00aa00ec03c8d671baa0a546fc8dc50d261fea017c05502ee00bc03c8d670182375466080b302f635f46e285550d36431c031405f84fe005202ac0691b4600bc0608ded00aa01e43f08d671b2630146ea8c0700e637dc45a807f1afa13ec69a880b111a005402f81ff015501fe01780c1180a301c9c282f5016501ce03c8d67018237b402a87e1026a1c5c395802f1b26071c85e8d7d1a6a1ecc0598197019e0312034c07900aa08a41018d6700e63752017c07900aa0a0c05b8dfb018202cc02a80790fc2098404d8c05180e18946fb80cb027e00bc610816d02e201a4133807f0abd032e6f980791ace03046f6802100aa1f846c98d7d2482071c38b91c8818301e46b38dd5052a410c6fc4079800a01e205bc6371bf501e60fe8078816737cc660826f1bd901e602a8d931b460004002814b016633041008df50b4a371458d81911be601e46be85230ec60e3c6a78dec8167368c00081a71b8901ce14a86bd1bf1018e14a8df880ab02cc6d1800503f637d40fb8d670a5a00ec03180730282375402a80c11bc60cf405b40c1800a07dc6b38dd5052a0a3c6fc8db51b8a0a946af40b782320c441af876b0d1a330401a93551afa1c64105825480ab02cc6d1800503f637d42fc80550a9e01e2059c073180a301c19581f280c734d405b80b300c502de0398141180a37546038067000a07dc6b38295051e37e46da8dc501aa049c00d8aa308c23ff2031c1f300c6054462a83b480c731b46fb81f31afa31546fa83b5100625dc6f98cc10bf645dc01180631bd902ce62a81f318da0ed46fb8151044a35f203cc60b1995018600281fb030e01840b38241106217da030c00503f6061c2da857d007602440a08001106a01cc03c82a1003601f406a90a50622172c03085f900ea01940598dc500c202cc6b3819b03ea35f4106888480cb019469140919ac637646ea8f5d1ba501f60f786470045) (ReplayFast.packedGroup 6 0x31404680cf01ba04bc40892cf0f361d440c184210256376400280531f02386c7bb83490622029c05080b3004a08e44108f7d1eea3c4c3d740cf81ba03145188091018a04bc0468493202245f43c9824b0f1628ec32a9433140e0b444f040c581ba023409780530272204496787910f3640e43a8878116063f3c57b40bf8122014c06b40bb80a62b62046c053011a0604048c05302710236046805302fd023619c84a5025e127406e84ff09d21e4481c878f015219dc0298ab10db6427c0b2408b88b6203408340618c9e014c0be812f00c210844da406192d2262c18e812f011604a4381405388020234062814509c61794097806100a627b40b94061811a03140a2806101762892030c173011a051402980bf241628c4134840480a705140308a2b011a03140308baf019e0184271812f00a602443a740cf811a0314200814500c2138c4b19093135902362008061011a26e4046814500c228ac0c2812f011a0184a578af2812352bc574408d828a0234513808d080205144b48091025e011c04680ff0ede3af40a289fe811b02441bc818508061004271812f011a061c7c1805313da1dd438a86ff20a64a0c0c48991019e25e20c4c4011395061e0488401025e27b44da41858f0601840c284e3028a1b7c02990db0e5d06160488145025e06141608ebd0a25061604884010eea1bfc0c2864f025e011c9354185828a12920c1d259025d041e1b28267020d06060bd854682ff04e422a417b82f61cf20bec139138905ee029842c82f30bac6de407f8bf20afa011c07f004505d62fc82b6826f04dc01140ad85d617e4056401d803a008a083c107004505ce40d8022802b0c1400a4171855600520b4c2eb03d501d603a801482cb0a8c00a416384ae00520adc539002905562fc815482af0bac2db415185d609320a7c2eb02c505361808014829313e40114145867e008a0a1c2eb06ad050600a8287004504f68528014825b17a400a412b84c6008a093c283004502ae17580aa822f071400a411185d606c2087c56900290436175855882170bac110410980460bac3be41058b020052081c5f904e503e6175870c81eb4aa400a40f185d60c92076c2eb044d03a62fc880681c317e43ad40cfa46e008a065d41f002903268178014818f4a3c00a40a381460052062d1f5004503063588014817f1b3c01140b58c6e008a053c635004502863118022813b15e401140978b0a008a04ac281002901e62fc85ca80df0bac19a406b85d60cc2034c32d0029018e0e78014807301bc0de802521d6020413684dd007a00e498c806903fe018a034cb4b08a22232031d47701821144082403980de0094035802304da08bc01c85f30bd900e6037802500d6032406781bd004609b411781e9045600f401c85f309764df421b403982be410c81786c50662225418594ac806743cc00a402580d20374019806900de114408c81e9037a009401182b7019e009c26f8d9b00260b7c17480a7012e0abc337859905910096012803880771384109937d17b100e601982e9007a30642318068806701a403781e308a2046411781e9045606f401e80dd012a00cc00982850b3200e41308e9b0a7500e600982b709be19cc247875b0ce2051a019c069002602541698081007a01bc0de822b03d208bc08c80b503c61144019803b09be08cc3e281b508ba14ec01c9043037237fc0f98337033244540a7403b856e098410181b926ce00ec34980c7018900ce0408033056e0294130860e80670204009803305a6114426f83ef099e02740dc81f318e206d434586870cd61ad46ef80db00c60cc403c403388ba00ca04ec03509862f94078868c812b0204034806f08a202d408c822f03d208ac0de803d037606fc0f98261056e137c04a809d0a161f142d8803509860f34346817501e2032c4c1409d80d201bc0f1822f037a118c264409580de08ac01e822f037e09842e58dce80d301a404a80e1013a02fc08c840306ca3c7c050879b0dfe074c36889d90e06291a070c37500d21414a17806f045e00f413b9003185501a601e942f00d2037a04ac3750a0a50bc037822b037a2014801809d016a00f48178094818b459c0c1409d807a02d41ba85410a0602740af80c5185502760378119017e02741ba80e10466021c20183650452098405c86f70df61d943ca80a1150629f43838a8681c314240408518818b080c17d857c813b046415b83750a12027424184570b0604b204ec8b5007a01bc0de822b03d208bc08c80b5018a150404e8509042e146204ec5090a0a0fcc04e803b0a36033c065900318ed032e06581bb057a057a065c2b102bd031603781e9037a00f41ba85090a82172c27086bf0196306434580c5091d032e22b80de818b020422e40b5816a01bc06284df0a7a0464115803d06ea07fc22890430d72133c1f78183018f3de414a810a816b2d2c0ff806f018a08cc01180bf023208bc115803d03f64c9c05a80c701b6130a063c1b9004e3b0c7a08cf71c763a4c7a4833b1931031608c8263056d03065a58202816b02d40638619040502fe08c806f045e08ac01e8177018a0464037822f03d208ac0de803d018200f403781bd045607a411780bf007a01bc115822f17860ccc0bb811903d206f4011824f0196029a05fc177017e18ec1998bc3014e13f4065cc6b183e06245e240bf82ee))) (q (q (ReplayFast.packedGroup 6 0x4d0c06f80d501a6323c0a680f50eee018c0f981f703f60cdc05186e30d22196c34981d5002e058c21c86730ed200ea03fc07f0f05013e133804e80ff001403f8118809b000405f400388020c1c001806f02d201340d681a1035e06546828e551f4e3a7c293854b104a0a646c182850d960442026c3071ee5000e18381ff00260ebc03580ab0006004c040845d0a3210049a183af035a06bc158804d01be077c05c8269045a257427784b28023026c00881cd03c20cba04dc071164a067c32d8657013502e6257826d017102fe05880391062079205cc831026502860058275014202e205dc00b0102076405c40a1810e1462044c07f00ae002c26980a101120c4418981dd000a04ea050c07f014e1e6c3a88057068e0a647194089814e1e6c3a88057068d01fe044807f00ae002c5778319038245ec4da407f80fe2e6a044c089014202ec03f89ae817710045cd40a181422c52059c25b018d02860448057001626d400980b3018203745cb8493016a0b548eb80a0816b138c002802302ca031c84892e704e207ec0ad40b381ba2e5c05a80b323a102d606e8b97013a03e451340a189c61b0436280230b7a12e482b85630141023608f83170119022600a881100fe0004002803921122e5c58a80890d2a52bc5754089a1122e5c0b3800b011202d416980fb20ae194c8808b9a8113011404487ed144102260058089173502d6009805714fa275400e80b38622027203fd0db1021000603f8000816305d400040ad815a000202ac055000102be0aa8000804f009c00040a78f6a0002050c2350001027634c80008133204c00040978206000204ac5bb0001024640a8000811b0494000408b81d20002042c0e10001020ea3e800080f71fd400040798cf60002036d26d00010196945800080c34a6c000405da6be000202cd00d0001015e128800080a7107c000404b88460002024c567000100f62ee8000806308dc000402b84760002014c23d0001008e03c80008043184c000401f802600760258000802b002c01740119ee2195c0f0814680170004211842b0852100c0368b9a8003014c09c80010f06002c00084548017005426980230016194c908400d81b605aa005c023025e003400580150092011400e400b8022003400580530272008c07e81a505d2015a00ec0010d550056000805305c50046006802301fa04bc02382791972014c09c802301fa0ba2006c12b0016032402981390002008c07e800d00d60a140c7815f07310036095800501621b1435780c903ae00f4356810904620004029814905c60004029812f07ca04e401191e50f1e1db419c8455001a1b949098ebd0db6069488c400b82562022000c12b0002021401180fd00a604e40008285000736fc8aa8daf060e06dc57a80f48003014c09c812b000a04bc14c800100160044068801d0182059404a8015208604f40f981f7010600cc3469155055a007c6ec8dd31b3a358c6978d79004214ac09a8239000600a438b401f80020044005812f00a60074019868d012a04f41888005018200540fb81f301b604e40328161015e08e402480bb13f1007609583070002115c008802300a604e400280fd1b7e2ffc174802b0162055c10140018046014c09c80fd00020ba4076800500261b342cc80810282014c09c81650182007401180fd00020ba4095904301be4d0c6e48bfb1b860874230865f114a05c41fd81271b1a017c02e80b3016a16947fe802f056a026200ec00100a604e400e91f102c9007601180fd00a604e400082e901d90006000801f060e007200fc061000a00040a5803d0162004c0298139004603f40b2816f003e09d47f98bfb01be2bd400d846101ea00c415c401f828204ac0028177004604bc65c8047003e0d6c050805880c30004015c005003a0c1c0fb810e8003001400980b10d9a014c09780611d3620d400082cb000a004c05886cd0256020437180611d3600c4015802301fa05249a191c70f8a14ba000c005016204bc029800080c3001400980b1025604bc0298097013a1be4053800080b337240668dc68093008c27f8206804b03ac931807a80470094011864e804b008c0248053025e037400686db084204e48928454804700940309243010e04bc0248053001a1084967802f0f1e1db4002812b04ea00e4009807b043e0d141658059034608a411c8e1104ce008c09b8af280c304bc0248061136a262c967831520be1e6a030c02500c201a412e812f009226d44c584d30842001411c813a80c304bc0248053025604e4064898b1322272c32982390632127495989208093014c4e3802500a604bc92180dd01220184045826701b2045408980130b0609f465c8049011a02c45438a7d150617ac104408d825e014c16580008117009404880bf0116023205fc0531779023691d80dd00a602344028bb32486004c06c8583010e014c5cd8655092e014c09792c325b611b433487790bce2c5a046c06123a20c4406e8053025e0b844c280cb060e0d045cd8bb30e92135424b910e8117004c0c6406180a610b406e80530dae125c39e84d50f82490c043812f01b2160c32a92c30dba117c2368392801b014c006402580c202fc0468025060e0244062812f00a603740b288110ca61084967878f0f221e4c3b690390f1628ec333846908da158c518808b145612ec1aa40258122) (ReplayFast.packedGroup 6 0x1d3437e87b7007e00842b18017809a006200ac005062207ec02f4011800200ac01487470152509451a400f8006002414280231b9d002600a8009004e1e6c3a88011001e04c2004c009002b00cc008400980122a4c00080110262015c00580450dfa0544014400980120014008813100ae002c0a880290dfa00fc01880188013008c0044011825e00140018057002a00e4008801b0046422400b401b800a02ca008c00504ea005402b806f02d237ac6cf8c010046021402a805d05a600c401680f30f3a006a007c057012500260068dde800703f4000c009000600044b44003801e057c13a90db000604c4000806b04ba14640438025016e029401b80110ac600bc02489ca805f001404a402584ea097428c80c1003205ac22b8e44801f00044e381310026015c02c809b00c1000e00190db0002271c0988025001e00ca012c0050006004c86d813100ae00041888035138d003e02c800d0121000e0028131001e52b413a80870006411c05280370022158c01280490129009600089ca8023015c000898b007a26e2001c00f04ea4ab4a5680330262015c270801907e20fbc008816b08ae035471a8077004a00140018054804b003414d86b709de3c8c44a8494802300043fc400f801e001401180330262015c0008073017600d437d814f0e9a00ea007c311006604c4000800d138e016404840018012001408c800f0802000400c400f80a200bc0d1800f01ba013a007c00500a2068c0178267001e158c0098025080200e405880dd0d7e28b40298a330172004434781530d363062029c065092e19548d94051802609d410f402f8026063401284011469009602c812f00c21e6c37f8057004a0974050802f004a01d2017c12f004a0374040825d0169009602c812f00c21e6c3a88057004a03bc07580f100510096097840100a600bc00080dd016209d402c80610f361d4402b802501b2004c02d801b00e20144014407180a627dc03e91ed001a449413381a306ca377c4fe81d100e100260048079010604bc03f808904ba037405a40898112020625c82d50101022604480dd025a2b24188809c8103001402b8081015a00fc0ae408380f2262a03fc00d011901e600480270f361bfc0298083025d0026004807e807b00f403c407f95fa0064201812f00fe1d3437d808280ff01fc09740b9800a000407380308013436c271840102421792001c003001102260448008811b023400440af82f2002203fc7810011001e003807e815b02f403f40ab815a0022053c1c10011024e049800881471494004409d813a002204fcef900fd02667198008812302440044097a2220022047c12300fd01e603c807e80db01b403f407da49e01fa03dd169001101a61ee807e80cb135403f405989a601fa02bc0570011014e029807e80a30c54004404b86320022015c02b001100ee80f800880530d1c0044019802a04ba006c30700130034004803b0032004c02a82750551006603d82e300fe002401d805500960034327805900321e4c023875f0e0a00a201dc0090076001412f86aa807700240bb809680130034034807f06720024269801909361e4c3af870500760144327403b80fe014c2698065001a1f3c2528131008e00a60808028803301fc029800d01f6006436d80dd0cba193c132847101ca1ef200cc07f00a6006493f8791207201f484f803a80fb01fc029800d05a60b743de83430c9d00ee00680fb02ce001403290570d4a01f40864031800203ec0264027814e01fa004c065001201bc00680690262009c271803100fe1aac00c81310d7e3f443274031813200ea004c00500320ce4355803100f60b8c01a807f001a0024355807b05c6014c03283390062050c1cc84a518c20b6c163864e80f7436c0064009813e002201ac07f00a6134c09d400980ca01ac032807b027e05b401a8009011e145419c83990215027e19c86ab02b21ef2047c027015e046203dc06506721aac03587bd00620c7c747406580ca0034034d0db05c50196002811900ca0ce403f80a70f361bfc25280530105019603f80650b7a04c40af80690f7a0ce403d86e5004a1ffc327406580fe014c00680c90ca6197488086da801b003405184e300ca008c063406580fe00142de84550146014c24e93310f221d94269800d011e137c10083dd078a027c5fe8beb182a1af414a8c0e801b028c271802300fe11540518053093a4cc43c8800d09a60014032811f09b6193c16d802f1bbe304c17882ef00721e146cb8df107a607ec70440a3801a0484354406580fe1154006840102f61274032812f01ba44f42dc406580fe1154006840102f6014c26989cd0f2240e47e7405181ba00a692786da801b023c00680650ade10b43e181310d7e0144351802900b2026e3cd86ff0141019600684a500fe04c4025808f05c6006401184d3139a1afc3c9864f2146019422881a51b0245cc3de80f70ce6030c0a3406580fe0b8c098808f00321afc327804b24261b6a006c07f011e138c20086a908aa00643278131106e012402380650db609d40064095895e003a047c09b09c61aa403f8275000a026c098845500321b9419c80990a3202540478029016e029401b84af00f2158c007409b825e01fc058804b005d0176000882f016100ee03f804b0162017479b400f801e00e40384017800a046412e80c104ea)) (q (ReplayFast.packedGroup 3 0x12fc260876500d100360378003800600340b48002801b00346e84003822e015c6cd800500be000c0fd80c88007000c0028009001e03040a680d500be018c12e80df020a114425380670a5d003e26e800980020024097800b001e004405580a3140e00040978009001e015c008806b003d00460028009001e02bc035812f00ae00a43a686fb0022004c05d40118002003c00480af025e015c01487470152025c00889f8801f001409780570016003c0608015018e022c00c801b00521bf401f80168037002458f804b15f90066000812f04ba015c0058009014e0c4400e8098802b16f400a8005025e015c005800f0052) (q (ReplayFast.packedGroup 2 0xa2000c00502320024000800b00ae000c18880290dfa011c41b87470eda001c51589ff097601b2003c00900020034001831100ae002c071808f005201ec00787470e921bf425f84c1023604742de918f0eca40e402380410086031c06488370d96194c451809f000d003e00080e300ae002c014807b0e92) (ReplayFast.packedGroup 0 0x2057c188813100ae004c05086fb0e9a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30719 : (runProg 6 (evenMask 217) (s30719,get4 s30719 0) p30719).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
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
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4661 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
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
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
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
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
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
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h26 h28 h63 h64 h70 h74 h78 h80 h87 h90 h94 h102 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u74 (R u70 (R u65 Z66 65) 70) 74)
  have u6 := (R u70 Z247 70)
  have u10 := (R u74 Z459 74)
  have u14 := (R u78 Z671 78)
  have u77 := (R u78 (R u74 (R u70 Z702 70) 74) 78)
  have u110 := (R u78 (R u74 (R u70 Z715 70) 74) 78)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s30719 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4200 u87 87),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u70 Z1140 70),Z5247,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z2048,(R (R Z6262 u16 16) u80 80),Z2048,Z2048⟩,⟨Z2846,(R (R Z7390 u16 16) u80 80),Z2846,Z2846⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(R Z4592 u102 102),(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1292,(R (R (R Z5396 u63 63) u102 102) u127 127),Z1292,Z1292⟩,⟨(R u107 Z2233 107),(R Z6578 u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R Z3078 u28 28) u64 64),Z7484,(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z587 u10 10) u16 16),Z4810,(R (R Z587 u10 10) u16 16),(R (R Z587 u10 10) u16 16)⟩,⟨(R (R Z1515 u77 77) u94 94),(R (R (R Z5583 u63 63) u87 87) u127 127),(R (R Z1515 u77 77) u94 94),(R (R Z1515 u77 77) u94 94)⟩,⟨(R u113 Z2506 113),(R Z6844 u28 28),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3432,(R Z7633 u28 28),Z3432,Z3432⟩⟩,⟨⟨Z996,(R Z4968 u87 87),Z996,Z996⟩,⟨(R u107 Z1827 107),Z5803,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2665,(R (R Z7316 u16 16) u80 80),Z2665,Z2665⟩,⟨Z3715,(R (R (R Z7740 u28 28) u64 64) u94 94),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4296,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1164,(R Z5287 u102 102),Z1164,Z1164⟩,⟨Z2064,Z6304,Z2064,Z2064⟩,⟨Z2873,Z7416,Z2873,Z2873⟩⟩,⟨⟨(R Z347 u87 87),Z4658,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R Z1383 u28 28),(R (R (R Z5430 u63 63) u87 87) u127 127),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u43 Z2250 43),Z6678,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3100,(R Z7532 u94 94),Z3100,Z3100⟩⟩,⟨⟨Z724,Z4859,Z724,Z724⟩,⟨Z1584,(R (R Z5704 u63 63) u127 127),Z1584,Z1584⟩,⟨Z2522,(R Z6877 u64 64),Z2522,Z2522⟩,⟨Z3500,(R Z7657 u94 94),Z3500,Z3500⟩⟩,⟨⟨Z1026,Z5016,Z1026,Z1026⟩,⟨Z1869,(R (R (R Z5836 u63 63) u102 102) u127 127),Z1869,Z1869⟩,⟨Z2681,(R (R Z7336 u16 16) u80 80),Z2681,Z2681⟩,⟨Z3794,(R Z7764 u28 28),Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z146,(R Z4404 u87 87),Z146,Z146⟩,⟨Z1213,(R Z5331 u87 87),Z1213,Z1213⟩,⟨Z2095,(R Z6364 u28 28),Z2095,Z2095⟩,⟨Z2889,Z7436,Z2889,Z2889⟩⟩,⟨⟨(R u70 Z382 70),(R (R Z4726 u63 63) u127 127),(R u70 Z382 70),(R u70 Z382 70)⟩,⟨Z1408,(R (R Z5505 u63 63) u127 127),Z1408,Z1408⟩,⟨(R u45 Z2310 45),(R (R Z6773 u16 16) u80 80),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u126 (R (R Z3207 u94 94) u110 110) 126),Z7576,(R u126 (R (R Z3207 u94 94) u110 110) 126),(R u126 (R (R Z3207 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4880 u102 102),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1647 u28 28) u64 64),(R (R Z5749 u63 63) u127 127),(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,⟨(R u113 Z2556 113),(R Z7073 u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3599,(R Z7681 u64 64),Z3599,Z3599⟩⟩,⟨⟨Z1044,(R (R Z5046 u63 63) u127 127),Z1044,Z1044⟩,⟨Z1888,Z5970,Z1888,Z1888⟩,⟨Z2746,(R (R (R Z7354 u16 16) u28 28) u80 80),Z2746,Z2746⟩,⟨Z3859,(R Z7787 u94 94),Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z186,Z4532,Z186,Z186⟩,⟨Z1240,Z5370,Z1240,Z1240⟩,⟨(R u74 Z2197 74),Z6462,(R u74 Z2197 74),(R u74 Z2197 74)⟩,⟨(R Z2996 u90 90),(R Z7459 u94 94),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨Z512,Z4779,Z512,Z512⟩,⟨(R Z1461 u90 90),(R Z5548 u87 87),(R Z1461 u90 90),(R Z1461 u90 90)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6801,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3318,(R (R Z7604 u64 64) u94 94),Z3318,Z3318⟩⟩,⟨⟨Z960,Z4928,Z960,Z960⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5773 u63 63) u127 127),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2626,(R (R (R Z7297 u16 16) u28 28) u80 80),Z2626,Z2626⟩,⟨Z3656,Z7709,Z3656,Z3656⟩⟩,⟨⟨Z1099,(R (R Z5207 u63 63) u127 127),Z1099,Z1099⟩,⟨Z1996,(R Z6132 u28 28),Z1996,Z1996⟩,⟨(R Z2809 u63 63),(R (R Z7370 u16 16) u80 80),(R Z2809 u63 63),(R Z2809 u63 63)⟩,⟨Z4032,Z7819,Z4032,Z4032⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4216,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1152,Z5258,Z1152,Z1152⟩,⟨Z2052,(R (R Z6278 u16 16) u80 80),Z2052,Z2052⟩,⟨Z2853,(R (R (R Z7394 u16 16) u64 64) u80 80),Z2853,Z2853⟩⟩,⟨⟨Z305,(R (R Z4618 u63 63) u127 127),Z305,Z305⟩,⟨(R Z1304 u90 90),Z5404,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u107 Z2238 107),(R Z6596 u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3083,(R Z7492 u94 94),Z3083,Z3083⟩⟩,⟨⟨(R (R (R Z591 u10 10) u16 16) u28 28),(R (R Z4818 u87 87) u102 102),(R (R (R Z591 u10 10) u16 16) u28 28),(R (R (R Z591 u10 10) u16 16) u28 28)⟩,⟨Z1521,Z5657,Z1521,Z1521⟩,⟨(R u113 Z2510 113),(R Z6850 u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3437,(R Z7642 u64 64),Z3437,Z3437⟩⟩,⟨⟨Z1005,(R Z4975 u87 87),Z1005,Z1005⟩,⟨Z1837,(R (R Z5810 u63 63) u127 127),Z1837,Z1837⟩,⟨Z2669,(R (R Z7320 u16 16) u80 80),Z2669,Z2669⟩,⟨Z3733,(R Z7746 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4326,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1201,Z5294,Z1201,Z1201⟩,⟨Z2068,(R Z6314 u94 94),Z2068,Z2068⟩,⟨Z2877,(R Z7422 u64 64),Z2877,Z2877⟩⟩,⟨⟨(R Z351 u87 87),Z4676,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1389,(R (R Z5463 u63 63) u127 127),Z1389,Z1389⟩,⟨(R u107 Z2270 107),(R Z6708 u64 64),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3104,Z7541,Z3104,Z3104⟩⟩,⟨⟨(R Z749 u16 16),Z4864,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1601,Z5721,Z1601,Z1601⟩,⟨(R u49 Z2527 49),(R (R Z7056 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3515,Z7662,Z3515,Z3515⟩⟩,⟨⟨Z1030,Z5026,Z1030,Z1030⟩,⟨Z1875,Z5843,Z1875,Z1875⟩,⟨(R u113 Z2708 113),(R (R Z7340 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3811,(R Z7772 u94 94),Z3811,Z3811⟩⟩⟩,⟨⟨⟨Z160,Z4476,Z160,Z160⟩,⟨Z1217,(R Z5335 u87 87),Z1217,Z1217⟩,⟨(R Z2099 u102 102),Z6392,(R Z2099 u102 102),(R Z2099 u102 102)⟩,⟨(R u113 Z2921 113),(R Z7445 u28 28),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u70 Z391 70),(R Z4737 u87 87),(R u70 Z391 70),(R u70 Z391 70)⟩,⟨Z1412,(R Z5526 u87 87),Z1412,Z1412⟩,⟨(R u109 Z2322 109),(R (R (R Z6778 u16 16) u64 64) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u126 Z3301 126),(R Z7587 u64 64),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z906,Z4886,Z906,Z906⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),Z5755,(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2576 49),Z7110,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3615,(R Z7686 u64 64),Z3615,Z3615⟩⟩,⟨⟨Z1067,(R (R Z5053 u63 63) u127 127),Z1067,Z1067⟩,⟨(R u45 Z1898 45),(R Z5992 u28 28),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R Z2758 u62 62),(R (R (R Z7358 u16 16) u28 28) u80 80),(R Z2758 u62 62),(R Z2758 u62 62)⟩,⟨Z3863,(R Z7792 u94 94),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),(R (R Z4550 u63 63) u127 127),(R Z190 u66 66),(R Z190 u66 66)⟩,⟨Z1244,Z5377,Z1244,Z1244⟩,⟨(R u43 Z2213 43),Z6470,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u43 Z3009 43),Z7466,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u107 Z542 107),Z4788,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1465 u90 90),(R (R Z5559 u87 87) u102 102),(R Z1465 u90 90),(R Z1465 u90 90)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6811,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3328,Z7612,Z3328,Z3328⟩⟩,⟨⟨Z972,(R (R Z4936 u63 63) u127 127),Z972,Z972⟩,⟨Z1754,(R (R Z5782 u63 63) u127 127),Z1754,Z1754⟩,⟨Z2646,(R (R Z7302 u16 16) u80 80),Z2646,Z2646⟩,⟨Z3675,(R Z7722 u64 64),Z3675,Z3675⟩⟩,⟨⟨Z1106,Z5215,Z1106,Z1106⟩,⟨Z2020,(R Z6168 u64 64),Z2020,Z2020⟩,⟨Z2816,(R (R Z7374 u16 16) u80 80),Z2816,Z2816⟩,⟨(R (R Z4048 u63 63) u127 127),Z7833,(R (R Z4048 u63 63) u127 127),(R (R Z4048 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4236,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1156,Z5270,Z1156,Z1156⟩,⟨Z2056,(R (R Z6288 u16 16) u80 80),Z2056,Z2056⟩,⟨(R Z2865 u64 64),Z7399,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z320,(R Z4628 u102 102),Z320,Z320⟩,⟨(R u26 Z1314 26),Z5409,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2242,Z6610,Z2242,Z2242⟩,⟨Z3090,Z7507,Z3090,Z3090⟩⟩,⟨⟨(R u74 Z605 74),(R Z4823 u87 87),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1572,(R (R Z5679 u63 63) u127 127),Z1572,Z1572⟩,⟨(R u113 Z2514 113),(R (R Z6855 u64 64) u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3464,(R Z7647 u28 28),Z3464,Z3464⟩⟩,⟨⟨Z1017,(R (R Z5001 u63 63) u127 127),Z1017,Z1017⟩,⟨Z1856,(R Z5819 u102 102),Z1856,Z1856⟩,⟨Z2673,(R (R Z7324 u16 16) u80 80),Z2673,Z2673⟩,⟨Z3759,(R Z7754 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4352,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1205,(R (R Z5302 u63 63) u127 127),Z1205,Z1205⟩,⟨Z2081,Z6332,Z2081,Z2081⟩,⟨Z2881,Z7426,Z2881,Z2881⟩⟩,⟨⟨Z360,(R (R Z4692 u63 63) u127 127),Z360,Z360⟩,⟨Z1393,(R Z5483 u102 102),Z1393,Z1393⟩,⟨(R u107 Z2274 107),(R (R Z6764 u16 16) u80 80),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u126 (R u109 Z3141 109) 126),(R Z7565 u64 64),(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z4869,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R (R Z1620 u87 87) u127 127),(R Z5728 u102 102),(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u49 Z2532 49),(R (R Z7060 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3525,Z7667,Z3525,Z3525⟩⟩,⟨⟨Z1034,(R Z5032 u102 102),Z1034,Z1034⟩,⟨Z1880,Z5853,Z1880,Z1880⟩,⟨(R u113 Z2718 113),(R (R (R Z7344 u16 16) u80 80) u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3820,(R Z7776 u94 94),Z3820,Z3820⟩⟩⟩,⟨⟨⟨Z172,(R (R Z4510 u63 63) u127 127),Z172,Z172⟩,⟨Z1221,Z5357,Z1221,Z1221⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6428,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2942,(R Z7451 u28 28),Z2942,Z2942⟩⟩,⟨⟨Z406,Z4747,Z406,Z406⟩,⟨Z1447,(R Z5536 u87 87),Z1447,Z1447⟩,⟨(R u45 Z2330 45),(R Z6783 u28 28),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u126 Z3305 126),(R (R Z7596 u28 28) u64 64),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R Z932 u66 66),Z4894,(R Z932 u66 66),(R Z932 u66 66)⟩,⟨Z1669,(R Z5761 u102 102),Z1669,Z1669⟩,⟨(R u113 Z2603 113),(R Z7141 u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3619,(R Z7693 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R Z1089 u87 87),Z5198,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R Z1939 u102 102),Z6012,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u126 Z2771 126),(R (R (R Z7362 u16 16) u80 80) u94 94),(R u126 Z2771 126),(R u126 Z2771 126)⟩,⟨Z3875,Z7803,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z4568,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R Z1248 u87 87),(R Z5382 u102 102),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨(R u43 Z2224 43),Z6484,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u107 Z3041 107),Z7470,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u107 Z551 107),Z4794,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1470,(R Z5568 u87 87),Z1470,Z1470⟩,⟨(R Z2482 u110 110),(R Z6819 u28 28),(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨Z3357,Z7618,Z3357,Z3357⟩⟩,⟨⟨(R Z985 u87 87),Z4943,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R (R Z1780 u66 66) u102 102),(R Z5789 u102 102),(R (R Z1780 u66 66) u102 102),(R (R Z1780 u66 66) u102 102)⟩,⟨Z2650,(R (R Z7307 u16 16) u80 80),Z2650,Z2650⟩,⟨Z3684,(R Z7732 u64 64),Z3684,Z3684⟩⟩,⟨⟨Z1122,(R (R Z5221 u63 63) u127 127),Z1122,Z1122⟩,⟨Z2029,(R (R Z6244 u16 16) u80 80),Z2029,Z2029⟩,⟨(R Z2836 u87 87),(R (R (R Z7382 u16 16) u64 64) u80 80),(R Z2836 u87 87),(R Z2836 u87 87)⟩,⟨Z4104,Z7838,Z4104,Z4104⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4252 u63 63) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1160,(R (R Z5276 u63 63) u127 127),Z1160,Z1160⟩,⟨Z2060,(R (R (R Z6292 u16 16) u64 64) u80 80),Z2060,Z2060⟩,⟨Z2869,(R Z7410 u64 64),Z2869,Z2869⟩⟩,⟨⟨Z333,(R Z4640 u102 102),Z333,Z333⟩,⟨Z1360,(R Z5419 u87 87),Z1360,Z1360⟩,⟨(R u43 Z2246 43),Z6632,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3094,(R Z7526 u28 28),Z3094,Z3094⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4848 u63 63) u127 127),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1577,(R (R Z5692 u63 63) u127 127),Z1577,Z1577⟩,⟨(R u113 Z2518 113),(R Z6868 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3489,(R Z7653 u94 94),Z3489,Z3489⟩⟩,⟨⟨Z1022,(R (R Z5011 u63 63) u127 127),Z1022,Z1022⟩,⟨Z1863,(R Z5828 u102 102),Z1863,Z1863⟩,⟨Z2677,(R (R Z7332 u16 16) u80 80),Z2677,Z2677⟩,⟨Z3763,(R Z7759 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4378 u87 87),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1209,(R (R Z5309 u63 63) u127 127),Z1209,Z1209⟩,⟨Z2085,(R Z6348 u64 64),Z2085,Z2085⟩,⟨Z2885,Z7432,Z2885,Z2885⟩⟩,⟨⟨(R (R Z377 u6 6) u16 16),(R (R Z4706 u63 63) u127 127),(R (R Z377 u6 6) u16 16),(R (R Z377 u6 6) u16 16)⟩,⟨Z1398,(R (R Z5493 u63 63) u127 127),Z1398,Z1398⟩,⟨(R u107 Z2278 107),(R (R (R Z6769 u16 16) u28 28) u80 80),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u126 Z3186 126),Z7570,(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4875 u63 63) u127 127),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1624 u87 87) u127 127),(R (R Z5742 u63 63) u127 127),(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨(R u113 Z2552 113),(R (R Z7064 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3572,Z7676,Z3572,Z3572⟩⟩,⟨⟨Z1038,(R (R Z5041 u63 63) u127 127),Z1038,Z1038⟩,⟨Z1884,Z5863,Z1884,Z1884⟩,⟨(R u113 Z2726 113),(R (R Z7349 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3830,(R Z7782 u94 94),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z176,Z4520,Z176,Z176⟩,⟨Z1226,Z5364,Z1226,Z1226⟩,⟨Z2155,(R Z6448 u64 64),Z2155,Z2155⟩,⟨(R u126 Z2978 126),(R Z7455 u94 94),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R u78 (R u74 Z486 74) 78),Z4772,(R u78 (R u74 Z486 74) 78),(R u78 (R u74 Z486 74) 78)⟩,⟨Z1457,(R Z5544 u87 87),Z1457,Z1457⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6789,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3309,(R Z7600 u94 94),Z3309,Z3309⟩⟩,⟨⟨Z941,(R (R Z4900 u63 63) u127 127),Z941,Z941⟩,⟨(R (R Z1675 u80 80) u94 94),Z5768,(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨(R u113 Z2613 113),(R (R Z7293 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3641,(R Z7697 u94 94),Z3641,Z3641⟩⟩,⟨⟨(R Z1094 u87 87),Z5202,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R Z1965 u6 6),(R (R Z6108 u16 16) u80 80),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R Z2783 u102 102),(R (R (R Z7366 u16 16) u80 80) u94 94),(R Z2783 u102 102),(R Z2783 u102 102)⟩,⟨Z4004,Z7810,Z4004,Z4004⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4578,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1252 u87 87),(R (R Z5389 u63 63) u127 127),(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨(R u107 Z2228 107),(R Z6548 u28 28),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z3073 u64 64),Z7479,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4799 u87 87),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1490,(R Z5577 u87 87),Z1490,Z1490⟩,⟨(R Z2486 u80 80),(R (R Z6839 u28 28) u94 94),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3394,(R Z7626 u64 64),Z3394,Z3394⟩⟩,⟨⟨Z990,(R (R Z4951 u63 63) u127 127),Z990,Z990⟩,⟨(R u43 Z1789 43),(R (R (R Z5795 u63 63) u102 102) u127 127),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2661,(R (R (R Z7311 u16 16) u80 80) u94 94),Z2661,Z2661⟩,⟨Z3707,(R (R Z7736 u28 28) u94 94),Z3707,Z3707⟩⟩,⟨⟨Z1128,(R Z5230 u87 87),Z1128,Z1128⟩,⟨Z2043,(R (R (R Z6254 u16 16) u28 28) u80 80),Z2043,Z2043⟩,⟨Z2840,(R (R Z7386 u16 16) u80 80),Z2840,Z2840⟩,⟨(R (R Z4118 u63 63) u127 127),(R Z7845 u64 64),(R (R Z4118 u63 63) u127 127),(R (R Z4118 u63 63) u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4206,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1143 u94 94),Z5248,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2049,(R (R Z6264 u16 16) u80 80),Z2049,Z2049⟩,⟨Z2847,(R (R (R Z7391 u16 16) u64 64) u80 80),Z2847,Z2847⟩⟩,⟨⟨(R u78 (R u70 Z287 70) 78),Z4596,(R u78 (R u70 Z287 70) 78),(R u78 (R u70 Z287 70) 78)⟩,⟨Z1293,Z5398,Z1293,Z1293⟩,⟨(R u107 Z2234 107),(R Z6580 u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3079,(R Z7485 u64 64),Z3079,Z3079⟩⟩,⟨⟨(R (R (R Z588 u10 10) u16 16) u28 28),(R (R Z4812 u63 63) u127 127),(R (R (R Z588 u10 10) u16 16) u28 28),(R (R (R Z588 u10 10) u16 16) u28 28)⟩,⟨(R (R Z1516 u77 77) u94 94),(R (R (R Z5585 u63 63) u87 87) u127 127),(R (R Z1516 u77 77) u94 94),(R (R Z1516 u77 77) u94 94)⟩,⟨(R u113 Z2507 113),(R (R Z6847 u28 28) u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3433,(R Z7634 u94 94),Z3433,Z3433⟩⟩,⟨⟨Z999,(R Z4970 u87 87),Z999,Z999⟩,⟨(R u107 Z1828 107),Z5804,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2666,(R (R Z7317 u16 16) u80 80),Z2666,Z2666⟩,⟨Z3718,(R Z7742 u28 28),Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4310 u63 63) u127 127),Z88,Z88⟩,⟨Z1166,(R Z5288 u102 102),Z1166,Z1166⟩,⟨Z2065,Z6308,Z2065,Z2065⟩,⟨Z2874,Z7417,Z2874,Z2874⟩⟩,⟨⟨Z348,Z4661,Z348,Z348⟩,⟨(R Z1385 u28 28),(R Z5446 u102 102),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u43 Z2251 43),(R Z6686 u64 64),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3101,(R Z7533 u94 94),Z3101,Z3101⟩⟩,⟨⟨(R Z746 u16 16),(R Z4860 u102 102),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1586,(R (R Z5706 u63 63) u127 127),Z1586,Z1586⟩,⟨(R u49 Z2523 49),(R (R Z7053 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3501,(R Z7658 u94 94),Z3501,Z3501⟩⟩,⟨⟨Z1027,Z5018,Z1027,Z1027⟩,⟨Z1870,Z5839,Z1870,Z1870⟩,⟨(R u49 Z2682 49),(R (R Z7337 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3799,(R (R Z7765 u28 28) u64 64),Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z152,(R Z4408 u87 87),Z152,Z152⟩,⟨Z1214,(R (R Z5332 u87 87) u102 102),Z1214,Z1214⟩,⟨(R Z2096 u102 102),Z6372,(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨Z2890,Z7440,Z2890,Z2890⟩⟩,⟨⟨(R u70 Z383 70),(R (R Z4728 u63 63) u127 127),(R u70 Z383 70),(R u70 Z383 70)⟩,⟨Z1409,(R (R Z5507 u63 63) u127 127),Z1409,Z1409⟩,⟨(R u45 Z2312 45),(R (R Z6774 u16 16) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u126 (R (R Z3208 u94 94) u110 110) 126),(R Z7577 u64 64),(R u126 (R (R Z3208 u94 94) u110 110) 126),(R u126 (R (R Z3208 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4882 u63 63) u102 102) u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R Z5751 u63 63) u127 127),(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2557 113),Z7077,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3602,Z7682,Z3602,Z3602⟩⟩,⟨⟨Z1063,Z5047,Z1063,Z1063⟩,⟨Z1889,Z5972,Z1889,Z1889⟩,⟨Z2750,(R (R (R Z7355 u16 16) u28 28) u80 80),Z2750,Z2750⟩,⟨Z3860,(R Z7788 u94 94),Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z187,Z4534,Z187,Z187⟩,⟨Z1241,(R (R Z5372 u63 63) u127 127),Z1241,Z1241⟩,⟨(R u74 Z2201 74),Z6464,(R u74 Z2201 74),(R u74 Z2201 74)⟩,⟨Z2999,(R (R Z7460 u64 64) u94 94),Z2999,Z2999⟩⟩,⟨⟨(R u43 Z519 43),Z4781,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1462 u90 90),(R (R (R Z5550 u63 63) u87 87) u127 127),(R Z1462 u90 90),(R Z1462 u90 90)⟩,⟨Z2435,(R Z6805 u64 64),Z2435,Z2435⟩,⟨Z3320,Z7607,Z3320,Z3320⟩⟩,⟨⟨Z962,Z4930,Z962,Z962⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5774,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2628,(R (R (R Z7298 u16 16) u80 80) u94 94),Z2628,Z2628⟩,⟨Z3671,Z7710,Z3671,Z3671⟩⟩,⟨⟨Z1100,(R Z5208 u87 87),Z1100,Z1100⟩,⟨Z2006,Z6140,Z2006,Z2006⟩,⟨Z2810,(R (R Z7371 u16 16) u80 80),Z2810,Z2810⟩,⟨Z4036,(R Z7822 u64 64),Z4036,Z4036⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4220,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1153,Z5263,Z1153,Z1153⟩,⟨Z2053,(R (R Z6280 u16 16) u80 80),Z2053,Z2053⟩,⟨Z2856,(R (R (R Z7396 u16 16) u64 64) u80 80),Z2856,Z2856⟩⟩,⟨⟨Z308,(R (R Z4620 u63 63) u127 127),Z308,Z308⟩,⟨(R Z1305 u90 90),Z5405,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u107 Z2239 107),(R (R Z6598 u64 64) u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3085,(R Z7502 u28 28),Z3085,Z3085⟩⟩,⟨⟨(R u74 Z593 74),(R Z4819 u87 87),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u26 Z1524 26),(R (R Z5662 u63 63) u127 127),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u113 Z2511 113),(R Z6851 u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3439,(R (R Z7643 u28 28) u94 94),Z3439,Z3439⟩⟩,⟨⟨Z1008,(R (R (R Z4978 u63 63) u87 87) u127 127),Z1008,Z1008⟩,⟨Z1849,(R (R Z5813 u63 63) u127 127),Z1849,Z1849⟩,⟨Z2670,(R (R Z7321 u16 16) u80 80),Z2670,Z2670⟩,⟨Z3735,(R (R Z7747 u28 28) u64 64),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4334,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1202,(R (R Z5297 u63 63) u127 127),Z1202,Z1202⟩,⟨Z2069,(R Z6316 u94 94),Z2069,Z2069⟩,⟨Z2878,Z7423,Z2878,Z2878⟩⟩,⟨⟨(R Z352 u87 87),Z4678,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1390,(R (R Z5472 u63 63) u127 127),Z1390,Z1390⟩,⟨(R u107 Z2271 107),(R (R Z6732 u16 16) u80 80),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3105,(R Z7556 u64 64),Z3105,Z3105⟩⟩,⟨⟨Z767,Z4865,Z767,Z767⟩,⟨Z1604,Z5722,Z1604,Z1604⟩,⟨(R u49 Z2528 49),(R (R Z7057 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3517,Z7663,Z3517,Z3517⟩⟩,⟨⟨Z1031,(R (R Z5028 u63 63) u127 127),Z1031,Z1031⟩,⟨Z1876,Z5847,Z1876,Z1876⟩,⟨(R u113 Z2712 113),(R (R Z7341 u16 16) u80 80),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3813,(R Z7773 u94 94),Z3813,Z3813⟩⟩⟩,⟨⟨⟨Z161,Z4478,Z161,Z161⟩,⟨Z1218,(R Z5336 u87 87),Z1218,Z1218⟩,⟨Z2100,Z6404,Z2100,Z2100⟩,⟨(R u113 Z2928 113),(R Z7448 u28 28),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u70 Z392 70),Z4740,(R u70 Z392 70),(R u70 Z392 70)⟩,⟨Z1444,(R (R (R Z5531 u63 63) u87 87) u127 127),Z1444,Z1444⟩,⟨(R u109 Z2323 109),Z6779,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u126 Z3302 126),(R (R Z7588 u28 28) u94 94),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z922,(R (R Z4888 u63 63) u127 127),Z922,Z922⟩,⟨Z1656,Z5756,Z1656,Z1656⟩,⟨(R u49 Z2579 49),(R Z7129 u28 28),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3616,(R (R Z7688 u28 28) u94 94),Z3616,Z3616⟩⟩,⟨⟨Z1068,(R (R Z5055 u63 63) u127 127),Z1068,Z1068⟩,⟨(R u45 Z1899 45),(R Z5994 u94 94),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R Z2759 u62 62),(R (R (R Z7359 u16 16) u28 28) u80 80),(R Z2759 u62 62),(R Z2759 u62 62)⟩,⟨Z3864,(R (R Z7793 u64 64) u94 94),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),(R (R Z4552 u63 63) u127 127),(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z1245,Z5378,Z1245,Z1245⟩,⟨(R u43 Z2214 43),Z6474,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u107 Z3028 107),(R Z7467 u64 64),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u107 Z545 107),Z4789,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1466,(R (R Z5561 u87 87) u102 102),Z1466,Z1466⟩,⟨(R (R Z2459 u16 16) u64 64),Z6812,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3335,Z7613,Z3335,Z3335⟩⟩,⟨⟨Z982,(R Z4938 u87 87),Z982,Z982⟩,⟨Z1755,Z5783,Z1755,Z1755⟩,⟨Z2647,(R (R Z7303 u16 16) u80 80),Z2647,Z2647⟩,⟨Z3677,(R Z7726 u64 64),Z3677,Z3677⟩⟩,⟨⟨Z1108,Z5217,Z1108,Z1108⟩,⟨Z2021,(R (R Z6234 u16 16) u80 80),Z2021,Z2021⟩,⟨Z2819,(R (R (R Z7376 u16 16) u64 64) u80 80),Z2819,Z2819⟩,⟨Z4056,Z7834,Z4056,Z4056⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4240,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1157,Z5271,Z1157,Z1157⟩,⟨Z2057,(R (R (R Z6289 u16 16) u64 64) u80 80),Z2057,Z2057⟩,⟨(R Z2866 u64 64),(R Z7401 u28 28),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z328,(R Z4630 u102 102),Z328,Z328⟩,⟨(R u26 Z1316 26),(R (R Z5411 u63 63) u127 127),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u43 Z2243 43),Z6614,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3091,(R Z7511 u64 64),Z3091,Z3091⟩⟩,⟨⟨(R u74 Z606 74),(R (R (R Z4825 u63 63) u87 87) u127 127),(R u74 Z606 74),(R u74 Z606 74)⟩,⟨Z1573,(R Z5682 u102 102),Z1573,Z1573⟩,⟨(R u113 Z2515 113),Z6858,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3465,(R Z7648 u28 28),Z3465,Z3465⟩⟩,⟨⟨Z1018,Z5007,Z1018,Z1018⟩,⟨Z1858,(R (R (R Z5822 u63 63) u102 102) u127 127),Z1858,Z1858⟩,⟨Z2674,(R (R Z7326 u16 16) u80 80),Z2674,Z2674⟩,⟨Z3760,(R Z7755 u28 28),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4366 u63 63) u127 127),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1206,Z5304,Z1206,Z1206⟩,⟨Z2082,Z6334,Z2082,Z2082⟩,⟨Z2882,Z7428,Z2882,Z2882⟩⟩,⟨⟨Z363,Z4694,Z363,Z363⟩,⟨Z1394,(R Z5484 u102 102),Z1394,Z1394⟩,⟨(R u107 Z2275 107),(R (R Z6765 u16 16) u80 80),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u109 Z3150 109),Z7567,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R Z776 u77 77),Z4871,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R Z1621 u127 127),(R (R (R Z5731 u63 63) u102 102) u127 127),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u113 Z2549 113),(R (R Z7061 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3545,Z7673,Z3545,Z3545⟩⟩,⟨⟨Z1035,(R Z5033 u102 102),Z1035,Z1035⟩,⟨Z1881,(R (R Z5856 u63 63) u127 127),Z1881,Z1881⟩,⟨(R u113 Z2719 113),(R (R Z7345 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3823,(R Z7777 u94 94),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z173,(R (R Z4512 u63 63) u127 127),Z173,Z173⟩,⟨Z1222,Z5358,Z1222,Z1222⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6434,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2946,(R (R Z7452 u28 28) u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4748,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1448,(R Z5537 u87 87),Z1448,Z1448⟩,⟨(R u45 Z2331 45),(R Z6784 u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u126 Z3306 126),(R Z7597 u94 94),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R Z933 u66 66) u90 90),Z4895,(R (R Z933 u66 66) u90 90),(R (R Z933 u66 66) u90 90)⟩,⟨(R (R Z1672 u80 80) u94 94),(R Z5763 u102 102),(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨(R u113 Z2604 113),(R (R Z7144 u64 64) u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3620,(R Z7694 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R Z1090 u87 87),Z5199,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1949,(R Z6026 u64 64),Z1949,Z1949⟩,⟨Z2773,(R (R (R Z7363 u16 16) u80 80) u94 94),Z2773,Z2773⟩,⟨Z3881,Z7804,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),Z4570,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R Z1249 u87 87),Z5384,(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨(R u43 Z2225 43),Z6486,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u107 Z3045 107),Z7474,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u107 Z554 107),Z4795,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1471,(R (R (R Z5571 u63 63) u87 87) u127 127),Z1471,Z1471⟩,⟨(R (R Z2483 u80 80) u110 110),(R Z6820 u94 94),(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,⟨Z3359,Z7619,Z3359,Z3359⟩⟩,⟨⟨Z986,(R Z4944 u102 102),Z986,Z986⟩,⟨(R Z1781 u66 66),(R Z5790 u102 102),(R Z1781 u66 66),(R Z1781 u66 66)⟩,⟨Z2651,(R (R Z7308 u16 16) u80 80),Z2651,Z2651⟩,⟨Z3686,(R (R Z7733 u28 28) u94 94),Z3686,Z3686⟩⟩,⟨⟨(R u70 Z1124 70),(R Z5224 u87 87),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z2032,(R (R Z6246 u16 16) u80 80),Z2032,Z2032⟩,⟨(R (R Z2837 u87 87) u127 127),(R (R Z7383 u16 16) u80 80),(R (R Z2837 u87 87) u127 127),(R (R Z2837 u87 87) u127 127)⟩,⟨Z4106,(R Z7839 u64 64),Z4106,Z4106⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4268,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨Z1161,Z5281,Z1161,Z1161⟩,⟨Z2061,Z6296,Z2061,Z2061⟩,⟨Z2870,Z7412,Z2870,Z2870⟩⟩,⟨⟨Z335,(R (R (R Z4646 u63 63) u102 102) u127 127),Z335,Z335⟩,⟨Z1371,(R Z5420 u87 87),Z1371,Z1371⟩,⟨(R u43 Z2247 43),Z6664,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3096,(R Z7528 u28 28),Z3096,Z3096⟩⟩,⟨⟨(R u45 Z631 45),Z4854,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1578,(R (R Z5697 u63 63) u127 127),Z1578,Z1578⟩,⟨(R u113 Z2519 113),Z6870,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3493,(R Z7654 u94 94),Z3493,Z3493⟩⟩,⟨⟨Z1023,(R Z5013 u102 102),Z1023,Z1023⟩,⟨Z1864,(R (R (R Z5831 u63 63) u102 102) u127 127),Z1864,Z1864⟩,⟨Z2678,(R (R (R Z7333 u16 16) u28 28) u80 80),Z2678,Z2678⟩,⟨Z3764,(R Z7761 u28 28),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4380 u87 87),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1210,(R (R Z5311 u63 63) u127 127),Z1210,Z1210⟩,⟨Z2092,Z6352,Z2092,Z2092⟩,⟨Z2886,(R Z7433 u64 64),Z2886,Z2886⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4708 u63 63) u127 127),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1399,Z5495,Z1399,Z1399⟩,⟨(R u45 Z2299 45),(R (R (R Z6770 u16 16) u80 80) u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u126 Z3189 126),Z7571,(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4876 u102 102),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1625,Z5744,Z1625,Z1625⟩,⟨(R u113 Z2553 113),(R (R Z7065 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3574,(R Z7677 u64 64),Z3574,Z3574⟩⟩,⟨⟨Z1039,Z5042,Z1039,Z1039⟩,⟨Z1885,(R (R Z5865 u63 63) u127 127),Z1885,Z1885⟩,⟨Z2731,(R (R Z7351 u16 16) u80 80),Z2731,Z2731⟩,⟨Z3831,(R Z7783 u94 94),Z3831,Z3831⟩⟩⟩,⟨⟨⟨Z177,(R Z4522 u102 102),Z177,Z177⟩,⟨Z1227,Z5367,Z1227,Z1227⟩,⟨Z2176,Z6450,Z2176,Z2176⟩,⟨(R u126 Z2983 126),(R Z7456 u94 94),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R u78 (R u74 Z492 74) 78),Z4774,(R u78 (R u74 Z492 74) 78),(R u78 (R u74 Z492 74) 78)⟩,⟨Z1458,(R Z5545 u87 87),Z1458,Z1458⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6792 u64 64),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3310,(R Z7601 u94 94),Z3310,Z3310⟩⟩,⟨⟨Z957,(R (R Z4902 u63 63) u127 127),Z957,Z957⟩,⟨(R (R Z1677 u80 80) u94 94),Z5769,(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨(R u113 Z2614 113),(R (R Z7294 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3652,(R Z7701 u94 94),Z3652,Z3652⟩⟩,⟨⟨Z1095,Z5203,Z1095,Z1095⟩,⟨(R Z1966 u6 6),Z6116,(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2787,(R (R (R Z7367 u16 16) u80 80) u94 94),Z2787,Z2787⟩,⟨Z4012,Z7813,Z4012,Z4012⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4580,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1253,(R Z5390 u102 102),Z1253,Z1253⟩,⟨(R u107 Z2229 107),(R Z6552 u28 28),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R (R Z3074 u28 28) u64 64),Z7480,(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨Z559,(R Z4805 u102 102),Z559,Z559⟩,⟨Z1503,(R Z5578 u87 87),Z1503,Z1503⟩,⟨(R u49 Z2495 49),(R Z6841 u28 28),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3395,Z7627,Z3395,Z3395⟩⟩,⟨⟨Z992,Z4960,Z992,Z992⟩,⟨(R u107 Z1815 107),Z5797,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2662,(R (R Z7312 u16 16) u80 80),Z2662,Z2662⟩,⟨Z3708,(R (R Z7737 u28 28) u94 94),Z3708,Z3708⟩⟩,⟨⟨(R u70 Z1131 70),(R Z5231 u87 87),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z2044,(R (R (R Z6256 u16 16) u28 28) u80 80),Z2044,Z2044⟩,⟨Z2841,(R (R (R Z7387 u16 16) u64 64) u80 80),Z2841,Z2841⟩,⟨(R (R Z4119 u63 63) u127 127),(R Z7847 u64 64),(R (R Z4119 u63 63) u127 127),(R (R Z4119 u63 63) u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4208,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1149,Z5253,Z1149,Z1149⟩,⟨Z2050,(R (R Z6270 u16 16) u80 80),Z2050,Z2050⟩,⟨Z2850,(R (R Z7392 u16 16) u80 80),Z2850,Z2850⟩⟩,⟨⟨(R (R u70 (R Z296 u66 66) 70) u102 102),Z4604,(R (R u70 (R Z296 u66 66) 70) u102 102),(R (R u70 (R Z296 u66 66) 70) u102 102)⟩,⟨(R Z1301 u90 90),(R (R Z5402 u63 63) u127 127),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u107 Z2235 107),(R Z6586 u94 94),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3080,(R Z7488 u64 64),Z3080,Z3080⟩⟩,⟨⟨(R (R Z589 u10 10) u28 28),(R Z4816 u87 87),(R (R Z589 u10 10) u28 28),(R (R Z589 u10 10) u28 28)⟩,⟨(R (R Z1517 u77 77) u94 94),Z5653,(R (R Z1517 u77 77) u94 94),(R (R Z1517 u77 77) u94 94)⟩,⟨(R u113 Z2508 113),(R Z6848 u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3434,Z7635,Z3434,Z3434⟩⟩,⟨⟨Z1001,(R Z4973 u87 87),Z1001,Z1001⟩,⟨(R u107 Z1830 107),(R (R Z5806 u63 63) u127 127),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2667,(R (R Z7318 u16 16) u80 80),Z2667,Z2667⟩,⟨Z3721,(R Z7743 u28 28),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4312 u63 63) u127 127),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1167,(R Z5289 u102 102),Z1167,Z1167⟩,⟨Z2066,(R Z6310 u28 28),Z2066,Z2066⟩,⟨Z2875,Z7418,Z2875,Z2875⟩⟩,⟨⟨(R Z349 u87 87),(R (R Z4672 u63 63) u127 127),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1387,(R (R Z5453 u63 63) u127 127),Z1387,Z1387⟩,⟨(R u43 Z2252 43),(R Z6688 u64 64),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3102,(R Z7534 u94 94),Z3102,Z3102⟩⟩,⟨⟨(R Z747 u16 16),Z4861,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1589,Z5712,Z1589,Z1589⟩,⟨(R u49 Z2525 49),(R (R Z7054 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3506,(R (R Z7659 u64 64) u94 94),Z3506,Z3506⟩⟩,⟨⟨Z1028,(R (R Z5020 u63 63) u127 127),Z1028,Z1028⟩,⟨Z1873,Z5840,Z1873,Z1873⟩,⟨(R u49 Z2688 49),(R (R Z7338 u16 16) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3800,(R (R Z7768 u28 28) u64 64),Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z158,(R (R (R Z4418 u63 63) u87 87) u127 127),Z158,Z158⟩,⟨Z1215,(R Z5333 u87 87),Z1215,Z1215⟩,⟨(R Z2097 u102 102),Z6380,(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨Z2891,(R Z7443 u64 64),Z2891,Z2891⟩⟩,⟨⟨Z385,Z4734,Z385,Z385⟩,⟨Z1410,(R Z5521 u87 87),Z1410,Z1410⟩,⟨(R u109 Z2319 109),(R (R Z6775 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u126 (R (R Z3209 u94 94) u110 110) 126),(R Z7579 u94 94),(R u126 (R (R Z3209 u94 94) u110 110) 126),(R u126 (R (R Z3209 u94 94) u110 110) 126)⟩⟩,⟨⟨Z883,Z4884,Z883,Z883⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z5753 u102 102),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2558 113),(R Z7098 u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3613,Z7683,Z3613,Z3613⟩⟩,⟨⟨Z1064,Z5048,Z1064,Z1064⟩,⟨Z1890,Z5982,Z1890,Z1890⟩,⟨(R Z2756 u62 62),(R (R (R Z7356 u16 16) u28 28) u80 80),(R Z2756 u62 62),(R Z2756 u62 62)⟩,⟨Z3861,(R (R Z7790 u64 64) u94 94),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4536,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z1242,(R Z5374 u102 102),Z1242,Z1242⟩,⟨(R Z2202 u110 110),Z6466,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u43 Z3002 43),Z7463,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4783 u63 63) u127 127),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1463 u90 90),(R Z5555 u87 87),(R Z1463 u90 90),(R Z1463 u90 90)⟩,⟨(R Z2456 u64 64),Z6806,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3322,Z7608,Z3322,Z3322⟩⟩,⟨⟨Z970,Z4932,Z970,Z970⟩,⟨Z1731,(R (R Z5778 u63 63) u127 127),Z1731,Z1731⟩,⟨Z2636,(R (R Z7299 u16 16) u80 80),Z2636,Z2636⟩,⟨Z3672,(R Z7711 u64 64),Z3672,Z3672⟩⟩,⟨⟨Z1102,Z5210,Z1102,Z1102⟩,⟨Z2017,Z6148,Z2017,Z2017⟩,⟨(R Z2811 u63 63),(R (R Z7372 u16 16) u80 80),(R Z2811 u63 63),(R Z2811 u63 63)⟩,⟨Z4040,Z7823,Z4040,Z4040⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4224 u102 102),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1154,(R (R Z5267 u63 63) u127 127),Z1154,Z1154⟩,⟨Z2054,(R (R Z6284 u16 16) u80 80),Z2054,Z2054⟩,⟨Z2859,(R (R (R Z7397 u16 16) u64 64) u80 80),Z2859,Z2859⟩⟩,⟨⟨Z309,(R Z4624 u102 102),Z309,Z309⟩,⟨Z1306,(R (R Z5407 u63 63) u127 127),Z1306,Z1306⟩,⟨(R u107 Z2240 107),(R (R Z6600 u64 64) u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3087,(R Z7503 u94 94),Z3087,Z3087⟩⟩,⟨⟨(R u74 Z594 74),(R Z4821 u87 87),(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u26 Z1530 26),(R (R Z5671 u63 63) u127 127),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u113 Z2512 113),(R Z6852 u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3460,(R Z7645 u28 28),Z3460,Z3460⟩⟩,⟨⟨(R Z1014 u28 28),Z4997,(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1850,(R (R Z5815 u63 63) u127 127),Z1850,Z1850⟩,⟨Z2671,(R (R (R Z7322 u16 16) u28 28) u80 80),Z2671,Z2671⟩,⟨Z3756,(R Z7748 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4338 u102 102),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1203,Z5298,Z1203,Z1203⟩,⟨Z2072,Z6328,Z2072,Z2072⟩,⟨Z2879,(R Z7424 u28 28),Z2879,Z2879⟩⟩,⟨⟨Z353,Z4680,Z353,Z353⟩,⟨Z1391,Z5477,Z1391,Z1391⟩,⟨(R u107 Z2272 107),(R Z6739 u94 94),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u126 (R u109 Z3137 109) 126),(R Z7560 u64 64),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R (R Z4867 u63 63) u127 127),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨Z1610,(R (R Z5724 u63 63) u127 127),Z1610,Z1610⟩,⟨(R u49 Z2529 49),(R (R (R Z7058 u16 16) u28 28) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3519,Z7664,Z3519,Z3519⟩⟩,⟨⟨Z1032,(R Z5029 u102 102),Z1032,Z1032⟩,⟨Z1877,(R (R Z5849 u63 63) u127 127),Z1877,Z1877⟩,⟨(R u113 Z2713 113),(R (R (R Z7342 u16 16) u64 64) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3817,(R Z7774 u94 94),Z3817,Z3817⟩⟩⟩,⟨⟨⟨Z163,Z4492,Z163,Z163⟩,⟨Z1219,(R (R (R Z5339 u63 63) u87 87) u127 127),Z1219,Z1219⟩,⟨(R Z2101 u102 102),(R Z6412 u28 28),(R Z2101 u102 102),(R Z2101 u102 102)⟩,⟨(R u113 Z2934 113),(R Z7449 u28 28),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u70 Z395 70),(R Z4743 u102 102),(R u70 Z395 70),(R u70 Z395 70)⟩,⟨Z1445,(R Z5532 u87 87),Z1445,Z1445⟩,⟨(R u109 Z2325 109),Z6780,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u126 Z3303 126),(R Z7592 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R Z930 u66 66) u90 90),Z4890,(R (R Z930 u66 66) u90 90),(R (R Z930 u66 66) u90 90)⟩,⟨Z1658,Z5757,Z1658,Z1658⟩,⟨(R u49 Z2588 49),(R Z7138 u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3617,(R Z7689 u28 28),Z3617,Z3617⟩⟩,⟨⟨Z1076,(R Z5194 u87 87),Z1076,Z1076⟩,⟨(R u109 Z1930 109),(R Z5996 u94 94),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u126 Z2762 126),(R (R (R Z7360 u16 16) u28 28) u80 80),(R u126 Z2762 126),(R u126 Z2762 126)⟩,⟨Z3866,(R (R Z7795 u64 64) u94 94),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4556,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1246,Z5379,Z1246,Z1246⟩,⟨(R u43 Z2222 43),Z6476,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u107 Z3033 107),Z7468,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u107 Z547 107),Z4790,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1467,(R (R Z5562 u87 87) u102 102),Z1467,Z1467⟩,⟨(R (R Z2460 u16 16) u64 64),Z6813,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3337,Z7614,Z3337,Z3337⟩⟩,⟨⟨(R Z983 u87 87),Z4941,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1771,(R (R Z5785 u63 63) u127 127),Z1771,Z1771⟩,⟨Z2648,(R (R Z7305 u16 16) u80 80),Z2648,Z2648⟩,⟨Z3680,Z7728,Z3680,Z3680⟩⟩,⟨⟨Z1110,Z5218,Z1110,Z1110⟩,⟨Z2025,(R (R Z6236 u16 16) u80 80),Z2025,Z2025⟩,⟨(R Z2834 u127 127),(R (R Z7377 u16 16) u80 80),(R Z2834 u127 127),(R Z2834 u127 127)⟩,⟨Z4078,(R Z7836 u64 64),Z4078,Z4078⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4244,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1158,Z5272,Z1158,Z1158⟩,⟨Z2058,(R (R (R Z6290 u16 16) u64 64) u80 80),Z2058,Z2058⟩,⟨Z2867,(R Z7402 u94 94),Z2867,Z2867⟩⟩,⟨⟨Z330,(R Z4632 u102 102),Z330,Z330⟩,⟨(R u26 Z1325 26),(R (R Z5414 u63 63) u127 127),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u43 Z2244 43),Z6618,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3092,(R Z7512 u28 28),Z3092,Z3092⟩⟩,⟨⟨(R u74 Z607 74),Z4838,(R u74 Z607 74),(R u74 Z607 74)⟩,⟨Z1574,(R (R (R Z5686 u63 63) u102 102) u127 127),Z1574,Z1574⟩,⟨(R u113 Z2516 113),Z6864,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3467,(R Z7650 u28 28),Z3467,Z3467⟩⟩,⟨⟨Z1020,Z5008,Z1020,Z1020⟩,⟨Z1859,(R Z5824 u102 102),Z1859,Z1859⟩,⟨Z2675,(R (R Z7328 u16 16) u80 80),Z2675,Z2675⟩,⟨Z3761,(R Z7756 u28 28),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4368 u63 63) u127 127),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1207,(R (R Z5306 u63 63) u127 127),Z1207,Z1207⟩,⟨Z2083,Z6344,Z2083,Z2083⟩,⟨Z2883,Z7429,Z2883,Z2883⟩⟩,⟨⟨Z372,Z4696,Z372,Z372⟩,⟨Z1395,(R (R (R Z5487 u63 63) u102 102) u127 127),Z1395,Z1395⟩,⟨(R u107 Z2276 107),(R (R Z6767 u16 16) u80 80),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u109 Z3151 109),(R Z7568 u28 28),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4872,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1622 u87 87) u127 127),(R (R Z5737 u63 63) u127 127),(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R u113 Z2550 113),(R (R Z7062 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3546,Z7674,Z3546,Z3546⟩⟩,⟨⟨Z1036,(R (R (R Z5035 u63 63) u102 102) u127 127),Z1036,Z1036⟩,⟨Z1882,(R (R Z5859 u63 63) u127 127),Z1882,Z1882⟩,⟨(R u113 Z2720 113),(R (R Z7347 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3825,(R Z7779 u94 94),Z3825,Z3825⟩⟩⟩,⟨⟨⟨Z174,Z4514,Z174,Z174⟩,⟨Z1223,Z5360,Z1223,Z1223⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6436,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u26 Z2962 26),(R Z7453 u94 94),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),(R (R Z4750 u63 63) u127 127),(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨Z1449,(R Z5539 u87 87),Z1449,Z1449⟩,⟨(R u45 Z2334 45),Z6786,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3307,(R Z7598 u94 94),Z3307,Z3307⟩⟩,⟨⟨(R (R Z934 u66 66) u90 90),(R (R Z4897 u63 63) u127 127),(R (R Z934 u66 66) u90 90),(R (R Z934 u66 66) u90 90)⟩,⟨(R Z1673 u94 94),(R Z5764 u102 102),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u113 Z2605 113),Z7152,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3633,(R Z7695 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R Z1091 u87 87),(R Z5200 u102 102),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1955,(R Z6028 u64 64),Z1955,Z1955⟩,⟨(R u126 Z2775 126),(R (R (R Z7364 u16 16) u80 80) u94 94),(R u126 Z2775 126),(R u126 Z2775 126)⟩,⟨Z3984,Z7805,Z3984,Z3984⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z4572,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R Z1250 u87 87),Z5385,(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨(R u107 Z2226 107),(R Z6500 u94 94),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z3047 u127 127),Z7475,(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨(R u107 Z556 107),Z4796,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1477,(R Z5573 u87 87),Z1477,Z1477⟩,⟨(R (R Z2484 u80 80) u110 110),Z6824,(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,⟨Z3392,(R Z7622 u64 64),Z3392,Z3392⟩⟩,⟨⟨(R Z988 u87 87),Z4947,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R (R Z1782 u66 66) u102 102),(R Z5791 u102 102),(R (R Z1782 u66 66) u102 102),(R (R Z1782 u66 66) u102 102)⟩,⟨Z2659,(R (R Z7309 u16 16) u80 80),Z2659,Z2659⟩,⟨Z3688,(R (R Z7734 u28 28) u94 94),Z3688,Z3688⟩⟩,⟨⟨Z1125,(R Z5225 u87 87),Z1125,Z1125⟩,⟨Z2035,(R (R Z6248 u16 16) u80 80),Z2035,Z2035⟩,⟨(R (R Z2838 u87 87) u127 127),(R (R Z7384 u16 16) u80 80),(R (R Z2838 u87 87) u127 127),(R (R Z2838 u87 87) u127 127)⟩,⟨Z4108,Z7840,Z4108,Z4108⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4282 u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1162,Z5282,Z1162,Z1162⟩,⟨Z2062,Z6298,Z2062,Z2062⟩,⟨Z2871,(R Z7414 u94 94),Z2871,Z2871⟩⟩,⟨⟨Z341,(R (R (R Z4648 u63 63) u102 102) u127 127),Z341,Z341⟩,⟨(R Z1381 u28 28),(R Z5424 u87 87),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u43 Z2248 43),(R Z6670 u64 64),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3098,(R (R Z7530 u28 28) u64 64),Z3098,Z3098⟩⟩,⟨⟨(R u45 Z633 45),Z4855,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1580,Z5699,Z1580,Z1580⟩,⟨(R u113 Z2520 113),(R Z6873 u64 64),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3496,(R Z7655 u94 94),Z3496,Z3496⟩⟩,⟨⟨Z1024,Z5014,Z1024,Z1024⟩,⟨Z1866,(R Z5832 u102 102),Z1866,Z1866⟩,⟨Z2679,(R (R (R Z7334 u16 16) u80 80) u94 94),Z2679,Z2679⟩,⟨Z3767,(R (R Z7762 u28 28) u64 64),Z3767,Z3767⟩⟩⟩,⟨⟨⟨Z139,(R Z4384 u87 87),Z139,Z139⟩,⟨Z1211,(R (R Z5326 u63 63) u127 127),Z1211,Z1211⟩,⟨Z2093,Z6354,Z2093,Z2093⟩,⟨Z2887,(R Z7434 u28 28),Z2887,Z2887⟩⟩,⟨⟨(R (R Z379 u6 6) u16 16),(R (R Z4718 u63 63) u127 127),(R (R Z379 u6 6) u16 16),(R (R Z379 u6 6) u16 16)⟩,⟨Z1404,(R (R Z5498 u63 63) u127 127),Z1404,Z1404⟩,⟨(R u45 Z2300 45),(R (R Z6771 u16 16) u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u126 Z3195 126),Z7572,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4878 u102 102),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1627,(R (R Z5746 u63 63) u127 127),Z1627,Z1627⟩,⟨(R u113 Z2554 113),(R (R Z7066 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3578,Z7678,Z3578,Z3578⟩⟩,⟨⟨Z1040,Z5043,Z1040,Z1040⟩,⟨Z1886,(R (R Z5867 u63 63) u127 127),Z1886,Z1886⟩,⟨Z2734,(R (R (R Z7352 u16 16) u64 64) u80 80),Z2734,Z2734⟩,⟨Z3854,(R Z7784 u94 94),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z184,(R Z4524 u102 102),Z184,Z184⟩,⟨Z1238,Z5368,Z1238,Z1238⟩,⟨(R Z2177 u10 10),(R Z6456 u28 28),(R Z2177 u10 10),(R Z2177 u10 10)⟩,⟨(R u126 Z2984 126),(R Z7457 u94 94),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R u78 (R u74 Z498 74) 78),Z4775,(R u78 (R u74 Z498 74) 78),(R u78 (R u74 Z498 74) 78)⟩,⟨Z1459,(R Z5546 u87 87),Z1459,Z1459⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6794,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R Z3315 u127 127),(R Z7602 u94 94),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z958,Z4921,Z958,Z958⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5770,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2616 113),(R (R Z7295 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3653,(R (R Z7704 u64 64) u94 94),Z3653,Z3653⟩⟩,⟨⟨Z1096,Z5204,Z1096,Z1096⟩,⟨(R Z1967 u6 6),Z6120,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2797,(R (R (R Z7368 u16 16) u80 80) u94 94),Z2797,Z2797⟩,⟨(R Z4020 u102 102),Z7815,(R Z4020 u102 102),(R Z4020 u102 102)⟩⟩⟩,⟨⟨⟨(R u78 (R u70 Z275 70) 78),(R (R Z4586 u63 63) u127 127),(R u78 (R u70 Z275 70) 78),(R u78 (R u70 Z275 70) 78)⟩,⟨Z1254,(R Z5392 u102 102),Z1254,Z1254⟩,⟨(R u107 Z2230 107),(R Z6560 u28 28),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R Z3075 u28 28) u64 64),(R Z7482 u64 64),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨Z565,Z4806,Z565,Z565⟩,⟨Z1507,(R (R (R Z5580 u63 63) u87 87) u127 127),Z1507,Z1507⟩,⟨(R u49 Z2497 49),(R Z6842 u28 28),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3397,Z7628,Z3397,Z3397⟩⟩,⟨⟨Z993,Z4962,Z993,Z993⟩,⟨(R u107 Z1818 107),Z5798,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2663,(R (R Z7314 u16 16) u80 80),Z2663,Z2663⟩,⟨Z3710,(R (R Z7738 u28 28) u94 94),Z3710,Z3710⟩⟩,⟨⟨(R u70 Z1133 70),(R Z5232 u87 87),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z2046,(R (R (R Z6258 u16 16) u80 80) u94 94),Z2046,Z2046⟩,⟨Z2843,(R (R Z7388 u16 16) u80 80),Z2843,Z2843⟩,⟨(R (R Z4120 u63 63) u127 127),(R Z7848 u64 64),(R (R Z4120 u63 63) u127 127),(R (R Z4120 u63 63) u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4212,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1151,(R (R Z5257 u63 63) u127 127),Z1151,Z1151⟩,⟨Z2051,(R (R Z6272 u16 16) u80 80),Z2051,Z2051⟩,⟨Z2852,(R (R Z7393 u16 16) u80 80),Z2852,Z2852⟩⟩,⟨⟨Z300,Z4608,Z300,Z300⟩,⟨(R Z1302 u90 90),Z5403,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u107 Z2237 107),(R Z6588 u94 94),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3082,Z7489,Z3082,Z3082⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z4817 u87 87),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u26 Z1520 26),(R Z5655 u102 102),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u113 Z2509 113),(R Z6849 u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3436,Z7639,Z3436,Z3436⟩⟩,⟨⟨Z1002,(R Z4974 u87 87),Z1002,Z1002⟩,⟨Z1833,Z5807,Z1833,Z1833⟩,⟨Z2668,(R (R (R Z7319 u16 16) u64 64) u80 80),Z2668,Z2668⟩,⟨Z3724,(R Z7744 u28 28),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4322,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1168,(R (R (R Z5291 u63 63) u102 102) u127 127),Z1168,Z1168⟩,⟨Z2067,(R Z6312 u28 28),Z2067,Z2067⟩,⟨Z2876,Z7421,Z2876,Z2876⟩⟩,⟨⟨(R Z350 u87 87),Z4674,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1388,Z5459,Z1388,Z1388⟩,⟨(R u107 Z2269 107),Z6690,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3103,(R (R Z7538 u64 64) u94 94),Z3103,Z3103⟩⟩,⟨⟨(R Z748 u16 16),Z4863,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1599,(R (R Z5716 u63 63) u127 127),Z1599,Z1599⟩,⟨(R u49 Z2526 49),(R (R Z7055 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3510,Z7661,Z3510,Z3510⟩⟩,⟨⟨Z1029,Z5025,Z1029,Z1029⟩,⟨Z1874,(R (R Z5842 u63 63) u127 127),Z1874,Z1874⟩,⟨(R u49 Z2694 49),(R (R Z7339 u16 16) u80 80),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3810,(R Z7771 u94 94),Z3810,Z3810⟩⟩⟩,⟨⟨⟨Z159,(R (R (R Z4420 u63 63) u87 87) u127 127),Z159,Z159⟩,⟨Z1216,(R Z5334 u87 87),Z1216,Z1216⟩,⟨(R Z2098 u102 102),Z6384,(R Z2098 u102 102),(R Z2098 u102 102)⟩,⟨Z2892,(R (R Z7444 u28 28) u94 94),Z2892,Z2892⟩⟩,⟨⟨Z389,Z4736,Z389,Z389⟩,⟨Z1411,(R Z5522 u87 87),Z1411,Z1411⟩,⟨(R u109 Z2320 109),(R (R Z6777 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),Z7584,(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u26 Z894 26),Z4885,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z5754,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨Z2575,(R Z7109 u94 94),Z2575,Z2575⟩,⟨Z3614,(R Z7684 u64 64),Z3614,Z3614⟩⟩,⟨⟨Z1065,(R (R Z5050 u63 63) u127 127),Z1065,Z1065⟩,⟨(R u45 Z1892 45),Z5984,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2757,(R (R (R Z7357 u16 16) u28 28) u80 80),Z2757,Z2757⟩,⟨Z3862,(R Z7791 u94 94),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4542,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨Z1243,Z5376,Z1243,Z1243⟩,⟨(R u43 Z2212 43),Z6468,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u43 Z3007 43),Z7464,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4785 u87 87),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1464,(R (R (R Z5558 u63 63) u87 87) u127 127),Z1464,Z1464⟩,⟨(R Z2457 u16 16),(R Z6809 u94 94),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3327,(R Z7611 u64 64),Z3327,Z3327⟩⟩,⟨⟨Z971,Z4934,Z971,Z971⟩,⟨Z1742,Z5780,Z1742,Z1742⟩,⟨Z2645,(R (R Z7301 u16 16) u80 80),Z2645,Z2645⟩,⟨Z3674,(R Z7717 u64 64),Z3674,Z3674⟩⟩,⟨⟨Z1104,Z5213,Z1104,Z1104⟩,⟨Z2018,Z6160,Z2018,Z2018⟩,⟨(R Z2813 u63 63),(R (R Z7373 u16 16) u80 80),(R Z2813 u63 63),(R Z2813 u63 63)⟩,⟨(R (R Z4046 u63 63) u127 127),(R Z7826 u64 64),(R (R Z4046 u63 63) u127 127),(R (R Z4046 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4232,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1155,(R Z5269 u102 102),Z1155,Z1155⟩,⟨Z2055,(R (R Z6286 u16 16) u80 80),Z2055,Z2055⟩,⟨(R Z2864 u64 64),Z7398,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z310,(R Z4626 u102 102),Z310,Z310⟩,⟨(R u26 Z1312 26),Z5408,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u107 Z2241 107),Z6608,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3089,Z7504,Z3089,Z3089⟩⟩,⟨⟨Z599,(R Z4822 u87 87),Z599,Z599⟩,⟨(R (R Z1543 u14 14) u62 62),Z5676,(R (R Z1543 u14 14) u62 62),(R (R Z1543 u14 14) u62 62)⟩,⟨(R u113 Z2513 113),(R Z6853 u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3463,(R Z7646 u28 28),Z3463,Z3463⟩⟩,⟨⟨Z1016,Z4998,Z1016,Z1016⟩,⟨Z1853,(R Z5818 u102 102),Z1853,Z1853⟩,⟨Z2672,(R (R (R Z7323 u16 16) u80 80) u94 94),Z2672,Z2672⟩,⟨Z3758,(R (R Z7753 u28 28) u64 64),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4350,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1204,Z5299,Z1204,Z1204⟩,⟨Z2080,Z6330,Z2080,Z2080⟩,⟨Z2880,(R Z7425 u94 94),Z2880,Z2880⟩⟩,⟨⟨Z359,(R (R Z4690 u63 63) u127 127),Z359,Z359⟩,⟨Z1392,(R (R Z5480 u63 63) u127 127),Z1392,Z1392⟩,⟨(R u107 Z2273 107),Z6743,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u126 (R u109 Z3139 109) 126),Z7562,(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R Z4868 u102 102),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R Z1619 u87 87),(R Z5727 u102 102),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u49 Z2530 49),(R (R (R Z7059 u16 16) u80 80) u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3521,Z7665,Z3521,Z3521⟩⟩,⟨⟨Z1033,(R Z5031 u102 102),Z1033,Z1033⟩,⟨Z1879,(R (R Z5851 u63 63) u127 127),Z1879,Z1879⟩,⟨(R u113 Z2714 113),(R (R (R Z7343 u16 16) u28 28) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3818,(R (R Z7775 u64 64) u94 94),Z3818,Z3818⟩⟩⟩,⟨⟨⟨Z164,Z4496,Z164,Z164⟩,⟨Z1220,Z5352,Z1220,Z1220⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6416 u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u113 Z2937 113),(R Z7450 u28 28),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z404 u80 80),Z4746,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1446,(R Z5533 u87 87),Z1446,Z1446⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u110 110),Z6781,(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R u109 (R Z2328 u77 77) 109) u110 110)⟩,⟨(R u126 Z3304 126),(R Z7593 u28 28),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R Z931 u90 90),(R (R Z4893 u63 63) u127 127),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1660,(R (R Z5760 u63 63) u127 127),Z1660,Z1660⟩,⟨(R u113 Z2602 113),(R Z7139 u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3618,(R Z7691 u28 28),Z3618,Z3618⟩⟩,⟨⟨Z1077,Z5197,Z1077,Z1077⟩,⟨(R u109 Z1931 109),Z6010,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u126 Z2769 126),(R (R (R (R Z7361 u16 16) u28 28) u64 64) u80 80),(R u126 Z2769 126),(R u126 Z2769 126)⟩,⟨Z3868,(R (R Z7796 u64 64) u94 94),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4560 u102 102),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1247,(R (R Z5381 u63 63) u127 127),Z1247,Z1247⟩,⟨(R u43 Z2223 43),Z6478,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u107 Z3035 107),Z7469,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4791 u102 102),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1468,(R (R (R (R Z5565 u63 63) u87 87) u102 102) u127 127),Z1468,Z1468⟩,⟨Z2478,Z6814,Z2478,Z2478⟩,⟨Z3339,(R Z7617 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R Z984 u87 87),Z4942,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R (R Z1779 u66 66) u102 102),(R (R Z5787 u63 63) u127 127),(R (R Z1779 u66 66) u102 102),(R (R Z1779 u66 66) u102 102)⟩,⟨Z2649,(R (R (R Z7306 u16 16) u64 64) u80 80),Z2649,Z2649⟩,⟨Z3683,(R Z7729 u64 64),Z3683,Z3683⟩⟩,⟨⟨Z1113,Z5219,Z1113,Z1113⟩,⟨Z2026,(R (R Z6242 u16 16) u80 80),Z2026,Z2026⟩,⟨(R (R Z2835 u87 87) u127 127),(R (R Z7378 u16 16) u80 80),(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩,⟨(R Z4092 u102 102),Z7837,(R Z4092 u102 102),(R Z4092 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4250 u63 63) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1159,Z5274,Z1159,Z1159⟩,⟨Z2059,(R (R (R Z6291 u16 16) u64 64) u80 80),Z2059,Z2059⟩,⟨Z2868,Z7406,Z2868,Z2868⟩⟩,⟨⟨Z331,(R Z4636 u102 102),Z331,Z331⟩,⟨(R (R u26 (R Z1331 u10 10) 26) u28 28),(R (R Z5416 u63 63) u127 127),(R (R u26 (R Z1331 u10 10) 26) u28 28),(R (R u26 (R Z1331 u10 10) 26) u28 28)⟩,⟨(R u43 Z2245 43),Z6620,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3093,(R (R Z7522 u28 28) u94 94),Z3093,Z3093⟩⟩,⟨⟨Z611,Z4844,Z611,Z611⟩,⟨Z1575,Z5688,Z1575,Z1575⟩,⟨(R u113 Z2517 113),Z6865,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3488,(R Z7652 u94 94),Z3488,Z3488⟩⟩,⟨⟨Z1021,Z5009,Z1021,Z1021⟩,⟨Z1862,(R (R (R Z5827 u63 63) u102 102) u127 127),Z1862,Z1862⟩,⟨Z2676,(R (R (R Z7331 u16 16) u64 64) u80 80),Z2676,Z2676⟩,⟨Z3762,(R (R Z7758 u28 28) u64 64),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4376 u87 87),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1208,Z5307,Z1208,Z1208⟩,⟨Z2084,(R Z6346 u64 64),Z2084,Z2084⟩,⟨Z2884,Z7430,Z2884,Z2884⟩⟩,⟨⟨(R (R Z375 u6 6) u16 16),Z4700,(R (R Z375 u6 6) u16 16),(R (R Z375 u6 6) u16 16)⟩,⟨Z1397,Z5489,Z1397,Z1397⟩,⟨(R u107 Z2277 107),(R (R Z6768 u16 16) u80 80),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u126 Z3185 126),(R Z7569 u94 94),(R u126 Z3185 126),(R u126 Z3185 126)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4873,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1623 u87 87) u127 127),Z5739,(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u113 Z2551 113),(R (R Z7063 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3564,Z7675,Z3564,Z3564⟩⟩,⟨⟨Z1037,Z5039,Z1037,Z1037⟩,⟨Z1883,(R (R Z5861 u63 63) u127 127),Z1883,Z1883⟩,⟨(R u113 Z2725 113),(R (R Z7348 u16 16) u80 80),(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3829,(R (R Z7781 u64 64) u94 94),Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z175,Z4518,Z175,Z175⟩,⟨Z1224,(R (R Z5362 u63 63) u127 127),Z1224,Z1224⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6440,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u126 Z2973 126),(R Z7454 u94 94),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R u65 Z446 65),Z4768,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1456,(R (R (R Z5541 u63 63) u87 87) u127 127),Z1456,Z1456⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6788,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3308,(R Z7599 u94 94),Z3308,Z3308⟩⟩,⟨⟨Z936,Z4898,Z936,Z936⟩,⟨(R (R Z1674 u80 80) u94 94),(R (R (R Z5767 u63 63) u102 102) u127 127),(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨(R u113 Z2612 113),Z7160,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3635,(R (R Z7696 u28 28) u64 64),Z3635,Z3635⟩⟩,⟨⟨Z1093,Z5201,Z1093,Z1093⟩,⟨Z1964,(R (R Z6106 u16 16) u80 80),Z1964,Z1964⟩,⟨(R u126 Z2778 126),(R (R (R Z7365 u16 16) u80 80) u94 94),(R u126 Z2778 126),(R u126 Z2778 126)⟩,⟨(R Z3996 u87 87),Z7809,(R Z3996 u87 87),(R Z3996 u87 87)⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4576,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1251 u87 87),Z5386,(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨(R u107 Z2227 107),Z6528,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3052,(R Z7478 u64 64),Z3052,Z3052⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4798 u63 63) u127 127),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1489,(R (R (R Z5576 u63 63) u87 87) u127 127),Z1489,Z1489⟩,⟨(R (R Z2485 u80 80) u110 110),(R Z6828 u64 64),(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,⟨Z3393,Z7623,Z3393,Z3393⟩⟩,⟨⟨Z989,Z4948,Z989,Z989⟩,⟨Z1784,(R Z5792 u102 102),Z1784,Z1784⟩,⟨Z2660,(R (R (R Z7310 u16 16) u28 28) u80 80),Z2660,Z2660⟩,⟨Z3691,(R (R Z7735 u28 28) u94 94),Z3691,Z3691⟩⟩,⟨⟨(R u70 Z1127 70),(R Z5229 u87 87),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z2038,(R (R Z6252 u16 16) u80 80),Z2038,Z2038⟩,⟨(R (R Z2839 u87 87) u127 127),(R (R Z7385 u16 16) u80 80),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩,⟨(R (R Z4117 u63 63) u127 127),Z7843,(R (R Z4117 u63 63) u127 127),(R (R Z4117 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4294,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1163,(R (R Z5284 u63 63) u127 127),Z1163,Z1163⟩,⟨Z2063,Z6302,Z2063,Z2063⟩,⟨Z2872,Z7415,Z2872,Z2872⟩⟩,⟨⟨Z344,Z4656,Z344,Z344⟩,⟨(R Z1382 u28 28),(R Z5426 u87 87),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u43 Z2249 43),Z6674,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3099,(R Z7531 u94 94),Z3099,Z3099⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4858 u63 63) u127 127),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1583,(R (R Z5701 u63 63) u127 127),Z1583,Z1583⟩,⟨(R u113 Z2521 113),Z6874,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3498,(R Z7656 u94 94),Z3498,Z3498⟩⟩,⟨⟨Z1025,Z5015,Z1025,Z1025⟩,⟨Z1867,(R (R (R Z5834 u63 63) u102 102) u127 127),Z1867,Z1867⟩,⟨Z2680,(R (R Z7335 u16 16) u80 80),Z2680,Z2680⟩,⟨Z3793,(R Z7763 u28 28),Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z141,(R Z4402 u87 87),Z141,Z141⟩,⟨Z1212,(R Z5330 u87 87),Z1212,Z1212⟩,⟨Z2094,Z6356,Z2094,Z2094⟩,⟨Z2888,(R Z7435 u94 94),Z2888,Z2888⟩⟩,⟨⟨(R u70 Z380 70),(R (R Z4720 u63 63) u127 127),(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1407,(R (R Z5502 u63 63) u127 127),Z1407,Z1407⟩,⟨(R u45 Z2301 45),(R (R Z6772 u16 16) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u126 (R Z3205 u110 110) 126),Z7573,(R u126 (R Z3205 u110 110) 126),(R u126 (R Z3205 u110 110) 126)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4879 u102 102),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1646 u16 16) u28 28),Z5747,(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨(R u113 Z2555 113),(R (R (R Z7067 u16 16) u64 64) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3589,Z7679,Z3589,Z3589⟩⟩,⟨⟨Z1041,Z5044,Z1041,Z1041⟩,⟨Z1887,(R (R Z5870 u63 63) u127 127),Z1887,Z1887⟩,⟨Z2737,(R (R (R (R Z7353 u16 16) u28 28) u80 80) u94 94),Z2737,Z2737⟩,⟨Z3858,(R (R Z7786 u64 64) u94 94),Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z185,Z4530,Z185,Z185⟩,⟨Z1239,Z5369,Z1239,Z1239⟩,⟨(R Z2178 u10 10),(R Z6458 u94 94),(R Z2178 u10 10),(R Z2178 u10 10)⟩,⟨(R u126 Z2989 126),(R Z7458 u94 94),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R (R u74 (R Z509 u66 66) 74) u90 90),(R Z4776 u102 102),(R (R u74 (R Z509 u66 66) 74) u90 90),(R (R u74 (R Z509 u66 66) 74) u90 90)⟩,⟨(R Z1460 u90 90),(R Z5547 u87 87),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6797 u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3317,(R Z7603 u94 94),Z3317,Z3317⟩⟩,⟨⟨Z959,Z4927,Z959,Z959⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5771,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2617 113),(R (R Z7296 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3654,Z7708,Z3654,Z3654⟩⟩,⟨⟨Z1097,Z5205,Z1097,Z1097⟩,⟨(R Z1969 u6 6),Z6124,(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R Z2808 u63 63),(R (R (R (R Z7369 u16 16) u64 64) u80 80) u94 94),(R Z2808 u63 63),(R Z2808 u63 63)⟩,⟨Z4030,(R Z7817 u64 64),Z4030,Z4030⟩⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R Z4588 u63 63) u127 127),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u26 Z1255 26),(R Z5393 u102 102),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R u107 Z2232 107),(R (R Z6568 u28 28) u64 64),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R Z3077 u28 28) u64 64),Z7483,(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R (R (R Z586 u10 10) u16 16) u28 28),Z4809,(R (R (R Z586 u10 10) u16 16) u28 28),(R (R (R Z586 u10 10) u16 16) u28 28)⟩,⟨(R (R Z1513 u77 77) u94 94),(R Z5581 u87 87),(R (R Z1513 u77 77) u94 94),(R (R Z1513 u77 77) u94 94)⟩,⟨(R u49 Z2505 49),(R Z6843 u28 28),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3399,(R Z7629 u64 64),Z3399,Z3399⟩⟩,⟨⟨Z995,(R (R Z4965 u63 63) u127 127),Z995,Z995⟩,⟨(R u107 Z1819 107),(R (R Z5801 u63 63) u127 127),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2664,(R (R Z7315 u16 16) u80 80),Z2664,Z2664⟩,⟨Z3712,(R (R Z7739 u28 28) u94 94),Z3712,Z3712⟩⟩,⟨⟨(R u70 Z1137 70),(R (R (R Z5234 u63 63) u87 87) u127 127),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z2047,(R (R (R Z6260 u16 16) u80 80) u94 94),Z2047,Z2047⟩,⟨Z2844,(R (R Z7389 u16 16) u80 80),Z2844,Z2844⟩,⟨Z4192,(R Z7850 u64 64),Z4192,Z4192⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30719 ok30719)
