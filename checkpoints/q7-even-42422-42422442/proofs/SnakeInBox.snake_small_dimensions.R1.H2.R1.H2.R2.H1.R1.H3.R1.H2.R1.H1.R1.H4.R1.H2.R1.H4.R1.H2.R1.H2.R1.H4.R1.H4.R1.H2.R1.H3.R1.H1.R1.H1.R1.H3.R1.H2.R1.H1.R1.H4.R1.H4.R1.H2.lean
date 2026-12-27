import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1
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
private def s21077 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 900818892124389428) (lf 155655) (lf 155655)) (node (lf 401423) (lf 8707529812508821061644) (lf 401423) (lf 401423)) (lf 2023641) (lf 2039929)) (node (node (lf 13624270987) (lf 139650863005736) (lf 13624270987) (lf 13624270987)) (node (lf 135802102669479) (lf 93468420816916) (lf 135802102669479) (lf 135802102669479)) (lf 1013431976714698912) (lf 3440925)) (node (node (lf 1261056277933637652) (lf 109964049170504) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 5302198343) (lf 6789167521225479897124) (lf 5302198343) (lf 5302198343)) (lf 136905372803301) (lf 3187075)) (node (node (lf 26940786647049) (lf 122606553661476) (lf 26940786647049) (lf 26940786647049)) (node (lf 100948774286038799349235726) (lf 11945787440) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 140203773452495) (lf 138550680248444))) (node (node (node (lf 7158066364012550996100) (lf 109964048973896) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 133602945179827) (lf 6789167508031340363788) (lf 133602945179827) (lf 133602945179827)) (lf 1777865) (lf 1121531563521802424)) (node (node (lf 10671480967) (lf 927847087897952300) (lf 10671480967) (lf 10671480967)) (node (lf 136901614297257) (lf 1098981673104474132) (lf 136901614297257) (lf 136901614297257)) (lf 1990851) (lf 3195205)) (node (node (lf 15100813471) (lf 918844288031883336) (lf 15100813471) (lf 15100813471)) (node (lf 99135754527527676485877768) (lf 101166076067876) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 7315742763) (lf 113262785183822)) (node (node (lf 128105521160357) (lf 1826864) (lf 128105521160357) (lf 128105521160357)) (node (lf 62128917192783) (lf 16375513136) (lf 62128917192783) (lf 62128917192783)) (lf 13577312605488510992464) (lf 17047249088))) (node (node (node (lf 11074183301) (lf 1135020366399242318) (lf 11074183301) (lf 11074183301)) (node (lf 64325255864357) (lf 1062952875548573708) (lf 64325255864357) (lf 64325255864357)) (lf 1826971) (lf 139105067180221)) (node (node (lf 114359947870348) (lf 1144046258291081260) (lf 114359947870348) (lf 114359947870348)) (node (lf 139101174472877) (lf 103365502828586) (lf 139101174472877) (lf 139101174472877)) (lf 16443547845) (lf 3359067)) (node (node (lf 99517413531813) (lf 139651802726478) (lf 99517413531813) (lf 99517413531813)) (node (lf 1663051) (lf 103365233475622) (lf 1663051) (lf 1663051)) (lf 110016824881924623630630956) (lf 105564659351587)) (node (node (lf 26941055131685) (lf 6125057697579801018376) (lf 26941055131685) (lf 26941055131685)) (node (lf 123709085556937) (lf 13154877508) (lf 123709085556937) (lf 123709085556937)) (lf 16846315699) (lf 139651802751054))) (node (node (node (lf 4899282953) (lf 8264916056523206393896) (lf 4899282953) (lf 4899282953)) (node (lf 103916265447573) (lf 8781695092272004923406) (lf 103916265447573) (lf 103916265447573)) (lf 2072797) (lf 3252619)) (node (node (lf 98966046916740) (lf 139650863104052) (lf 98966046916740) (lf 98966046916740)) (node (lf 1614019) (lf 129754989854828) (lf 1614019) (lf 1614019)) (lf 1908841) (lf 3309929)) (node (node (lf 1035927981128999074) (lf 1144037464345411660) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 130305886871749) (lf 9002812842170206535722) (lf 130305886871749) (lf 130305886871749)) (lf 130307497500845) (lf 918841538447507508)) (node (node (lf 103915460010125) (lf 1071931485487235080) (lf 103915460010125) (lf 103915460010125)) (lf 120960776175764) (lf 16712114357) (lf 1080956280149770280)))) (node (node (node (node (lf 1204357) (lf 1080962877219536948) (lf 1204357) (lf 1204357)) (node (lf 2886000655) (lf 765699906978791436) (lf 2886000655) (lf 2886000655)) (lf 1826967) (lf 66528306077753)) (node (node (lf 5167489035) (lf 819754099771080748) (lf 5167489035) (lf 5167489035)) (node (lf 9076626847213796245654) (lf 1062930883168043028) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1892581) (lf 3162407)) (node (node (lf 10671579275) (lf 131954281726064) (lf 10671579275) (lf 10671579275)) (node (lf 13893165191) (lf 828752495148138532) (lf 13893165191) (lf 13893165191)) (lf 136904835899561) (lf 3416479)) (node (node (lf 57727112224777) (lf 114359947386960) (lf 57727112224777) (lf 57727112224777)) (node (lf 131405532717199) (lf 107764756545584) (lf 131405532717199) (lf 131405532717199)) (lf 1144046262788341966) (lf 112163072270412))) (node (node (node (lf 4630585349) (lf 131954281529456) (lf 4630585349) (lf 4630585349)) (node (lf 1089971177462849698) (lf 93467883945996) (lf 1089971177462849698) (lf 1089971177462849698)) (lf 16711885001) (lf 2056315)) (node (node (lf 9597722761) (lf 1135012670757371948) (lf 9597722761) (lf 9597722761)) (node (lf 136902151184553) (lf 765702107344224292) (lf 136902151184553) (lf 136902151184553)) (lf 7047258181) (lf 3408201)) (node (node (lf 303139) (lf 1117002671636545608) (lf 303139) (lf 303139)) (node (lf 128107132035271) (lf 1062952877159186468) (lf 128107132035271) (lf 128107132035271)) (lf 15906726059) (lf 138549405139068)) (node (node (lf 1044936279962468516) (lf 1827004) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 62128917192777) (lf 1044938479589195826) (lf 62128917192777) (lf 62128917192777)) (lf 132507192074449) (lf 1135017070347386952))) (node (node (node (lf 2617319431) (lf 139653010407520) (lf 2617319431) (lf 2617319431)) (node (lf 11363716797751741530132) (lf 129751768203276) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 1126021967398912154) (lf 1139548161054703836)) (node (node (lf 10134659219) (lf 900819993112412212) (lf 10134659219) (lf 10134659219)) (node (lf 138551351550124) (lf 1062942981286101034) (lf 138551351550124) (lf 138551351550124)) (lf 7449944167) (lf 3375457)) (node (node (lf 125906229469349) (lf 139653010686048) (lf 125906229469349) (lf 125906229469349)) (node (lf 13758980235) (lf 12617826342) (lf 13758980235) (lf 13758980235)) (lf 132507057873069) (lf 918841537910636588)) (node (node (lf 59926403964965) (lf 90169080578056) (lf 59926403964965) (lf 59926403964965)) (node (lf 15101206733) (lf 1071984267280367720) (lf 15101206733) (lf 15101206733)) (lf 68727597867109) (lf 139653010448480))) (node (node (node (lf 13490004101) (lf 1144008874626744360) (lf 13490004101) (lf 13490004101)) (node (lf 134702591025301) (lf 10738630676) (lf 134702591025301) (lf 134702591025301)) (lf 1843423) (lf 3227913)) (node (node (lf 10671546515) (lf 9150503893848021368884) (lf 10671546515) (lf 10671546515)) (node (lf 97926681079912863791333380) (lf 13959954512) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 66528037642313) (lf 3375473)) (node (node (lf 1384489) (lf 1144052857642647630) (lf 1384489) (lf 1384489)) (node (lf 130306155323533) (lf 101166478721066) (lf 130306155323533) (lf 130306155323533)) (lf 8855504637150434525356) (lf 1135014320561684532)) (node (node (lf 1062952877763674276) (lf 101164197019656) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 729171) (lf 16443547829) (lf 100067102146604)))) (node (node (node (node (lf 1204359) (lf 12886392990) (lf 1204359) (lf 1204359)) (node (lf 3288703017) (lf 6272631652368769122316) (lf 3288703017) (lf 3288703017)) (lf 1108007568620961942) (lf 113643491687329514818043960)) (node (node (lf 13758472331) (lf 105565331488812) (lf 13758472331) (lf 13758472331)) (node (lf 3825639465) (lf 846774596413046804) (lf 3825639465) (lf 3825639465)) (lf 1876131) (lf 3309873)) (node (node (lf 19059671052) (lf 1008916279908368456) (lf 19059671052) (lf 19059671052)) (node (lf 57729259986953) (lf 11006246948) (lf 57729259986953) (lf 57729259986953)) (lf 136904835670185) (lf 3383707)) (node (node (lf 57728185999369) (lf 1004403882979688484) (lf 57728185999369) (lf 57728185999369)) (node (lf 8781650092566125265038) (lf 130854501072944) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 62129856946257) (lf 123158390112352))) (node (node (node (lf 4630814725) (lf 927851485004939336) (lf 4630814725) (lf 4630814725)) (node (lf 1482805) (lf 1062926485121531916) (lf 1482805) (lf 1482805)) (lf 1007691) (lf 16980599019)) (node (node (lf 14026924169) (lf 9150503889449974857772) (lf 14026924169) (lf 14026924169)) (node (lf 1116994424628740264) (lf 1062939682751217700) (lf 1116994424628740264) (lf 1116994424628740264)) (lf 7315693605) (lf 3391821)) (node (node (lf 1351843) (lf 1080976073640771660) (lf 1351843) (lf 1351843)) (node (lf 128107668971721) (lf 127554355527716) (lf 128107668971721) (lf 128107668971721)) (lf 16846250155) (lf 105564391890984)) (node (node (lf 1400875) (lf 6789032397843495747592) (lf 1400875) (lf 1400875)) (node (lf 132505178595533) (lf 1044938479991849016) (lf 132505178595533) (lf 132505178595533)) (lf 132507124990160) (lf 1008918479804039244))) (node (node (node (lf 13355786375) (lf 139654621020280) (lf 13355786375) (lf 13355786375)) (node (lf 101716973740181) (lf 765699907113009166) (lf 101716973740181) (lf 101716973740181)) (lf 794717) (lf 9335178535360133824700)) (node (node (lf 12013756563) (lf 1116992775226589236) (lf 12013756563) (lf 12013756563)) (node (lf 106115490054304) (lf 12617777200) (lf 106115490054304) (lf 106115490054304)) (lf 15638257863) (lf 3490145)) (node (node (lf 8412526040113757855906) (lf 1135043458425127032) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1679437) (lf 828755793683021866) (lf 1679437) (lf 1679437)) (lf 139104396091621) (lf 1116987276527599660)) (node (node (lf 59926672416781) (lf 91268592222216) (lf 59926672416781) (lf 59926672416781)) (node (lf 16174948553) (lf 16376103028) (lf 16174948553) (lf 16174948553)) (lf 16712114419) (lf 1135043458626453624))) (node (node (node (lf 2885787659) (lf 1144013272673321000) (lf 2885787659) (lf 2885787659)) (node (lf 134702322458773) (lf 9002749779680795328532) (lf 134702322458773) (lf 134702322458773)) (lf 1843297) (lf 3293453)) (node (node (lf 12282159239) (lf 9298086853637220974644) (lf 12282159239) (lf 12282159239)) (node (lf 112713432342661) (lf 15839002732) (lf 112713432342661) (lf 112713432342661)) (lf 108807456308923179341512744) (lf 3277173)) (node (node (lf 57727112241189) (lf 1144050659827318880) (lf 57727112241189) (lf 57727112241189)) (node (lf 8707854109071898132676) (lf 1062952877561839658) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1957999) (lf 13087801526)) (node (node (lf 1062952877763625100) (lf 12617580552) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 974931) (lf 17114800375) (lf 927836091842150444)))) (node (node (node (node (lf 1335435) (lf 131953610440816) (lf 1335435) (lf 1335435)) (node (lf 1369155862660481064) (lf 8707601870102859120652) (lf 1369155862660481064) (lf 1369155862660481064)) (lf 8120901705) (lf 136905641238713)) (node (node (lf 918828891447050372) (lf 1135007173199233068) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 101717107974313) (lf 7674674278363839266836) (lf 101717107974313) (lf 101717107974313)) (lf 1892515) (lf 3424565)) (node (node (lf 999887088878043278) (lf 139653010604128) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 57729796874249) (lf 97867541135396) (lf 57729796874249) (lf 57729796874249)) (lf 9150634525732254580904) (lf 12215148702)) (node (node (lf 101716168335497) (lf 122608164356138) (lf 101716168335497) (lf 101716168335497)) (node (lf 53331750412365) (lf 1071984262045827120) (lf 53331750412365) (lf 53331750412365)) (lf 62129722695761) (lf 136352529645688))) (node (node (node (lf 13221568645) (lf 1008918477321011276) (lf 13221568645) (lf 13221568645)) (node (lf 29140480991253) (lf 8707664920497642422284) (lf 29140480991253) (lf 29140480991253)) (lf 2056413) (lf 1711436586065756252)) (node (node (lf 14027071629) (lf 9150593961442522431532) (lf 14027071629) (lf 14027071629)) (node (lf 1007667) (lf 11141382182) (lf 1007667) (lf 1007667)) (lf 15638241445) (lf 3457359)) (node (node (lf 1351717) (lf 1008919579114340430) (lf 1351717) (lf 1351717)) (node (lf 8560226109437932765320) (lf 846770199574429734) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 68727060930637) (lf 1008898686447255592)) (node (node (lf 1053936882281627786) (lf 828750301493657608) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 14027448521) (lf 127555697705016) (lf 14027448521) (lf 14027448521)) (lf 16577896691) (lf 139651668533324))) (node (node (node (lf 7305658333200028598407) (lf 864785697729773608) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 99517816152213) (lf 103363622862862) (lf 99517816152213) (lf 99517816152213)) (lf 1843421) (lf 140204511707358)) (node (node (lf 172037) (lf 1008911881727639604) (lf 172037) (lf 172037)) (node (lf 106115490054304) (lf 11946688562) (lf 106115490054304) (lf 106115490054304)) (lf 16040911015) (lf 3309923)) (node (node (lf 10847144904496058220550) (lf 1144052857239994440) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 59928551661581) (lf 1098971775351783466) (lf 59928551661581) (lf 59928551661581)) (lf 139104396091565) (lf 100067639058484)) (node (node (lf 95119232770189) (lf 828737101985349640) (lf 95119232770189) (lf 95119232770189)) (node (lf 679955) (lf 130855843250256) (lf 679955) (lf 679955)) (lf 16980582645) (lf 100066833711144))) (node (node (node (lf 11476770955) (lf 1008911880922333224) (lf 11476770955) (lf 11476770955)) (node (lf 9002857884217955877012) (lf 6789167512429386874900) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1585320401457315920) (lf 3473689)) (node (node (lf 3825393673) (lf 9150666023434607001652) (lf 3825393673) (lf 3825393673)) (node (lf 13758931077) (lf 846768000416923684) (lf 13758931077) (lf 13758931077)) (lf 132506789404841) (lf 3424633)) (node (node (lf 31338833174537) (lf 1144052860461219960) (lf 31338833174537) (lf 31338833174537)) (node (lf 8707854107422429315212) (lf 9003074050948594499626) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 140203907735783) (lf 113262785380430)) (node (node (lf 7449485355) (lf 6272559594774731063308) (lf 7449485355) (lf 7449485355)) (lf 974871) (lf 16577880247) (lf 1135001674701570092))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 918833290633904180) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 909361) (lf 9002677717688710758412) (lf 909361) (lf 909361)) (lf 1777815) (lf 66528440393833)) (node (node (lf 11476885643) (lf 9150593959243499175976) (lf 11476885643) (lf 11476885643)) (node (lf 828762948696850582) (lf 801722100888240148) (lf 828762948696850582) (lf 828762948696850582)) (lf 1013431976446263456) (lf 3490077)) (node (node (lf 1261056277933637640) (lf 112163072426060) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 13893181639) (lf 846770199440212004) (lf 13893181639) (lf 13893181639)) (lf 132506789388489) (lf 3219847)) (node (node (lf 57727649128485) (lf 122606956314666) (lf 57727649128485) (lf 57727649128485)) (node (lf 100949364644900102929465358) (lf 1044936275599491120) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1144046262788374758) (lf 138551552819324))) (node (node (node (lf 872488965) (lf 112163072229452) (lf 872488965) (lf 872488965)) (node (lf 133602810945683) (lf 846770197829599244) (lf 133602810945683) (lf 133602810945683)) (lf 2040025) (lf 9187586568371679461560)) (node (node (lf 13892706439) (lf 1008911881190768684) (lf 13892706439) (lf 13892706439)) (node (lf 106115288703145) (lf 12617678868) (lf 106115288703145) (lf 106115288703145)) (lf 1990819) (lf 3227973)) (node (node (lf 123708011454623) (lf 927851487286640712) (lf 123708011454623) (lf 123708011454623)) (node (lf 99135754527527676485861384) (lf 882808892064038948) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 16040960235) (lf 123156242350176)) (node (node (lf 128104447385737) (lf 936849883133509688) (lf 128104447385737) (lf 128104447385737)) (node (lf 53331750395977) (lf 8707691962986127622194) (lf 53331750395977) (lf 53331750395977)) (lf 13577312605488242360368) (lf 918844288233209928))) (node (node (node (lf 13221666949) (lf 1080987066475348064) (lf 13221666949) (lf 13221666949)) (node (lf 64325255864341) (lf 12617613324) (lf 64325255864341) (lf 64325255864341)) (lf 2056395) (lf 139104664527069)) (node (node (lf 114359947870344) (lf 1144050656337657900) (lf 114359947870344) (lf 114359947870344)) (node (lf 139100905971885) (lf 882798996190953514) (lf 139100905971885) (lf 139100905971885)) (lf 16443547813) (lf 3391835)) (node (node (lf 95119098552453) (lf 1080987068757049440) (lf 95119098552453) (lf 95119098552453)) (node (lf 5302231115) (lf 1044926379994775590) (lf 5302231115) (lf 5302231115)) (lf 110016382146554406048989228) (lf 105564660326444)) (node (node (lf 26941055131661) (lf 738665108900970504) (lf 26941055131661) (lf 26941055131661)) (node (lf 132505178579145) (lf 1044949475376562256) (lf 132505178579145) (lf 132505178579145)) (lf 1126035163149394098) (lf 1080987068958376032))) (node (node (node (lf 9740205152082650513412) (lf 8855211866882985787432) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 134702859493557) (lf 765699907515662356) (lf 134702859493557) (lf 134702859493557)) (lf 16980353229) (lf 3293443)) (node (node (lf 1237015) (lf 1144024268595068980) (lf 1237015) (lf 1237015)) (node (lf 1630403) (lf 1540256) (lf 1630403) (lf 1630403)) (lf 66528037642343) (lf 3309933)) (node (node (lf 1035920284480454790) (lf 1144046260438564940) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 130305886871693) (lf 97867943788586) (lf 130305886871693) (lf 130305886871693)) (lf 139104127393965) (lf 927848737702264884)) (node (node (lf 130304812884133) (lf 9127198728) (lf 130304812884133) (lf 130304812884133)) (lf 134155184308372) (lf 16980549861) (lf 1116985077168799784)))) (node (node (node (node (lf 1335429) (lf 1116991674238566452) (lf 1335429) (lf 1335429)) (node (lf 352271) (lf 87970325856268) (lf 352271) (lf 352271)) (lf 2023623) (lf 13872496543863466164312)) (node (node (lf 5167751181) (lf 864790096044785708) (lf 5167751181) (lf 5167751181)) (node (lf 1107986675685179542) (lf 1098959680723877908) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 1925349) (lf 3457325)) (node (node (lf 86871821664394) (lf 136352328237176) (lf 86871821664394) (lf 86871821664394)) (node (lf 8486430125394151096454) (lf 103365099257892) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 136905372803273) (lf 3473789)) (node (node (lf 31339370061833) (lf 122609506451536) (lf 31339370061833) (lf 31339370061833)) (node (lf 8781650092566125297862) (lf 114361826410544) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1144045712696983758) (lf 112163273834572))) (node (node (node (lf 1409392645) (lf 136352328040568) (lf 1409392645) (lf 1409392645)) (node (lf 8929043885775664726162) (lf 801717702841729036) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 1007709) (lf 1024123)) (node (node (lf 10805698701) (lf 139650863038508) (lf 10805698701) (lf 10805698701)) (node (lf 864792845495992488) (lf 90170691289124) (lf 864792845495992488) (lf 864792845495992488)) (lf 7047258149) (lf 3424585)) (node (node (lf 319523) (lf 1135017070146060360) (lf 319523) (lf 319523)) (node (lf 128106595147913) (lf 1098981674178215972) (lf 128106595147913) (lf 128106595147913)) (lf 16846282987) (lf 17047249054)) (node (node (lf 1044928033423917192) (lf 13154017348) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 12396716473473078755400) (lf 1098981675117740082) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 132507057856721) (lf 139651400097864))) (node (node (node (lf 9597689991) (lf 1117024659587399792) (lf 9597689991) (lf 9597689991)) (node (lf 11363716797751741415444) (lf 130851279847436) (lf 11363716797751741415444) (lf 11363716797751741415444)) (lf 1810525) (lf 1139548161054703804)) (node (node (lf 10403094675) (lf 918834391621926964) (lf 10403094675) (lf 10403094675)) (node (lf 138551150149804) (lf 1071950180540858410) (lf 138551150149804) (lf 138551150149804)) (lf 7047274535) (lf 3408225)) (node (node (lf 99517413499013) (lf 1117024661869101168) (lf 99517413499013) (lf 99517413499013)) (node (lf 15772278987) (lf 127554489745446) (lf 15772278987) (lf 15772278987)) (lf 139104127639757) (lf 927848737165393964)) (node (node (lf 59926403964941) (lf 747672308155727880) (lf 59926403964941) (lf 59926403964941)) (node (lf 16174948557) (lf 15570796648) (lf 16174948557) (lf 16174948557)) (lf 68727597867061) (lf 139653010710624))) (node (node (node (lf 13490266249) (lf 864790095776350248) (lf 13490266249) (lf 13490266249)) (node (lf 103915996881045) (lf 6567779561946705330196) (lf 103915996881045) (lf 103915996881045)) (lf 1827023) (lf 3293449)) (node (node (lf 12282159251) (lf 9298077846437966217268) (lf 12282159251) (lf 12282159251)) (node (lf 11953940559313576148996) (lf 1062977066146562152) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 66528037642281) (lf 3457393)) (node (node (lf 26940786663461) (lf 9150666047623862812768) (lf 26940786663461) (lf 26940786663461)) (node (lf 121509793800333) (lf 882808892466692138) (lf 121509793800333) (lf 121509793800333)) (lf 9298240007368015970476) (lf 139650057658420)) (node (node (lf 1062944631225090188) (lf 882808890184990728) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 974937) (lf 9298276040563618513076) (lf 105564660285484)))) (node (node (node (node (lf 1335431) (lf 109963377885256) (lf 1335431) (lf 1335431)) (node (lf 7583703085) (lf 738667307924226060) (lf 7583703085) (lf 7583703085)) (lf 6510288969) (lf 13872496543862660726840)) (node (node (lf 11610988677) (lf 1008906383632629804) (lf 11610988677) (lf 11610988677)) (node (lf 8120639541) (lf 8707664924895688933396) (lf 8120639541) (lf 8120639541)) (lf 1925351) (lf 3162419)) (node (node (lf 156136825323532) (lf 1080987068085960800) (lf 156136825323532) (lf 156136825323532)) (node (lf 57729796874309) (lf 6789203550022498926628) (lf 57729796874309) (lf 57729796874309)) (lf 9150666052579048063176) (lf 13087801379)) (node (node (lf 101716168335525) (lf 122608164306980) (lf 101716168335525) (lf 101716168335525)) (node (lf 8781650092016033906830) (lf 1540144) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 62129856946225) (lf 131954281570416))) (node (node (node (lf 9463472261) (lf 1080973872335814728) (lf 9463472261) (lf 9463472261)) (node (lf 31339638579237) (lf 1098955282677366796) (lf 31339638579237) (lf 31339638579237)) (lf 12765696389844770111562) (lf 17114816755)) (node (node (lf 14027071631) (lf 1144026467081486380) (lf 14027071631) (lf 14027071631)) (node (lf 1116998273120780456) (lf 11007164452) (lf 1116998273120780456) (lf 1116998273120780456)) (lf 15906709733) (lf 3359055)) (node (node (lf 1368227) (lf 1117004870659801164) (lf 1368227) (lf 1368227)) (node (lf 128107132035209) (lf 129753378816036) (lf 128107132035209) (lf 128107132035209)) (lf 15772246187) (lf 107215269986344)) (node (node (lf 368683) (lf 76974940848136) (lf 368683) (lf 368683)) (node (lf 14027448525) (lf 12617973816) (lf 14027448525) (lf 14027448525)) (lf 132507124957392) (lf 1080976073842098252))) (node (node (node (lf 11208351879) (lf 139654889455740) (lf 11208351879) (lf 11208351879)) (node (lf 103915996995749) (lf 6272631653468280750094) (lf 103915996995749) (lf 103915996995749)) (lf 8389369933) (lf 1139544861982818492)) (node (node (lf 801725406134829203) (lf 1135007173736103988) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 12953551032) (lf 129753110380592) (lf 12953551032) (lf 12953551032)) (lf 15638257831) (lf 3514795)) (node (node (lf 8412490009117514285188) (lf 139654621298808) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 59928551710733) (lf 103365501911082) (lf 59928551710733) (lf 59928551710733)) (lf 132507057823949) (lf 1116999921515298860)) (node (node (lf 59926403915789) (lf 765686706665242632) (lf 59926403915789) (lf 59926403915789)) (node (lf 16175079633) (lf 129755526299716) (lf 16175079633) (lf 16175079633)) (lf 136905641320629) (lf 139654621323384))) (node (node (node (lf 5033271307) (lf 105565331456040) (lf 5033271307) (lf 5033271307)) (node (lf 6936804533563976614036) (lf 90169885884436) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 12986944728738600517712) (lf 3326221)) (node (node (lf 819742003734659206) (lf 1144027567130001460) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 15369576645) (lf 16375873652) (lf 15369576645) (lf 15369576645)) (lf 108807751488355205487591464) (lf 3342709)) (node (node (lf 31339370061863) (lf 1144052858850607200) (lf 31339370061863) (lf 31339370061863)) (node (lf 8117504253868195217548) (lf 1071960076816597034) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 7584211023) (lf 109963377926216)) (node (node (lf 3288686631) (lf 114358336749576) (lf 3288686631) (lf 3288686631)) (lf 679959) (lf 16712130791) (lf 1008900885134966828)))) (node (node (node (node (lf 1597579) (lf 136351656951928) (lf 1597579) (lf 1597579)) (node (lf 1466419) (lf 90169349013516) (lf 1466419) (lf 1466419)) (lf 729161) (lf 136904835801273)) (node (node (lf 1171471) (lf 139650191949868) (lf 1171471) (lf 1171471)) (node (lf 136901614297269) (lf 8707691946493453205524) (lf 136901614297269) (lf 136901614297269)) (lf 1990891) (lf 3359035)) (node (node (lf 999887088878010510) (lf 1135039059707527280) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 99135754527527676485877828) (lf 8560118002699601379364) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 9150666052579047833768) (lf 13087719582)) (node (node (lf 128105521160359) (lf 14966669354) (lf 128105521160359) (lf 128105521160359)) (node (lf 62127843434573) (lf 15570108464) (lf 62127843434573) (lf 62127843434573)) (lf 62129722695729) (lf 138551351337084))) (node (node (node (lf 10000375941) (lf 1117004868378099788) (lf 10000375941) (lf 10000375941)) (node (lf 64324987412517) (lf 97865930522636) (lf 64324987412517) (lf 64324987412517)) (lf 1810587) (lf 1711436586065690716)) (node (node (lf 14027071625) (lf 9298167914032467279916) (lf 14027071625) (lf 14027071625)) (node (lf 172631513251882) (lf 93469226172458) (lf 172631513251882) (lf 172631513251882)) (lf 16443613413) (lf 3490127)) (node (node (lf 29140078370853) (lf 1080977173152399438) (lf 29140078370853) (lf 29140078370853)) (node (lf 8560262138234951729288) (lf 93469628776486) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 68727060930605) (lf 1135014319756378152)) (node (node (lf 1053936882281627786) (lf 936836692550746120) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 132506252353743) (lf 129754720993336) (lf 132506252353743) (lf 132506252353743)) (lf 16846332147) (lf 1008919579315667022))) (node (node (node (lf 1122313) (lf 7379472340983537303592) (lf 1122313) (lf 1122313)) (node (lf 134702322573477) (lf 9529851918) (lf 134702322573477) (lf 134702322573477)) (lf 15101305037) (lf 140204243271902)) (node (node (lf 434197) (lf 1080969475765698612) (lf 434197) (lf 434197)) (node (lf 1597507) (lf 103366442352696) (lf 1597507) (lf 1597507)) (lf 16577781927) (lf 3178857)) (node (node (lf 100616656707719) (lf 8855446073854818779212) (lf 100616656707719) (lf 100616656707719)) (node (lf 100344827939109294114947140) (lf 11408900138) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 132507057627309) (lf 107214598996020)) (node (node (lf 130303739125925) (lf 103363220209672) (lf 130303739125925) (lf 130303739125925)) (node (lf 16443449493) (lf 129757942218856) (lf 16443449493) (lf 16443449493)) (lf 139104933028021) (lf 105564391850024))) (node (node (node (lf 13624254603) (lf 1080969474960392232) (lf 13624254603) (lf 13624254603)) (node (lf 9002857885867424645268) (lf 846770198366470164) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1013431976714764496) (lf 3490073)) (node (node (lf 3825377289) (lf 1144046258827952180) (lf 3825377289) (lf 3825377289)) (node (lf 15369543813) (lf 8560036937906308562980) (lf 15369543813) (lf 15369543813)) (lf 136904835915977) (lf 3449251)) (node (node (lf 57728185999399) (lf 1004392885984198664) (lf 57728185999399) (lf 57728185999399)) (node (lf 8707854109071898083468) (lf 129753781469226) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 132507192058063) (lf 123157517459552)) (node (node (lf 401447) (lf 666609713886167052) (lf 401447) (lf 401447)) (lf 103367511432038938879508502) (lf 17114783975) (lf 139649520746540))))) (node (node (node (node (node (lf 1106053) (lf 927840489888661556) (lf 1106053) (lf 1106053)) (node (lf 7449485327) (lf 81373255860236) (lf 7449485327) (lf 7449485327)) (lf 1827015) (lf 66528440393785)) (node (node (lf 13624500363) (lf 1144037461929492520) (lf 13624500363) (lf 13624500363)) (node (lf 1107986675685277862) (lf 828743699055116308) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 843877) (lf 3522845)) (node (node (lf 1261056277933621256) (lf 113262584053838) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 15503794375) (lf 8707628904894762926116) (lf 15503794375) (lf 15503794375)) (lf 132506789388457) (lf 3375485)) (node (node (lf 31338833158153) (lf 14966587440) (lf 31338833158153) (lf 31338833158153)) (node (lf 100949364644900102929432590) (lf 1062950674377408560) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1080995317913796814) (lf 109964049014856))) (node (node (node (lf 1409359877) (lf 113262583857230) (lf 1409359877) (lf 1409359877)) (node (lf 133602945163411) (lf 8707628891700623392780) (lf 133602945163411) (lf 133602945163411)) (lf 15101272265) (lf 1121531562716496056)) (node (node (lf 13892837519) (lf 1080969475228827692) (lf 13892837519) (lf 13892837519)) (node (lf 136902151184565) (lf 9003074038853966594068) (lf 136902151184565) (lf 136902151184565)) (lf 8929278100447367282850) (lf 3260741)) (node (node (lf 15101075617) (lf 1008916280579457096) (lf 15101075617) (lf 15101075617)) (node (lf 114912455614661) (lf 936852087592583204) (lf 114912455614661) (lf 114912455614661)) (lf 16846266603) (lf 123158389833824)) (node (node (lf 128105521160329) (lf 114361826435152) (lf 128105521160329) (lf 128105521160329)) (node (lf 62127843418185) (lf 9002839868166017318962) (lf 62127843418185) (lf 62127843418185)) (lf 132507192107241) (lf 927851487487967304))) (node (node (node (lf 13221798021) (lf 1117015863494377568) (lf 13221798021) (lf 13221798021)) (node (lf 64324987297813) (lf 107761535320076) (lf 64324987297813) (lf 64324987297813)) (lf 1663131) (lf 139104664527037)) (node (node (lf 114359947853960) (lf 1144052855360946220) (lf 114359947853960) (lf 114359947853960)) (node (lf 105565801316524) (lf 936842191719497770) (lf 105565801316524) (lf 105565801316524)) (lf 15369543845) (lf 3490139)) (node (node (lf 125905692598437) (lf 1117015865776078944) (lf 125905692598437) (lf 125905692598437)) (node (lf 13893214411) (lf 11140464678) (lf 13893214411) (lf 13893214411)) (lf 139104396091627) (lf 105564659540012)) (node (node (lf 59926672416811) (lf 846766899026231304) (lf 59926672416811) (lf 59926672416811)) (node (lf 14027432137) (lf 1071971073140834384) (lf 14027432137) (lf 14027432137)) (lf 2007157) (lf 1117015865977405536))) (node (node (node (lf 11342520455) (lf 9150359772062875484200) (lf 11342520455) (lf 11342520455)) (node (lf 101716973625493) (lf 936836693356052500) (lf 101716973625493) (lf 101716973625493)) (lf 794719) (lf 3350935)) (node (node (lf 188435) (lf 7600977391653600460852) (lf 188435) (lf 188435)) (node (lf 1663171) (lf 1044949473497514064) (lf 1663171) (lf 1663171)) (lf 66527500755017) (lf 3342701)) (node (node (lf 8486322021408760414342) (lf 1144052857508429900) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 130306155323589) (lf 8707691958588081111082) (lf 130306155323589) (lf 130306155323589)) (lf 9298240007368016167116) (lf 1008905283517022260)) (node (node (lf 130303739076749) (lf 846777894142672904) (lf 130303739076749) (lf 130303739076749)) (lf 134154915709076) (lf 139104664461493) (lf 1134999475678314536)))) (node (node (node (node (lf 1597573) (lf 1135006072748081204) (lf 1597573) (lf 1597573)) (node (lf 909355) (lf 1062937482385784844) (lf 909355) (lf 909355)) (lf 1630359) (lf 13872496543863466164280)) (node (node (lf 9887797121270128132100) (lf 9297969755648862617644) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1107986125593821334) (lf 9932505108) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 1990885) (lf 3211569)) (node (node (lf 156136825323532) (lf 138551351492732) (lf 156136825323532) (lf 156136825323532)) (node (lf 1646665) (lf 1044925280483147812) (lf 1646665) (lf 1646665)) (lf 136905372803241) (lf 3506557)) (node (node (lf 57728186064937) (lf 1310803) (lf 57728186064937) (lf 57728186064937)) (node (lf 8191291231262545068174) (lf 127555966140464) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1974385) (lf 113262785462350))) (node (node (node (lf 4630618117) (lf 138551351296124) (lf 4630618117) (lf 4630618117)) (node (lf 1089970077883973778) (lf 828739301008605196) (lf 1089970077883973778) (lf 1089970077883973778)) (lf 680011) (lf 17114833147)) (node (node (lf 14026924173) (lf 1144024268058198060) (lf 14026924173) (lf 14026924173)) (node (lf 9150449853405433594024) (lf 103365100175396) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 7852630117) (lf 3457353)) (node (node (lf 352291) (lf 139651400073288) (lf 352291) (lf 352291)) (node (lf 128107132035269) (lf 12617809956) (lf 128107132035269) (lf 128107132035269)) (lf 16040943819) (lf 774711505823563816)) (node (node (lf 1044936279962468488) (lf 15838576723) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 114912858317001) (lf 12617924658) (lf 114912858317001) (lf 114912858317001)) (lf 132507124990184) (lf 927853686511222860))) (node (node (node (lf 10134560903) (lf 1135039058096914544) (lf 10134560903) (lf 10134560903)) (node (lf 103916265447603) (lf 134149814779916) (lf 103916265447603) (lf 103916265447603)) (lf 6510321741) (lf 1139548161054572732)) (node (node (lf 12013707411) (lf 1008906384169500724) (lf 12013707411) (lf 12013707411)) (node (lf 1135012671898681516) (lf 1098971778305130538) (lf 1135012671898681516) (lf 1135012671898681516)) (lf 16040927463) (lf 3440993)) (node (node (lf 125906229502117) (lf 1135039060378615920) (lf 125906229502117) (lf 125906229502117)) (node (lf 13893197963) (lf 129753513033766) (lf 13893197963) (lf 13893197963)) (lf 139104127639725) (lf 1008900885470511148)) (node (node (lf 26941055082509) (lf 6789149491433807593480) (lf 26941055082509) (lf 26941055082509)) (node (lf 132506252353737) (lf 15839232108) (lf 132506252353737) (lf 132506252353737)) (lf 13724918087124272316468) (lf 1135039060579942512))) (node (node (node (lf 900812293645844612) (lf 7527082322370501181480) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 134702859460773) (lf 6789140490831622602772) (lf 134702859460773) (lf 134702859460773)) (lf 2089183) (lf 3195149)) (node (node (lf 10671546503) (lf 1144026467618357300) (lf 10671546503) (lf 10671546503)) (node (lf 11953940561512599404548) (lf 1071984265401319528) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 62129453998121) (lf 3482023)) (node (node (lf 31338833174565) (lf 9298240000213807661152) (lf 31338833174565) (lf 31338833174565)) (node (lf 130305886822541) (lf 936852087995236394) (lf 130305886822541) (lf 130305886822541)) (lf 9298226494919463764140) (lf 139651064430644)) (node (node (lf 1062952877763674252) (lf 936852085713534984) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 729111) (lf 2023543) (lf 900814494077878316)))) (node (node (node (node (lf 1597575) (lf 112162401140812) (lf 1597575) (lf 1597575)) (node (lf 7583703081) (lf 6789140486433576091660) (lf 7583703081) (lf 7583703081)) (lf 8120967257) (lf 13872496542763149099064)) (node (node (lf 13758472325) (lf 1080963977670688812) (lf 13758472325) (lf 13758472325)) (node (lf 8120639529) (lf 9002812830075578630164) (lf 8120639529) (lf 8120639529)) (lf 1990887) (lf 3309875)) (node (node (lf 8191075032088930599054) (lf 1117015865104990304) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 44535120437257) (lf 846774597486788644) (lf 44535120437257) (lf 44535120437257)) (lf 9150666052579048063144) (lf 94568940027948)) (node (node (lf 92919941079177) (lf 14966620196) (lf 92919941079177) (lf 92919941079177)) (node (lf 1712209) (lf 936856480001851440) (lf 1712209) (lf 1712209)) (lf 62129856913457) (lf 131954483134576))) (node (node (node (lf 10000343173) (lf 1117002669354844232) (lf 10000343173) (lf 10000343173)) (node (lf 31339638579221) (lf 9395634188) (lf 31339638579221) (lf 31339638579221)) (lf 1827037) (lf 17114816747)) (node (node (lf 10805682313) (lf 1144027566593130540) (lf 10805682313) (lf 10805682313)) (node (lf 1116998273120764072) (lf 765703206855852070) (lf 1116998273120764072) (lf 1116998273120764072)) (lf 16443580645) (lf 3408207)) (node (node (lf 1400995) (lf 1135019269169315916) (lf 1400995) (lf 1400995)) (node (lf 8560262142083443769540) (lf 130852890460196) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1941613) (lf 918841537642201128)) (node (node (lf 94569476931722) (lf 6789041405042750504968) (lf 94569476931722) (lf 94569476931722)) (node (lf 123709085573321) (lf 8707800052675719594040) (lf 123709085573321) (lf 123709085573321)) (lf 132506990739664) (lf 1117004870861127756))) (node (node (node (lf 11208417415) (lf 6641602578033813061672) (lf 11208417415) (lf 11208417415)) (node (lf 103915996995733) (lf 738668407435853838) (lf 103915996995733) (lf 103915996995733)) (lf 761933) (lf 1148555360443678942)) (node (node (lf 1220629) (lf 139650192015412) (lf 1220629) (lf 1220629)) (node (lf 12953551008) (lf 1310768) (lf 12953551008) (lf 12953551008)) (lf 16577847527) (lf 3162467)) (node (node (lf 8412526037914533249156) (lf 139654889734268) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 44535388872717) (lf 936842186350526506) (lf 44535388872717) (lf 44535388872717)) (lf 132507057823917) (lf 139649520787500)) (node (node (lf 11068532859376786292748) (lf 846770197561163784) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 8855446076609906966728) (lf 8781695128555888640080) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 16980549875) (lf 774711505488019496))) (node (node (node (lf 9597722763) (lf 1008906383364194344) (lf 9597722763) (lf 9597722763)) (node (lf 9002857885867424759956) (lf 765693303735009300) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 12986944728738600517712) (lf 3408153)) (node (node (lf 1543675913) (lf 8855446060660679245876) (lf 1543675913) (lf 1543675913)) (node (lf 13490495621) (lf 747687701318516772) (lf 13490495621) (lf 13490495621)) (lf 108807751488355205353373736) (lf 3252619)) (node (node (lf 26940786663433) (lf 1144050660901060720) (lf 26940786663433) (lf 26940786663433)) (node (lf 8707800064226900869260) (lf 12617859114) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 140203907735787) (lf 112162401181772)) (node (node (lf 401451) (lf 127552476479496) (lf 401451) (lf 401451)) (lf 974919) (lf 16712130743) (lf 1080958479173025836)))) (node (node (node (node (lf 1335443) (lf 138550680207484) (lf 1335443) (lf 1335443)) (node (lf 11289920812058490978322) (lf 765688905688498188) (lf 11289920812058490978322) (lf 11289920812058490978322)) (lf 991321) (lf 1121531563521933528)) (node (node (lf 10671480971) (lf 900825490133680172) (lf 10671480971) (lf 10671480971)) (node (lf 106115288719529) (lf 9002839851673342902292) (lf 106115288719529) (lf 106115288719529)) (lf 1925315) (lf 3547567)) (node (node (lf 999886538786652302) (lf 139654084345968) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 99135164195684672269221896) (lf 8707691955289546227748) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 9150666052578913616040) (lf 12886237342)) (node (node (lf 128104447402121) (lf 122607894986800) (lf 128104447402121) (lf 128104447402121)) (node (lf 53331750412361) (lf 15838576688) (lf 53331750412361) (lf 53331750412361)) (lf 62129722499121) (lf 138551552901244))) (node (node (node (lf 11074117765) (lf 1135019266887614540) (lf 11074117765) (lf 11074117765)) (node (lf 64324987412501) (lf 8707691942095406694412) (lf 64324987412501) (lf 64324987412501)) (lf 1827019) (lf 1711436585663037532)) (node (node (lf 87970460827784) (lf 1144037462197927980) (lf 87970460827784) (lf 87970460827784)) (node (lf 106115557138605) (lf 801734202898137130) (lf 106115557138605) (lf 106115557138605)) (lf 15906676933) (lf 3211601)) (node (node (lf 55528894341157) (lf 1117005970171428942) (lf 55528894341157) (lf 55528894341157)) (node (lf 8560262142083443769480) (lf 801731996492890150) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 62129722466349) (lf 810742501865848876)) (node (node (lf 128654337392778) (lf 1062937482117349384) (lf 128654337392778) (lf 128654337392778)) (node (lf 15101206735) (lf 936856487249707076) (lf 15101206735) (lf 15101206735)) (lf 16443662515) (lf 1117005970372755534))) (node (node (node (lf 4899020807) (lf 7527046293573482151976) (lf 4899020807) (lf 4899020807)) (node (lf 134702322573461) (lf 7674674275065304383502) (lf 134702322573461) (lf 134702322573461)) (lf 16980386013) (lf 3187075)) (node (node (lf 12147925139) (lf 1116998272784728116) (lf 12147925139) (lf 12147925139)) (node (lf 565315) (lf 1062950677867495480) (lf 565315) (lf 565315)) (lf 15503777959) (lf 3211625)) (node (node (lf 127005875314855) (lf 9150593979034708475980) (lf 127005875314855) (lf 127005875314855)) (node (lf 100344237589254090412032012) (lf 6789203553321033809962) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 139104127590605) (lf 105565197197364)) (node (node (lf 130304812884139) (lf 936823494652854280) (lf 130304812884139) (lf 130304812884139)) (node (lf 16443285653) (lf 134156257230956) (lf 16443285653) (lf 16443285653)) (lf 16712114405) (lf 900812295054622760))) (node (node (node (lf 10403045515) (lf 1116998271979421736) (lf 10403045515) (lf 10403045515)) (node (lf 101717107957927) (lf 8707628896098669903892) (lf 101717107957927) (lf 101717107957927)) (lf 8302034753247350751392) (lf 3375389)) (node (node (lf 1261038683465875464) (lf 9298276004821570879540) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 8412634141899923931268) (lf 91270471270436) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 136904835915945) (lf 3473785)) (node (node (lf 57727112241161) (lf 122604673695752) (lf 57727112241161) (lf 57727112241161)) (node (lf 1695823) (lf 134151828045866) (lf 1695823) (lf 1695823)) (lf 140203907735759) (lf 123158390030432)) (node (node (lf 3288653839) (lf 6567707499954620760076) (lf 3288653839) (lf 3288653839)) (lf 1827033) (lf 17114783927) (lf 100067639017524))))) (node (node (node (node (node (lf 1138821) (lf 1008905283181477940) (lf 1138821) (lf 1138821)) (node (lf 352295) (lf 738678309214519308) (lf 352295) (lf 352295)) (lf 2023647) (lf 66528440295481)) (node (node (lf 1155085) (lf 1144052855092510760) (lf 1155085) (lf 1155085)) (node (lf 1107986675685277846) (lf 103364025516052) (lf 1107986675685277846) (lf 1107986675685277846)) (lf 106994141370981130044981282) (lf 3195173)) (node (node (lf 10671579283) (lf 123158188703840) (lf 10671579283) (lf 10671579283)) (node (lf 15503843527) (lf 93469494558756) (lf 15503843527) (lf 15503843527)) (lf 136904835899593) (lf 3391869)) (node (node (lf 57728185999397) (lf 101165807853624) (lf 57728185999397) (lf 57728185999397)) (node (lf 131405666967751) (lf 12348489776) (lf 131405666967751) (lf 131405666967751)) (lf 1144046262788374734) (lf 109964250579016))) (node (node (node (lf 2483101701) (lf 123158188507232) (lf 2483101701) (lf 2483101701)) (node (lf 819754100241744018) (lf 9002776796880513089548) (lf 819754100241744018) (lf 819754100241744018)) (lf 16711950553) (lf 1121530463204868280)) (node (node (lf 927828394254614662) (lf 1116998272247857196) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 136901614280873) (lf 129752305074196) (lf 136901614280873) (lf 136901614280873)) (lf 7315726437) (lf 3293509)) (node (node (lf 123158188531870) (lf 1080973874617516104) (lf 123158188531870) (lf 123158188531870)) (node (lf 128106595147973) (lf 1044938478649671716) (lf 128106595147973) (lf 128106595147973)) (lf 15906726091) (lf 136350381883512)) (node (node (lf 828755251310133384) (lf 1540179) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 62128917192781) (lf 101167015591986) (lf 62128917192781) (lf 62128917192781)) (lf 132507192107217) (lf 1008916280780783688))) (node (node (node (lf 1006706695) (lf 1135030262003892320) (lf 1006706695) (lf 1006706695)) (node (lf 11363446580124630417428) (lf 127552744914956) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 2056347) (lf 139104127525053)) (node (node (lf 3422724115) (lf 105565331554356) (lf 3422724115) (lf 3422724115)) (node (lf 138551351550132) (lf 1044928582776586282) (lf 138551351550132) (lf 138551351550132)) (lf 9003074085041038983332) (lf 3318163)) (node (node (lf 99517145063557) (lf 1135030264285593696) (lf 99517145063557) (lf 99517145063557)) (node (lf 15772262603) (lf 8560118003799113007142) (lf 15772262603) (lf 15772262603)) (lf 132507057873101) (lf 107215270019116)) (node (node (lf 24741897609229) (lf 8560027915313891016712) (lf 24741897609229) (lf 24741897609229)) (node (lf 132506252353741) (lf 13960183888) (lf 132506252353741) (lf 132506252353741)) (lf 68727597867123) (lf 1135030264486920288))) (node (node (node (lf 11342520453) (lf 9297933724652820332584) (lf 11342520453) (lf 11342520453)) (node (lf 134702591025317) (lf 1062937482922655764) (lf 134702591025317) (lf 134702591025317)) (lf 778319) (lf 3514795)) (node (node (lf 188423) (lf 8855355988668131672116) (lf 188423) (lf 188423)) (node (lf 1613893) (lf 1071971071261786192) (lf 1613893) (lf 1613893)) (lf 66527500738633) (lf 3285391)) (node (node (lf 1035927981061849222) (lf 1144037464479629390) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114912724033677) (lf 9002839863767970807850) (lf 114912724033677) (lf 114912724033677)) (lf 9298240007368016167084) (lf 1008913530995081268)) (node (node (lf 846771849111306380) (lf 8560117987306438590472) (lf 846771849111306380) (lf 846771849111306380)) (lf 134155184144532) (lf 16980549813) (lf 139649252311080)))) (node (node (node (node (lf 1138823) (lf 139650057617460) (lf 1138823) (lf 1138823)) (node (lf 7449436175) (lf 10738565132) (lf 7449436175) (lf 7449436175)) (lf 2023575) (lf 13872496543863466033208)) (node (node (lf 11610988683) (lf 1144013272941756460) (lf 11610988683) (lf 11610988683)) (node (lf 1515577) (lf 6789203541226405904404) (lf 1515577) (lf 1515577)) (lf 1876163) (lf 3244337)) (node (node (lf 19059671060) (lf 17047224502) (lf 19059671060) (lf 19059671060)) (node (lf 40136939708425) (lf 1062939679261065252) (lf 40136939708425) (lf 40136939708425)) (lf 132506789159081) (lf 3539325)) (node (node (lf 57727649128457) (lf 122606552743972) (lf 57727649128457) (lf 57727649128457)) (node (lf 8781650092566125297806) (lf 129754989428784) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 62129856946281) (lf 123158188548192))) (node (node (node (lf 4630683653) (lf 17047224478) (lf 4630683653) (lf 4630683653)) (node (lf 1089971177395601554) (lf 103363488645132) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 1007699) (lf 16980599027)) (node (node (lf 10805698697) (lf 8265060173910305767468) (lf 10805698697) (lf 10805698697)) (node (lf 1116998273120780468) (lf 936838893184614436) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 7315693637) (lf 3490121)) (node (node (lf 417827) (lf 1008918479602712652) (lf 417827) (lf 417827)) (node (lf 128107668906181) (lf 114360215797796) (lf 128107668906181) (lf 128107668906181)) (lf 16040943787) (lf 878296496611885096)) (node (node (lf 1044936279962452104) (lf 6051162634893771505672) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 123709085573325) (lf 129754318340146) (lf 123709085573325) (lf 123709085573325)) (lf 1085498367919587536) (lf 1008918477656555596))) (node (node (node (lf 11208302727) (lf 1135043456143425656) (lf 11208302727) (lf 11208302727)) (node (lf 101716973740197) (lf 846758103335731214) (lf 101716973740197) (lf 101716973740197)) (lf 8389402717) (lf 1139548160517701820)) (node (node (lf 12013723795) (lf 1080963978207559732) (lf 12013723795) (lf 12013723795)) (node (lf 106115557171361) (lf 11409817642) (lf 106115557171361) (lf 106115557171361)) (lf 16577798375) (lf 3473761)) (node (node (lf 6641602578041397330052) (lf 139654084427888) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8634004080183119200394) (lf 801734195516145706) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 130307900154029) (lf 1008913530458210348)) (node (node (lf 59926672416805) (lf 8560036922513145774088) (lf 59926672416805) (lf 59926672416805)) (node (lf 15101206729) (lf 15973449838) (lf 15101206729) (lf 15101206729)) (lf 139104933028083) (lf 139654084452464))) (node (node (node (lf 1006739467) (lf 8264952085320225423400) (lf 1006739467) (lf 1006739467)) (node (lf 134702859460757) (lf 846766899831537684) (lf 134702859460757) (lf 134702859460757)) (lf 1826975) (lf 3244301)) (node (node (lf 12282224791) (lf 8855364995867386429492) (lf 12282224791) (lf 12282224791)) (node (lf 13758963909) (lf 15570567272) (lf 13758963909) (lf 13758963909)) (lf 66527500509225) (lf 3506545)) (node (node (lf 22542605918217) (lf 1144046261780742240) (lf 22542605918217) (lf 22542605918217)) (node (lf 130306960629901) (lf 1044938479052324906) (lf 130306960629901) (lf 130306960629901)) (lf 9298240007367613317292) (lf 12886392995)) (node (node (lf 8707709974640019669132) (lf 1044938476770623496) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 680007) (lf 16712130803) (lf 918828892587393068)))) (node (node (node (node (lf 1204363) (lf 123157517418592) (lf 1204363) (lf 1204363)) (node (lf 62125695672361) (lf 846766899294666764) (lf 62125695672361) (lf 62125695672361)) (lf 794713) (lf 136905775554793)) (node (node (lf 13758734477) (lf 1116992774689718316) (lf 13758734477) (lf 13758734477)) (node (lf 106115288719541) (lf 97866467393556) (lf 106115288719541) (lf 106115288719541)) (lf 1892547) (lf 3326259)) (node (node (lf 999887088878043286) (lf 1135030263614505056) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 57729259970569) (lf 9002812838871671652388) (lf 57729259970569) (lf 57729259970569)) (lf 8855486620552901755048) (lf 98966986539060)) (node (node (lf 128104447402149) (lf 93464058789930) (lf 128104447402149) (lf 128104447402149)) (node (lf 44535523156041) (lf 13959299120) (lf 44535523156041) (lf 44535523156041)) (lf 62129856716849) (lf 136352328081528))) (node (node (node (lf 11074084997) (lf 1135017067864358984) (lf 11074084997) (lf 11074084997)) (node (lf 64325255864371) (lf 6789203536828359393292) (lf 64325255864371) (lf 64325255864371)) (lf 1810635) (lf 2072701)) (node (node (lf 14026907785) (lf 8855446056262632734764) (lf 14026907785) (lf 14026907785)) (node (lf 417835) (lf 1071947981517602854) (lf 417835) (lf 417835)) (lf 15638241477) (lf 3440975)) (node (node (lf 1466531) (lf 139651668508748) (lf 1466531) (lf 1466531)) (node (lf 7969930299079227113608) (lf 6567806593440074252326) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 68726792478797) (lf 927848736896958504)) (node (node (lf 128654404575394) (lf 765699906710355976) (lf 128654404575394) (lf 128654404575394)) (node (lf 132505178595529) (lf 114361557975096) (lf 132505178595529) (lf 132505178595529)) (lf 7852679219) (lf 1135019269370642508))) (node (node (node (lf 13356032135) (lf 819749701456068648) (lf 13356032135) (lf 13356032135)) (node (lf 134702859460787) (lf 846770197963816974) (lf 134702859460787) (lf 134702859460787)) (lf 1024093) (lf 140204511772894)) (node (node (lf 172051) (lf 918839889180065844) (lf 172051) (lf 172051)) (node (lf 12953518240) (lf 828760198708920370) (lf 12953518240) (lf 12953518240)) (lf 16040911047) (lf 3228003)) (node (node (lf 8412526040113556504708) (lf 1144037464076976200) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 59928820162573) (lf 1062942977795948586) (lf 59928820162573) (lf 59928820162573)) (lf 139104396091597) (lf 139651064365100)) (node (node (lf 103915460059301) (lf 8781415865796572561416) (lf 103915460059301) (lf 103915460059301)) (node (lf 680003) (lf 129756331606096) (lf 680003) (lf 680003)) (lf 139104664576181) (lf 810740302507049000))) (node (node (node (lf 10403029131) (lf 900825489865244712) (lf 10403029131) (lf 10403029131)) (node (lf 9002839869819446395028) (lf 6567806583544469602324) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1585320401457348696) (lf 3424537)) (node (node (lf 3825393685) (lf 1144037462734798900) (lf 3825393685) (lf 3825393685)) (node (lf 15369609413) (lf 6789149506826970382372) (lf 15369609413) (lf 15369609413)) (lf 136905372803303) (lf 3408249)) (node (node (lf 57727649128487) (lf 1144052859924349040) (lf 57727649128487) (lf 57727649128487)) (node (lf 8707854109071898132620) (lf 8781695107665167712298) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 132507192090831) (lf 113261912809550)) (node (node (lf 3288686607) (lf 129751499767816) (lf 3288686607) (lf 3288686607)) (lf 581655) (lf 17114783987) (lf 1116987276192055340)))) (node (node (node (node (lf 1597587) (lf 17047142558) (lf 1597587) (lf 1597587)) (node (lf 100617462112403) (lf 6567806579146423091212) (lf 100617462112403) (lf 100617462112403)) (lf 1843417) (lf 1121531563521933496)) (node (node (lf 13892706443) (lf 918839888643194924) (lf 13892706443) (lf 13892706443)) (node (lf 136902151184567) (lf 101165002326036) (lf 136902151184567) (lf 136902151184567)) (lf 1925283) (lf 3178821)) (node (node (lf 12953329823) (lf 139654889652348) (lf 12953329823) (lf 12953329823)) (node (lf 99135754527523827993837576) (lf 9002839860469435924516) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 7449976939) (lf 13087801502)) (node (node (lf 101716168319113) (lf 14966816816) (lf 101716168319113) (lf 101716168319113)) (node (lf 62127843434569) (lf 15972810800) (lf 62127843434569) (lf 62127843434569)) (lf 62129454063665) (lf 17047224483))) (node (node (node (lf 13221601413) (lf 1117005967889727566) (lf 13221601413) (lf 13221601413)) (node (lf 31339638464533) (lf 101164465455116) (lf 31339638464533) (lf 31339638464533)) (lf 2056415) (lf 139105067245805)) (node (node (lf 114358739894408) (lf 9150666019036560490540) (lf 114358739894408) (lf 114358739894408)) (node (lf 139101174472885) (lf 828755800662409258) (lf 139101174472885) (lf 139101174472885)) (lf 15906676901) (lf 3359063)) (node (node (lf 88255274378863047984037892) (lf 1135020368680943694) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8560262142083443753096) (lf 828753594659766310) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 68726792233005) (lf 100067102187564)) (node (node (lf 1417261) (lf 10738532360) (lf 1417261) (lf 1417261)) (node (lf 16174948559) (lf 1044942878306795588) (lf 16174948559) (lf 16174948559)) (lf 16577880243) (lf 1135020368882270286))) (node (node (node (lf 4899020805) (lf 7600833269868454576168) (lf 4899020805) (lf 4899020805)) (node (lf 103916265447589) (lf 12617629710) (lf 103916265447589) (lf 103916265447589)) (lf 1810637) (lf 3227907)) (node (node (lf 12147925125) (lf 1135012671294242868) (lf 12147925125) (lf 12147925125)) (node (lf 614467) (lf 12349341752) (lf 614467) (lf 614467)) (lf 9076870068535266164902) (lf 3228009)) (node (node (lf 819747502366670982) (lf 9298167931624653324364) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 100344827939109294114947084) (lf 8707664936990316838954) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 139104127590573) (lf 107215270084660)) (node (node (lf 130303739125901) (lf 1044909887320358920) (lf 130303739125901) (lf 130303739125901)) (lf 134155184308420) (lf 136905641205941) (lf 1008898686111711272))) (node (node (node (lf 11476787339) (lf 1135012670488936488) (lf 11476787339) (lf 11476787339)) (node (lf 101717107859607) (lf 9002776801278559600660) (lf 101717107859607) (lf 101717107859607)) (lf 1013431976714764448) (lf 3391773)) (node (node (lf 1261056275651919880) (lf 1144052855897817140) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1630279) (lf 765702099828031524) (lf 1630279) (lf 1630279)) (lf 128108608430249) (lf 3506553)) (node (node (lf 31339370061861) (lf 1004403881100640264) (lf 31339370061861) (lf 31339370061861)) (node (lf 100949364644900102929465414) (lf 1062947375842476080) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 140203773485263) (lf 136352529563768)) (node (node (lf 7449485351) (lf 6789068428839538032652) (lf 7449485351) (lf 7449485351)) (lf 1777863) (lf 16577781943) (lf 105565197156404))))))
set_option maxRecDepth 524288 in
private def p21077 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x32e442b85df10ca1cb4397886108ca105442c8855059e21a423685fd1992196c32b88670ae210e4314844f0d7e11dc2e286c90d961c4438486b30d8219fc3838cc70c76100c210810f02220a2c42d80d509b20f9c64782f710ba14e41a983a310c610cc2be83ef06fe217a42ac85710b2177c432886110d23324433844f082a119423b86cb0e121c1c6658855052e18ac33f85fd08da043c35f80d50b8a09ec6058cc307cd336e06f80dd004133662e586be99af13a41904cd5881a102c1434cd388c21942668c27b04fa09e2667c5d5094932e665c8c6588d2107c63242858e121bda141c283081e0a12666c6830da61c32665c62b0b9618e2664c5fd197532e64308cb90fa9331e42b85fd1976219c3158639021e03542e28cc588da0f8c661c4390cad32ee2368cba997321642ef8865082a119422884770d961c24383867f0d921c4436086b310ae1cb4397846f01de046c637809b1972219c315863b0c72043c08885c50b96035442a829707c60f9c20084210516216c0298ca105f221741d18353086602941f7838110bd32e642b885918e2111c2ef8865082a119422884770d961c2433f8cb9021d330606a810e98df10ec21a8c6e99631c2433f810e98b311a465846bf88ca10542278c5887f71c4435f83fa997f17dc2fd84a4879b11a41e6842508f51ae637686b8997b155c1e58376997718b432b4cb981b6215415f8cb78bce11843264cb5882a114423b4cb38a7213a45ed4cb187a61202657c41909d2184a239c413075211ca656c3bf072132ae1fa83208bbf177c4344ca981b6043a653c5450c621922652c4b902a1328e2378ca10096046a650c46f18e230a464fc1070041327623083e2993711446334c9988a2105c6338101192f1b3464ac6fb0ced17be2f985ef0949324e2be838a992311b408b84470cad323e31a86330949177e42c85f10bbe108c310829f10ad323601d80e1002e0262645c6330b85083e1078b90991302941c64c8788be0f8a642c2ef07bd320e1a08378990314e431e4c7f8da61b4263ec0cd044d31ee0878c6b989a19d2634c45d0c99315e2808c568bbf31a442c45d38ba6177c2524c6990d231a42f8846d0b8a1f5409188610cae1194314862d18d6219a63cc5d30bbe31ca63bc6cb0e121c1c63ac62b0c7131a66348ae298e715d42bc84a498e311bc637c0ef022d31b623185570c9d31ae22786390e0e1c243658c6698bf043c62f868298d317642f082ca98cf105c23b4c6588b211fa62ec46918b9318e5f8863898c31c243834c5f8da61c3431c4c5d884e312a62dc4cd0ca9316631c847717e32fc43834c578be211b427b84a50c6a15d432a4c558bba314e27984a498a317d43104c4f97e6043a626c7090cfd312e22e847e9893103c3104c478da21b4c37f4c4588da17c432b456f88d215ba621c5f11883178461fc4230c4130a6084811697df117c17783e08de70d345f744dd80f2301226dc4dd09b61042332c5fd0cad0ab609984dd0de50a0609982ad0502104426e8c28855b04cc0b082ad0be61992068c49b093e03441164c3d8076026261dc6ff0da619ea60ac4b30a2906ee294807903be06ea343cc150d0d30e60418448986f10a42084c358a5206da617c137185d30ce26085ea986313342c14c2f819a09746034c2d88b20f8a615c5f5085214443114c2980ae058a613c07f03710bb616e835905d91a9e36386a6984b0d8c1b784488a83163c2a042eb85ba0baa2a0c51f0a81308e21084108de7015c0b2466589ba1042313c6650de5187e30f84010c4d1b7e37a86de8cdb1c0c3364c21897e159a60fc53108913076323864117bd306e098804104d6055a60cc42107c51a4e38086928ca7110c1bb464b8c9610e432946f1899a145a373c4cd0a291a9635286e70de1197606385b7025e1a7c32e869304390786098803d03c2053a60bc05302c53056381868c8daf04c436b4c038262300a372c6650dc91a263808688982704c402284c502a9149e292852708913046078828a981f14a40dc437b85c2011426282fc867f14a42b44001825e05ec19f800104390dd61bd843706e930361a483768ce31b1c33846a38dea1a8a605c131008a13140a94c098a6602140dd4c078b7a08b236bc4c30b7a08b400481568cc3198436b8486980b14bc0dc4c03844e08a4004848d02ad15be22c841f08f915ae2b5848b0add278625b851293af12f432449d393a607d410689e093a7274c10189d6906712942bd85688fbb01fc29481bc8a3b14743ee883509d620ca600c469084a0f3c23e451d8a3a1f8c27487e08a3b13b4277884a8a371474244851a97ff11a420f8410938f05dc0b589c697fb11a4213847e97f711a41d7834507190cbe197832708212fe6297858497ef14c40dc4bf597ca047427ac10900410cfe265815886730cfc1ff833889e714b42958448890b13d424284f2821b1144086847517e719fc5f8c7090d951aee1a1835c8ccf199c35d43ad88d60c0c1a283ad07192fbe1818469076a0e325f6c4690782116c23d4beb868a0dc25f4c5c104592f9e4e589d902f6277a2c4c52f0379161e2c484930b0d1af604181ba87570c5417483ab0d421c0c35e4be581d2041c08e4be3896a144a2a5c54b0aba12922a6c54d0abe12925f0c41708e52f7e03b807b089104fe24f848b0082055a094c129027d) (ReplayFast.packedGroup 6 0x60c56a4ae588462fbc6428aaf81aa178466180fc938f15bc45185df067233ec17788a1113e0e644dd8aaf15c90eb62b788a3194e19e44528b2f15d222941d383ad113e02a44e34b2f8ade228c2118ae9074e0e8444f88a105de0c0c19b463d994e22a422b867908462cbc1ca83d107720f141e788a51142227c45183430a72342c3658c4d0d6231841ad82e70c7618f42158bf58b8a2f5e06a83e4965f19e42118ca70e861d1c597850b0b6616d42918bd70ada0bbc64283350ba20c142524bd7897612f430e840b06692cbe33c8423172e049c4518ca7115222945978c6b016a271c44f8bb78ad62f5a5cbc45908f52cbe4528ca71152115c33c84230bbe228c0938c6b0d5a33fc36586b10e22141c5cb818103162cbc5db815302a2302c133804107c927760758020938f117c1778c8506ea0dcc25d83470acd20ce10a89dc8e230ce467d82e705de325a384c46719051c0e2e88c548e03148c41943ab85ba0eaa37dc0ef19411be60778ca28deb119464c465d846e1972376c46f17e90436232810c8db3115c65446b3876e1aca36ac46b19591b4e2328cb48a83129c2a046c7826a30d2176c4af05d91b160ba89c688f3119423c421d825e0872174c2dd05d10e062338380870b119c1c2437f88ce0dfa1c1c467070510ce36984328d071b4c34146af8da61aba001c6f5000519a637a86688d431c0c350468b8dda1a2a361c6fb0df11a6637d869882b31c240ac46b18e121ac232fc7110cbd1a6e388869a8cd71b1c33544878e021b5424346c18db2121a219c6c50865197e360843282b31b0c21940038cbe000a095c12b02b111ce23284729a17105c23ac46508e93216210845f19092166230885898b711b462d4d09824a316263ec13718f9312e2368c4a984f04d46134c2b854230aa60bc133182d137609a84dc8fbb04d43ee4c07826e301a36bc25b0dad2fde09a8bf697d304dc5f44589826a16220abc13102ad055609881548d7b04d435e4151826205420a9c13102a5053e098814e82cb04cc0b241678266059a0dac13503691206234848088ff11a423f447d88d211f223dc46908f5058e099816282c304cc0b0415f8266057a1a7c2e5069d0bf617082fc871b11ac1c6448388d2120a185c2e3061506f609a81bc836f04d40db41b9826a06e21c7c46b071d0e2e235838a872311ac1c8439388d60e4a32ac46d0ca919662368658845b04dc116422f826e08ba115c1370455089e09b8226845304dc114411b88de046a08ac46f0229045e2378116823311bc08c465788da195a32dc46d0cb50f0621283c0991717dc64541bb826a06ea604c13518112fb62128bec97cb11bc5f24aaf89c2062419c8c0b155d341e01c806c9a0b138430f4c578c6a18cc2bc8c570ba6187a08ec46f0239340e2b5853915b93406182841098f317c430e8c790ca933fe45288a913e60f1467ec89f0ad614e44fb4bd78a722f5a67dc30307720cf267cc56b19ef14e45784c6b874231ac1d64c97913e228429c834306b52f8620b84650206325c5f04c9d868a0dda42cc5e310b1316e2fd8c5a9937178c2ea8c7298cf32744554c298c5a1992607c545197d1c1e235830308211bfe2378c28878311a422d83c108f919fe22b8c7488ef115c23284770d961c2433f86fd88ae043a33ccca71152115c2ef88a70cf2107c21088a3113a1b462328c670cef1b4436686d30df61bfc33b8c048d5b119464d46798e0e19e461d867b88b2300233cc8a70bbe303c45284eb0e0e227422c8061083a0a5437e83f907ea040c33c867b0dda1b4c35686ff063e185467ac2e70b8a0f7a1e6c4590799303e455846d0e0e11646074707914e10742ef8295194e22a4451846519361b4436686d30df61bfc33b8c05113a1c1c45284eb0c260fe464c80d505922fbc44f856b19e714e45e64707994e22a445388a308ca326c36587090bbe1b4436986ff0d9a1bec33b8c05113a1c1c33f86c90e221b0422b83d1059218ac08781110c7603545f7889f06a60d5c4d2843299e302740508020980b107414a806109de3012677c46508ed33b631586be987704843f546fd883a0a542778c3b0c260fdc37e86ff0dda1b4c356867b063e03f417380d507c130ee20e829500c213bc0818c3b0c251bde37b860a855709841554ceb873a2f9a674c3a90b4532960988ca499cf035407e4ce581aa0f8a671c6310c5e1292670c3b306e11aae37d86aa99bf325c07e469d8aa2337a342c69d0d0931ee63d80fc980b30140814cdf8a8a129266ec4691895331e623861299870a444454c458c5a3112627c45108ca313c5f04cb988d2107c23d4ca791561fac64ec62d0cca2242649c4630aae179c3244c838b420dfc29a8c82991311bc18183b9191131ae05288a08ccb11bc3324c49812a008260cc469181f0f4c23d4c0587f2184a5f3c30106411f5621187d490d317c431043ad874e0ea41d0889f113a0eb4450466380061b1c3314867826a3012432ccc107c51ace1818c9287db1c443594105826a303a07ec10507da03f2215c42b021d1bae37686ea90c7100c624486188c6155c324485f889219246538557069d21762f984f70c39216e231864890b30bcc1ef485788c221562f38c188fab176464e4191968606445f345df9972177c42c81230fa91cbe3078285850a1c1a396c45701b632a463581008bbf)) (q (ReplayFast.packedGroup 6 0x10c44c54a5d8bfa195a4f9c42508f5262e0938c6713152156230841d01aa036c089888b10aa22724e3c0af00ce1bb24c5c2c9178d14460ad8c10889701e404c436186c2182a218c45919710c3e07a86fc82271b0c089830f05ce17141f343ad808a13140ab436187ea0c6a187c4e90c29044e35586c309d20c6c1fa861281ff107423c405f99361952028c34306fd000e028811300be02ec0018451082e03e436586cd189a1aac64a80ff05ff108c02580d501b619d4445845f0bc20f94173844b113a0dec19184e1035d044e001804b051e0a9c44580db01fa3254366805101f31144685405f8846017c08983ad0006105c68586cb0d9a31343558c9501f203fe18780fe81f30eb468586cd0d56105c08980030846012c06a80db0cea222c21b85e107ca0b9c07c889d063a0bfc18089f3114202bc1c640f980d6144419e840b0c45000e00180519876228a001c00300a202cc02d8423009611c42288d0b024e1b2c626811306c203e428683d1035e32a444585e102921c44311843b081e047207cc4511a161b2c089889f18c2108c02588a50862112c30f850913161f5423080f89317114468586cb189a1bf4454471187be0f8c06f82fc8897144430f443188a217142ec8c8111510c3e02583f7112232a437e888b115217842308c2b061e22721b0c003082e114468586cd02261aac3658c4d0846117c1e283b3113a22841808ca9111617841ef82e71a0a0c6a187c4230bea32a444585e107be188c17384e10635044e02582a11121014602d84230096035406d86750faa222c225845908be178415388a307ca342c17386cb0d623184028850d07a2044a028c89f1152229429c835b086218ea001c0511146105c00140f993760f7a001c00300b6108c0258471024e11bc4c5830f0a1a0d8407c8891054217d454c81af0c4601042f085dd02ad0d86025830f0a1a000c238812708de0eb4685898b0d9a3254080828f075a342c3658c4d084632a444585e10c4617c4455430f800611c4093846f075a342c36586b11316016c211804b114a0c3c07c8891054217d454c83610e22176423083df0c4612dc4ddc04305f90c3e0018471024e11bc1d68d0b13161b3464a81010096016c1d68d0b0d961ac4452828f0e2222740018471024e227c4dd82ff061e0c0445080a5071a02fc1a0808706b926ee02583ad1a161b2c35888a5051e1c4444e86cd0d56313444f84231952222c2f0861f09c20c6c17383df08c22edc45447118846144419e8711081622a42ec86229317108c02587430e8e035406d80fb0cea1f544458439054e0d842868c7911550d86454889f114a15ac29c8bb480070eb402d804b06c2227420d8002875b108c228805e8007108c001805f972e228a001c04b00b60d8444e805f00ba117c33a83510e8a1d042388d0b024e1b241f6898b137603e40728891054217d41d68a5d021a01bc001808c9377012c1b0889d08e2049c4c58d0b0d9a325435586cb189a117c33a8423020232a444585e107be0b9c18d84e1051e178430f498b85fe0c0445080a50d530d141c646798bb2187a1b0c2ef06c119d621180d501b62f5c1f143ad8136029445083850ae2196c45543618a220ce2001c0030cdd0b3638085b282270dec0d7405188462e5a025cca71152115c33c84230bbe0eb444e80610836012c1ca8051077e0f4c45088a30602342c36688910d5632542fa832109c21894147829b01fa036c4454051859a329c2ef86791152115c1d6889d00c2012c20d88a509da0d8417386a9138d012e16685df075a22740308ca71152115c33c84230ade228c4c5839d0746228444f845f068a012c1b98aaf07c2021c33a80d5189a044a025c2cd0ade228c1d6889d13160e7445083a3113e0d142ef806105f226fc036804b00a20e324c5c2cd0bbe0eb444e80610cf2108c4c589bb112217d461a806d006a00e45fd8a64859b0eb444e841b0bbe018465388a908ae19e416683950166320c1df83d31142228c09383011a161b343558c95063a0b9c557843b112203bc08e4c83859a02ec1d6889d0836177c0308ca71152115c33c88a509da0d841738cfd0d530e5422f83c9155e228c64a86cd1a150d861ca83230d521aac35886cd08ea228c1e483bd192d0b361d6889d0cf2108c1668361172e228c093839d0746228444f80a5068a18f61c7857d11550d8616683ad113a106c2ef8061194e22a422b8679084618f40578b971146342c36686ab192a0d84270832106460bfc18082e711422abc21b838c86c3227420d8061084616d42d9852306c22abc22f856d0976187c1f2828f19cd2abe21183df155e0f821b0c89d05ce00e425e831d05fa0bfc1808361071a22825fdc0db07ca2f5e2f0888a8c7b01844f942cd8bbe0eb444e8061114a18f405780b5059a0e7c1d283a91142227c4518bfb08be0d140288d0706e50b361d685df113a018445284ed0836329c45484570cf2108c5cb88a31a161b343558c9506420c8c5e383f705ce0b3407f85e117ad315601a803907c130d60788051082118f644e88a50cf2108c31e83a50752227c4518b2f88be11ea419c2f707bd18f645288330bbd0eb665388a90c7a0eb41e883c515cb22944e3ccf9113d0eb631e86790846177c2b788a3075a142c4e3805b0d5a2bbc57486cd192a2b9444f839911420c0c19a8c0b1566) (q (ReplayFast.packedGroup 6 0x1034076838d19e30d340104ca187220e3c2068c1f888a04725f7c42117dd2f8614e82a31199229e210833c8d8306e429785290b6114de01d803f07c110b668c842c80bf18b4453805e89eb06e46048c1e885b33c41ae43d98646195c65d83e107c618cc17d85ea86bb346408d811901da13d21adc06700ca0082188c03d194102261db857d0b6501761d1844f082e11945f08101004a0c4402e831707f610b41ec835d06b614dc04486c09a4b143c2d94d2388860dc2690c07f0b11347e18480a30719347603583369a37200c1cc880499af01ac66b4d19820e03a408b40d3820e034a68bc4630ac6193a68ac4f100c619ac3704d138d961ab2688c10708910e0e1cc83430705343e0f48d0d83e2341e03c81bc8ddf107437748918ab2193a240c0ed1121116e22d84809a0b0c8c23f8d03880232462018c90864710ec21c83230cad33fe200865699fb0f3c0358425067912061e4848099f714e4315863a99f30d3c2244cf78b9633b2219c4330e19339e31a865499cb14fc31d4cd78a1e0f4419c46638b96198a661c55903e132c66588cd719862d4a66bc1c1039a288a661c1c7145d32c65858cb1160532e60e081cf16e132d60e48b8e9963070c50b4cad8082329e2618156866315640f4432986620ca420844d189a2133c2084c4b896a312a651cbd1175a08ec5964ca1897e07940ab472f883a1b0c64a861307f20402331c72f199502260448662993f115c0884c99882a26d2640cc810d95325e2f2864a9117155c4454c8388c6155c1b84c81989a32a2285c4290a160cd262bc5f10cae315c32d4c7989a6059a635c70d0d061b62633c2950bbd314614f8c50989f01fc0104c4b8966192a610c529184130ee37e8c3597e61ab2608c3b1071d303e172844897f70a741694beb8afa0e2a3f8c57d0fe12f5e2668c8e976f0a7c5dac6570cb621a431286350c66133425a84a4972f00f40ab4ae5852a13ac30a4aaf991e195a2c0c181170d15fe2c0857f09490bf625e82fc93cb0c2c20849dd8c56197a4dcc4b517c612542f549b597e633ba2ddc5bb0bd510ae3658c4d18c210aa1b0c45f190e0f842e282e706c1262e36186ab06c122ae3868c7f1a1522a62be8654914f154460748a58686197a451c557079616d2450c44506ed227e1808050913b014c0b3488b87622faa433c62d10bb17c432a485581aa1bf2343c3010d0d1ae635c86ce8fd7171433f4747807e0bf2191c40f022d0c8607785fd050d0c7620d85c507ce0b9c191832106391d1604383788e8717f432a46ef852604041fc860e8ccf00e401983748c7b117423d46078bf208842e1454185ea0cda217c4a5069615dc1c543f7802e03821c4c07f10cd0c861fb860902050c3e65f865485ff171467240ff89e60e241a740fd90ba338c32640e786020e0203ac0750131012e07889dc8007000c1ca843100950396213847a8097000c02588a301ce039444f83a307322274450806b0a1e108467d40e581ce228c001839501fa22741ce80e5114103f602580e700060e54035850f05de0ce2073c8a30006229463587ea81cb0d1431e80a50fd5000e00180e501ce22ac20f8c4a81cf0c3c07280e707a622941e7889d114e13a41de88a106020f2444f8343115214e42b980f586fe168433386ee81cf0c3c07283d30792227c0018c5d0ad6229462e8cf71151039655782ff061e000c02587430e8e039402d806500ce01ac05887451146105c07f86cd0d56227407a8c950d92119408182931116039c45480fd077e228418083210c0e18241fd842f0d7d03f657288a881eb0ecc1e588a1114a0c0466b40e58006012c06d888b01ca03dc07a80fd1371039617f88a3061e150407280db1116262c42a454181b6222c07f86cd0d56039c07d8540931703f4025489181d2008242ac00301f62b7a3a2c0e30fd61bfc64f811485ff228c17f8c4e885710ac31c47098d96114465846758ae61c2217fc8a71146012c06a8745051e036c44584230faa19d42f0845f07ca0bfc035837b059209ea17fc8a301f21b34355874501f60a3c20b82fe8e8b035420b830f0006012c07c80db0d9a222c35584230faa19d415385e108be0f943a282e70a1a0f441df889d06f622840d7830100b60c723a2c89f114a340c454474189820bf2371c34507151a1e2b983848907109c241412982521a1c10c430f80062ba207ec2991121034e07480d281b313640b340039876000c45380d90526222c187898b0176228c22880f90d961b3462686ab01ca043c073c41d01aa11842f386e307ce1084173889d063a0c8c18084e911420efc45240e5859227c206cc30f131602e405d80b30006229c61d804b02d21d143a088a308a203e45f086cd01ca039c64a889101fa036c06c888b053227644d889b500de279433182c90d22215410c430f98760c3c07d8aaf989e228a54cc3e706f609ea187cc3b061d299631686588dc7035406d83e30bce222a187c98b0006229c451845101f21b2c626830f0a8203d408745418c6e03e43668c950d561b2c35886c907da114420e87450e82040406a80db01b2035c42a8461111622942f383d1077e0f2c1f3889d1142227c173805d06021aec1a1808906360d6c1bf86630dc61502187c8a301f21b2c62688a9061e000c45388a301f21b3464a841d0096040406d888b11220a641648bb29317) (ReplayFast.packedGroup 6 0x1fd26cbc3bd08fa0ffc201838d1b2b111408a4cfb88a633ea572c41d15c9020621b80809aff0a8c6bf4cb5838232d2663c4cd198d275e03c89d69b2701fc0da46b3884e21a2176c46d0d6500b601682ec976b107c5da4d0582463412656c2711959039622e80e490b3108442c4cf184360aec0d881ed04a607aa1c8c391071e0c246784d918bf617dc6478c730cb10dfe1ce830106fd03fe2248081810203fa19ac2e105c6125c24784210669363e2ed864a9b1b0f2c1b94d85814a0e4a54ec41f08b20f7a19ac335066e01ac28a4a7194d62a741198a708b07160c1c94a8f888e193a4e0ca8f0f851b164e08d850d8a2bec0c089ce9b17003400d809919070f2c17082e5190536261df8d88947b28b451e81c51441362617282e317d5361e2ac82c30c9536164e089df161a05bc5a1450b85c20b8c2854d8388460f82640cc8101f13606077828a9aff05040d7434d813e0d341c64d619ac215942928654976b11641f0499f899a14ac2524999884e17c45da4993933e26640e08992950f002c04c4983807a2a1a4c0c9831301261603c81b4930726140e089829afb12e401e81529af7134c0b04d77830607342ef499d8972068c4c7c03702a525fe0ce8d7692fb124c2b4497b92fe25ec4c7818512f925ee0c5817f12f525fe4ce8991030225fa6bcc4d302c9031e2db80c7043935de269804f02c935d64d482bd08da11bc4174d7389b205826b8c05302bd35be02781629adb013c0af4d6b89a6058a21ac43f086a22426b4c0bb0b65359e235846d0b4a161a2e9c54f094913de312862109ee174a6b2c4d9182d358e180839d0701358629185649abf108c23085d907bd357617b83709ab712cc25d861c9a63104c6984d4d882611e26a5c0531a6d3526077811f0235262e20c84e9131534365178b0b03a62e3a65dcd0d036d2a5629484bf03b615a24ebc1d9007a026239fc0b501760dca2dfccbb0bee16fc54a89d7003e1cfc664822f175935160de81e6966f1bac3674a958e7e04d40998137152a2cdc0fd8b4e9397118422449c3897a130432549c19386060c0bb818f1381270e4e1818902e2272a6a1cd451725270e6a189c29a8b2cb40e68a429a0f2dbc59381c11719337601a806c946f337451b8a230392285a51bc1cb146d33765208b29038e2dc24ebc5bf0c5a19644eb852308c2193a4ebccbb197e18b465d840113ad331e2d28c14988b0a8c1694ba38036003404c4a8f8f8a13a43d34a87897e054a39fc73f0b7e18b465b4a4f8a5e341a39fc4610e7d225e15b8b6e8e7f16fc65d862d0cb2193c2918401188a275c6a48d45151e3324236873f0ac60b54169811f112e03841588133003204c41ea810b1a96293c11c8af903f62c2a527ca4f04022a1a39fc62d0cb216fc32785231976332439f88969627130c0a84a8f8c5a19640df8d4f0b7e350251bc1d31605225e200862d08c2275c547475b838207140e18b1317460c4451b45bf857e0b0466485bf19ba0b3c3ad889717032e045c38237046a08cc5d08a8d195a2c424ebc4610bc6275c1ef489799ba0b046648897198e084c0928892998f337444b8cc9198e04944894cc78c5a196465d8cdd112e0afc6648575198e18b42308d35151f353400d8a8e998f04943bd4897912e337415f8cbb1992047c31686590e321c6c40c85751a99225e1608c451992331c1098896998f10542288cef0d963134654875b85820afc316865919921d6c46788890366084c6a78b5a8eb7332415f87590eb632ec2fb862d198e19626accb11143607445994d57962235560fa8b069aa70adc5674cdd99ba0b0431686591a9e06cc5674d5196d208cc58346bd8d7a11226a7c52f036d3536230862d197e178c6a686489a8705f457a4cdd8582332465d840119ba0afc4498b3d1111331e69a8c72974b10542758cc719dd2cf62288c3519512c5e1ea82b0952b07d41038b3c951f10046a28d49197e00546a14a6b951e2a5458b824314d52a56120823f15292a3e5d28a8f048a2c4a6a6c40100860f7c25e8d489a9703fc2244d49803a007c65f4d47897e05426a2c00b001a32fa44ec4d91139350e070802105c20f826a0c1b316e934d623085510bc61922699c0d517dd2f8622684748c1f171467643d9826604c40d543d585460a741ea811f0ff90f566998d2f17c2105c15482a3053a0a3c1ec80e307f21ff408b811b11a21d6c3ac843b088e0294050842d0d5a34dc03386cd0d86183c30985c509c206ac1ea8c9180820f9a1eccd350bda34cc14e82a305521ff46978be1051e1d6c3ac842d0dea035464883d89a7f010402283e09a7b125c24e858485f70bec1ef4d3b8922002c25180e10bd60f8a69cc4cd0a26122c2c24d3782ce17ec26c865487ab0a74033804505f200fc17a81ab018a059c1ea85790cb134d66998d2f17c2105c15482a3053a0a3c468875b0eb21ff435686f5085a1b3406a800500ce1b0c30786130b8a138469b81170876111c1f183e70802011469a4d37800a100c20783e507c6011421c8d358356036432a4d3385460a7446a405f8c9e017c3264d31889e11d2697c12518c9040620e81009a5b107c22c804387be010c1f14d2b859e11fa2e0c54d0c9d16fe11485c10b7e195a694c3e307be0334021c04301c10cf61e8850f067916ee67185ba97cb2f94693811d0dda1114184838c9a4f)))) (q (q (ReplayFast.packedGroup 6 0x30da581cb03197232d45a94b0396162ca40e28b029cd702946a4422f801208ba6e3cbd10c122f2a64bc551192d09fe13f8dc69cd30a7c2fa82869c4f115c7134ce58c5633325f8c413074633945f0cbf117c1399e06d8c3a98ff31fc3564d8f8ab2363a732c05702c51886326861f0c42133c6714e638966187a722c39917c239143644c178be2196a5d5cdb507ce0f8c1b684210e8d2cae2698c16962b06fc2b446a585d61a942e64281837e06d213fc27f05012a862ad8374855b0ab40b28055082129be5508a6f165608f458a4aa197562a4411d8aa09757091411c8baa843b16dc10e4e6181de1d0c5d3c447023919ee090867a953f12dc28c49f3879e27ca54bc107022914ce1de8532846708cc11f8239174d08ce54f8233152d05be0b7818116892eb65968aa304722eb272fc9f1062e2f0230bc4b50c2e17aa72ec0cb02152b7656e8c149cb716242d84e5988aa115c4af4c0182423002623cdbd03da053a305cabf056e2b5a239c41509d211cc623860a9caf00dc69ac4b902a9333e5cd8609174116f62de82288c93118469a8ccf0c9137361388dcc9cab011c69bc02300c5343603f81bc942f343450b40ed9a6e352c076811c976f17f42118bb69ca7360c2f54e5184a6075c71e822d002e366a727c1d703693936133834a80df01bc0464e4b809e06540364b1b96122c6c0bb8af69c9329b411e8b1e9a1b392468681cd148139260e981cf145d285e5948a171a1931a63168c689c8f14c40db4d8f8586363a722c467089a2292721c4610c5a1922720c0cb01c12c5e58b82ae8a6702942998121086e10ec1c6840d022938fe25985189c7b002400381d70372126c11642e9862e0ba2613c529184d0c7606a80fb063913ee28384fb191d38ee3658c611b2f113c71448338bba108c41945338242365a040c44501010216299808486c310641b0485f981e217a69dc01d1a752e061188b809a4f03a46934aaf8bfa2aba1d5c029075531de2278c771bd538e621185d918a138de0f68dbd03cd285e0e88a168be717cc3124df3994e37cc0ab4e1f85ca0b841bc4e139c3e384c4934e1f8752387a71ac423190d38ce15282d29b4f0ee46d34e319996235a2bfc55b06ee0d1c04281ec8abb15742bf4e2f8bfa321c17b84031c12323a2d0c4e90b4109ce09b82729c5b158c3284e2b97e218ea714c62b1c4f14ec31d4e0d868a0ec41bb4c11868a3042397c2f907c1044e20a84e91c1a0ea4366872f022517b62f686569c4b06cc1098b5a9aff016c6bf4beb868a0ec45f54e23877e2faa710c0b90b690c1e18386d4997b118c65e4e138752384a70fc3a11245322e6458c7298db18b46364381810e0e0270ec00b003a038270dc89d035937b60358dec9c330f8c1f3842106f536466c886569c2f0be41f34e1587520e9c4904e13873a24ea435c293052a21aa708cab302d62ae2707c1d315a538361d4847899d313a4674474187c21d041f14e0b8bda19522a5c6070a961942086c0d50219382609b813305190e0605e80c501360e541c04b37966e168a62cc45d18b137b61e28dec99a7179c6694a9988c22a62430c62d10c1381e2ad81f09c0b12f425d83de999b115c29f8df9199a18ea354c3b30d51354e6a98ad89c0717141f24e0189d213bc43d4dff986a327a249c4930acd37f629a8a3d039607445a8491189d224426fdc3cb018937e622a808b022137de1e583749beb17a46f9c2f707cd37c61a283b306ed1cbe06a872e95d714ec575489f872e227a6f7c4151bd537b604b80c49bd7113c6774caf8e1e19fa619c3e118660f8a4dfcad5137e0604559461589d21064361861507ea32ba6f4c4eb09d221da680c5ff1a0117962f285d709490eee1dd8430876b10941da847a9bcf0dec0f84c2d883e30b26f2c2990a2133d620f85371b89185636186ab0c2a33d418d435f8a7a0d7a6f1cc730ca93786259851299cb114c6724ae58b8a2b92051c0a300410fbe31688908147012c0ad806501460166184805880a30d0c1f6865f07de0142251c491094617aa6efc555098607aa6eec48f094217aa6edc167060e13641c94dd989b206b26ebc48f092e145256ec48915b9375624784970a25160e24b82e3093a0b942c144998922126428a4dd380c227d26e8c29311a5373e0de848b092614526e6c04102a90cce199851a9b9701046d74dc9819a08b26e3c15f02c2015426d4dc5883e30b43a08bb4810b02140de4dc3826204d40f34dc1853a06ba54cc5e715312f8e0d781a709a62f8a6dfc14103e109460668251045536f625f81549b7714a42b24add89261592533c40108060a1a4decadd14ce03ec4de4db98bfa196a1fec3fd089136de2de8da49b6b12ec25e83e69b67100432a4db187322f826d7c4bf02ad36b629a81ec8697130c0aa430f85260a5443740898afa0222176c46b0606308a044c2ed0112110c1a58503061d33963158ce48a9315242524dab85460b426d4c0a50231369e181834c9b4b130c2f54a9987c6108454c4273826209ca6d1c4c30ca10e9614988ce850b0a141d24da1845a0a326cfc5ff060e2ffa6cec4f90a0a323a6cdc1b90916055a6bbc2e30821023e047809300412ee65908b87177235dc51f460d8916124c28c43eb826e04cc14443a58c1a0fac30a40f58a7213a41d28343060203d223ec425076a11f26ccc5390a7e) (ReplayFast.packedGroup 6 0x1f3a3d6c7ad0477003400f823b10d2038211dc5f105c2108c1f084390cad08e611c8a6b046e08ec72447ad8f421d8c3c881230f4a1eb43c384290a161ab43658c4d18c21ef43ce8d3d10cd1ef617086fd17ea19fa3d6c2e1073a03e46408d5f08461b2c3af879d189a1eb23ddc6c91b611eb62f0885507c91e9622884570f49142e1e8850a8f4b0b846af87c68f1b1fac359477980c2279a3b1c2e1001a007c5da8a9d0e971784070412382461e3239bc4230bea35da215c4230bc20f92091c77902461f043df412382461eec2288a2d0ec610ac3de82e10c5637bc67686cb0b8a313463086fd193e18ec06a80870a6a0f941f3842108be1e943d686d117e21cdc3a58721857a36fa091cc6502461c82516c779094210ac2478231145a17ac3e0ccc90f8128b611882e1001a007c516846114a303841f34a2d88561ef41708a9d0f7633dc3df423994d629c411a8239163d28860d18e5688570b846af84230f7e10ac2f08a9d07ca1eec06a8c3a885728843dd82e11abe1efc211842a94430b84006801f01c22ed2215c44f0ec60b84006801f01c2380c215443f887e1042504c41319d5270e04a89b780d20312489c43b151d24262b98940919f11841ef45498aaa1522462c04104d6053a45dc4270c391bd62288ba507f21bd2215c6ad01b610aa44cc1d704a6366a446c19f1c99222e5168a150382288207ec0fd05c2357a07ec42301f921b62ad85b08ff3069c63c81ae8e8b14342da4607879210c20b6c16d1705175e2eb86068dc334bc00146dd918a1a8445d80031a0a1fe236dc44506e11a8635087f88d77001c0ab46a7864e0dea352c29b0bea3102350c8c500061a8444c84510d5a1b2c6268ca9111a0a6426246a1913217f422886ad0d963134654888d01de000c14b828b0d27047c6a48d650d751a2629a8744886710cc67d465d9a7e329a278c4631115131608f82d6895f179c72144a79b7215e455743c7968e060c59f435d8be2305c5eb865681fb357c2ec8461138603f20b0c11b0232103c223865682bf05846b8815f092e00141ae42798036007c0858c0e845f179c230885707ce386417e822f04f10bae24a851882cb351c589864a82572c4c467814e818f047c638405f878e10c2017c3d308610096230862d00bd00060d98ac105d62afc0008ac3095e00947438aa90a6a06fc12f8e85005e067c0d089b715762b1c3528a50805f2b3412f84af061a053c0f08151000a002402080371412122424684b914c626dc1ac8ac7005e1a7c344869302562b34253817d156a059413e80c71579129e642886c85d7000456184af004a0c347438aa9037e0bac56084a7029e010401b8a6301f626da175cac11d0e2aa40008ac3095e009418684a702d214d40df89131576242401e891b159a2e5c25c8ac70b36182424286dd0d4237cc03589b6805f00bc17544a78cba09ac0178a62800300941868e87155206fc26280451816055c0b482310dc22afc35389b7133a06545638abb156a129c2cd84cb09e22b0436d891b04a61a243498acd157a16dc00046a78dc21a9c55f46e19d0e2aa402281bf098a055c12f8ac08d4f39fc7438aa9037e131460d8ac08d4b1b743508df28cbb09ac531865d05d504ae11e8abd045609f455a8049099605f4095465d84da2b34129825f157a197455f40258d4a26dc7438aa90a6a06fc4898909007a2b04012814f04d6097c7404025837e3a1c55485351226242401e8abb1582246c56684ad0d4a26dc0b48025183612e42628ac715860c5c2cd8df30d4e1b845288e7d090937ce0148355862e0baa012c1bf1d0e2aa429a8913121200f456086a5136e298c0128ac306f60dac6f9825f06a900960df8e87155214d44898909007a2aec560891b159a12b401286a70dc20d54528c1690326068455a8ac709960c5c2cd84f0804b00940df8e87155214d44898909007a2b0448d8acd095a0bac18b8ac703420d52352ce87155214d40df899d158e129c4898abb12122b043528195156a07f40548a508d4b06fc01b891b159a244c484899d158e302c0a78ac30462094c135825f157a298c55f85b7005e18243528313016e2b12743c1c9159d3a160df84c3172e3a0e489890886ab03ec55f42e980460d541744e81957e39fe07d8a629cfb182455f4adf95e62bbc3048ade9923324450481c1140d32460e681c3155124765078ad503862b3a48dc26d194d244e48981d103962aea489cac903862b4a484ca0b141a071450448cf808a3242448c2c111211aee63884470e850e06180834307021aea303c62f0c0d2066484891301b6233c40c82bf196e18b448e49138e12246c4894e7b82423192384c7090d5939ce22c841f0bc22a7473987109033206448dcc65024a2422168c11f05a12256059811c9033244c48d88191cce233a40cc9131236105c6f586cb18c2313440c890908ae047c57182bd112a18ac64f863b1cf3074456a4869884617841528868875f0ebc2184e778bc238d273ac4511901336e66d83e29ce712dc30e4e7188521c1a178c44508760f14178809506e537362618dcc9cdf04dc099828285d312a41744e6d88be0bbc1b84cdf9962079c0014cb999be33ba35ecc090a521af2377c0db0b961bba61bcc37155532d60e58afe892712242494c379576071c5054b29899e134419784230a352c2e28b85150bea)) (q (ReplayFast.packedGroup 6 0x4742fe87b68f7f225c5d447bb803e003417080e11b0518e670e8bac85ff115c3148439189a318408782ff0c711ee660984c31ca509fe13f81268f6f0a3434acd651b7109fe13f8427056907760ee86c68ce319c434a47b5837e353a0ebc1d71a9d1ece26c8163001e16223d5c1a902da177a3d4c1951add1e9e22f83768f4b06fc0e28a23183627e23d1cb8f145e072c5a947839bfa28f40e18b648edb37f45c247698ed207340e881c316091da63b08a19038228923b0c1c5039e28423afc37b1b9a0f7a1d1c3a3106d1d2e445874b1612070c580474b839a071c5a84749992230da39dc11f08591cd61e289c28e5f076c610472b84a62262392c5f11175185e01b8e4a84a7094c71e45b98b72185a390c4511cb1160e2c1805c8e2700dc44641e583ca260a350c45f10651a266c4805c8c130b84717454b88c6152a028c46700a10f1e04b8e06867b01ac19e419188b233d20c6c04104ca053a0c3c03f06da229c17e40d181a213ca0bdc1cf03a2281a0bcc45f0e5d05ce0b98179032206340c589ce82f305cc4e68b3f031e2d1a0b9c17302f205d40bb89e682f305cc4ec817d170505ce0b9817b02f2277a0b6c18702da2c6c0b9817b1619061e30483c702fe061c5a1460995ee2bd40c68afa82db05ac0b8816c8c07364c301460593fe280c11b89fc8c07046408481b4885710ac55b81f9156910ae0ff81f31595085e27582170b450f861ef827107c1104e6ee8a5086f3104c44f83ed0f7509a62768be682470b84006801f0846117c1ef874b08be360a07bc4e50f89017607b842b00ba048c2df87d2824710ac07b87d1024609a43d287c484d318ac17084170d5a1b2c30486050f6903de091805d06f210542288689074211d43658c4d01ee32a422882e1021e035423085bf07ce179c3b640f782460de402e82690d12114420a83a108ea1b2c630842b0c061a8467d80f68d43123c24e86030aca114420a83a108ea1b3436186cb189a0b843db8ca90ed2043c0888df901aa021c35087250e42108439d8ae507c91bd614a86f48c07114420a83a108ea1b2c62686030e26043a392c415074211d436686ab1baa1ea427486d1141235fc39d471388be114420a83a108ea1b343558d330f5213a450480fb0225180e22f862b0c051a26134805d0d1216fc3e7468984d2048c1bc87cd0c561a2430287b28d1310541708db10c121b2a302c45f0c071ab430286ca86f3180c1bc4675976a2a741fdc0d50b8a139a1bcc05d0e26048c02e826907f610ac3e3862b08be1f1c17082e5093a123c1bc837106e6025c2b3437988ae1f0c1ca83c51baa27043d38379012e02e41b48aeb0e9d0de618082e105ca0de429a863b0e0a1c2c1f686eb0ce9181622b82e105ca313463081110d1218ea1fdc49d0f86123c3d884550f9616fc3e385650a7226b421942698c060fec02e842b0e5609a439244a185c20b943024269823e0b84250848f0f960b5c1918d0307be0f8413485ea8e57017430183fb0e2716fc3e543fb80ba048c1fd85bf190611443dc839919021db415f872b0cef047c16a43fb87f61ab2302c45f1b190fee365845107f619dc07b43fb989a0b8417283cb0222021c22f837281ef11443658c4d19523184364841508ce0b8424e801b0f6e1d843158ced193e1bf42e2863b010e03541f2853508421e8c18086d10e6a0f5439081b90e9207446fe81cb132e181407b83fa8cef11443658c4d022211443658c4d19520b8420a86090ed2022c35082bd0ade1e0a304cc61189a11443158c9f1c8a18ec1ac89aa8c0734bc02e456f852e0b4a23cc2e1001a007c230847907c1139e22b86fd0d0a1c3c63a447988f20f7a272c2e1001a007c5da8a9d08f3179c07044338c56119c1a1843287e72dd45c981c517990cde1e58097154103e61e1855b1cd9017602e842b01f21e4419b878706770f3c21843378f321ccc0068497091e005418684ef00c2146403689f481f31e84215879900ba1ccc09182e308da03e438f877101de17f419b8c230f0d0cde09187950742105433b847885b71b0c64a8c0481f31c7c399879905b61e1c1e8829501f21e1c3cc841505c20b8c3ce844f08420cdc02d8ced17ea32e216dc7330f320e7427780f90f3a34c436686ab00c2282207ccc290ee10176215812306761e542b787ab05c21e5466b8787073a1efc3c5844d05c2335c3c3839d00ba118407c8c810d961d7c62685e719820f9a02ec7130f320b6c3ce839d1a621b2c3668c950d621b2431584e709ca10746768e450c12180c2e383f300b91efe3ca82e105ca320c1e5879d01f21b2c22f8c4d06e6021c64f456f86761e5421581230e3e15bc3b847bd8242116a2b7c2e119ae1e1c2b787910f3210741ce830105c2353436586cd189a3184355831b0f4230a43ce84510cfe18ac37e8c9f0c76171406a835907ce117c3c5456f87a604842b747ab805e1e4219dc771067616342158123093a006c24b87ab061a0e7c6ea81bd0b0a15cc5bb8bd5173207dc53080b315d91eb65da8cad15391eae3c387a10e3e03bc23782e30bfa308a19dc42b0f320b8417184e109d21e1c035833a8f4b18ac1708457176a2a7406a85c518bd1bde31c8c610ded0cee210833a8a1719940778ba688571d8c09187a50f5a1f2c28580f919021b2c3b68c4d021e0b8406a842a8a170e741d087ab0a16) (q (ReplayFast.packedGroup 6 0xe9c455465b8ab6025c1e581ed010a1e9a314c0a5018118461a28ce08c131da45878b57038e28c22f5cbdf1879141e51582371465131e27985ee89832a744dd8c2c88270b3c56a4387891225f21bcc5cf0b8508ee231837683c7108c2084117897e078c60d4101823e36a2075c44308723572067cc7f0e19031e06786330c5a10e40638e1d01d617f47048e6f08060a7c61940eb818e1d640638e1d019e1f3c733843901b604c409b877b083e2eb45398d2b0465031e06387cf1cce033c21c80eb02021eec5db41018f9e031c22b810118d6332a080c0cf020234bc42240eb8202031c3e7845701d632a422b86850e1e332c40d40eb818e03ac06787cf08ae08ec2e28ca90d0a32ba080c0c701d6033c3e786330c5a10e42368d05111a399c1bc85f1182e1eec381823b08460aa430c81011ae621d408b86c486f3399c22b8ca90f82245208bcc550e75031e06783791a0a045c22380c71199045e1bc80cf0f9e111c32f8403023e045a1bcc0eb019e1f3c22b8387024a201c20986ad06f21b2a248c6710439104e22b8629087220244058807083a091c35f8def1006171436586cd190a31343558c951002043c18ec3a9063a044a1c3c0eb019e0b5c56a83d5101208543eb437998c231d42e2823a84970adc6a840f997662a8c07d89f081d7033c075824b01f218b421c8379114d09263198248849718cc06780eb111a08a407c862d087212440988e1d0bd61d645378239059e20ca07cc0cf01d634143e78c17111a15f407c824b1c3a1b6462686cb0ef61ddc20b8e751b620e743ba8bef0ee5092e21c85f1182e18cc2be805d049503e660b857d00ba17c4319843901f2092e45d8c7281f3033c075888d0eb103ae07587cf01f2092c1c3881b07f333dc40b4387887234240674379803e00341708412849703ac3fe42498c6a32fc639865a81f303ac21c85f111761eec3198c170e3231ca075c0cf0c5a10e42fe80eb1c1239bc201829f1a7503ae0678db90d1217f4319862d087231cc07c84030f8603ac61941399726297c0fe8b4881d7033c6dc86330d1231cc2fe80f908061f0c075857d0c5a10e4236885501c212d46d280351b82033c6dc857d01f218cc3448c730bfa100c3e18439096a03ac070803508da2154260803b01e215e40b187cf0c6a0fdc0de862d1b4a19d43148ddf0d8a0e1c3eb8cd90fbd03e63448139019e36e42be85790ae21f3c21c80f9100a092468488068493202c22b843919da37bc2e286cb0cbe3134210810f100203541bc83e70c12200a09ccdb90c6631cc2fe813881f3033c3e780f91b7215e42fe862919b2172c22b80db083a0a4c36c8c7b0e5a1a041fc86990d86184412582490312086c143828d053a058c3ef805717fd03e606784391a1218b431a80cf1b7215f41c3883f0886211473a839d073220d407c883a870f0b2c3fb81b717f606cc3f1821116a50c962ad809706ed0a16142867e84ff2c8411a8b18848f0e9c5f08cfa820337343dc40cf819e04042f8862d058e1f3c21c8247084e11ec45d827f11b60f2444a88d684ff10e460c4247819e236408086ef0f9d033e08080cf0be204e621c88ba819f18b416380cf01b604e43198635087204043dd84a50be2091c483827f024e1edc07782a102bb0574145427f888e31c441342479cce1f3a09cc137026a387453d82b71521033e08087cf0db21a14387878d02021f3c21c8bfd0db21a043b1813901b61a6406784270be211b4123827f08221dbc64784d7182d091e14787cf0872038c396841b048e27cc480424781de27cc4104139820210e421385f11131033e21c842708f617c4236813704362fa4008801f019e10444cc8c17051e135c1c38249048e323c18585c50272356c2838325098d22566b08cf28ddf108c32fc2ff1a250fde00383f6820318b416387cf08ae111c22186290872197c46e84030202036c46c86ef08ca1b2c57189a7189a31840ac8127022218ec04383530a6a235c44a837682031f3c32f84570201237631687cf0cbe115c319843918660354080c10f189a1b2c37781011cce2512080c7cf08ae043c3408c950d3218b416384470b9633b4080829301c6209c125890718e236e408e81391a4202ac66f47c18d0a1c3c66546ef91ba37bc46c465f805e18b43e784570c6610e432f88db08621f0406a810f0d0a1c3c67d83c911ad197e21c841f08f60ef421c862d0f9e107c23d847f058e18a41e4865e8cfb1b643408c950d861bba32fc12108ae1b6433e86850e1e237c32f882491bf38c4499465f88ce0d0c4d3865e9177108c44c48a78c6618d43168439023e1cec6818d1902c20b5400280431a1a0b2c0478ddf0bd5226625a85dd0c3911d671584748f6f18b41638635088e049c07787b7023a2fa40558d0d0012311c66f423b8be210e4236823b084630fc1f183df0c3a010c15484fb096a032444bcb290a2d223622380c69117100c02148339a32340c02147c3853e1f0c62844b5896e12d41ef4703888e10e42118c3f0c4a133438147cf8c5a1f3c4198947108e18b422380c7122d2156244843900860f7c00880c905e62792419cc65024a3194316812110591fae08f884682030a4c08047d3816a0b523e7cb3d0c5a237c223880d018e234a3e6c12715c509fe15085f108da0a343db827e8f8712d431247c1883e30ca3dbc44701de) (ReplayFast.packedGroup 6 0xb8c14540d18022029c2ac80f10196192c0f680d10696001c05883d101fe16242d640ff819615640f681bd1c721832078c0bb144216d2068c0110196029c2ac81ed053a021432584c3122610d40988cc901620efc02e80d10b5a13e467189ca81a314bc2d48dd90b1502c605f8d210b61029e00880cb014e0592056c1c31485029e00880cb17f5027e3d1809f014e070c52040a796e2027e0e881c51445005e00b807d8012026203ace1d0495004616a82d7057e0b0414e85eb002201d42d685b1194a01f405680b1022e26fc2ef407d85ae0a7416a82c1057e004403a85ad194a33246a4874a80eb0b5416082d7053a17ac15f8cc90c8e191432085571a8e01d46a487fb13021d2416a82c117be026400480330216030c1df885e80eb0b5416082bf18b2332403e80750ff639ac050809d00ba029c37d873d167a1d3203ac2d505820b5c14e82bf1a8e17ac2ab807d00ea1d2203ec2d505820b5c14e82bf1a8e00442f5807d013e134c2d980ad01621d242ef89d301a206240c08b9a81a32cd41068b06813f01f400482d5057e1914323888b092901f6006800b05aa190432282d70d3a17e42e1827d00220b5416082d7053a17ac2158ad4802303443ad860505ae0a7416a82c1057e00441df809f00fa182465285b480fb11ac32386450c82155c2a8827900fa042c07f407d803a1c042fc82250b85004666482d7053a1d6c068849f0c0a359416a82c1057e162c24484cd02a2228c30486470c8201f424a8011002e029a03ec40901e203fc03e80a6893f0b5416082bf091615140a8860881a31d6c16b829d0c0a359416a82c10bd60afc664846f1a3231bc0778e6b00ba12542c5849f01a210b414684010a0d1d6e16b829d0c0a359416a82c1057e1d6a24ac4950bfe36823adc5df15aa2ae43818177194a2bba381ce1115a9181616a82c105ae0a7415f8cc91a921814381874b8ff6182616a82c10c111c0e32386450aae169c0608649991a2eaa304c5eb039918160f0814f006e02f22f5c985036a364c06080bd001e001c1e8806c8a0f118416082bf0a6e03340218645022d0a2e1df838c8497338c32441cd800209040e68ad28483000456441cd83822ac20bdc0cb05820afc12086c709362614125817b15620734506424b9556383c50542418366032c56741178ed20902066c461075a197446740cb8582045c37087cf057e032c2df82cf117a226c22880cd0516230a08bc7cf05820afc06583ad022e1b5c2f5824388c20f9a08bc0cb05820afc1218117049619143b180db0d75092e16780db0496070c5418a8b046e2a1208bc243057e0b0416780cb093632b408b86050506141c0e18b808a0f07d428346058196045c1608c1b195a0afc3044243857e0b0416780cb093618141888763172e090c304c0b9191a03ac42d4605857e0b0416780cb0936182465681170e060a0c302823716be1c660e88b4e8c130b3c121864501b61822121c24314f22d9c11e8b5c8487090c53f823516c1090e121823714ed1c0e24d8a1f050608dc302460994fa29d40e889f88c0b2d6451381d116f1092e06582cf05820afc12581c50c0a2a6c5498a01046e1d8c30446058c8a0c4430246bb8d76070c0e58a888d7727ec0e28a008c132a2c50181c506222a922f5cc1b091a372224dc1b7036a122c35d428b993232a2141c7830ed9092e5428a8313f608dc3b18a8a846719741ef40cd84661d6c14186d7019908ce2fa861f0c4a1b5c2018e68819b17d4431828a819716fc16082bf0466223c06582c1019a092c24d898516f6073c583449b83820714599424b819a032c0fa82c10d8e1914323899b0bd5033606582c10dde0334363823f8382073451440cb8466032c11f8703049602d415b423f847e092c2df827f16b608345cf42b78f762c4213fc5230b4a30c2125c23f0c82191c16087b8847f2e7411f878d16210906304824103a632d2120ca130392287211fc23f16222d6c0e48b9c847f0b044c24233859e08cc13f82410582092c167823f174230bc38c423f8482092c11982b7047e07d45408c2f16f90ade1198d54848308cc15b82411aad0ade167823304ff2da40fa8b86849708cc16782c11702092c0fa8b6284670b3c16082bf036a06dc00b849b045a0fdc119827f14e5033616087750dde26543bb40cb8b7e0afc3e185bf0196036c09287091109032e06585bf0582033409dc11f0ff50336167813b01b61dca065c7d70b7e0b3c16082bf0e96005c06680cb0fbe0a44230811f0ff604ec15b899109ea2c023efc5bf023e1f9a3a5c7d70b7e0b0415f8035023e038401d87fb0fce0b3c3ef897b05221184167813b03a21d2c58e47df8fbe28540c089b08fbf05fc0c589ae8faf16fc16782c10f9e047c3fd87e702760a4458447cf857e16fc3e1c11f101d1f066fc8bf31b6117ae5d586470bd51eee5ad81c714691ee64d086bc8f6f2e743c6c1d314691dd650d8b1103862c1a2f5c641058217aa3a5c641059e0b0435e874b0bd730742f5877518491dde32386410d7900d601a80e08eeb047c72e4773852229b23b1c4c3172d1d6e0cb8ca4856f0adc3ad472d806e053a38cca8d170208fc1218b110dae2e82381c3d5035d1bbe6ac81cf039a292236cc3f71c8233e2362c2671625145625c85148d7f118c7164699818e297233ac5f1018e195a338c44f19f6))))) (q (q (q (ReplayFast.packedGroup 6 0x1f41df82c5058e15645f28ca10126162405f803703d5020e03a85330eba2cf43c74081814a0204206828b088a0462040c0a5023501d6052807d077e047c06180c1006601d405280211a4e365468f40759cd6004429987810eb2399c3bd4031872a2c92016c48d05d5004600882c101060cc4098855903da00b403a864b098602ac03e8ce308c22242016c011002f0b0416a40118106004400b82bf019600b401880a701022acc56c85bd18fa2bcc1228a68814f0afc44440818436032c6a9403182f6005a016c017057e004460180cb0106354a00bc01103f6228c0168017007a020464b815305460b6405c80b5006102066d78ca70c9500c601e85b50b660c441518099035a003c06c4017805a0344040803103f600b400b801101062bfc2d98aab015629541048d7315f102060538083005a00c404081fd14a602ac554408183f60044016801700622be40688080814f07ec0168011002e00c40f98af9010202e455640819ae616ca018c083002207ec016801701022c0c2a88d07114603340e08031061a1d1c5b58313062e2db405b89d4806300440fd802d002e020406681c10106341c2c6803107a216cc07e8183095607f452b80a913aa009c024403183f6020c008802d002e020468380cd030607042558b030aa2228c2c6874716d600c408585b31ae6029c02489d5015207f452b410b81722b02066c02d019a034605c82d4819b020c00881fb005a005c04087d313b6009c68380cd09562c0c2a888a30b1a16cc068804901fb35cc05340f1800a003c04c40d1861a0c6418b87471729012602484cb1a2903360b88189014e35b44ed40818bbe03340688b9b02e206245a2808113c503460c1818102d627d40408b4a819b2cc4588818f02ee272457e8081816e013c06c85b2802f00440fd808101e20a8c1ea802d114632345d680170455020611482d8805b07ec0418011005a32c404080f1019a03f4128810b05460f540a883f71946178c1ed847901a218fc2dd813b0b5a032426c816586b606aa068c02d010632c4040801103f603c407e825102160f544d48ca307b611e42f182a302a21184451864f0a8a034434e86d9000a002403381ab09b619dc079413b8c7e16ec2d684d709aa10fa085c01103f600b40418cb101fa033415885df196e18b4085813b0e05042e2ef8d6d027626fa07ec2d90f5608a46b985df0b6602ec0c28b311392063c58840cd81fa19e2040c7d50102020c0168cb103f6228c00880f1019a059408582291772177c1488888845306a40d7804f01b235a20b2c02d002207ec4518081019a03c43ea82d902172c5c1148bac819b03c41174081810600b465881fb0022192c2d685b5077e01742ec864b08c203c42f185e70c9e054411485bb175a2c5c116402d83f6020c09882fd098611040ab800d0102027c2d6802d023e326c3fd402d8102020c04f8441075a05940b4858d17822b5410c868f0d46290c0168bcc81030bf4261844102ae00dc0068165026207ec2a2808105b203140c985a701e2033425283ff0802137a040c1fb11460bf4261844102ae001c01b85450102190c31f8009023e042c224434f94be07dc5b9820514ad020621e834f077e16cc04080be88930ff432e44418bce0bf60b281fb114600443258441008a0bf41d683d100d634941518e1b017d11063258165048631146e5407d85ca01f20b2c1fb114605946058c9702a6010454c82670485081e5c980ad815a2dd20fdc207010600440fd40fd854a054407e41fb9af607ea103c2d30106066c0fdc1fb16b6081c5a241fb83f607d459d443588562d6c52d8209168910ae52f840983ee2dd20c5c18516422c440c589c8830b06144f4817f13c506160c28580872b2db40e08b8a87170b8c172838b00b9092e0d08d7c817b0b8c172805d077e02f207fc07903762fdc32740bd87160e24604838c810702f436380bd08c2302407f82bf0196092c6a781b50bd616b42878985197a001c04183f707fa1d02125c0bd1c8d03fe230824a817b0b341ca82c10ab2244c325843501fe047c0428461089218c46878d0d03b21c4c05e439585820aa420440ff859a0b0409a842b05aa03fc09285590c96004458b844103b21c4c05883951cea2122220c461112218c41608559197503fe16085590c96099c661807901fd10ae16080248813156432586190b5a14bc2c48d0f000e3932166c2c105a50096344802484971b1c723864e845b133426c87aa844b16c426685b480eb02e471084cd0b61004600880cb00ea0b4a078c4610c5e175432640a7967207045a0407d85c60a2c02e407580ea156436380750aae156414b8461014e00440658cc900fa193431786491962223c6518dc91a5208b4121842100120bf203ec0750a8a15442ab855900221184053811f0196332431f85d50ff601f4658899317be1124078834e80eb0a7414b80111c721184053811f01963324325864f0bc617543188cbb03d2089465880b91b1638842d884cd133e146403a8bef003108960f487fa82a304dc31c873c81ff02e472d407d837e10ec220844712261af4658807700fa042a078c5570a8a1b1c65880ab1b16006438083070949006600c8a8681a30efc16640a78022032c2b781310022032c66480a70ab210d4489864b0986034471080ab017216c42668461112213cc2218ce30b16) (ReplayFast.packedGroup 6 0xcfa1f8c53b0a7e256a00fce1d01c2007c21642ed83fa06fc176817b05890ede0ba8afc85db0bb40fe4395837e05ec165433f837e0cfa1c7c38f0a7614f449a438f929a14fc498433f942e32c4702833e85db06fc16542cd995a2cb20fec2ed1a5e21240fe82ed1a5e22f448c82cd053a0b040088e6b0b0e25bc4428967042a15cc5c842fd83ee297a0fec2ed1a5e07f447b42f181aa38d20fec2f105da34bc17e8848830b021c0c2414397262d240fe81f303fe297c5ba8d21179d00160028143071d0bf608f8423123203bc2fa829f18de346421b828685e30bb4697884912e60bf422b87c90f9625c44b7841d0526172c08f83b712ce18ac28e8663050a1c141f8891909d20e542168c7112ae0bc44b042fd88ae22f44b8841d05260bf44b083b712ce18ac28e86630a061c121dbce6b12310bf608f87cb0f92143c2ad83cb0cce1be448c42ed905e39ec4a4415d876e102c17641038bfe0572071c8590842340426b404b80960bb2033c0ef0bfa0bf2032ccff08e9016e02d806700ca040c21680e3138d153670586128a8b118c1d98c9d0aba1b8a03ec05d014a01f42c145278212047228ec457199514661e585570b5d0756045853d03a90ca619485128a1f025c6fd41b18a2203bc0d881af138e1bfa286c0df0a0f117c70b42fd85fa0baa26dc51b0a3a2f2a26bcce309ad10be04884da872f07443b0435589520d5212dc25b1b6d0e061cb838082bf04cc0af426f97de09bc642440b881617e4217431f89d2106418f450387e20e52280c3ad0f59137e13084de89db12d4289417981be05e226fc2631859136e1e58c0c81cf0d0c073413b8bfa03bc704813a89af0b0c2a68cd289ab2b3c0d988b8899717c426585e10ba217c40638de2865f0cbc44b43799abe0b843ea85d908c2108c2f888670c5a390c45d861d0a46316c63e83791c3a1292265c4230bba140430e446b80ba11ac39b432587960c92073c39701cd127e59e8808892b2cf4401443f8846178466d4383873210fc1c142f585ea0f9223cc5e10e2212d42244475887621921a6c5f5054230fa01ac34d0069119e6438265078d11262fa829b0c4511063ea80d50e1110fe35c8d0a871b0e3402e42f385e60f9221ec1b311790fee5f783fb190910de6038d28883704d46a0441181aa171471a43db8a9e35121ecc5270acd0e5623388a487232a5c01a438f80ce1fe21afc41109b639921a5c0c70cc90cc62b085d2861304840b841b19c120a6414381b1035d0c1e0528c1f19110bf6126828c85d717f46c0420f94b2083c5a942af98c637aa152cc8f10b90a4606a8087051714d40b14269814a1aa2128c4ed0b4501861cf806084930f24597422d845a33ea122c5f9050d090629e86dc845f155428185b4845b1c142b98050845706b434c42298be2356c6b04209886e110c32641fb81160d7a0d8c21f06b506b615e856e835309246c84189854a19d20c2c1b11b59060e227862b08e905c60858c7082cf06cc120416399e209da0aac2490cc90546063885c827714146ce8c730e8504666a181bb1a81042e223866481fb0f2c3a240f581223122078c11f1b55036629a8cf104e901d60518074819b07c40f38e051b75028e1bd83e08103116420f89b9096a1302030c41b00c209a203acd3f0ebe0d2c70c40598ae603d201ac3bf014a01f403a808100b2033401a813b014603c41ad80bf01fa169406c809317c90366052807d06b606ac0d783bf017e0364041816704fa2eb2078c13501e2042c05a8cb103ce0542085c00b077e0f6405f85a50a1a304425185590131028e1df80a500fa0164066813b010201d4051810b016a0f642d28ca0821704d465881e70e79028e1df80a500fa0164066813b0216020408f835b01460abc28681ab014a036403e83bf02ce00145f240a3819a02941df807d06b602fc02c8081023e01d408c80a2827704c4188835b017d042e0668059014a01f408580ef027606a40d385a506b61b5420583ea8277029408580cd00b2020408f807500fa0efc099835b014602fc08cc09303763504001410b819a029406c805900fa042c099835b035e169436a830902cd042e0d3875906b503f61df80a5194100d60708035007602fa06cc57b060d03360408059023e02941df80cd01b2328400185550ab214cc2be857b0b4a042c07e81631ade00140aa818a821721c443c8e6710fd03f60b68173006e36f2066c081023e033406c8002819b020408f82b5014a0efc066838f0daa16cc21b83ff0c32010a066c0a50102047c03a807d077e162406680bf19be00dc71b40cd823e029404980e1019a2f9206cc07500b206fc0828d4080b3020403a80d900b20efc2d880fd014a0efc05f810b007a34d2085c577023e02941df8d0f0216000a07ec11f01f9016606c8081023e01d402c80fd816a288450b81f10005016606c850d0102047c03a8059026204d408c8b0303d21d5202cc0a5077e02fc06c850500fa03f40cb8059172d0466052811881fb02941df80bf00ea042c07e41198afa1b547308309055e1fe2085c1bf1606302426e838e81fb029403e83bf017e020408f8075000607a40498589072103c609b813114dd03661df85b481a327c45968189179503360988137175a1d72053c07d06b6030a02cc0a5017e024c0478d2700b1020e68f834501e101d603a8083014a)) (q (ReplayFast.packedGroup 6 0xb5c07582970ef606a20cdc3cb0d12011c08f80eb0e4606a2075c45f0aa60bdc2f480eb19fe0f7a0c5c0470316047c41c418b808e1ebc3448839098a1cec1918d030352098c17d413f99ca011c09f895d008e25ac29d82bd03162bc40ee84d4827f04fc137818b057a01d40008d5315e2093412b84931bc22b7a0c5c62b057a062c29d8e270e1a1a0c64f86fd01aa04f403a819b0ace148c31a865883372e740e18b7a831f05b439c418b808e047c421413f857a011c2b5813f12b6084c5ce417597e637e20b4c42105e504f622f8df482530c7407d8cab08e502ce71d86ac808f34bc023812918ca04846648810808f0b1c0238129016639ec4154047805e181c22c813d09be39ec414845918ca10c430089f30176208402384e90fb6146c14a8778828706fc16440759a9e01d2094c47105da04a42f08143084e181c22c84df0e2212d430f4143825210c426f8a9d065a187a094cd2f08e2036c303843118ca116409e84df079e0f4c05d818b1102011e5f180468167137c62140ad8736115c315822c80c703d41ba4055852a242a025cda70095011e54e81af034e0cb426989e0804f098412a82868047009c5c9801513e2011c0118b491aca2f3c02a8bcb031e165443d4055808e009c0118b2b1691008e0238027172600544f8817510f6008c5e5859f086e2f1a011c015004e27c45c981750e621ccc01184b303fe2f3c29184cd198e12942f7829f04fd011e0138b93002a27c452f8139008e2f2c0c7887b0b2a2f3c3d98408808f009c01184b3027226a417e4027808e009c5e38b931796167c00a89f10632249c19c894300c6015449d839905de24c202acbc717262f2c2cf80a51051011e03180230286065c3ee80150756337a013c43700c500564f8802317260054013818f179616940ce402780aa00540a1802714be0b546b28b2b016616ca013c055002a2e4c4f88359008e163401185a70b4a2f1c5e58319004e19ac348821903ee06fc6a78b7480ab02b45e78055025102b60948169002a16345c9814313e2008c2d385a5113a2f1c5e5829d06322ecc0d782d903b602ac52180ad04321a3c36f86a3090a0ba46e38bc101f60f72094c015172627c452f835914be2e4c0948bcb02d2163401185a7178e0c640cd8b750376290c72a866b0d221ed410c419b94be07dc5c941298046169410740159726050c4f880151796063c09480631aca0b545e78595023e1f82094c14300c627c400a8bcb1726008c0cd8bcf0b2a063c0fc8b75184e076c0df81291659066e5fd889c80c72e4c1008a5e802b050c00a81c880ab2e4c01187dd03f900564d48023033612cc02a8014804f008c69b80631486009c0f28b2c84070c4c10141db83b6309a00acd79002a134c60a84b30a2e10a409985231ace17bc15642cd80520d5214fc6330cad080e5e189ed062e2ef2094c4ab0251071e0748a9683330b8c172838c80df12ec731402382862f340cc82031726071c0b48197032a2f2c4f8859b0392140452181d104321a3c34686690cda348452f8d4f00462e4c5e681d11caa01bc18682cc841f2f3c1028b92840706640e481e98a5e32ea0e4c19d1725071e5c9819902861ecc0cec203179d06665e689a9028606642c681811726166c5e58197069d06060cc858d16ea2f340a18b2d03922e4c0f4859d0b36000c5e38bcb0302066e0cd82d28303000c2ef817f03022ecc4f8897f053e0cca0cccb75179a050c10781c702d206640ca819317260fcc4f882d90aee297c0558a4300e2008c10c868d0cda02341ab80b3178d06660e3820f16ea050c5968b9303f22f3c0ce856103320b4a0cecb7502d22f340e484b1033a2e4a2b0c1af0aee0a7444e8a5e833b067409489f0869f12e417ec0551af5083e1f980030aee15840f641c796ea050c5c981c71aca0bf20e3c1c71725015e1a7820e80ab134c6b5805700a915ee0df81b883e707cc5c942cd86a20b322bbc409172515861d58a5e8abb18b468b4129804e04a22a8c43b0db5153e21c86528a7b10ec450405580aa2c2a29cc4b90de10c4e1898bbf063227aa189c313062a27ba03ace470cb101b620f8074801f003c003806c8a63117c25a41b7837e06da28ec4b90dcd140e240811c8a03076426e41f383e62dd21eec3dd154510de0598ae283e707cc5a443f18a4616ca042c08503cd0f6625e8746875702ac5714359840a2f3a0e3c1c716e90b360438bcd03e20d641bd8bc084db397c5e5426b8d8e2f32120c5311a1907f60fc8b74810b14a40428c390379074e4118539105904fe09f896d0482257a0e3c1f9179d04fe1f888b70a7222ba09ec26d04d6386206dc0db05da07f420588f681b7007c17681fd037e036c55183f708c204f407f8d40827b06fc521813d037e2f3432581d3059904f66e58b2d038e140201dc00115c1007e00f803b1a5e23da01dc01f05da07f420588d8803f0bb44d481fd037e036c551813d003e2e4c09f8b2d1a86073c646803b179a117c3508e4107b104f60fe82ed01b62a8c0df858d172604fc5968d43027a073c6468bcd06a2117c1e5836d06c62f1c5718bc10e7e0eac4f8413f87ee06fc6e5813f03720fca00fc43703fa0bb406d8aa3081606fc4b889731092172c08f8bd1003e32b401d8d428a0304145ba443783fa0bb44a4840b837e140420f84590862319412483d30172) (q (ReplayFast.packedGroup 6 0x1ab46ff8c770d921b2c04385c50d36318431d853519e2243c07785f505360d34033828880cb0b2401cc19b057a009c3fd811f03360af401387fb03360af422784170d5a019423b80d5057a1b2c35886c907da171401387570eaa226c735873b18de22d40b480eb07ce22cc45682e700720e020eac1bf03a61b1c37787b71ab1074e15b823f0ee9066e0a1844f0c56105c6f586cb18c218ec0d584ad0d921a6c6ff84770396035c15d85b70462066c2e686270d2e08720bccd930a4e06d209ec3d1136d01d60238075027a009c4b9413d804e011c03a8949008e009c03a8849004e011c03a896f057a22f431587c90f96389c382870b0d361a2c08f843d04260aec0ea891904362584216829714ce05e203ac027027a01d44aa413d80ea04f40138976827b01d40138853004e074c03a82bd0dba11bc4bc84510da61b2c366811f189a1b0c3558df9021e259406a826f027a117c4ac86d1075213a40898887123e0d845748aef051e03bc08184010651074e03a82bd0dba009c22885e1082e26d46fc810f05e22592030c06110f901d6013807503b6253c15e81d283b7009c03a894f057a23040cd897480eb076c352807483b7009c0ed82bd082e091c63b8deb0d961b3463086ab192a365c46188b308ee09bc22f831d1159076e4a984150d5a33b412384770d9a24dc3558c9504de117c18e892c83a723043158417199a31dc23b841112c501d603a80b3103101d6013890f057a226a032cc770db9016e09a8c4f0dd9009e013886900e9009e013804700ca016c35289448357113c157406781de073202dc065004e016c352895080b7019435280271056113c032805b00ce1ab43658c4d18c231d42e2869503550736211835e811f011c4834065811e01942f885e1084618720d8c4171206091c40c408f811e310c032408f80ca098c02d82ab0c3617c46624065804e242a02dc05b00ca1a9403a406580b60194047818b8bc2108c22441638dda0274010408f8316000c0a08027008e251402d8299011d01960328163008e209a0b1c04700ca009c4a2878f0a1213f43c88c8f0cca016a032c16300b60b240a0829900ca20b20b1c05b0532019c0cb86a5011f009c0c5895100ca000a02dc08f008e241c02d808f80ea0a8c621405b80b60b22032c62b08a21ab436486cb0d36313463086fd193e19fc31d80d5010e1714145405b857a009c48682bd1216178415381410c56114435686c90d961a6c6268c61193e1bf4148863a804f016c3008075008e209c300807500b6011c0c58003128e115c3c8878f08da058c07780670bfa009c047887906be0a54210892509de0a142e282db0d0201920b1c0470c0201d4483805b80b6180403a882d00b6114420a8cef0d96313408780d50c02062c36e80750f361e74236890d01de019c2fe808f10fe0d7c36884211255016e02d860100ea062c001844f0c5604fc29a8def0d96313464f80870dfa035467685c5008e049c364869b08ca204407687db0da2208464281d3104620a41ab835307a226244ee408f8bfa050414c851103620c8410f8221011e36e4332850b1a42267c21c8db503d5016e300844f1bde1b2c6268111010e1bf406a86c90d3618ac09f853519da171403a818b0006016c077806701da019634a8065023903b60a0829902c5016e30080750ede1dc46f786cb189a1bf406a844f02223184364862b027e062c001846500b621cc15982950da224045f7890319f60d5c1a9881913ba0f444d1405b889e37bc3658c4d0222021c37e80d50d9a325436186c90d3618ac09f853519da171420a814119e207ac13b828f00b603b40d584e1048234842a641c985be0f5c4ee41ab889e019408e8403081e197c32b4065888e0192076cc4d0222021c0a081ab03d606bc07682ff0806090408e41af888e042423a85891b6506761e5886c831706fc03a82c882d3171428640eb88420bd2044c453086501d615e80890dba06bc15e81c90d5a1b2c6308c4d0d920fb423284570c561bf464f867f0c7603542e280750a6a021c22b898d031627741a083530fde0f2c3d340758d12318415e867f0b8a313437e80d5023e01d438a81a9033a03ac0b487e90fde1fb46dc80e70fe106be15e80890dba073420b86ad0d96313463081af0ea61d4445f87f70e76091c37e867f116203542e28506835f0af436e86ad0d9a325435586cb189a115c3158ced0dfa04fc2e280d5035e047c0c541cd8112072615e80470e9a1d3c3f9811f0e76180c06f8d5304ae062a0d7c7f51b321fbc137845f063a1fb20d3c0a504d2103408d413f9c5637ba044c13f01120b5c14b826304c2062c40e4089827e06bc34481a7023e1ca40d4808901d620f2044c729082e11446fc87c1189a210436580890746342a0d7c1af057a01d415e82d704c6098412f81cd0e9215ac1b78baa835f0af408f80751c4a21320d3c047034e211c0b88916834f011c3f5413f827e069c0cd82d7052e098c130818b1035069e09f81a703361a2420b811f0e4e06a4075883b0f8220fc2be8db9103503ae1e580ea834f066c059884b023e05c440c419d8402082c5ad419b9bde1b2c6308c4d0d921a6c22b82bd19da18ac64f86fd0b8a18ec0e580d503a20aec209821b04ee104c5c38ccf01f626744f1413f99ca04fa0c5c3231a060f8a09fc13f008e062c0cd83cb0d12) (ReplayFast.packedGroup 6 0x14c03085bf11a60fec35686750d9a325435586cb189a23444648ced0dfa117c18e408991e223bc12388e4810b19d408f8d190b7e031c34484c50646297432b81611a060ac42fb809d1a96010c69d8da50b720592039c08907d2091a030c053069600d601a805300e500d659e805300c2235459e811f1a92026c63786ad0d96318436483ed082e00d402e801111fe23cc3b58dff08ee19fc39d808701aa171409e83e711c60be407388ec806b0efc042840d01d200d2042c0a50dfe0e42030c05300c201ce59e88e080c3014c030811f00a63524735809b00e6161c35686c907da2cf447985730742038c573838511da0f1418088e280c3114435686cb189a0182039cb3d11f5018665488d480ab108c2f080ed033a1a8422f817502ba13cc27b405382c6018402a80df0072014c2f38d87004e18b435f81fd08c2105c237890310320e9c03980850566093406a81fe810b0504042405581be00e40298163121a1ab43658c61004e11443158dff010e18ec29a807d0566015203ec0271b7d01ce043810d1755018601c890f00a7014c614805300c2058c2ac85d701de009c03e814d0bce11840fe865b0c62343c0988e1909ae099412c85ff050d018606f80530072058c3cf846100fa009c2f3864b0ac6157c29a86ad0d9e1bac10480ef08de018438883ff129e254c4968e150b4215c46c2890880a7058c01c8027046201cc057805302c600e43ce80d78bfa03bc704814d02a9014e35686cb18c23134364869b082e058c228862b1bfe11dc33f80870c7603542e285350bfa03bc013868903e207b4678814b035e034c146811d00a6016a057c231004e00e40b1807308e202ba039c6ad0d96318462686c90d36105c0df845108ca25543158dff08ee19fc015863b134e035c116807306a602342488184815f008c0b880af0a15037e01c80df02b60914487415b81be058c6c7846f01de17d46af818b02b612dc19740df81be1a940b18039121a108c2f086ad0d9631843648417004e11443158dff08ee18ec06a8e7707ca240c29a808708ca0d5c1a9822d134a0f446f340df8072037c4868039082e11dc06a8e77036105a64d383530459037e01c816901be25520b4c0ef08de05a2032c09700c9037e14d82eb0bea03bc23780df039905a62fa829b0d5a1b2c63084170cfe11dc2e280d50846062c0f183e503c239dc35341638072000c0138ae31726058c5218985015610aa0b1cb93010e0744135820682b7176c61585f5054e0fac2308d5f08d6062c06c82f709fa338c0b440df854e0c8410f82eb02b617d407783eb08d6062c2f08163032e037c107424d90e61bd448542458c5a07e202acbb300aa21ca110c22104890536013848b029a1554687423f9b8e2eca0c2cc9f0c5618ec0c282ba845f0a5c17580f10d2508b622b89dc827f113c09f40eb83a203aa036c45900d9087601383948433009c1764217808e102a078c02701e1083e0138cd08417009c2b74205804e38ca100c04705b107fe0138a9883fb009c66941f9804e32da0fbc02704e90786013827a83bb009c16541db804e0b120e9c027058d06d61b683d88337011c634418f804e09ca0c1c02703c105f601389a882eb009c2334169804e152a024c17d0091057620384c681d71e941cb40e3889a0e0a06cc42308f101d631586ad0d963134364869b082e009c6ff86fd0306021c06a80d880cb0cc40f840618bae038a01cc11f15c6009e01382bf008e00e4413802700ca18b4332806080cb011c01382bf00722522030c027057e023c01cc0610072009c15f82c300ca000a030c061004e155c01c8451057e0b0c0018047024e1ab43658c4d0222021c65e8c0902cd018601c8027057e0b0c001806100cb208c0ba86ac80c3009c2318039057e114422086ad0d961b34626810f0bce09bc06a824305ce20ac41480eb104100e601c8451004e0afc16180030d5a1b2436583ed189a37e4088810f010e035401384610bce0f8c1ff8857057e0b0c001806110c212bc70c86c703a501860018937125a155c1e5842f04d232f40d981b512820d041ce837f1ac608145aa40398072114401382bf0586000c35686cb189a37e408780d50bce118412183e305c201d40308793129624c436882f910f6019440c406180ea114401382bf058600e435686cb189a043c06a80031bf211842f383e304860b9c08880870d9a1aac0758061121503ae1d48c950d560c744c54061804e175c1ff82e1057e254c3cb89330a8a0be449e806500c101d62288027057e0b0c01c86ad0d96313408780d5000637e423085e707c60ffc12182e110ae1b3c3758929124e1e1449082f904d2384c4918573042e21dc48080658806100414c851114ce087c0b140398882009e01c8047004e25cc01c802710a600e40138955186a009c01c82bd0dba01d40d9811f08a237e40888965010e0f2c1378065018225644b48d93073a2b1201cc047004e00e44248027008e00e44a48039008e009c075891881db156c04b83cb0a7903ae14b84c480cf04cc0c74065877e18a201cc027007220bc03280390c56113c013841700ce254c6ff847718ee04fc06a85c5121e009c35686c90d3614d404389530f421e7c03a8d7501de03b444086d1125a0f44210826f1a0208bc0ae85b1126e25042b8835700a1019e013803900ca105c6ba862b089e)))) (q (q (ReplayFast.packedGroup 6 0x1a243d08005002202f40918005093a123c5d1856d0019027e0dc800d800a000c006848f010a045c0138156812700140ee408d9c3e0dcc1d885668113127400d81b9003d021604f81ed000501860ef844a803f07bc51b80038dc2021445e8061000621a400f40618dc2022200fc08500c2007c37080e31125007e0428061003e0184063808d14ba1fa2046c08500c2000c68280898d32224a042c003006a005c3f440618dc2018444980350fd201863708003002e1fcc45c8297004e047c0788c6715b5010e04883490475005e00b8089053a010c0428061000a084436e404381120a5c0028cc900862cf4447404381120a5c14e8461000a04ac10e8042811300ac04480cb05a50226044821d05b1022601a8005005633243fd4085806a1f92038c07f09e9014e1d683cb1bee16d42828b9680730eb411940178c6e00aa002c039035a00e4013801705a2001402940398072005c262403980e2001401c822b102d01c600280da80a700e440b4005800a00440154039802e04941004005800a0b0404640058056001410c808c800b02340138699000a023402380b2800b02340138699011a009c33a808d004e011c00b80530072047c68c800501c200ac03887650ece10b2038cd19044e01c43be842c80e304c4251823880a7023401380c7008e005c01c811f02be01c4015877d00a61cec43a8085011200dc0b940898a3a14542678654810b005c0b68dd715ba1cec00380931b9e07aa038c11f011a009c0238017034e017401580530e761cd428d808900e221bc187808480a704c40294089811205ca01cc08d008e00e2079c21504a103b61ed81f081d30ee419a40e78bb2066a071ccc901b5037e67185c0819f34fc29b81f0816700ac48b40b18b322e32057c4fd0be5023600b82d2811300dc0b640678056019610c8ae280a7126403340398056205a00bc0391a5e0f541518017023e014c2df8b3d01b5014e1ea829d0552019200bc01700720aa414e8d2f005602240298914811300e414e8d2f122d014e01c8d2f083a0a3c15183d500a600ac06d80c70e4217b433140658056245c1fc891480a7025c02983cb0ab6019428782cf016207b2032c0530ab60f2c01c81a50b69014e01c80971a5e014c160856303e2067c011405380720a8c154808d059e047c04480971b86117c23680c70cae196413c85fb0bee014c03283f71cba0514629408d80720aa414e83d51a5e37b4015828f122a245c042c5cb050a244440c40399a5e021401c80db052e021401c8918810b00e401a881f052e2cf440740398072332431681f906f2021201cc0390056023414b8918811b00e4044c02b01b500e604480390056022414b881681131a640c482b0810f00d406d40858d320ac203ac08500ea05bc1db408580ea27240b589d080eb278c0b78b1080e300d4441405191ea19f44b6402b8056004c044402b802600d40154013802600d40288cf70ffa33dc34c880e80a3004c02880708027004c03a820b004e37bc3658c4d193e1194364862b027e05a401a881480eb082c01a881b00a3021443480c714ba02bc04280130c5621a4063885d0ae217c403a88a9010e00d42288b3d0d5a346c40280510d91021e01a8494810b021401a8852810b08140678035167a1ff203acb3d006a200c338880880e300d459e880a80ab0f2c01380971aea370c1e3855b066e128402a81410b6a08941778a9e8027004c01a80890057082c40e40138026105423b80d508be33b42e283e705ee18ac09f85351bfe021c70f80711c1a11441fd8b3d06a200d4015821b00ea204c36887d907aa07dc3fe4075843601d438b84a7101d01d614b81f680e3004c01a80710112207401a884d08be0a5c03a842117de0bbc64283c501aa097437a8cd51a3a1f9203ac6d30d9a325435586cb189a00d44268451106e043c1d484e90226105409440718026105422f803500e202143698cf707f601d46764071804e18ac00984150c02117c1a8803508a21b4c1fd8ced08ee04fc36585c501aa14d46268111010e37c4015821b03ee0a8c26d402b882a11dc22886d30d963134088802b0d9e1bac23286c903921a6c67685c70b9218ac09f8035057604b403881cb0a4202343378673041a07d433086e50a8633a427188310742037a03ac4770d9a20043558c950639004e01a80e300ea004c59e880b0416206a009c5f110d21a2406388a914ba05442bc85f10d4211b422f80b30026007470e80f317de0c2c0f140b382a2108c2658d29191501d607180e7006a213c425862b07f6105c0598b3d106a06ac3fb880b0752171403a82971035039e434867481c7038c01a8850819f108c62885c5019e19fa071c03510a6105c23b841118ed037e59b8cee815f00d440e4089806a2cf44064085806a127a039cde91c02249a030c4131725014e20085f71865010e6a080ff1a8500d659e803500a601844634035967a014c03080350cea2c5c042811f1a3216fc11380af00e60404052843b088a042408d8403081a0e4c2c4804311f20e94305404391a6105c044860f0085022612388e880e702bc0308053023e00d468c8227010a1ab43658675162e105c2df808901be01cc47c88e7074a18ac4c38e4481bf2c5c228846511fa23ac6e8834315ae261c15c815880e716fc20b808900e6232a057c053006a02140308819006a) (q (ReplayFast.packedGroup 6 0x25c05f803b006e05ec02a8c128077068c2da4037879600ec2ab80371bee153c0fe8172806f00ec09883cb0aae010c0048037008a111c0864045807601146498172808b0f2c01d8557001200dc02681310086036c02280b508c613c41b88013068e014c3288861004e052c24484b90b161462029c131032e099c07084f902561462026c46302a604fc0c180131b4500ee00483cb026200ec08f81c70182030c02680458796002401b813100a604540a980450aa100ee1e580090286015c01d87b5006a10d426c87a9018604844a4404d809a03d2029c3cb0182024402940578012018c04881230502015a031c3cb001202fc0b185b2806f00f401b80be80a7071c053403b8262002401d8091012a032c02982810286015a029c03b00a604c404a80cb012215d42bd814307e5014e09884bf01e100ee1e5803b02a2117c0b2837680770f2c00480c1023e050c05f8037010a01140ca81430869002622f8008804300d44a3400980760084004804500a606a40bd8097068e304c0138d0d0109014e01d8021001201141e5813f097216d2022c4bf027e04ea010c3cb007604c405080f5013a0084022817b06ea056c013809d037100ee04e80a1079604c4062803b00420114031403b818a0f2c02985af097200ec004814b012e05a453280868077028404e80c50282051c0988021020e11bc0388141004e0214055803a80a703f406280a5013a02841e5813101ba014c01381410292051c0af8021010a06b4054812b0b16019c046808b18da088c0d885c2825713e46ec40538796031411280c507960374029812b014a04c4078858a82d305b400281d281fb031407e40dd813a0284296852b035d03160d58423013a04ec0828557079603741888169006e031206ec557013a02840988147004206c40df836d01ba0f9a0dfc09d004e04ec0dcc105040d06c6138825b01a506ae04e813b020a12fc05083cb035606bc1b181b1006e052c0138206836302840d5809d0276151c2bd83cb0aae06c40d78363018906c604e813b0a8e15ec1e5855706de0316062811f0286081a0d7c46f1a2204c401080f5035d06ae09d84bf079606c40a5802702e206ac10341b1888610e401e81af808a0dca0d6c265049e034a0d5c36d06de0f82024c4a9062e01220bcca3b140a08f452641119c0a04ca00bc94f0222005c40c4071837e01c2067c1bf02f1000e067800280a706fc02940ed81da000a01cc1bf007106a6192800280ab01540014005800a000a03ec07d0005035e06b8002834f157400141a5837e1cb200cc1bf0031020e0df8082833b06fc1254199837e0e1a0cbc1bf0ec506360df849a831706fc4c24105837e0412075c0eb000506260df88c4830b06fc613417b866e000a0bac1bf123505ce0df83ac82e306fc723416f837e329a0b6c57f000505ae1f7800282d306fc6d74165837e1b1a0b1c1bf133905860df8d7c82bf06fc1c4415d837e2e020adc1bf1a8d05660df86c082af06fc6564155837e13720a9c1bf181505460df8c08829f06fc36b414d837e2fda0a5c1bf02ad05160ec800282830504001413f837e054a09ec1bf029d04ee2ad8002826f06fc2b54133837e15b204cc1bf013104b60f8800282570514001412983ce000a092c1bf0acd048e0df81dc822f06fc0ed41138ac6000a006c00d0005033619f80cd0005025e04b8002822334bc087c96f00a320644218943045e043c028867512d5043e4a185bf12dd00560cf801481f30194002810f022232b4261898f01f104460028111097e054c605804104850446032864a821f00140c68c0b0d8a090a059c0950165037e5708aad039e2b42006c00d01bd016e006805a81af003406b404b801a012a086c00d0a05042600682a48203003409d40ff801a132a07bc00d087d03d600680f481e300340d440eb801a1522074c00d06b5038e006835c81c300342f240db801a1202065c00d0e7502f600684fa81670034216409f801a315a049c00d19c502360068cbe811700346474067801a1292010c00d004100ae0158067023e34bc4244063801a018a044c089011608d40758a7481171c6450f40898d7607140e58235145501be1418089046a01ba044cb7f1472070c5af406f8d7629f200dc005000605ec0ee400b8036002c01a871c8017002c02e401d8bfa04cc09b80ef0519002e00d875d026204dc005801d01c2011c5d6405d8f1e006e02e801b00cb00140bd800280bb024c00dc0050836000a009c4391a450046006864b00de11742138620801b003401a8011002e1c6a006c00d002216fc27287ca8023003438f803509ca1e42006c00d05c601741728e2300221e82006c01b0022004c006849d092e123c2b280650a261e1c3ce878b19661e52032c00d01d2017200dc05d075e02cc008c01100560014001849d091e15b45d1801b0f8e1ec429f808b1491006e17080470f5a0222008c02b000a0174170849d05c6123c22f801b0c2200442b38beb00c9006e02e82e105ca1274247845f0119004e006809f0fa2006c05e80130f8902f6697801a813f003407b800d0036005c3bf401b801a1e62008c0b901560662006c011000a006c006849d091e048c2b48ba3013d004602e801105c609a438f4011802202ce3c880350e3d0046006805d093a123c02383bd01ca06641c58565090602ac6908084801b) (ReplayFast.packedGroup 6 0x46a003c02900b6007404f80070c1a134c71f8048800f00a402f809b0bfa03bc08b813f01a205fc027811519ba09f4069800702a500a61a5809b00b6007404f8029013a183401684d30972019a04ec05f00da185c6e9402985d6093c014409b80da028c02d801d013e023427084ef00be0d2c04bc01d05320c8404f809704b6052a04bc01d01de0a6411081030bfa3794190821f000e037c0a080eb023d0236002807c810b0884080405b80b60014285805280b7029404d80a3004218ac032806d00b6023435a8c6108ae02b4713863b026a14d4002809d012e03b4042800904821d0c02940a39cf618b43328025800a014a005c62d03f2002c012405b800a03d2003c05b000e010204fc6750536027a036c00500da3194090882080e7161c0784071883e1164017860701460332036c00501f2208202fc00500be01c43ed405f80be00bc0ad806d00e6033620f845901b60332039c00502b62204017800310fa01cc28d862d03f20ad4435811482b7001422c8c010fb5017e5f6800511020014001887d00be01cc28d80a0827b16ac02341398226043c18a81388043001401040f9800a03e2023c13d008e0c540654157800a055a09ac005006a24ba070c131026a007a06fc0e7002b038400a80de82b305940a3401b8036080a02ac01b00a9055e00d87cc818f006c063415380361efa0a8c01b04d9053e00d816a81db006c076414b803608fa068c01b01a1052600d81a6828f006c10340cd80360332042c01b010900c600d8030804b006c01241438036341a024c01b0091022600d8088827f006c593413d80362f0209dc01b16d504e600d8b88825f006c328412d8036193a095c01b178904a600d8b90824f006c5e4412580362c8a091c01b1389047e00d81808233006c5e1411780362e3208ac01b1761044e00d8b8a821f006c4ed410d80362db2084c01b1671041e00d8b6e81ff006c5a940fd80362752050c01b179500560e780dc800b006c050800507e6062c00a40a1800a059400d80a081f300d449240f5806a24e200fc0b1003d03c600d8bce803f006c0898097003d008e00d802281cf006c08c40e38036005428083f281c3006c5c940df80362cb206ec01b1799036e23d80b908fd00e600d846113960ff40be80391325032e00d8bc68163006c6a0408780360fca03fc01b0c9501be00d8ae2809b006c06f4047803627c2013c0150037006c002804d008e009c043834b00a5013600d804c80cb00d4087401b8036045a006c04705420194625800c80cb0a8403f40578a52049200ac0151725015602a859d016101565e1859b171501060de858919cd00ee01e84b9029500a6077803a802b1bbc00a80650196292c0eb8a42802b07440e18bcd16f6005402b8bdd00520104129806e805307445e6802702e62f4c02b8bdd002a070c5bd814b027a123425c8e5117b62ebc11b8bbb00aa064c4fb80291699032e37780651492147c5218027002a015c0b98a4d148a12b416e80db0196052c24684b91ca2291c51d84c9025e08dc2db8a3f090e067c34f82cd1365032e00a80410195036e00a8027027a0624065c25302f102be486834b1059004602b81970109003622e8427008e02bc00885cf0019031e0988135030103161b48136818724fc1cf892a818317d473840bd8a26017c260407f8bea109c3124071806a21e2037cbaf047a2a9a001c42701820924073822900e2011c2368459086217844f9807f077a031c10b806f010a2174001852f0db101fe2138bfd017211ea038c0c30e4a109c12485f100e2217405e8e73018d01c602380c30e4a109c060819b049208a403881810972038a038c725099a011c06186b3084e03040cd8249045201c4062807f0a71031602384270182066c124822903d101c60d084fd0a1201c40c08a4f021101fe5fc858900fe1bca061c0c1084e011c09881350016030c5f680c504520602062c5db0335030e213800b0be2092473940c1879a017c2f88459117639cc260800b01fd02ce67e81268053084c0144001800226f2053c15102e230e414040a19a820012047c08f014200bc46c40a1811e00d43ff408f811e001400a80a1031a0fcc18882068143001400a8119000a00540c08071017201e40ac408f802a2b8a024ccbb030100a60148048811b0e7c343408b831e002a044c207025101c650b812c80df11640238bb5032237141bd8a170005015e091807100ae0a3c0ba8007004e065c00a81570c8a053c727806e80e301c429a8057004e065c00a81570986053c044407d806a2512038c175000e1cac02b8027032e055c00a807d03a201c203ec28f02ba0052038ca3b046a2812032ca29038a2922031ca0f1cf22bc202bc0570c8a048a02bc11702ea001c1408027032e0a0c1678e8280ab067c0d24053806a241a028c185017d01360238005104e2cf400a40458b262f62021c34b010d00ee2fe828c802b009c02380150036236200ac0350036009c3ff4009806a00540048027018e19940474009802a00ec00487bd034e01441098b92807700ec00480430e5e148c2c284d903e5010e02180090f7a04e426c87a90045010e04e8589008602ac0424043826202cc042403b802a0ecc1a28d1f014a142c6ed8138802b00543de8037806a2522015c09700f9005608f802b01f2019400a82d880130f2c00480370276))) (q (ReplayFast.packedGroup 6 0x1bf4342870f1c5218ec67d8535001e0fec0688028801f116420f84b50a361304015801a80170034270800a801b0024002800d0c56115c1de8c2d01aa1bf4342870f00aa18ea006c5c5000600b40038459001613ac274805f00da0c0c059847c8017000c0168009000a004c142828f09ce03540458bb505ce002c014806c8017139c142867f0e1a1abc315845708321bdc1fa80fb063d00266648012800f0004003800900260c2404d40078026002400583af0776107c003801701de367c22c800f005a0ed4006806c801f116400780d8800f0104003400f81de0302006c4ed09d20282005c0430025002601a801301de00040428037060e001a000c00100ca00241d0800d0039002600080650ae60df4039800b0012028c002400b801a01f2004c00d000201942b9837d002602b403980a5001201f2000c00d001e00440ab805d0026002c002800701de17f423684211846340400a8001019e06cc0358d6f0656041c08480ff02ee017a00ac013013e00b433e80d7011d0046006803502ad003e007803501c5003e033800d80220014006802d001e0cec036802f00b20192008c015003e1174008814f00c900560098cc9001e0e6c2b9845d001a00b400a806d0602227c27484190d6e1aac18d82e7083e233c30a85e7052601a200acc0101c50036009800f00420e6c00a83cf00da000c2b9889f07da1ba4079805f08aa0d0c35a86b103f601fc00680ad0009005600180210ae60df42c68587001e0e6c095400f802a00bc007801706fa034c2c383c917da2f641cf806c801f00bc0328003005a005400c80050ae600bc1be83fb00da0e7c1e4800f1a7204aa00ac01500260c240754015805e029c2b9837d00e5004e00980148043000c00fc02f002d004e009802f00c9006e20f8469010226e429880bd09a230b40648d2c803300440a44015804a01ba009c06f0026028c066401380de004c03780250a6602340908005078202b405d4013800e0332008c011002602d4000401382b2009c04384610092024401040118032059c00c80230022275c0264011803200440118167002a05f4230805a8023008c04a80190122004400f80ae8023008c00c8461023e00440b9812f0036004a00fc16f009900660118031012204140188023012200040548019003e079407481c708b6055a018c023000200cc03080b08033038400c402380c6059448e4021829a04b200dc0b70001001607680050042036a002c071000900060288001003600fc1b681b5097a108400c809900c201dc03d8039004600c42028305064e02ac4e580be807304dc0cc8093007100c60288001003606d42108023067a061c0b080e680470144000801b07a206d200dc03b004600ec0008051007a011400d84b3008e04dc02b836f006227cc0364047807a00ec0008051008e06640dd801e808f01140728001007603e400d89f31bc1011601e803b00ca000402880b906d20f3c0628c5d033201b40168de109d206ec0a1403d88d200ec0008051026200f425f804506d203140cc809901f2024c5ef404580a200040f2803b00ca006c02284ff099a01b40658138808b006c01d8001008a10942138de0808b000401d82490c7a04da018c13900a600c407e83150382049201dc00100a2022403683d100f2037a000c0dd00a2000402580f100ca011402a84cd00ea024402384b706d62784041803b009d020e06e8055008a133429d80c701ee178404180f50186084c0894047800203c4023806c81e3012c00080f101b903d6049885a81e3008c5f684250c7a03d2025c00100a201d4025804701be01b403cc01b19ae0582000c001079601d6028804981be275c043400180020374032807500a202e40aa81668003014405c80dd020203c407a8099000201241fb4001813201e408f819d00010406028803d009903f609d831502190146028802681f3117401140bf87e204ca055c4390a4a024c0884051828e0144055802307922a540ea40ab81f202fc1e880ab00da037c1bd8088817f02fc0af85b281f312cc2948185017e16ac58a80f18792008a065c0cb0b2e03c2057c463029a04ba055c3650b560f0c0a8806c80eb01d4094859b024d0116022859d0b2204a2022c0450225022609e815080eb164c2c7811680370ce400d4065802e01d4003867b00c901c622c89f300e100266dc8009021603bc638811d1a4202ac044401b803601b2002c005015d03d6002838e8187001406140b3800a02ca076c00512a903ae00288228013001400440e3800a20ba06dc0051059034e002890881a300143c440cd800a243a05dc0051205029e0028930814b0014497409d800a24ea04dc0051281025e0028824811b00144824085800a24e203fc0050f3d01f6002882680eb0014414406f800a2042034c00511c1019e002894880b7029c0a24053821e048c0e080fc8097012c2a3836d036e051a025c04b004d013e0aa811e8097012c08f836702aa16c2025c36701c616c2024c5e700fd00de0028036808317f40778706805b0014016882b00fa0f3c0038952805b10c4002807d105500a61dc8303005217f40254029884201a42a0401d804601bc05d80ca800f39ec003400f89d20e7c08c4007800a014c02d80a301de007404f808d0696001c04b82990109001e02f85fd01de00a40038075001e010404480a9016a) (q (ReplayFast.packedGroup 1 0x6000800701c500060008003000a00bc04e400580060eec03240038006001c0008096800700340018009000a18ac22b858d0026002c2e28c2d01aa) (ReplayFast.packedGroup 0 0x800702ad))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21077 : (runProg 6 (evenMask 217) (s21077,get4 s21077 0) p21077).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6401 := (m.poolC false [20, 23] [40] 0 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h12 h14 h16 h23 h29 h30 h31 h64 h72 h76 h78 h87 h88 h93 h106 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u95 := (R u31 Z1572 31)
  have u32 := (R u31 (R u29 (R u23 Z1574 23) 29) 31)
  have u27 := (R u31 (R u29 (R u23 Z1583 23) 29) 31)
  have u15 := (R u31 (R u29 (R u23 Z1586 23) 29) 31)
  have u63 := (R u31 (R u29 (R u23 Z1587 23) 29) 31)
  have u42 := (R u106 Z2155 106)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u105 := (R u109 (R u107 (R u106 Z2129 106) 107) 109)
  have good : Claims4 f s21077 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5238 u15 15),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u31 (R u23 Z1156 23) 31),Z6913,(R u31 (R u23 Z1156 23) 31),(R u31 (R u23 Z1156 23) 31)⟩,(R u107 Z2229 107),Z3052⟩,⟨⟨(R u65 Z233 65),(R (R Z5381 u32 32) u63 63),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1395,(R (R Z7226 u64 64) u128 128),Z1395,Z1395⟩,(R Z2485 u128 128),Z3454⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R (R Z5663 u27 27) u32 32),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u43 Z1789 43),Z7413,(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2665,Z3866⟩,⟨⟨Z1001,(R Z6236 u16 16),Z1001,Z1001⟩,⟨Z2018,(R (R (R Z7642 u64 64) u88 88) u128 128),Z2018,Z2018⟩,Z2830,(R Z4506 u27 27)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5268 u15 15) u32 32),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1284,Z6961,Z1284,Z1284⟩,(R u107 (R u106 Z2270 106) 107),(R Z3101 u128 128)⟩,⟨⟨(R u72 Z331 72),(R Z5466 u32 32),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1448,(R Z7263 u30 30),Z1448,Z1448⟩,(R u113 Z2518 113),Z3633⟩,⟨⟨(R u72 Z812 72),(R Z5753 u32 32),(R u72 Z812 72),(R u72 Z812 72)⟩,⟨Z1862,(R (R Z7452 u64 64) u128 128),Z1862,Z1862⟩,(R u49 Z2688 49),(R Z4228 u15 15)⟩,⟨⟨Z1030,(R (R (R Z6492 u64 64) u88 88) u128 128),Z1030,Z1030⟩,⟨Z2057,(R (R (R Z7687 u64 64) u88 88) u128 128),Z2057,Z2057⟩,(R Z2861 u64 64),(R (R Z4588 u32 32) u63 63)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5296 u15 15),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1322,(R Z7005 u30 30),Z1322,Z1322⟩,(R u109 Z2321 109),Z3193⟩,⟨⟨(R (R u72 Z403 72) u88 88),(R Z5505 u63 63),(R (R u72 Z403 72) u88 88),(R (R u72 Z403 72) u88 88)⟩,⟨Z1560,(R (R Z7323 u16 16) u30 30),Z1560,Z1560⟩,(R u113 Z2556 113),Z3733⟩,⟨⟨Z920,(R (R Z5773 u32 32) u63 63),Z920,Z920⟩,⟨Z1890,(R (R Z7503 u30 30) u88 88),Z1890,Z1890⟩,Z2756,(R Z4329 u32 32)⟩,⟨⟨Z1096,Z6779,Z1096,Z1096⟩,⟨Z2086,(R (R (R Z7781 u30 30) u64 64) u128 128),Z2086,Z2086⟩,(R u113 Z2937 113),(R Z4672 u63 63)⟩⟩,⟨⟨⟨(R u12 Z161 12),Z5322,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1345,Z7164,Z1345,Z1345⟩,(R u109 (R u106 Z2361 106) 109),Z3322⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R Z5616 u32 32) u63 63),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z7366 u16 16) u30 30),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,Z2628,Z3799⟩,⟨⟨(R Z984 u87 87),(R Z5831 u63 63),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1975,Z7586,Z1975,Z1975⟩,Z2779,Z4440⟩,⟨⟨Z1138,(R Z6826 u88 88),Z1138,Z1138⟩,(R u106 (R Z2203 u105 105) 106),(R u106 Z2988 106),(R Z5204 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5243 u15 15),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u23 Z1160 23),(R Z6919 u16 16),(R u23 Z1160 23),(R u23 Z1160 23)⟩,(R u107 Z2237 107),Z3067⟩,⟨⟨(R u14 Z256 14),(R Z5431 u27 27),(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1410,(R Z7234 u88 88),Z1410,Z1410⟩,(R u113 Z2506 113),Z3498⟩,⟨⟨(R u109 Z659 109),(R (R Z5668 u27 27) u32 32),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u107 Z1828 107),(R Z7424 u88 88),(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2669,Z3875⟩,⟨⟨Z1005,(R Z6269 u16 16),Z1005,Z1005⟩,⟨Z2038,(R (R Z7653 u30 30) u88 88),Z2038,Z2038⟩,(R Z2838 u87 87),(R Z4558 u32 32)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5273 u15 15) u32 32),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1302 u93 93),(R (R Z6970 u64 64) u128 128),(R Z1302 u93 93),(R Z1302 u93 93)⟩,(R u107 Z2276 107),Z3105⟩,⟨⟨(R u72 Z380 72),(R Z5471 u32 32),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1457,(R Z7294 u16 16),Z1457,Z1457⟩,(R u49 Z2525 49),Z3653⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5758 u32 32),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1869,(R Z7457 u30 30),Z1869,Z1869⟩,(R u113 Z2714 113),(R Z4246 u15 15)⟩,⟨⟨(R Z1037 u88 88),(R (R (R Z6600 u30 30) u64 64) u128 128),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2066,(R Z7700 u30 30),Z2066,Z2066⟩,Z2872,Z4616⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5306 u15 15) u63 63),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1330 u30 30),(R (R Z7033 u64 64) u128 128),(R Z1330 u30 30),(R Z1330 u30 30)⟩,(R u109 (R Z2328 u105 105) 109),(R Z3205 u128 128)⟩,⟨⟨(R u65 Z434 65),(R Z5589 u27 27),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1569 u78 78) u93 93),(R Z7328 u16 16),(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,(R u49 Z2576 49),Z3758⟩,⟨⟨Z924,(R (R Z5782 u32 32) u63 63),Z924,Z924⟩,⟨(R u109 Z1925 109),(R (R (R Z7538 u30 30) u64 64) u128 128),(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2764,Z4340⟩,⟨⟨Z1102,(R (R Z6792 u64 64) u128 128),Z1102,Z1102⟩,⟨(R u72 Z2090 72),(R Z7788 u30 30),(R u72 Z2090 72),(R u72 Z2090 72)⟩,Z2957,(R Z4706 u63 63)⟩⟩,⟨⟨⟨(R u72 Z180 72),(R Z5326 u63 63),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1349,(R (R (R Z7187 u16 16) u64 64) u128 128),Z1349,Z1349⟩,(R u109 (R u107 Z2409 107) 109),Z3353⟩,⟨⟨(R u107 Z551 107),Z5629,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1754,(R (R (R Z7387 u16 16) u64 64) u128 128),Z1754,Z1754⟩,Z2645,Z3826⟩,⟨⟨Z989,(R Z5852 u63 63),Z989,Z989⟩,⟨Z1985,(R (R Z7596 u64 64) u128 128),Z1985,Z1985⟩,Z2783,Z4464⟩,⟨⟨(R Z1143 u88 88),(R (R Z6847 u64 64) u128 128),(R Z1143 u88 88),(R Z1143 u88 88)⟩,(R u43 Z2210 43),(R u106 Z2992 106),(R (R Z5210 u15 15) u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5248 u15 15) u27 27) u32 32),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u23 Z1202 23),Z6933,(R u23 Z1202 23),(R u23 Z1202 23)⟩,(R u107 (R Z2241 u105 105) 107),Z3076⟩,⟨⟨(R u72 Z277 72),(R (R Z5444 u27 27) u32 32),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u12 Z1427 12),(R Z7239 u30 30),(R u12 Z1427 12),(R u12 Z1427 12)⟩,(R u113 Z2510 113),Z3550⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30),(R Z5675 u27 27),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30)⟩,⟨Z1847,(R (R (R Z7433 u64 64) u88 88) u128 128),Z1847,Z1847⟩,Z2674,Z3881⟩,⟨⟨Z1009,Z6312,Z1009,Z1009⟩,⟨Z2047,(R (R Z7657 u30 30) u88 88),Z2047,Z2047⟩,Z2843,(R Z4572 u32 32)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5278 u15 15),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1307,(R Z6978 u88 88),Z1307,Z1307⟩,(R u45 Z2309 45),(R u109 Z3139 109)⟩,⟨⟨(R u72 Z386 72),Z5485,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R Z1463 u76 76),(R Z7303 u16 16),(R Z1463 u76 76),(R Z1463 u76 76)⟩,(R u49 Z2529 49),Z3672⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5764 u32 32),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1880,(R (R Z7482 u64 64) u128 128),Z1880,Z1880⟩,(R u113 Z2725 113),(R Z4274 u32 32)⟩,⟨⟨Z1042,Z6721,Z1042,Z1042⟩,⟨Z2078,(R Z7736 u30 30),Z2078,Z2078⟩,(R (R Z2890 u88 88) u128 128),Z4632⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5311 u15 15) u63 63),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1336,(R Z7055 u16 16),Z1336,Z1336⟩,(R u45 (R u14 Z2333 14) 45),Z3209⟩,⟨⟨(R u65 Z449 65),(R Z5595 u27 27),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1672 u88 88) u95 95),(R (R (R Z7334 u16 16) u30 30) u88 88),(R (R Z1672 u88 88) u95 95),(R (R Z1672 u88 88) u95 95)⟩,(R u113 Z2604 113),Z3762⟩,⟨⟨Z931,(R Z5786 u32 32),Z931,Z931⟩,⟨Z1943,(R Z7568 u88 88),Z1943,Z1943⟩,Z2771,Z4358⟩,⟨⟨Z1111,(R (R Z6805 u64 64) u128 128),Z1111,Z1111⟩,⟨(R u72 Z2094 72),(R (R (R Z7796 u30 30) u64 64) u128 128),(R u72 Z2094 72),(R u72 Z2094 72)⟩,(R u106 Z2975 106),Z4724⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5351 u63 63),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1353,Z7200,Z1353,Z1353⟩,Z2435,Z3378⟩,⟨⟨(R u107 Z558 107),Z5636,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1770,(R (R (R Z7394 u16 16) u64 64) u128 128),Z1770,Z1770⟩,Z2651,Z3847⟩,⟨⟨Z993,(R Z5867 u63 63),Z993,Z993⟩,⟨Z1990,(R Z7601 u30 30),Z1990,Z1990⟩,Z2787,(R (R Z4476 u27 27) u32 32)⟩,⟨⟨(R Z1147 u88 88),(R (R (R Z6855 u30 30) u64 64) u128 128),(R Z1147 u88 88),(R Z1147 u88 88)⟩,(R u43 Z2217 43),(R u107 Z3031 107),(R Z5215 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5254 u15 15) u27 27),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1227 u8 8) u32 32),Z6942,(R (R Z1227 u8 8) u32 32),(R (R Z1227 u8 8) u32 32)⟩,(R u43 Z2250 43),Z3093⟩,⟨⟨(R Z298 u78 78),(R Z5452 u27 27),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1441,Z7251,Z1441,Z1441⟩,(R u113 Z2514 113),Z3566⟩,⟨⟨(R Z774 u95 95),(R (R Z5701 u27 27) u63 63),(R Z774 u95 95),(R Z774 u95 95)⟩,⟨Z1856,(R (R Z7443 u64 64) u128 128),Z1856,Z1856⟩,Z2678,(R (R Z4206 u15 15) u27 27)⟩,⟨⟨Z1023,(R Z6416 u30 30),Z1023,Z1023⟩,⟨Z2051,(R Z7679 u88 88),Z2051,Z2051⟩,Z2852,(R Z4580 u32 32)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5287 u15 15),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1315,Z6988,Z1315,Z1315⟩,(R u109 Z2316 109),(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R u72 Z394 72),Z5500,(R u72 Z394 72),(R u72 Z394 72)⟩,⟨(R u31 (R u29 Z1479 29) 31),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u31 (R u29 Z1479 29) 31),(R u31 (R u29 Z1479 29) 31)⟩,(R u113 Z2552 113),Z3684⟩,⟨⟨Z883,(R Z5769 u32 32),Z883,Z883⟩,⟨Z1886,(R Z7492 u30 30),Z1886,Z1886⟩,Z2748,Z4294⟩,⟨⟨(R Z1091 u87 87),(R Z6769 u16 16),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u72 Z2082 72),(R (R Z7762 u64 64) u128 128),(R u72 Z2082 72),(R u72 Z2082 72)⟩,(R u113 Z2921 113),(R Z4648 u63 63)⟩⟩,⟨⟨⟨Z139,(R Z5317 u32 32),Z139,Z139⟩,⟨Z1341,(R (R Z7109 u30 30) u88 88),Z1341,Z1341⟩,(R u109 (R u106 Z2356 106) 109),(R (R Z3261 u95 95) u128 128)⟩,⟨⟨(R u14 (R u12 Z470 12) 14),(R Z5612 u32 32),(R u14 (R u12 Z470 12) 14),(R u14 (R u12 Z470 12) 14)⟩,⟨(R (R Z1677 u88 88) u128 128),(R (R (R Z7352 u16 16) u64 64) u128 128),(R (R Z1677 u88 88) u128 128),(R (R Z1677 u88 88) u128 128)⟩,(R u113 Z2614 113),Z3773⟩,⟨⟨(R Z960 u27 27),(R Z5816 u63 63),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1962,(R Z7576 u88 88),Z1962,Z1962⟩,Z2775,(R Z4422 u27 27)⟩,⟨⟨Z1127,(R Z6819 u88 88),Z1127,Z1127⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z7841 u64 64) u128 128),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R u106 Z2984 106),(R (R Z5196 u15 15) u27 27)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z5377 u32 32),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1358,Z7217,Z1358,Z1358⟩,(R (R Z2460 u16 16) u64 64),Z3436⟩,⟨⟨(R u12 Z573 12),Z5647,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u106 Z1775 106),(R Z7402 u30 30),(R u106 Z1775 106),(R u106 Z1775 106)⟩,Z2661,Z3860⟩,⟨⟨Z997,(R Z5872 u63 63),Z997,Z997⟩,⟨Z1994,Z7628,Z1994,Z1994⟩,Z2818,(R Z4488 u27 27)⟩,⟨⟨(R u23 Z1152 23),Z6904,(R u23 Z1152 23),(R u23 Z1152 23)⟩,(R u43 Z2224 43),(R u107 Z3041 107),(R Z5220 u15 15)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5239 u15 15),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u31 (R u23 Z1157 23) 31),Z6915,(R u31 (R u23 Z1157 23) 31),(R u31 (R u23 Z1157 23) 31)⟩,(R u107 Z2230 107),Z3054⟩,⟨⟨(R u65 Z237 65),Z5409,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1407 u95 95),(R Z7227 u88 88),(R Z1407 u95 95),(R Z1407 u95 95)⟩,(R Z2486 u128 128),Z3456⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R (R Z5664 u27 27) u32 32),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u107 Z1815 107),(R Z7414 u30 30),(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2666,Z3868⟩,⟨⟨Z1002,(R Z6244 u16 16),Z1002,Z1002⟩,⟨Z2020,(R Z7647 u88 88),Z2020,Z2020⟩,(R Z2835 u87 87),(R Z4508 u27 27)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5269 u15 15) u32 32),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1290,(R Z6962 u30 30),Z1290,Z1290⟩,(R u107 (R u106 Z2271 106) 107),Z3102⟩,⟨⟨(R u72 Z333 72),(R Z5468 u32 32),(R u72 Z333 72),(R u72 Z333 72)⟩,⟨Z1450,(R (R (R Z7264 u30 30) u64 64) u128 128),Z1450,Z1450⟩,(R u113 Z2519 113),Z3635⟩,⟨⟨Z813,(R Z5754 u32 32),Z813,Z813⟩,⟨Z1863,(R Z7454 u30 30),Z1863,Z1863⟩,(R u113 Z2708 113),(R Z4234 u15 15)⟩,⟨⟨Z1031,Z6545,Z1031,Z1031⟩,⟨Z2060,Z7693,Z2060,Z2060⟩,(R Z2865 u64 64),Z4592⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5303 u15 15),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1323,(R (R (R Z7008 u30 30) u64 64) u128 128),Z1323,Z1323⟩,(R u109 Z2325 109),Z3201⟩,⟨⟨(R (R u72 Z404 72) u88 88),(R Z5507 u63 63),(R (R u72 Z404 72) u88 88),(R (R u72 Z404 72) u88 88)⟩,⟨Z1563,(R Z7325 u16 16),Z1563,Z1563⟩,(R u113 Z2557 113),Z3735⟩,⟨⟨Z921,(R Z5779 u32 32),Z921,Z921⟩,⟨(R u45 Z1892 45),(R Z7507 u88 88),(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2757,(R Z4330 u32 32)⟩,⟨⟨Z1098,(R Z6781 u88 88),Z1098,Z1098⟩,⟨Z2087,(R Z7782 u30 30),Z2087,Z2087⟩,(R Z2942 u105 105),Z4696⟩⟩,⟨⟨⟨(R Z164 u8 8),Z5323,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1346,(R Z7175 u16 16),Z1346,Z1346⟩,(R u109 Z2363 109),Z3325⟩,⟨⟨Z512,(R Z5624 u63 63),Z512,Z512⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,Z2633,Z3816⟩,⟨⟨(R Z985 u87 87),(R Z5834 u63 63),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1979,(R (R Z7587 u64 64) u128 128),Z1979,Z1979⟩,Z2780,Z4444⟩,⟨⟨Z1139,(R (R (R Z6828 u64 64) u88 88) u128 128),Z1139,Z1139⟩,(R u106 (R Z2204 u105 105) 106),(R u106 Z2989 106),(R Z5205 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5244 u15 15),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u31 (R u23 Z1162 23) 31),(R (R Z6920 u16 16) u88 88),(R u31 (R u23 Z1162 23) 31),(R u31 (R u23 Z1162 23) 31)⟩,(R u107 Z2238 107),(R Z3073 u64 64)⟩,⟨⟨(R u14 Z267 14),(R Z5433 u32 32),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R Z1411 u95 95),(R Z7236 u88 88),(R Z1411 u95 95),(R Z1411 u95 95)⟩,(R u113 Z2507 113),Z3531⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R Z5669 u27 27) u32 32),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1833,(R (R Z7425 u30 30) u88 88),Z1833,Z1833⟩,Z2671,Z3877⟩,⟨⟨Z1006,(R Z6272 u16 16),Z1006,Z1006⟩,⟨Z2043,(R (R Z7654 u30 30) u88 88),Z2043,Z2043⟩,(R Z2839 u87 87),(R Z4560 u32 32)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5274 u15 15) u32 32),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1304,(R Z6971 u88 88),Z1304,Z1304⟩,(R u45 Z2300 45),(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u72 Z381 72),(R (R Z5472 u32 32) u63 63),(R u72 Z381 72),(R u72 Z381 72)⟩,⟨(R Z1460 u76 76),(R (R Z7295 u16 16) u88 88),(R Z1460 u76 76),(R Z1460 u76 76)⟩,(R u49 Z2526 49),Z3654⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5759 u32 32),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1873,(R Z7459 u30 30),Z1873,Z1873⟩,(R u113 Z2718 113),(R (R Z4252 u15 15) u63 63)⟩,⟨⟨(R Z1038 u88 88),(R (R Z6649 u64 64) u128 128),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z2075 u8 8),(R Z7703 u30 30),(R Z2075 u8 8),(R Z2075 u8 8)⟩,Z2878,(R Z4620 u63 63)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5307 u15 15),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1333 u30 30),(R (R Z7035 u64 64) u128 128),(R Z1333 u30 30),(R Z1333 u30 30)⟩,Z2329,(R Z3206 u128 128)⟩,⟨⟨(R u65 Z437 65),(R Z5590 u27 27),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1570 u78 78) u93 93),(R Z7329 u16 16),(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,(R u49 Z2579 49),Z3759⟩,⟨⟨Z926,(R Z5783 u32 32),Z926,Z926⟩,⟨(R u109 Z1930 109),(R (R Z7560 u64 64) u128 128),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2768,Z4344⟩,⟨⟨Z1105,(R Z6794 u88 88),Z1105,Z1105⟩,⟨(R u72 Z2091 72),(R (R (R Z7790 u30 30) u64 64) u128 128),(R u72 Z2091 72),(R u72 Z2091 72)⟩,Z2959,(R Z4708 u63 63)⟩⟩,⟨⟨⟨(R u72 Z186 72),(R Z5342 u32 32),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1350,Z7191,Z1350,Z1350⟩,(R u109 (R u107 Z2419 107) 109),Z3357⟩,⟨⟨(R u107 Z554 107),Z5630,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1755 u42 42),(R Z7388 u16 16),(R Z1755 u42 42),(R Z1755 u42 42)⟩,Z2646,Z3829⟩,⟨⟨Z990,Z5863,Z990,Z990⟩,⟨Z1987,(R Z7598 u30 30),Z1987,Z1987⟩,Z2784,(R Z4466 u63 63)⟩,⟨⟨(R Z1144 u88 88),(R Z6849 u30 30),(R Z1144 u88 88),(R Z1144 u88 88)⟩,(R u43 Z2213 43),Z2994,(R (R Z5212 u15 15) u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5249 u15 15) u27 27),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u23 Z1205 23),(R Z6934 u88 88),(R u23 Z1205 23),(R u23 Z1205 23)⟩,(R u43 Z2247 43),(R Z3077 u64 64)⟩,⟨⟨(R u72 Z285 72),(R Z5449 u27 27),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u12 Z1429 12),Z7244,(R u12 Z1429 12),(R u12 Z1429 12)⟩,(R u113 Z2511 113),Z3553⟩,⟨⟨(R (R (R u14 Z697 14) u16 16) u30 30),(R Z5698 u27 27),(R (R (R u14 Z697 14) u16 16) u30 30),(R (R (R u14 Z697 14) u16 16) u30 30)⟩,⟨Z1849,Z7434,Z1849,Z1849⟩,Z2675,(R Z3934 u32 32)⟩,⟨⟨Z1017,(R Z6316 u30 30),Z1017,Z1017⟩,⟨Z2048,(R (R (R (R Z7659 u30 30) u64 64) u88 88) u128 128),Z2048,Z2048⟩,Z2844,(R Z4574 u32 32)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5281 u15 15),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1309,(R Z6980 u88 88),Z1309,Z1309⟩,(R u45 (R Z2312 u13 13) 45),(R u109 Z3143 109)⟩,⟨⟨(R u72 Z388 72),(R Z5487 u63 63),(R u72 Z388 72),(R u72 Z388 72)⟩,⟨(R Z1464 u76 76),(R (R (R Z7306 u16 16) u64 64) u128 128),(R Z1464 u76 76),(R Z1464 u76 76)⟩,(R u113 Z2549 113),Z3680⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5765 u32 32),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1882,(R (R Z7485 u64 64) u128 128),Z1882,Z1882⟩,(R u113 Z2726 113),(R Z4276 u32 32)⟩,⟨⟨(R u29 (R u23 Z1044 23) 29),(R (R Z6730 u64 64) u128 128),(R u29 (R u23 Z1044 23) 29),(R u29 (R u23 Z1044 23) 29)⟩,⟨(R u72 Z2079 72),(R (R (R Z7740 u30 30) u64 64) u128 128),(R u72 Z2079 72),(R u72 Z2079 72)⟩,(R (R Z2891 u88 88) u128 128),Z4636⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5312 u15 15) u63 63),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1338,Z7069,Z1338,Z1338⟩,(R u45 Z2337 45),(R Z3210 u128 128)⟩,⟨⟨(R Z455 u105 105),(R Z5596 u27 27),(R Z455 u105 105),(R Z455 u105 105)⟩,⟨(R (R (R Z1673 u88 88) u95 95) u128 128),(R (R Z7339 u16 16) u88 88),(R (R (R Z1673 u88 88) u95 95) u128 128),(R (R (R Z1673 u88 88) u95 95) u128 128)⟩,(R u113 Z2605 113),Z3763⟩,⟨⟨Z932,(R (R Z5787 u32 32) u63 63),Z932,Z932⟩,⟨Z1953,(R (R Z7569 u30 30) u88 88),Z1953,Z1953⟩,Z2772,Z4360⟩,⟨⟨Z1114,(R Z6806 u88 88),Z1114,Z1114⟩,⟨(R u72 Z2095 72),(R (R Z7829 u64 64) u128 128),(R u72 Z2095 72),(R u72 Z2095 72)⟩,Z2976,(R Z4728 u63 63)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5353 u27 27) u32 32),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1354,(R (R Z7201 u64 64) u128 128),Z1354,Z1354⟩,(R Z2456 u64 64),Z3380⟩,⟨⟨(R Z559 u76 76),(R Z5637 u63 63),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u106 Z1771 106),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u106 Z1771 106),(R u106 Z1771 106)⟩,Z2653,Z3849⟩,⟨⟨Z994,(R Z5868 u63 63),Z994,Z994⟩,⟨Z1991,(R Z7602 u30 30),Z1991,Z1991⟩,(R u23 Z2797 23),(R Z4478 u27 27)⟩,⟨⟨(R u23 Z1149 23),(R (R Z6873 u64 64) u128 128),(R u23 Z1149 23),(R u23 Z1149 23)⟩,(R u43 Z2218 43),(R u107 Z3033 107),(R Z5217 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5255 u15 15) u27 27),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1254,(R (R Z6945 u64 64) u128 128),Z1254,Z1254⟩,(R u43 (R u12 Z2251 12) 43),Z3098⟩,⟨⟨Z300,(R (R Z5453 u27 27) u63 63),Z300,Z300⟩,⟨Z1443,Z7253,Z1443,Z1443⟩,(R u113 Z2515 113),Z3589⟩,⟨⟨(R Z775 u95 95),(R Z5703 u27 27),(R Z775 u95 95),(R Z775 u95 95)⟩,⟨Z1858,Z7448,Z1858,Z1858⟩,Z2679,(R (R Z4208 u15 15) u27 27)⟩,⟨⟨Z1024,(R (R Z6448 u64 64) u128 128),Z1024,Z1024⟩,⟨Z2052,(R (R (R Z7681 u64 64) u88 88) u128 128),Z2052,Z2052⟩,Z2853,(R Z4582 u32 32)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5289 u15 15),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1316,(R (R Z6991 u64 64) u128 128),Z1316,Z1316⟩,(R u109 Z2317 109),(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R u72 Z397 72),Z5501,(R u72 Z397 72),(R u72 Z397 72)⟩,⟨(R (R u29 (R Z1491 u13 13) 29) u30 30),(R (R Z7320 u16 16) u88 88),(R (R u29 (R Z1491 u13 13) 29) u30 30),(R (R u29 (R Z1491 u13 13) 29) u30 30)⟩,(R u113 Z2553 113),Z3686⟩,⟨⟨Z894,(R Z5770 u32 32),Z894,Z894⟩,⟨Z1887,(R (R Z7500 u64 64) u128 128),Z1887,Z1887⟩,Z2749,Z4308⟩,⟨⟨(R Z1093 u93 93),(R Z6773 u16 16),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z2083,(R (R Z7765 u64 64) u128 128),Z2083,Z2083⟩,(R u113 Z2924 113),Z4656⟩⟩,⟨⟨⟨Z141,Z5318,Z141,Z141⟩,⟨Z1342,(R (R (R Z7117 u64 64) u88 88) u128 128),Z1342,Z1342⟩,(R u109 Z2357 109),(R (R Z3262 u95 95) u128 128)⟩,⟨⟨(R u14 (R u12 Z471 12) 14),(R Z5613 u32 32),(R u14 (R u12 Z471 12) 14),(R u14 (R u12 Z471 12) 14)⟩,⟨Z1678,(R (R Z7353 u16 16) u30 30),Z1678,Z1678⟩,(R u113 Z2616 113),Z3793⟩,⟨⟨Z970,Z5828,Z970,Z970⟩,⟨Z1964,(R (R (R Z7577 u64 64) u88 88) u128 128),Z1964,Z1964⟩,Z2776,(R Z4424 u27 27)⟩,⟨⟨Z1128,(R (R Z6820 u30 30) u88 88),Z1128,Z1128⟩,⟨(R u106 Z2197 106),(R (R Z7845 u64 64) u128 128),(R u106 Z2197 106),(R u106 Z2197 106)⟩,Z2985,(R (R Z5198 u15 15) u32 32)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z5378 u32 32),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1359,(R Z7218 u30 30),Z1359,Z1359⟩,(R Z2482 u128 128),Z3437⟩,⟨⟨(R u12 Z579 12),(R Z5649 u63 63),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u106 Z1777 106),Z7406,(R u106 Z1777 106),(R u106 Z1777 106)⟩,Z2662,Z3861⟩,⟨⟨Z998,Z5972,Z998,Z998⟩,⟨Z1995,(R (R Z7629 u64 64) u128 128),Z1995,Z1995⟩,Z2819,(R Z4494 u27 27)⟩,⟨⟨(R u31 (R u23 Z1153 23) 31),(R Z6905 u88 88),(R u31 (R u23 Z1153 23) 31),(R u31 (R u23 Z1153 23) 31)⟩,(R u43 Z2225 43),(R u107 Z3042 107),(R (R Z5221 u15 15) u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5240 u15 15),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u23 Z1158 23),(R (R Z6916 u64 64) u128 128),(R u23 Z1158 23),(R u23 Z1158 23)⟩,(R u107 Z2235 107),Z3056⟩,⟨⟨(R u65 Z239 65),(R Z5411 u63 63),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1408 u95 95),(R Z7228 u88 88),(R Z1408 u95 95),(R Z1408 u95 95)⟩,(R u49 Z2490 49),Z3458⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R (R Z5665 u27 27) u32 32),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u107 Z1818 107),Z7419,(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2667,Z3873⟩,⟨⟨Z1003,(R (R Z6248 u16 16) u88 88),Z1003,Z1003⟩,⟨Z2021,(R Z7648 u88 88),Z2021,Z2021⟩,(R Z2836 u87 87),(R Z4554 u32 32)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5270 u15 15) u32 32),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1296,Z6967,Z1296,Z1296⟩,(R u107 Z2273 107),(R Z3103 u128 128)⟩,⟨⟨(R u72 Z335 72),(R Z5469 u32 32),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1452,Z7288,Z1452,Z1452⟩,(R u113 Z2521 113),Z3637⟩,⟨⟨(R u72 Z823 72),(R Z5756 u32 32),(R u72 Z823 72),(R u72 Z823 72)⟩,⟨Z1864,(R Z7455 u30 30),Z1864,Z1864⟩,(R u113 Z2712 113),(R Z4236 u15 15)⟩,⟨⟨Z1035,(R Z6577 u30 30),Z1035,Z1035⟩,⟨Z2061,Z7695,Z2061,Z2061⟩,Z2867,Z4596⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5304 u15 15),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1327,(R (R Z7021 u64 64) u128 128),Z1327,Z1327⟩,(R u109 Z2326 109),Z3202⟩,⟨⟨(R (R u72 Z405 72) u88 88),(R Z5508 u63 63),(R (R u72 Z405 72) u88 88),(R (R u72 Z405 72) u88 88)⟩,⟨(R (R Z1566 u78 78) u93 93),(R Z7326 u16 16),(R (R Z1566 u78 78) u93 93),(R (R Z1566 u78 78) u93 93)⟩,(R u113 Z2558 113),Z3739⟩,⟨⟨Z922,(R Z5780 u32 32),Z922,Z922⟩,⟨(R u109 Z1918 109),(R (R (R Z7511 u64 64) u88 88) u128 128),(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2762,(R Z4331 u32 32)⟩,⟨⟨Z1099,(R Z6784 u30 30),Z1099,Z1099⟩,⟨(R u72 Z2088 72),(R Z7784 u30 30),(R u72 Z2088 72),(R u72 Z2088 72)⟩,Z2946,Z4700⟩⟩,⟨⟨⟨(R u72 Z173 72),Z5324,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1347,(R Z7182 u16 16),Z1347,Z1347⟩,(R u45 (R u43 Z2383 43) 45),Z3328⟩,⟨⟨(R u43 (R u12 Z516 12) 43),Z5625,(R u43 (R u12 Z516 12) 43),(R u43 (R u12 Z516 12) 43)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7383 u16 16),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,Z2636,Z3817⟩,⟨⟨Z986,(R Z5837 u63 63),Z986,Z986⟩,⟨Z1981,Z7593,Z1981,Z1981⟩,Z2781,Z4450⟩,⟨⟨Z1140,(R Z6839 u30 30),Z1140,Z1140⟩,(R u106 (R Z2205 u105 105) 106),Z2990,(R Z5206 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5245 u15 15),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u31 (R u23 Z1163 23) 31),(R Z6928 u16 16),(R u31 (R u23 Z1163 23) 31),(R u31 (R u23 Z1163 23) 31)⟩,(R u107 Z2239 107),(R Z3074 u64 64)⟩,⟨⟨(R Z270 u8 8),Z5441,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R Z1412 u95 95),(R (R (R Z7237 u64 64) u88 88) u128 128),(R Z1412 u95 95),(R Z1412 u95 95)⟩,(R u113 Z2508 113),Z3546⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R Z5670 u27 27) u32 32),(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨Z1837,(R Z7429 u88 88),Z1837,Z1837⟩,Z2672,Z3878⟩,⟨⟨Z1007,(R (R (R Z6289 u16 16) u64 64) u128 128),Z1007,Z1007⟩,⟨Z2044,(R (R Z7655 u30 30) u88 88),Z2044,Z2044⟩,Z2840,(R Z4564 u32 32)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5275 u15 15) u32 32),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1305 u93 93),(R Z6972 u88 88),(R Z1305 u93 93),(R Z1305 u93 93)⟩,(R u45 Z2306 45),(R u109 Z3134 109)⟩,⟨⟨(R u72 Z383 72),(R Z5480 u63 63),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1461,(R (R Z7298 u16 16) u30 30),Z1461,Z1461⟩,(R u49 Z2527 49),Z3656⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5760 u32 32) u63 63),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1875,(R (R (R Z7460 u30 30) u64 64) u128 128),Z1875,Z1875⟩,(R u113 Z2719 113),Z4254⟩,⟨⟨(R Z1040 u88 88),(R (R Z6697 u64 64) u128 128),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2076,(R (R (R Z7704 u30 30) u64 64) u128 128),Z2076,Z2076⟩,(R (R Z2888 u88 88) u128 128),Z4624⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5308 u15 15),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1334,(R (R Z7036 u64 64) u128 128),Z1334,Z1334⟩,(R u45 Z2331 45),(R Z3207 u128 128)⟩,⟨⟨(R u65 Z440 65),(R Z5593 u27 27),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1571 u78 78),(R Z7330 u16 16),(R Z1571 u78 78),(R Z1571 u78 78)⟩,(R u113 Z2602 113),Z3760⟩,⟨⟨Z927,(R Z5784 u32 32),Z927,Z927⟩,⟨(R u109 Z1931 109),(R (R Z7563 u64 64) u128 128),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2769,Z4350⟩,⟨⟨Z1107,Z6796,Z1107,Z1107⟩,⟨Z2092,(R (R (R Z7793 u30 30) u64 64) u128 128),Z2092,Z2092⟩,(R Z2970 u42 42),Z4716⟩⟩,⟨⟨⟨(R Z191 u76 76),Z5344,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1351,Z7192,Z1351,Z1351⟩,(R u109 (R u107 Z2420 107) 109),Z3373⟩,⟨⟨(R u107 Z556 107),(R Z5631 u63 63),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1756 u42 42),(R Z7389 u16 16),(R Z1756 u42 42),(R Z1756 u42 42)⟩,Z2647,Z3830⟩,⟨⟨Z991,Z5864,Z991,Z991⟩,⟨Z1988,(R Z7599 u30 30),Z1988,Z1988⟩,Z2785,(R Z4468 u63 63)⟩,⟨⟨(R Z1145 u88 88),(R Z6850 u30 30),(R Z1145 u88 88),(R Z1145 u88 88)⟩,(R u43 Z2214 43),Z2999,(R Z5213 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5250 u15 15) u27 27),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u23 Z1208 23),Z6936,(R u23 Z1208 23),(R u23 Z1208 23)⟩,(R u43 Z2248 43),(R Z3078 u64 64)⟩,⟨⟨(R u72 Z286 72),(R Z5450 u27 27),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u12 Z1433 12),Z7246,(R u12 Z1433 12),(R u12 Z1433 12)⟩,(R u113 Z2512 113),Z3560⟩,⟨⟨Z772,(R Z5699 u27 27),Z772,Z772⟩,⟨Z1850,(R Z7435 u30 30),Z1850,Z1850⟩,Z2676,(R Z4194 u15 15)⟩,⟨⟨Z1018,(R (R Z6348 u64 64) u128 128),Z1018,Z1018⟩,⟨Z2049,(R Z7667 u88 88),Z2049,Z2049⟩,Z2847,(R Z4576 u32 32)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5282 u15 15),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1310,(R (R (R Z6981 u64 64) u88 88) u128 128),Z1310,Z1310⟩,(R u109 Z2313 109),(R u109 Z3145 109)⟩,⟨⟨(R u72 Z390 72),(R Z5493 u63 63),(R u72 Z390 72),(R u72 Z390 72)⟩,⟨(R Z1465 u76 76),(R Z7307 u16 16),(R Z1465 u76 76),(R Z1465 u76 76)⟩,(R u113 Z2550 113),Z3682⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5766 u32 32),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1884,(R (R Z7487 u64 64) u128 128),Z1884,Z1884⟩,Z2734,Z4284⟩,⟨⟨(R (R Z1089 u87 87) u93 93),Z6738,(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z2080,Z7755,Z2080,Z2080⟩,(R (R Z2892 u88 88) u128 128),Z4640⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5314,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1339,(R Z7070 u88 88),Z1339,Z1339⟩,(R u45 (R u14 Z2338 14) 45),(R Z3258 u128 128)⟩,⟨⟨Z459,(R (R Z5597 u27 27) u63 63),Z459,Z459⟩,⟨(R (R (R Z1675 u88 88) u95 95) u128 128),(R (R (R (R Z7342 u16 16) u64 64) u88 88) u128 128),(R (R (R Z1675 u88 88) u95 95) u128 128),(R (R (R Z1675 u88 88) u95 95) u128 128)⟩,(R u113 Z2612 113),Z3765⟩,⟨⟨Z933,(R (R Z5788 u32 32) u63 63),Z933,Z933⟩,⟨Z1956,(R Z7572 u88 88),Z1956,Z1956⟩,Z2773,(R Z4366 u63 63)⟩,⟨⟨(R Z1119 u30 30),(R Z6809 u30 30),(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨Z2096,Z7834,Z2096,Z2096⟩,(R u106 Z2978 106),(R Z5193 u15 15)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5358 u27 27),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1356,(R Z7215 u88 88),Z1356,Z1356⟩,(R Z2457 u16 16),Z3433⟩,⟨⟨(R u12 Z567 12),Z5643,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u106 Z1772 106),(R Z7399 u88 88),(R u106 Z1772 106),(R u106 Z1772 106)⟩,Z2654,Z3854⟩,⟨⟨Z995,(R Z5870 u63 63),Z995,Z995⟩,⟨Z1992,(R (R (R Z7604 u30 30) u64 64) u128 128),Z1992,Z1992⟩,Z2815,(R Z4482 u27 27)⟩,⟨⟨(R u31 (R u23 Z1150 23) 31),(R (R Z6877 u64 64) u128 128),(R u31 (R u23 Z1150 23) 31),(R u31 (R u23 Z1150 23) 31)⟩,(R u43 Z2222 43),(R u107 Z3035 107),(R Z5218 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5256 u15 15) u27 27),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1278 u27 27),(R Z6959 u88 88),(R Z1278 u27 27),(R Z1278 u27 27)⟩,(R u43 (R u12 Z2252 12) 43),(R Z3099 u128 128)⟩,⟨⟨(R u72 Z328 72),(R Z5464 u32 32),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1444,Z7255,Z1444,Z1444⟩,(R u113 Z2516 113),Z3620⟩,⟨⟨(R Z776 u95 95),(R (R Z5704 u27 27) u63 63),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨Z1859,Z7449,Z1859,Z1859⟩,Z2680,(R (R Z4214 u15 15) u32 32)⟩,⟨⟨Z1025,(R Z6456 u88 88),Z1025,Z1025⟩,⟨Z2054,(R (R (R Z7684 u64 64) u88 88) u128 128),Z2054,Z2054⟩,Z2856,(R Z4584 u32 32)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5290 u15 15),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1317,Z6997,Z1317,Z1317⟩,(R u109 Z2319 109),(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R (R u72 Z400 72) u88 88),(R Z5502 u63 63),(R (R u72 Z400 72) u88 88),(R (R u72 Z400 72) u88 88)⟩,⟨Z1556,(R Z7321 u16 16),Z1556,Z1556⟩,(R u113 Z2554 113),Z3690⟩,⟨⟨Z901,(R Z5771 u32 32),Z901,Z901⟩,⟨Z1888,(R Z7501 u88 88),Z1888,Z1888⟩,Z2750,Z4318⟩,⟨⟨(R (R Z1094 u87 87) u93 93),(R Z6775 u16 16),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨(R u72 Z2084 72),(R Z7776 u30 30),(R u72 Z2084 72),(R u72 Z2084 72)⟩,(R u113 Z2928 113),Z4664⟩⟩,⟨⟨⟨(R u12 Z150 12),Z5319,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨Z1343,Z7131,Z1343,Z1343⟩,(R u109 Z2358 109),Z3318⟩,⟨⟨(R u106 Z495 106),(R Z5614 u32 32),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7358 u16 16),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2617 113),Z3794⟩,⟨⟨Z971,Z5829,Z971,Z971⟩,⟨Z1965,Z7578,Z1965,Z1965⟩,Z2777,(R Z4430 u32 32)⟩,⟨⟨Z1130,(R Z6823 u88 88),Z1130,Z1130⟩,⟨(R u106 Z2201 106),(R (R Z7851 u64 64) u128 128),(R u106 Z2201 106),(R u106 Z2201 106)⟩,(R u106 Z2986 106),(R Z5199 u15 15)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z5379 u32 32),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1388,Z7223,Z1388,Z1388⟩,Z2483,Z3451⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z5650,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨Z1780,(R (R Z7410 u64 64) u128 128),Z1780,Z1780⟩,Z2663,Z3862⟩,⟨⟨Z999,(R Z5984 u88 88),Z999,Z999⟩,⟨Z1996,(R (R Z7632 u64 64) u128 128),Z1996,Z1996⟩,Z2821,(R Z4496 u27 27)⟩,⟨⟨(R u23 Z1154 23),Z6906,(R u23 Z1154 23),(R u23 Z1154 23)⟩,(R u107 Z2227 107),(R u107 Z3044 107),(R (R Z5235 u15 15) u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z5242 u15 15),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u31 (R u23 Z1159 23) 31),(R Z6917 u16 16),(R u31 (R u23 Z1159 23) 31),(R u31 (R u23 Z1159 23) 31)⟩,(R u107 Z2236 107),Z3061⟩,⟨⟨Z247,(R Z5417 u63 63),Z247,Z247⟩,⟨(R Z1409 u95 95),(R (R Z7229 u30 30) u88 88),(R Z1409 u95 95),(R Z1409 u95 95)⟩,(R u49 Z2505 49),Z3489⟩,⟨⟨(R u109 Z657 109),(R (R Z5667 u27 27) u32 32),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u107 Z1827 107),(R (R Z7422 u64 64) u128 128),(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2668,Z3874⟩,⟨⟨Z1004,(R Z6253 u16 16),Z1004,Z1004⟩,⟨Z2028,(R (R (R Z7651 u64 64) u88 88) u128 128),Z2028,Z2028⟩,(R Z2837 u87 87),(R Z4556 u32 32)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5272 u15 15) u32 32),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1301 u93 93),Z6969,(R Z1301 u93 93),(R Z1301 u93 93)⟩,(R u107 Z2274 107),(R Z3104 u128 128)⟩,⟨⟨(R Z352 u87 87),(R Z5470 u32 32),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1454,(R (R Z7289 u64 64) u128 128),Z1454,Z1454⟩,(R u49 Z2523 49),Z3639⟩,⟨⟨(R (R Z826 u76 76) u78 78),(R Z5757 u32 32),(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨Z1866,(R Z7456 u30 30),Z1866,Z1866⟩,(R u113 Z2713 113),(R Z4242 u15 15)⟩,⟨⟨(R Z1036 u88 88),(R (R (R Z6597 u30 30) u64 64) u128 128),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2063,(R (R Z7696 u64 64) u128 128),Z2063,Z2063⟩,Z2869,Z4604⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5305 u15 15),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1328 u30 30),(R (R Z7030 u64 64) u128 128),(R Z1328 u30 30),(R Z1328 u30 30)⟩,(R u109 Z2327 109),Z3204⟩,⟨⟨(R u1 Z414 1),(R (R Z5588 u27 27) u32 32),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1568 u78 78) u93 93),(R Z7327 u16 16),(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,Z2574,Z3756⟩,⟨⟨Z923,(R Z5781 u32 32),Z923,Z923⟩,⟨(R u109 Z1924 109),Z7526,(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2763,(R Z4332 u32 32)⟩,⟨⟨Z1101,Z6788,Z1101,Z1101⟩,⟨Z2089,(R (R (R Z7786 u30 30) u64 64) u128 128),Z2089,Z2089⟩,Z2947,Z4704⟩⟩,⟨⟨⟨(R u72 Z179 72),Z5325,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1348,(R Z7184 u16 16),Z1348,Z1348⟩,(R u45 (R u43 Z2393 43) 45),Z3337⟩,⟨⟨(R u43 (R u12 Z521 12) 43),Z5628,(R u43 (R u12 Z521 12) 43),(R u43 (R u12 Z521 12) 43)⟩,⟨Z1731,(R Z7385 u16 16),Z1731,Z1731⟩,Z2642,Z3823⟩,⟨⟨(R Z988 u87 87),(R Z5846 u63 63),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1982,Z7595,Z1982,Z1982⟩,Z2782,Z4452⟩,⟨⟨(R Z1142 u88 88),Z6843,(R Z1142 u88 88),(R Z1142 u88 88)⟩,(R u106 (R Z2206 u105 105) 106),(R u106 Z2991 106),(R (R Z5207 u15 15) u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5246 u15 15) u63 63),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u23 Z1164 23),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u23 Z1164 23),(R u23 Z1164 23)⟩,(R u107 Z2240 107),(R Z3075 u64 64)⟩,⟨⟨(R u72 Z276 72),(R Z5442 u63 63),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1413,Z7238,Z1413,Z1413⟩,(R u113 Z2509 113),Z3547⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30),(R (R (R Z5671 u27 27) u32 32) u63 63),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30)⟩,⟨Z1841,(R Z7430 u88 88),Z1841,Z1841⟩,Z2673,Z3879⟩,⟨⟨Z1008,(R Z6304 u88 88),Z1008,Z1008⟩,⟨Z2046,(R (R Z7656 u30 30) u88 88),Z2046,Z2046⟩,Z2841,(R Z4570 u32 32)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5276 u15 15) u32 32) u63 63),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1306 u93 93),(R (R Z6973 u30 30) u88 88),(R Z1306 u93 93),(R Z1306 u93 93)⟩,(R u45 Z2307 45),(R u109 Z3137 109)⟩,⟨⟨(R u72 Z384 72),Z5483,(R u72 Z384 72),(R u72 Z384 72)⟩,⟨(R Z1462 u76 76),(R Z7301 u16 16),(R Z1462 u76 76),(R Z1462 u76 76)⟩,(R u49 Z2528 49),Z3658⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5763 u32 32),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1877,(R (R Z7478 u64 64) u128 128),Z1877,Z1877⟩,(R u113 Z2720 113),Z4256⟩,⟨⟨(R Z1041 u88 88),Z6716,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2077,(R (R Z7729 u64 64) u128 128),Z2077,Z2077⟩,(R Z2889 u88 88),Z4630⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5310 u15 15),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1335,(R Z7044 u30 30),Z1335,Z1335⟩,(R u45 Z2332 45),(R Z3208 u128 128)⟩,⟨⟨(R u65 Z446 65),(R Z5594 u27 27),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1663,(R (R (R Z7331 u16 16) u64 64) u128 128),Z1663,Z1663⟩,(R u113 Z2603 113),Z3761⟩,⟨⟨Z930,(R (R Z5785 u32 32) u63 63),Z930,Z930⟩,⟨Z1939,(R Z7567 u88 88),Z1939,Z1939⟩,Z2770,Z4352⟩,⟨⟨Z1108,Z6801,Z1108,Z1108⟩,⟨(R u72 Z2093 72),(R (R (R Z7795 u30 30) u64 64) u128 128),(R u72 Z2093 72),(R u72 Z2093 72)⟩,Z2973,(R Z4720 u63 63)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5347,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1352,(R Z7193 u30 30),Z1352,Z1352⟩,(R u109 (R u107 Z2421 107) 109),Z3375⟩,⟨⟨(R u107 Z557 107),Z5634,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u106 Z1768 106),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u106 Z1768 106),(R u106 Z1768 106)⟩,Z2648,Z3831⟩,⟨⟨Z992,(R Z5865 u63 63),Z992,Z992⟩,⟨Z1989,(R Z7600 u30 30),Z1989,Z1989⟩,Z2786,(R (R Z4474 u27 27) u32 32)⟩,⟨⟨Z1146,(R Z6851 u30 30),Z1146,Z1146⟩,(R u43 Z2216 43),(R u107 Z3028 107),(R Z5214 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5253 u15 15) u27 27),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1214,(R Z6937 u30 30),Z1214,Z1214⟩,(R u43 (R u12 Z2249 12) 43),Z3080⟩,⟨⟨(R u72 Z289 72),(R Z5451 u27 27),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1440,(R (R Z7247 u64 64) u128 128),Z1440,Z1440⟩,(R u113 Z2513 113),Z3561⟩,⟨⟨(R Z773 u95 95),(R Z5700 u27 27),(R Z773 u95 95),(R Z773 u95 95)⟩,⟨Z1853,Z7442,Z1853,Z1853⟩,Z2677,(R Z4202 u15 15)⟩,⟨⟨Z1019,(R Z6401 u88 88),Z1019,Z1019⟩,⟨Z2050,(R (R (R Z7677 u64 64) u88 88) u128 128),Z2050,Z2050⟩,Z2850,(R Z4578 u32 32)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5283 u15 15),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1311,Z6982,Z1311,Z1311⟩,(R u109 Z2315 109),Z3158⟩,⟨⟨(R u72 Z392 72),Z5499,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u31 (R u29 Z1477 29) 31),(R Z7317 u16 16),(R u31 (R u29 Z1477 29) 31),(R u31 (R u29 Z1477 29) 31)⟩,(R u113 Z2551 113),Z3683⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5767 u32 32) u63 63),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1885,Z7490,Z1885,Z1885⟩,Z2742,Z4288⟩,⟨⟨(R (R Z1090 u87 87) u93 93),(R Z6766 u16 16),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z2081,(R (R Z7758 u64 64) u128 128),Z2081,Z2081⟩,(R u49 Z2902 49),Z4644⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5315 u27 27),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1340,(R Z7098 u30 30),Z1340,Z1340⟩,(R u45 (R u14 Z2339 14) 45),(R (R Z3260 u95 95) u128 128)⟩,⟨⟨(R u14 (R u12 Z460 12) 14),(R Z5609 u32 32),(R u14 (R u12 Z460 12) 14),(R u14 (R u12 Z460 12) 14)⟩,⟨(R (R (R Z1676 u88 88) u95 95) u128 128),(R Z7343 u16 16),(R (R (R Z1676 u88 88) u95 95) u128 128),(R (R (R Z1676 u88 88) u95 95) u128 128)⟩,(R u113 Z2613 113),Z3769⟩,⟨⟨Z934,(R Z5810 u63 63),Z934,Z934⟩,⟨Z1959,(R Z7574 u88 88),Z1959,Z1959⟩,Z2774,(R Z4368 u63 63)⟩,⟨⟨Z1126,Z6815,Z1126,Z1126⟩,⟨(R u45 (R u43 Z2113 43) 45),(R (R Z7839 u64 64) u128 128),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,Z2979,(R Z5195 u15 15)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z5373 u32 32),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1357,Z7216,Z1357,Z1357⟩,(R (R Z2458 u16 16) u64 64),Z3434⟩,⟨⟨(R u12 Z568 12),(R Z5646 u63 63),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u106 Z1774 106),Z7401,(R u106 Z1774 106),(R u106 Z1774 106)⟩,Z2659,Z3859⟩,⟨⟨Z996,(R Z5871 u63 63),Z996,Z996⟩,⟨Z1993,Z7624,Z1993,Z1993⟩,Z2816,(R Z4486 u27 27)⟩,⟨⟨(R u23 Z1151 23),(R (R Z6880 u64 64) u128 128),(R u23 Z1151 23),(R u23 Z1151 23)⟩,(R u43 Z2223 43),(R u107 Z3037 107),(R Z5219 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z5257 u15 15) u27 27) u63 63),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1283,Z6960,Z1283,Z1283⟩,(R u107 (R u106 Z2269 106) 107),(R Z3100 u128 128)⟩,⟨⟨(R u72 Z330 72),(R Z5465 u32 32),(R u72 Z330 72),(R u72 Z330 72)⟩,⟨Z1446,(R (R Z7256 u64 64) u128 128),Z1446,Z1446⟩,(R u113 Z2517 113),Z3632⟩,⟨⟨(R u72 Z811 72),(R (R Z5707 u27 27) u63 63),(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1861,Z7451,Z1861,Z1861⟩,(R u49 Z2682 49),(R (R Z4216 u15 15) u32 32)⟩,⟨⟨Z1029,(R (R Z6460 u30 30) u88 88),Z1029,Z1029⟩,⟨Z2055,(R (R (R Z7686 u64 64) u88 88) u128 128),Z2055,Z2055⟩,Z2859,(R (R Z4586 u32 32) u63 63)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5295 u15 15),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1321,(R (R Z7000 u64 64) u128 128),Z1321,Z1321⟩,(R u109 Z2320 109),Z3189⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z5503,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1558,(R Z7322 u16 16),Z1558,Z1558⟩,(R u113 Z2555 113),Z3716⟩,⟨⟨Z906,(R Z5772 u32 32),Z906,Z906⟩,⟨Z1889,(R Z7502 u88 88),Z1889,Z1889⟩,Z2754,(R Z4322 u27 27)⟩,⟨⟨Z1095,(R (R (R Z6778 u16 16) u64 64) u128 128),Z1095,Z1095⟩,⟨(R u72 Z2085 72),(R Z7777 u30 30),(R u72 Z2085 72),(R u72 Z2085 72)⟩,(R u113 Z2934 113),Z4668⟩⟩,⟨⟨⟨(R u12 Z156 12),Z5320,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z1344,(R (R (R Z7144 u30 30) u64 64) u128 128),Z1344,Z1344⟩,(R u109 (R u106 Z2360 106) 109),Z3321⟩,⟨⟨(R u106 Z505 106),(R Z5615 u32 32),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R (R Z7361 u16 16) u64 64) u128 128),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,Z2626,Z3795⟩,⟨⟨(R Z983 u87 87),Z5830,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1967,Z7584,Z1967,Z1967⟩,Z2778,(R Z4432 u32 32)⟩,⟨⟨Z1131,(R Z6824 u88 88),Z1131,Z1131⟩,(R u106 (R Z2202 u105 105) 106),Z2987,(R Z5203 u15 15)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5380 u32 32),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1394,Z7225,Z1394,Z1394⟩,(R Z2484 u128 128),Z3452⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z5652 u63 63),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨Z1784,(R Z7411 u88 88),Z1784,Z1784⟩,Z2664,Z3863⟩,⟨⟨Z1000,Z5992,Z1000,Z1000⟩,⟨Z2017,(R Z7639 u88 88),Z2017,Z2017⟩,Z2827,(R Z4504 u27 27)⟩,⟨⟨(R u23 Z1155 23),Z6907,(R u23 Z1155 23),(R u23 Z1155 23)⟩,(R u107 Z2228 107),(R u107 Z3045 107),(R (R Z5237 u15 15) u32 32)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21077 ok21077)
