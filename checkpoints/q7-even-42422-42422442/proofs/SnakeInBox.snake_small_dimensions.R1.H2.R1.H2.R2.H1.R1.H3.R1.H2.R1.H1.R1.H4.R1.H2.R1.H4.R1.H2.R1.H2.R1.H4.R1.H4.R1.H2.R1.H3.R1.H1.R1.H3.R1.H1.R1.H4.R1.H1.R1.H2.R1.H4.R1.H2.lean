import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H4_R1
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
private def s19746 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9297933711458680799248) (lf 90117) (lf 90117)) (node (lf 57727649128487) (lf 78074720927756) (lf 57727649128487) (lf 57727649128487)) (lf 9002984002601856041108) (lf 16443547861)) (node (node (lf 1138699) (lf 900806791724777500) (lf 1138699) (lf 1138699)) (node (lf 16040468651) (lf 12617678868) (lf 16040468651) (lf 16040468651)) (lf 8389369941) (lf 3227913)) (node (node (lf 114910844559503) (lf 8264952079822667284510) (lf 114910844559503) (lf 114910844559503)) (node (lf 1482921) (lf 8707628904894762926116) (lf 1482921) (lf 1482921)) (lf 15906676901) (lf 734173610343907344)) (node (node (lf 7969714099905612644488) (lf 9372026969911710318676) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 414375151149809676) (lf 114361961513040) (lf 414375151149809676) (lf 414375151149809676)) (lf 1135037413930598572) (lf 1144008874291871788))) (node (node (node (lf 1597587) (lf 9372080975723843518480) (lf 1597587) (lf 1597587)) (node (lf 97318121808009) (lf 846766899294666764) (lf 97318121808009) (lf 97318121808009)) (lf 1728663) (lf 2007273)) (node (node (lf 1946296333) (lf 927836086473162780) (lf 1946296333) (lf 1946296333)) (node (lf 1071953479747289230) (lf 936838893184614436) (lf 1071953479747289230) (lf 1071953479747289230)) (lf 1843297) (lf 3227941)) (node (node (lf 3422724115) (lf 8855446048566051340318) (lf 3422724115) (lf 3422724115)) (node (lf 1613893) (lf 936853187104210980) (lf 1613893) (lf 1613893)) (lf 13282160193960349040712) (lf 1080953530968047640)) (node (node (lf 105014166282383) (lf 16376291444) (lf 105014166282383) (lf 105014166282383)) (node (lf 5436465225) (lf 15839248492) (lf 5436465225) (lf 5436465225)) (lf 9372026984762366017742) (lf 1144027568137027662))) (node (node (node (lf 10000375941) (lf 8855148807692109463576) (lf 10000375941) (lf 10000375941)) (node (lf 24741897609229) (lf 936852085981970444) (lf 24741897609229) (lf 24741897609229)) (lf 15101272265) (lf 68727664967788)) (node (node (lf 9961593089371192508422) (lf 1080973869248479260) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 97318390276241) (lf 104465417109552) (lf 97318390276241) (lf 97318390276241)) (lf 106994141370981130044981282) (lf 3309873)) (node (node (lf 117108257235077) (lf 8265042159511796252716) (lf 117108257235077) (lf 117108257235077)) (node (lf 44535120437257) (lf 846773498377797674) (lf 44535120437257) (lf 44535120437257)) (lf 132506789159081) (lf 123158389325852)) (node (node (lf 303139) (lf 936836692550746120) (lf 303139) (lf 303139)) (lf 62128917192721) (lf 132507192107185) (lf 6346364587667236257808))) (node (node (node (lf 22541666230281) (lf 9371756720948718764056) (lf 22541666230281) (lf 22541666230281)) (node (lf 130304007577765) (lf 792721505279934484) (lf 130304007577765) (lf 130304007577765)) (lf 1810635) (lf 69826908110942)) (node (node (lf 44531361898509) (lf 1144052852273938460) (lf 44531361898509) (lf 44531361898509)) (node (lf 64324987297813) (lf 134153170583668) (lf 64324987297813) (lf 64324987297813)) (lf 7315726437) (lf 3162479)) (node (node (lf 10671546503) (lf 8265096207105371308084) (lf 10671546503) (lf 10671546503)) (node (lf 8560262142083443769540) (lf 1062953977476120624) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1941613) (lf 954852741804097566)) (node (node (lf 125905692565637) (lf 96766150443016) (lf 125905692565637) (lf 125905692565637)) (lf 696403) (lf 16846315699) (lf 1143993478645252112)))) (node (node (node (node (lf 1138821) (lf 8264952072126085890064) (lf 1138821) (lf 1138821)) (node (lf 57727112224777) (lf 738678309214519308) (lf 57727112224777) (lf 57727112224777)) (lf 974937) (lf 139104664330421)) (node (node (lf 9597722763) (lf 1080950779503951900) (lf 9597722763) (lf 9597722763)) (node (lf 12819243151) (lf 12751896596) (lf 12819243151) (lf 12819243151)) (lf 8389369885) (lf 3195149)) (node (node (lf 97317584773261) (lf 7822320294045380313118) (lf 97317584773261) (lf 97317584773261)) (node (lf 8187691034) (lf 8707655926492527198244) (lf 8187691034) (lf 8187691034)) (lf 7449944167) (lf 900827137522073616)) (node (node (lf 253979) (lf 9372081019704308629600) (lf 253979) (lf 253979)) (node (lf 4058707078566841499718) (lf 1044942878306795588) (lf 4058707078566841499718) (lf 4058707078566841499718)) (lf 13503521126143666995278) (lf 1008905283517022260))) (node (node (node (lf 1409359877) (lf 810731499300290584) (lf 1409359877) (lf 1409359877)) (node (lf 128104447385737) (lf 855775198061051916) (lf 128104447385737) (lf 128104447385737)) (lf 9076798002143725928598) (lf 8523849851)) (node (node (lf 80999653353768227677749252) (lf 1135001672419213340) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288702993) (lf 765703206855852070) (lf 3288702993) (lf 3288702993)) (lf 53332622901328) (lf 3211559)) (node (node (lf 12013756563) (lf 9372026940224896368670) (lf 12013756563) (lf 12013756563)) (node (lf 1026937276696404162) (lf 114360215797796) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 13282160193960348811304) (lf 89620801110044)) (node (node (lf 8191210140627843072142) (lf 76974940848136) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 53331750412361) (lf 114362363281476) (lf 53331750412361) (lf 53331750412361)) (lf 62129856946225) (lf 1144030866671910996))) (node (node (node (lf 13221666949) (lf 9371702677753190219800) (lf 13221666949) (lf 13221666949)) (node (lf 59926672416805) (lf 1098982772079230988) (lf 59926672416805) (lf 59926672416805)) (lf 14564270233) (lf 139105067245805)) (node (node (lf 113809185431691) (lf 1080977167783411740) (lf 113809185431691) (lf 113809185431691)) (node (lf 1080961228892078224) (lf 1071953479075741744) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 1876163) (lf 3227973)) (node (node (lf 954846693886673028) (lf 7822347323339725979692) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 128106595147973) (lf 936852087995236394) (lf 128106595147973) (lf 128106595147973)) (lf 7315742763) (lf 138546787147804)) (node (node (lf 1351843) (lf 846766899026231304) (lf 1351843) (lf 1351843)) (lf 132506252353743) (lf 132507057856721) (lf 9297843639466133225488))) (node (node (node (lf 79790579942186610048679940) (lf 8855392002071987912728) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 130304812884133) (lf 10738630676) (lf 130304812884133) (lf 130304812884133)) (lf 1728715) (lf 1148555359906676926)) (node (node (lf 44531361882121) (lf 9297915704756752678942) (lf 44531361882121) (lf 44531361882121)) (node (lf 103915996995749) (lf 13959954512) (lf 103915996995749) (lf 103915996995749)) (lf 7852630117) (lf 3178869)) (node (node (lf 48380189523988) (lf 9298167918430513791028) (lf 48380189523988) (lf 48380189523988)) (node (lf 8560262142083443769480) (lf 107763951239216) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 68727060930605) (lf 1080953531370700830)) (node (node (lf 8412490009117514285188) (lf 104466222219272) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1728659) (lf 13724936101522781667380) (lf 8855148803294062952464)))) (node (node (node (node (lf 1138823) (lf 8855337954478412857360) (lf 1138823) (lf 1138823)) (node (lf 92919941079177) (lf 104464343203852) (lf 92919941079177) (lf 92919941079177)) (lf 581655) (lf 974951)) (node (node (lf 11476787339) (lf 900812289282998300) (lf 11476787339) (lf 11476787339)) (node (lf 16040419495) (lf 129752305074196) (lf 16040419495) (lf 16040419495)) (lf 794719) (lf 3211535)) (node (node (lf 114909770817673) (lf 9371846796239801221150) (lf 114909770817673) (lf 114909770817673)) (node (lf 16912982196) (lf 97867541135396) (lf 16912982196) (lf 16912982196)) (lf 16577798375) (lf 1144021517400522768)) (node (node (lf 414347110381682700) (lf 14161428530) (lf 414347110381682700) (lf 414347110381682700)) (node (lf 131405666967695) (lf 15839232108) (lf 131405666967695) (lf 131405666967695)) (lf 140203907735783) (lf 1144013272338382900))) (node (node (node (lf 2483134469) (lf 1008889885857382424) (lf 2483134469) (lf 2483134469)) (node (lf 1400875) (lf 8707628891700623392780) (lf 1400875) (lf 1400875)) (lf 5973385241) (lf 1007723)) (node (node (lf 79174300680324) (lf 954862082686615580) (lf 79174300680324) (lf 79174300680324)) (node (lf 62125695639569) (lf 103365502828586) (lf 62125695639569) (lf 62125695639569)) (lf 8302034753247350751392) (lf 3162411)) (node (node (lf 29139004497941) (lf 8264916056523206393896) (lf 29139004497941) (lf 29139004497941)) (node (lf 5302198343) (lf 96768163708966) (lf 5302198343) (lf 5302198343)) (lf 15638257865) (lf 98966985670684)) (node (node (lf 123705863954577) (lf 855765302187819016) (lf 123705863954577) (lf 123705863954577)) (node (lf 62127843434513) (lf 134154378182736) (lf 62127843434513) (lf 62127843434513)) (lf 62129722695761) (lf 1144037461594194016))) (node (node (node (lf 2617368583) (lf 7822194189957278826520) (lf 2617368583) (lf 2617368583)) (node (lf 97318390292621) (lf 134149814779916) (lf 97318390292621) (lf 97318390292621)) (lf 1007699) (lf 1139548161054703836)) (node (node (lf 13892722831) (lf 1080980466318344220) (lf 13892722831) (lf 13892722831)) (node (lf 98968060313746) (lf 104465551327282) (lf 98968060313746) (lf 98968060313746)) (lf 1892547) (lf 3318163)) (node (node (lf 1237015) (lf 9298113870836938735660) (lf 1237015) (lf 1237015)) (node (lf 128107132035269) (lf 12752076842) (lf 128107132035269) (lf 128107132035269)) (lf 15906726091) (lf 756694358199435294)) (node (node (lf 1351717) (lf 6494001586253917896712) (lf 1351717) (lf 1351717)) (lf 123709085524113) (lf 1085498367919587536) (lf 774698303697944592))) (node (node (node (lf 110511187435657) (lf 9298167903037351002136) (lf 110511187435657) (lf 110511187435657)) (node (lf 8707709976289488486564) (lf 8560036929110215540756) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1663131) (lf 3219847)) (node (node (lf 360314359609655304) (lf 7822194193255813709854) (lf 360314359609655304) (lf 360314359609655304)) (node (lf 16443220149) (lf 15973220462) (lf 16443220149) (lf 16443220149)) (lf 7852564517) (lf 3309941)) (node (node (lf 10268893333) (lf 8855365006862502707272) (lf 10268893333) (lf 10268893333)) (node (lf 13893197963) (lf 1098981675117740082) (lf 13893197963) (lf 13893197963)) (lf 139104396091627) (lf 1144003926154002462)) (node (node (lf 6912548903) (lf 882809989696618504) (lf 6912548903) (lf 6912548903)) (lf 3394597273064513765396) (lf 16980549875) (lf 7822176171160722800656)))) (node (node (node (node (lf 1204363) (lf 9371900831738748370960) (lf 1204363) (lf 1204363)) (node (lf 128104984289447) (lf 1098966279404814348) (lf 128104984289447) (lf 128104984289447)) (lf 1827033) (lf 17114783987)) (node (node (lf 15944059559947) (lf 1080956277062172700) (lf 15944059559947) (lf 15944059559947)) (node (lf 16040583335) (lf 792723705108496420) (lf 16040583335) (lf 16040583335)) (lf 1843423) (lf 3227925)) (node (node (lf 7674638247921714299016) (lf 8265096195010743402526) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 565315) (lf 1062952877159186468) (lf 565315) (lf 565315)) (lf 16040911015) (lf 878294296514854936)) (node (node (lf 51679127093270) (lf 1540191) (lf 51679127093270) (lf 51679127093270)) (node (lf 8781650092566125297806) (lf 13154893892) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16175194319) (lf 954876383787122766))) (node (node (node (lf 4630814725) (lf 6346391613663047041048) (lf 4630814725) (lf 4630814725)) (node (lf 1417261) (lf 96766418878476) (lf 1417261) (lf 1417261)) (lf 15101272277) (lf 17114816755)) (node (node (lf 94567664820356) (lf 1144013269854748700) (lf 94567664820356) (lf 94567664820356)) (node (lf 11879686289) (lf 1098971778305130538) (lf 11879686289) (lf 11879686289)) (lf 843877) (lf 3326251)) (node (node (lf 46732801187861) (lf 8264952087519248678956) (lf 46732801187861) (lf 46732801187861)) (node (lf 15503794375) (lf 12617826342) (lf 15503794375) (lf 15503794375)) (lf 15638241481) (lf 113260637044764)) (node (node (lf 123156108132504) (lf 765699906710355976) (lf 123156108132504) (lf 123156108132504)) (lf 7584096337) (lf 4169459615997977296944) (lf 1144052856904466556))) (node (node (node (lf 13355786375) (lf 9371720692151699734552) (lf 13355786375) (lf 13355786375)) (node (lf 130303739125925) (lf 96766553096206) (lf 130303739125925) (lf 130303739125925)) (lf 1007643) (lf 1139544861982818492)) (node (node (lf 7600770206283894702214) (lf 1135030259721961500) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1482805) (lf 127555966599272) (lf 1482805) (lf 1482805)) (lf 1990851) (lf 3211625)) (node (node (lf 188423) (lf 9371954890327439704108) (lf 188423) (lf 188423)) (node (lf 128107668971721) (lf 1062952877964492848) (lf 128107668971721) (lf 128107668971721)) (lf 16040943787) (lf 810734798842003486)) (node (node (lf 88255274414891845003001860) (lf 91268592222216) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 1008921229322158224) (lf 1085497268139327664) (lf 954842291477118992))) (node (node (node (lf 7379454313395251101828) (lf 9372080980121890029592) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8707709976289488437388) (lf 846774596413046804) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 794717) (lf 3293443)) (node (node (lf 114908697059469) (lf 9371720695450234617886) (lf 114908697059469) (lf 114908697059469)) (node (lf 134702859460773) (lf 8560036937906308562980) (lf 134702859460773) (lf 134702859460773)) (lf 15638241477) (lf 878285499884830736)) (node (node (lf 10268876937) (lf 8855446078252865290324) (lf 10268876937) (lf 10268876937)) (node (lf 5436383245) (lf 12752142386) (lf 5436383245) (lf 5436383245)) (lf 139104127590573) (lf 878300894658461736)) (node (node (lf 26940786663461) (lf 7674728314962298044424) (lf 26940786663461) (lf 26940786663461)) (lf 134704470204565) (lf 134706483601589) (lf 7600833256674315042832))))) (node (node (node (node (node (lf 90119) (lf 9371720687753653223440) (lf 90119) (lf 90119)) (node (lf 57727112241161) (lf 720657313635139596) (lf 57727112241161) (lf 57727112241161)) (lf 9003002017000365523092) (lf 16443547829)) (node (node (lf 1006739467) (lf 927828389891653660) (lf 1006739467) (lf 1006739467)) (node (lf 12819243175) (lf 936853186030469140) (lf 12819243175) (lf 12819243175)) (lf 6241820701) (lf 3293449)) (node (node (lf 88520417976457) (lf 8855247890182446678046) (lf 88520417976457) (lf 88520417976457)) (node (lf 1482905) (lf 846773497975144484) (lf 1482905) (lf 1482905)) (lf 16443547845) (lf 878288798419763216)) (node (node (lf 1269787) (lf 9372081013107238862932) (lf 1269787) (lf 1269787)) (node (lf 486439342660206604) (lf 127556101046376) (lf 486439342660206604) (lf 486439342660206604)) (lf 1135039063399366828) (lf 1144021519279570988))) (node (node (node (lf 7158066364012550996100) (lf 711652306021744664) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128104984289445) (lf 855774098549407756) (lf 128104984289445) (lf 128104984289445)) (lf 2023623) (lf 1908953)) (node (node (lf 3020038157) (lf 954857684640038940) (lf 3020038157) (lf 3020038157)) (node (lf 1071961176731369614) (lf 1062939682751217700) (lf 1071961176731369614) (lf 1071961176731369614)) (lf 436900847076180048) (lf 3309861)) (node (node (lf 10403094675) (lf 9298167906335885885470) (lf 10403094675) (lf 10403094675)) (node (lf 5704851525) (lf 1044939578161299492) (lf 5704851525) (lf 5704851525)) (lf 13282160193960349040680) (lf 1080971123154092056)) (node (node (lf 8191075032088930599054) (lf 720652915320127496) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 6510223439) (lf 15973466222) (lf 6510223439) (lf 6510223439)) (lf 1974385) (lf 1008922877850550356))) (node (node (node (lf 11074117765) (lf 9297870665461944008728) (lf 11074117765) (lf 11074117765)) (node (lf 59926403964965) (lf 1044938477039058956) (lf 59926403964965) (lf 59926403964965)) (lf 1843417) (lf 68727664967772)) (node (node (lf 9961593097067773902854) (lf 1135017065582231580) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 132503030833321) (lf 882802294725836848) (lf 132503030833321) (lf 132503030833321)) (lf 1892581) (lf 3350935)) (node (node (lf 117110136316053) (lf 8855337969871575646252) (lf 117110136316053) (lf 117110136316053)) (node (lf 57729259970569) (lf 8707655929791062081578) (lf 57729259970569) (lf 57729259970569)) (lf 15638012073) (lf 131952334995484)) (node (node (lf 319523) (lf 10738532360) (lf 319523) (lf 319523)) (lf 123709085573321) (lf 132507192074449) (lf 7600743184681767469072))) (node (node (node (lf 40133852274697) (lf 8855337958876459368472) (lf 40133852274697) (lf 40133852274697)) (node (lf 130304812916909) (lf 103364831641620) (lf 130304812916909) (lf 130304812916909)) (lf 2056413) (lf 140204578824383)) (node (node (lf 26939175854089) (lf 6346436652957855711262) (lf 26939175854089) (lf 26939175854089)) (node (lf 63775231590420) (lf 1556640) (lf 63775231590420) (lf 63775231590420)) (lf 7852597349) (lf 3244399)) (node (node (lf 711652314142883974) (lf 8855392017465150701620) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 7969930299079227113608) (lf 1071961176730878000) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 68727060930661) (lf 954870333990141982)) (node (node (lf 125906229436549) (lf 855781794862481416) (lf 125906229436549) (lf 125906229436549)) (lf 1745107) (lf 9224480056519836713138) (lf 6346391609265000529936)))) (node (node (node (node (lf 1204357) (lf 8855247882485865283600) (lf 1204357) (lf 1204357)) (node (lf 57727649128457) (lf 747685508469276684) (lf 57727649128457) (lf 57727649128457)) (lf 729111) (lf 9298262528114529304756)) (node (node (lf 10403029131) (lf 1134993975837704220) (lf 10403029131) (lf 10403029131)) (node (lf 16040583345) (lf 107762072190996) (lf 16040583345) (lf 16040583345)) (lf 15101305045) (lf 3244301)) (node (node (lf 114909770817677) (lf 8265042151815214858270) (lf 114909770817677) (lf 114909770817677)) (node (lf 8187625498) (lf 96768029491236) (lf 8187625498) (lf 8187625498)) (lf 7047274535) (lf 954842291477176336)) (node (node (lf 10671579283) (lf 9372081028500401651824) (lf 10671579283) (lf 10671579283)) (node (lf 3468348217263261270030) (lf 13154877508) (lf 3468348217263261270030) (lf 3468348217263261270030)) (lf 140203907735787) (lf 1008913530995081268))) (node (node (node (lf 2483101701) (lf 900803493189877784) (lf 2483101701) (lf 2483101701)) (node (lf 11879653513) (lf 91268860657676) (lf 11879653513) (lf 11879653513)) (lf 1777753) (lf 1024123)) (node (node (lf 95117487743115) (lf 1144008871808172060) (lf 95117487743115) (lf 95117487743115)) (node (lf 7583703085) (lf 792724804620124198) (lf 7583703085) (lf 7583703085)) (lf 123709890896033) (lf 3227943)) (node (node (lf 7748434236364146507923) (lf 9372080983420424912926) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 954873085387358340) (lf 127554355527716) (lf 954873085387358340) (lf 954873085387358340)) (lf 13282160193960214593576) (lf 107212987154460)) (node (node (lf 8191210140077751713934) (lf 720654014831771656) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 62127843434569) (lf 129755526299716) (lf 62127843434569) (lf 62127843434569)) (lf 62129856913489) (lf 1135030259721961507))) (node (node (node (lf 13221798021) (lf 6641602569237720039448) (lf 13221798021) (lf 13221798021)) (node (lf 59926672416781) (lf 12751831052) (lf 59926672416781) (lf 59926672416781)) (lf 1777817) (lf 139105067180221)) (node (node (lf 9731956871) (lf 1135020364117164060) (lf 9731956871) (lf 9731956871)) (node (lf 434227) (lf 1098975076840013872) (lf 434227) (lf 434227)) (lf 1876131) (lf 3260741)) (node (node (lf 954862087250813074) (lf 9298086849239174463532) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 128107132035271) (lf 1044938479052324906) (lf 128107132035271) (lf 128107132035271)) (lf 7449960491) (lf 138551552344092)) (node (node (lf 1368227) (lf 855774098280972296) (lf 1368227) (lf 1368227)) (lf 123709085573265) (lf 132507057856689) (lf 9371630615761105649680))) (node (node (node (lf 79791760605864921497911300) (lf 9298113859841822457880) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 130303739076749) (lf 846766899831537684) (lf 130303739076749) (lf 130303739076749)) (lf 2056403) (lf 1148553160883421374)) (node (node (lf 44533509398541) (lf 9371702681051725103134) (lf 44533509398541) (lf 44533509398541)) (node (lf 134702322573477) (lf 15570567272) (lf 134702322573477) (lf 134702322573477)) (lf 7315693637) (lf 3195253)) (node (node (lf 48380189523976) (lf 9371954894725486215220) (lf 48380189523976) (lf 48380189523976)) (node (lf 8560262142083443753096) (lf 129754184122416) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 7584194605) (lf 1080971123556745246)) (node (node (lf 8412526037914533249156) (lf 882808890184990728) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1744981) (lf 13724904574675183108148) (lf 9297870661063897497616)))) (node (node (node (node (lf 1204359) (lf 8265069165716397735952) (lf 1204359) (lf 1204359)) (node (lf 128104447402149) (lf 882793497290637324) (lf 128104447402149) (lf 128104447402149)) (lf 974871) (lf 2023667)) (node (node (lf 11476885643) (lf 927833887449874460) (lf 11476885643) (lf 11476885643)) (node (lf 12819193999) (lf 134150351650836) (lf 12819193999) (lf 12819193999)) (lf 778319) (lf 3244303)) (node (node (lf 114910844559497) (lf 7822347315643144585246) (lf 114910844559497) (lf 114910844559497)) (node (lf 16912982188) (lf 104466222448676) (lf 16912982188) (lf 16912982188)) (lf 15638257863) (lf 89620398440472)) (node (node (lf 50579481247764) (lf 12752224339) (lf 50579481247764) (lf 50579481247764)) (node (lf 131405532684431) (lf 15973449838) (lf 131405532684431) (lf 131405532684431)) (lf 16175194343) (lf 1144021519816441908))) (node (node (node (lf 4630618117) (lf 1080947480969052184) (lf 4630618117) (lf 4630618117)) (node (lf 10994736873683535806474) (lf 846773496364531724) (lf 10994736873683535806474) (lf 10994736873683535806474)) (lf 6510288969) (lf 17114833147)) (node (node (lf 774698310208405636) (lf 1008905279020367900) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7583703057) (lf 882798996190953514) (lf 7583703057) (lf 7583703057)) (lf 1013431976714764448) (lf 3195179)) (node (node (lf 46731190542357) (lf 8855211866882985787432) (lf 46731190542357) (lf 46731190542357)) (node (lf 6912860231) (lf 8560090982201348735014) (lf 6912860231) (lf 6912860231)) (lf 15638257833) (lf 107214463729692)) (node (node (lf 123705863905425) (lf 8707529810309797806088) (lf 123705863905425) (lf 123705863905425)) (node (lf 6510223433) (lf 130857722298476) (lf 6510223433) (lf 6510223433)) (lf 62129722695729) (lf 1144037463741677664))) (node (node (node (lf 9597689991) (lf 8264916047727113371672) (lf 9597689991) (lf 9597689991)) (node (lf 130304007577771) (lf 738678309348737038) (lf 130304007577771) (lf 130304007577771)) (lf 679963) (lf 1139548161054703804)) (node (node (lf 10671480971) (lf 1135023662652096540) (lf 10671480971) (lf 10671480971)) (node (lf 133052988022946) (lf 11946688562) (lf 133052988022946) (lf 133052988022946)) (lf 1892515) (lf 3162467)) (node (node (lf 2080579607) (lf 9371900847131911159852) (lf 2080579607) (lf 2080579607)) (node (lf 114912455598217) (lf 134151828045866) (lf 114912455598217) (lf 114912455598217)) (lf 15906726059) (lf 774708756708950046)) (node (node (lf 29140078370853) (lf 6567788562548890320904) (lf 29140078370853) (lf 29140078370853)) (lf 132505178546321) (lf 1085498367919587504) (lf 810727101253779472))) (node (node (node (lf 110512261177481) (lf 9371954879332323426328) (lf 110512261177481) (lf 110512261177481)) (node (lf 8707655931444491223180) (lf 93468420816916) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 2056347) (lf 3227907)) (node (node (lf 79724190736521) (lf 8264916051025648255006) (lf 79724190736521) (lf 79724190736521)) (node (lf 12148056213) (lf 16375873652) (lf 12148056213) (lf 12148056213)) (lf 6778560549) (lf 3252619)) (node (node (lf 10805780631) (lf 8855446071655795523656) (lf 10805780631) (lf 10805780631)) (node (lf 1053955576127045770) (lf 12617924658) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 139104127639725) (lf 1144021518340046878)) (node (node (lf 10847144904496058220550) (lf 1044939576282251272) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 4280059004650550607892) (lf 16443662549) (lf 8855193839290336739344)))) (node (node (node (node (lf 1335435) (lf 8855446040869469945872) (lf 1335435) (lf 1335435)) (node (lf 15637749927) (lf 10738565132) (lf 15637749927) (lf 15637749927)) (lf 1777863) (lf 17114783975)) (node (node (lf 1946263563) (lf 1134999473395925020) (lf 1946263563) (lf 1946263563)) (node (lf 16040386703) (lf 103365100175396) (lf 16040386703) (lf 16040386703)) (lf 1827023) (lf 3293461)) (node (node (lf 7674638256168252850316) (lf 8855392005370522796062) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1614019) (lf 1098981674178215972) (lf 1614019) (lf 1614019)) (lf 16577781927) (lf 927848735823216664)) (node (node (lf 51679127093262) (lf 1827004) (lf 51679127093262) (lf 51679127093262)) (node (lf 8781650092566125265038) (lf 1098992671039324240) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 17114718443) (lf 1008919579315667022))) (node (node (node (lf 9463472261) (lf 6641539518842936737816) (lf 9463472261) (lf 9463472261)) (node (lf 26941055131685) (lf 855781795130916876) (lf 26941055131685) (lf 26941055131685)) (lf 14564368585) (lf 17114816747)) (node (node (lf 1171471) (lf 927851479636181020) (lf 1171471) (lf 1171471)) (node (lf 16174686381) (lf 11409817642) (lf 16174686381) (lf 16174686381)) (lf 876645) (lf 3178801)) (node (node (lf 83417800140907063963435012) (lf 9297969755648862617644) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8486430125394151096454) (lf 882809991709884454) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 15638241449) (lf 113262784528412)) (node (node (lf 123156108132496) (lf 792721504474628104) (lf 123156108132496) (lf 123156108132496)) (lf 6510223377) (lf 508967238280806448) (lf 684626310076760080))) (node (node (node (lf 13355835527) (lf 7822230218754297856024) (lf 13355835527) (lf 13355835527)) (node (lf 130303739125901) (lf 12617629710) (lf 130303739125901) (lf 130303739125901)) (lf 4501428942933141831706) (lf 2089087)) (node (node (lf 1187857) (lf 1144037459110920220) (lf 1187857) (lf 1187857)) (node (lf 29140480991253) (lf 129754989854828) (lf 29140480991253) (lf 29140480991253)) (lf 1990819) (lf 3228009)) (node (node (lf 10268893331) (lf 9298239971626505338924) (lf 10268893331) (lf 10268893331)) (node (lf 119311039013001) (lf 12617908272) (lf 119311039013001) (lf 119311039013001)) (lf 16846250155) (lf 878300893987373086)) (node (node (lf 88255274414894044026257412) (lf 846770197561163784) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 1080978823360086160) (lf 7852679219) (lf 1008885487810871312))) (node (node (node (lf 7379454317793297612932) (lf 756691601501437980) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11879669927) (lf 855781795667787796) (lf 11879669927) (lf 11879669927)) (lf 8389402717) (lf 3318163)) (node (node (lf 97316511015049) (lf 7379508364282998194206) (lf 97316511015049) (lf 97316511015049)) (node (lf 134702322458773) (lf 91270471270436) (lf 134702322458773) (lf 134702322458773)) (lf 15638241445) (lf 89619861569552)) (node (node (lf 10805780617) (lf 9298167936022699835476) (lf 10805780617) (lf 10805780617)) (node (lf 7315529741) (lf 129754318340146) (lf 7315529741) (lf 7315529741)) (lf 1135039063399416036) (lf 900827139132686376)) (node (node (lf 22542605918217) (lf 107761266884616) (lf 22542605918217) (lf 22542605918217)) (lf 9003002018649834406084) (lf 16980549861) (lf 7822194185559232315408))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 7600869285471334072336) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26940786647049) (lf 855765302456254476) (lf 26940786647049) (lf 26940786647049)) (lf 729171) (lf 16443416757)) (node (node (lf 2885787659) (lf 954849988058529820) (lf 2885787659) (lf 2885787659)) (node (lf 11879637135) (lf 1044939577087557652) (lf 11879637135) (lf 11879637135)) (lf 1024093) (lf 3326217)) (node (node (lf 97316510998665) (lf 9297969747952281223198) (lf 97316510998665) (lf 97316510998665)) (node (lf 1384601) (lf 855780697229885476) (lf 1384601) (lf 1384601)) (lf 16443547813) (lf 878294295977984016)) (node (node (lf 2080612379) (lf 9298240000213807661152) (lf 2080612379) (lf 2080612379)) (node (lf 1695823) (lf 129755124301932) (lf 1695823) (lf 1695823)) (lf 1957999) (lf 900827139937992756))) (node (node (node (lf 1089541) (lf 756688302966538264) (lf 1089541) (lf 1089541)) (node (lf 11342749833) (lf 8707601870102859120652) (lf 11342749833) (lf 11342749833)) (lf 1630359) (lf 135256306680024)) (node (node (lf 1946263557) (lf 1008900880973791260) (lf 1946263557) (lf 1946263557)) (node (lf 1450033) (lf 1071946882005975076) (lf 1450033) (lf 1450033)) (lf 53332622934104) (lf 3326245)) (node (node (lf 12013707411) (lf 9371954882630858309662) (lf 12013707411) (lf 12013707411)) (node (lf 97926681115941660810297348) (lf 1098982773689843748) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 108807456308923179341512744) (lf 1135014318682636312)) (node (node (lf 8191210140627843104918) (lf 846753704886501384) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 7583965263) (lf 16376119412) (lf 7583965263) (lf 7583965263)) (lf 62129856946281) (lf 1080980471888609364))) (node (node (node (lf 13221601413) (lf 9371657641756916432920) (lf 13221601413) (lf 13221601413)) (node (lf 59926403964941) (lf 1062952875548573708) (lf 59926403964941) (lf 59926403964941)) (lf 15101272217) (lf 68727664902236)) (node (node (lf 87420906365067) (lf 1144024264971190300) (lf 87420906365067) (lf 87420906365067)) (node (lf 132503030833297) (lf 1044931881311469616) (lf 132503030833297) (lf 132503030833297)) (lf 1925349) (lf 3178821)) (node (node (lf 117110136283269) (lf 9298059827641410191404) (lf 117110136283269) (lf 117110136283269)) (node (lf 57729796874249) (lf 97867943788586) (lf 57729796874249) (lf 57729796874249)) (lf 8855486620552901755048) (lf 131954482479132)) (node (node (lf 352291) (lf 6125057697579801018376) (lf 352291) (lf 352291)) (lf 132505178595529) (lf 132507192074417) (lf 7822104113566684741648))) (node (node (node (lf 40134926016521) (lf 8855364980474223640600) (lf 40134926016521) (lf 40134926016521)) (node (lf 130304007577741) (lf 104464343269396) (lf 130304007577741) (lf 130304007577741)) (lf 1810587) (lf 1148555360443678942)) (node (node (lf 44533509398543) (lf 6641584558137745408030) (lf 44533509398543) (lf 44533509398543)) (node (lf 12685058227) (lf 1062957274937262148) (lf 12685058227) (lf 12685058227)) (lf 7047258181) (lf 3285391)) (node (node (lf 1253401) (lf 9371900851529957670964) (lf 1253401) (lf 1253401)) (node (lf 8560226109437932765320) (lf 1098982774495150128) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 7584194661) (lf 1008895937332641822)) (node (node (lf 6641602578041397330052) (lf 8560090965708674318344) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1728707) (lf 2007157) (lf 6641539514444890226704)))) (node (node (node (node (lf 1335429) (lf 9371756716550672252944) (lf 1335429) (lf 1335429)) (node (lf 97318121824421) (lf 765699906978791436) (lf 97318121824421) (lf 97318121824421)) (lf 680007) (lf 2023543)) (node (node (lf 11476770955) (lf 1144001175226662940) (lf 11476770955) (lf 11476770955)) (node (lf 16040468623) (lf 114359142055956) (lf 16040468623) (lf 16040468623)) (lf 16980386013) (lf 3293453)) (node (node (lf 114910844559501) (lf 8855337962174994251806) (lf 114910844559501) (lf 114910844559501)) (node (lf 139100905971885) (lf 846774597486788644) (lf 139100905971885) (lf 139100905971885)) (lf 7449927719) (lf 954842291477438480)) (node (node (lf 10671579275) (lf 1826976) (lf 10671579275) (lf 10671579275)) (node (lf 114912858300615) (lf 13960183888) (lf 114912858300615) (lf 114912858300615)) (lf 132507192090831) (lf 1080962877555081268))) (node (node (node (lf 4630585349) (lf 927825091356753944) (lf 4630585349) (lf 4630585349)) (node (lf 15637815465) (lf 6494019602851450667020) (lf 15637815465) (lf 15637815465)) (lf 6510288981) (lf 1040507)) (node (node (lf 95117487743109) (lf 900818886352863260) (lf 95117487743109) (lf 95117487743109)) (node (lf 3288670225) (lf 11141382182) (lf 3288670225) (lf 3288670225)) (lf 123709622460577) (lf 3309863)) (node (node (lf 1220629) (lf 6641602578033813061672) (lf 1220629) (lf 1220629)) (node (lf 1026930679425286276) (lf 134151425392676) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 16175145191) (lf 92369915805724)) (node (node (lf 88521357598865) (lf 78074452492296) (lf 88521357598865) (lf 88521357598865)) (node (lf 62128917192783) (lf 127557308317776) (lf 62128917192783) (lf 62128917192783)) (lf 62129856913457) (lf 1135030259721961539))) (node (node (node (lf 1006706695) (lf 7379472332187444281368) (lf 1006706695) (lf 1006706695)) (node (lf 59926403915789) (lf 127552744914956) (lf 59926403915789) (lf 59926403915789)) (lf 1007709) (lf 139104664527037)) (node (node (lf 10671497359) (lf 1144027563506122780) (lf 10671497359) (lf 10671497359)) (node (lf 417811) (lf 11812470832) (lf 417811) (lf 417811)) (lf 1925351) (lf 3293509)) (node (node (lf 954862087049461892) (lf 8265096202707324796972) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 114912455614601) (lf 1062952877561839658) (lf 114912455614601) (lf 114912455614601)) (lf 16040960235) (lf 139648916504604)) (node (node (lf 1400995) (lf 8560027915313891016712) (lf 1400995) (lf 1400995)) (lf 132505178595473) (lf 132507057660081) (lf 711647907975233552))) (node (node (node (lf 84122371432583) (lf 9371900836136794882072) (lf 84122371432583) (lf 84122371432583)) (node (lf 130304812884109) (lf 855774099086278676) (lf 130304812884109) (lf 130304812884109)) (lf 1728667) (lf 9408965512754617893054)) (node (node (lf 44533509398537) (lf 7379472335485979164702) (lf 44533509398537) (lf 44533509398537)) (node (lf 12685058213) (lf 1099008062188847212) (lf 12685058213) (lf 12685058213)) (lf 7315693605) (lf 3228021)) (node (node (lf 48380189507592) (lf 9372026952319524274228) (lf 48380189507592) (lf 48380189507592)) (node (lf 647243) (lf 134152230699056) (lf 647243) (lf 647243)) (lf 8389501029) (lf 1134996726899245086)) (node (node (lf 8412526040113556504708) (lf 1044938476770623496) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 51133264076821) (lf 112434676543674628493180980) (lf 9371657637358869921808)))) (node (node (node (node (lf 1335431) (lf 8855364976076177129488) (lf 1335431) (lf 1335431)) (node (lf 11879653543) (lf 1044923083876270092) (lf 11879653543) (lf 11879653543)) (lf 4353854988144442130454) (lf 2089207)) (node (node (lf 13624500363) (lf 954855485616750620) (lf 13624500363) (lf 13624500363)) (node (lf 16040583339) (lf 747687708834709540) (lf 16040583339) (lf 16040583339)) (lf 1040479) (lf 3293455)) (node (node (lf 114910844690577) (lf 8265069173412979130398) (lf 114910844690577) (lf 114910844690577)) (node (lf 17114325151) (lf 936852087592583204) (lf 17114325151) (lf 17114325151)) (lf 15638257831) (lf 107212584484888)) (node (node (lf 50579481247756) (lf 1540179) (lf 50579481247756) (lf 50579481247756)) (node (lf 8781650092566125297862) (lf 16376103028) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 140203907735759) (lf 927851487487967304))) (node (node (node (lf 2483200005) (lf 1134990677302804504) (lf 2483200005) (lf 2483200005)) (node (lf 11611234443) (lf 855780695619272716) (lf 11611234443) (lf 11611234443)) (lf 6510288921) (lf 16980599027)) (node (node (lf 94567664820362) (lf 1080962874132037660) (lf 94567664820362) (lf 94567664820362)) (node (lf 11216124826914660876304) (lf 1044928582776586282) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 1013431976714698912) (lf 3244331)) (node (node (lf 46732801155093) (lf 9297933724652820332584) (lf 46732801155093) (lf 46732801155093)) (node (lf 5302181895) (lf 104466222465062) (lf 5302181895) (lf 5302181895)) (lf 16175145189) (lf 109962102112284)) (node (node (lf 88521290481808) (lf 738678308946083848) (lf 88521290481808) (lf 88521290481808)) (node (lf 7583965257) (lf 134156257230956) (lf 7583965257) (lf 7583965257)) (lf 62129722499121) (lf 1135039060579942512))) (node (node (node (lf 10134560903) (lf 8855211858086892765208) (lf 10134560903) (lf 10134560903)) (node (lf 103915460059301) (lf 747685508603494414) (lf 103915460059301) (lf 103915460059301)) (lf 1007691) (lf 1139548161054572732)) (node (node (lf 10671480967) (lf 1144030862041055260) (lf 10671480967) (lf 10671480967)) (node (lf 1089970077883973778) (lf 12752224416) (lf 1089970077883973778) (lf 1089970077883973778)) (lf 1990891) (lf 3309923)) (node (node (lf 204823) (lf 8855446056262632734764) (lf 204823) (lf 204823)) (node (lf 128107668906181) (lf 855781797546836016) (lf 128107668906181) (lf 128107668906181)) (lf 16846282987) (lf 878296495940796446)) (node (node (lf 88253503491431971867082756) (lf 846767998537875464) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 132506252353681) (lf 1085498367919390896) (lf 900799095143366672))) (node (node (node (lf 6198790635083801870468) (lf 9298239960631389061144) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8707709976289488486540) (lf 855780696156143636) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 9224371956932425629850) (lf 3252619)) (node (node (lf 88520417992845) (lf 8855211861385427648542) (lf 88520417992845) (lf 88520417992845)) (node (lf 16443154597) (lf 6494001601647080685604) (lf 16443154597) (lf 16443154597)) (lf 15906709733) (lf 3187075)) (node (node (lf 10268893321) (lf 8855446074954330406990) (lf 10268893321) (lf 10268893321)) (node (lf 7315480589) (lf 1044939579100823602) (lf 7315480589) (lf 7315480589)) (lf 139104396091621) (lf 774711505823563816)) (node (node (lf 1035920284480454790) (lf 1098982771810795528) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 134704738771141) (lf 16443662517) (lf 6641602564839673528336)))) (node (node (node (node (lf 1597579) (lf 9298167898639304491024) (lf 1597579) (lf 1597579)) (node (lf 128104447402121) (lf 6272631652368769122316) (lf 128104447402121) (lf 128104447402121)) (lf 2023641) (lf 2023669)) (node (node (lf 15944059559941) (lf 1144006672784883740) (lf 15944059559941) (lf 15944059559941)) (node (lf 16040583311) (lf 104464611803172) (lf 16040583311) (lf 16040583311)) (lf 2089183) (lf 3178789)) (node (node (lf 7674638256168252850312) (lf 9298113863140357341214) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1630403) (lf 12617809956) (lf 1630403) (lf 1630403)) (lf 15503777959) (lf 954870333587488792)) (node (node (lf 51679127060494) (lf 1728702) (lf 51679127060494) (lf 51679127060494)) (node (lf 8781650092016033906830) (lf 1099005865178857576) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 17114718439) (lf 1080977173353726030))) (node (node (node (lf 11074084997) (lf 7822131139562495524888) (lf 11074084997) (lf 11074084997)) (node (lf 26941055131661) (lf 97865930522636) (lf 26941055131661) (lf 26941055131661)) (lf 1777877) (lf 1144052860663513322)) (node (node (lf 43432789811215) (lf 954873077803057180) (lf 43432789811215) (lf 43432789811215)) (node (lf 16174686377) (lf 801737501433020464) (lf 16174686377) (lf 16174686377)) (lf 876647) (lf 3211569)) (node (node (lf 83418980840614172431630340) (lf 9371756731943835041836) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1646665) (lf 1062953976805031974) (lf 1646665) (lf 1646665)) (lf 16175145161) (lf 116559171977244)) (node (node (lf 1008894837821472912) (lf 104464343171080) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 7583965201) (lf 132507192107241) (lf 5829855753602429288464))) (node (node (node (lf 11208417415) (lf 8264952076524132401176) (lf 11208417415) (lf 11208417415)) (node (lf 103915728511141) (lf 12751847438) (lf 103915728511141) (lf 103915728511141)) (lf 1827037) (lf 69827176611934)) (node (node (lf 9346855575561) (lf 1135039055815114780) (lf 9346855575561) (lf 9346855575561)) (node (lf 64324987412517) (lf 1540256) (lf 64324987412517) (lf 64324987412517)) (lf 1597603) (lf 3309929)) (node (node (lf 10671562903) (lf 9372026947921477763116) (lf 10671562903) (lf 10671562903)) (node (lf 128107132035209) (lf 882809992380973104) (lf 128107132035209) (lf 128107132035209)) (lf 15772246187) (lf 900827138461597726)) (node (node (lf 95119098552453) (lf 855780695350837256) (lf 95119098552453) (lf 95119098552453)) (lf 1080987069898670224) (lf 16443662515) (lf 1080943082922541072))) (node (node (node (lf 7379454317793767399558) (lf 774706000279355420) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 12819243179) (lf 97866467393556) (lf 12819243179) (lf 12819243179)) (lf 6510321693) (lf 3178761)) (node (node (lf 114908697059465) (lf 7600869293167915466782) (lf 114908697059465) (lf 114908697059465)) (node (lf 7919255574) (lf 6494019616045590200356) (lf 7919255574) (lf 7919255574)) (lf 16443613413) (lf 79169333723152)) (node (node (lf 14563942553) (lf 9371954912317672259668) (lf 14563942553) (lf 14563942553)) (node (lf 7315431437) (lf 134152364916786) (lf 7315431437) (lf 7315431437)) (lf 1080994218402152620) (lf 1008900885470511148)) (node (node (lf 57727112241189) (lf 114358336749576) (lf 57727112241189) (lf 57727112241189)) (lf 8117540287063797563540) (lf 16980549845) (lf 8264916043329066860560))))) (node (node (node (node (node (lf 1106053) (lf 7822230214356251344912) (lf 1106053) (lf 1106053)) (node (lf 57727649128485) (lf 81373255860236) (lf 57727649128485) (lf 57727649128485)) (lf 729159) (lf 139104664461525)) (node (node (lf 2885804043) (lf 1008893184392282140) (lf 2885804043) (lf 2885804043)) (node (lf 16040468647) (lf 1098982772616101908) (lf 16040468647) (lf 16040468647)) (lf 761885) (lf 3178765)) (node (node (lf 114908697043081) (lf 9371756724247253647390) (lf 114908697043081) (lf 114908697043081)) (node (lf 12080971928) (lf 8560081973902582349860) (lf 12080971928) (lf 12080971928)) (lf 15369543845) (lf 878300893047848976)) (node (node (lf 237595) (lf 9372026976508780085344) (lf 237595) (lf 237595)) (node (lf 61028331806735) (lf 1556668) (lf 61028331806735) (lf 61028331806735)) (lf 69826572574799) (lf 927840490224205876))) (node (node (node (lf 872488965) (lf 774702701744455704) (lf 872488965) (lf 872488965)) (node (lf 15637749925) (lf 90169349013516) (lf 15637749925) (lf 15637749925)) (lf 2023575) (lf 2056315)) (node (node (lf 3020136461) (lf 1080958476085461020) (lf 3020136461) (lf 3020136461)) (node (lf 3288703017) (lf 11007164452) (lf 3288703017) (lf 3288703017)) (lf 53332622934096) (lf 3162407)) (node (node (lf 12013723795) (lf 9298239963929923944478) (lf 12013723795) (lf 12013723795)) (node (lf 125908377215173) (lf 12752027684) (lf 125908377215173) (lf 125908377215173)) (lf 13282128667113555558440) (lf 1144021517937393688)) (node (node (lf 8191210140627843104910) (lf 855760904141242376) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 5436465169) (lf 8707800059272789360708) (lf 5436465169) (lf 5436465169)) (lf 62129856946257) (lf 1135023667417153620))) (node (node (node (lf 11074183301) (lf 6346436649659320827928) (lf 11074183301) (lf 11074183301)) (node (lf 26941055082509) (lf 12617613324) (lf 26941055082509) (lf 26941055082509)) (lf 1777865) (lf 68727262249052)) (node (node (lf 9731956875) (lf 1008919572671741980) (lf 9731956875) (lf 9731956875)) (node (lf 132503030800529) (lf 1062946279820984368) (lf 132503030800529) (lf 132503030800529)) (lf 1990885) (lf 3195205)) (node (node (lf 810731505810817156) (lf 9371846803936382615596) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3246987285079943315464) (lf 104466222497834) (lf 3246987285079943315464) (lf 3246987285079943315464)) (lf 7449976939) (lf 138549404860444)) (node (node (lf 417827) (lf 6493992579054663139336) (lf 417827) (lf 417827)) (lf 114912858284177) (lf 132507191877809) (lf 8855121781696298680336))) (node (node (node (lf 40134926082057) (lf 9298086838244058185752) (lf 40134926082057) (lf 40134926082057)) (node (lf 103915460010125) (lf 882793497827508244) (lf 103915460010125) (lf 103915460010125)) (lf 2056415) (lf 1148555360443547838)) (node (node (lf 26939175837705) (lf 7822176178857304195102) (lf 26939175837705) (lf 26939175837705)) (node (lf 12148170917) (lf 13154648132) (lf 12148170917) (lf 12148170917)) (lf 7047258149) (lf 3342703)) (node (node (lf 13745371906056) (lf 8855446060660679245876) (lf 13745371906056) (lf 13745371906056)) (node (lf 8560262138234951729288) (lf 12752126000) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 8389533805) (lf 1008913529518686238)) (node (node (lf 8412526040113757855906) (lf 8707664918298619166728) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 1990867) (lf 68727329169461) (lf 7822131135164449013776)))) (node (node (node (node (lf 1597573) (lf 8265042144118633463824) (lf 1597573) (lf 1597573)) (node (lf 11342766245) (lf 792721504743063564) (lf 11342766245) (lf 11342766245)) (lf 974919) (lf 1040503)) (node (node (lf 13624254603) (lf 774711497837576220) (lf 13624254603) (lf 13624254603)) (node (lf 11476983951) (lf 127553281785876) (lf 11476983951) (lf 11476983951)) (lf 16980353237) (lf 3162383)) (node (node (lf 97317584773257) (lf 9298059819944828796958) (lf 97317584773257) (lf 97317584773257)) (node (lf 12685050028) (lf 855781796741529636) (lf 12685050028) (lf 12685050028)) (lf 16040927463) (lf 1008913528579162128)) (node (node (lf 86871821664394) (lf 14161313828) (lf 86871821664394) (lf 86871821664394)) (node (lf 114912858267791) (lf 15570796648) (lf 114912858267791) (lf 114912858267791)) (lf 16175194347) (lf 1080971125033140276))) (node (node (node (lf 1409392645) (lf 954846689523630104) (lf 1409392645) (lf 1409392645)) (node (lf 128104984289417) (lf 846770197829599244) (lf 128104984289417) (lf 128104984289417)) (lf 5973385289) (lf 1007731)) (node (node (lf 774698310208405636) (lf 927840484519739420) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7583703081) (lf 792727003643379754) (lf 7583703081) (lf 7583703081)) (lf 1013431976714764496) (lf 3326247)) (node (node (lf 15944596496403) (lf 7822194198753371848744) (lf 15944596496403) (lf 15944596496403)) (node (lf 1026937276495052932) (lf 8560081975002093977638) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 132506789404873) (lf 107213658325020)) (node (node (lf 123705863954585) (lf 6124985639985762959368) (lf 123705863954585) (lf 123705863954585)) (node (lf 53331750412305) (lf 129756331606096) (lf 53331750412305) (lf 53331750412305)) (lf 62129856716849) (lf 1135030264486920288))) (node (node (node (lf 2617319431) (lf 7600833261072361553944) (lf 2617319431) (lf 2617319431)) (node (lf 97318390292645) (lf 130851279847436) (lf 97318390292645) (lf 97318390292645)) (lf 761883) (lf 139104127525053)) (node (node (lf 113810124972175) (lf 1008922871206674460) (lf 113810124972175) (lf 113810124972175)) (node (lf 942131) (lf 103366039699506) (lf 942131) (lf 942131)) (lf 1990887) (lf 3342661)) (node (node (lf 954862087250813060) (lf 8855392013067104190508) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 128106595147913) (lf 12617859114) (lf 128106595147913) (lf 128106595147913)) (lf 16846266603) (lf 139651063988252)) (node (node (lf 1466531) (lf 90169080578056) (lf 1466531) (lf 1466531)) (lf 132506252353737) (lf 132506789224625) (lf 756683904920027152))) (node (node (node (lf 84122371432581) (lf 8855446045267516456984) (lf 84122371432581) (lf 84122371432581)) (node (lf 6936768500368374268044) (lf 90169885884436) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 2056395) (lf 3162371)) (node (node (lf 360314359609671692) (lf 7600833264370896437278) (lf 360314359609671692) (lf 360314359609671692)) (node (lf 12685058197) (lf 15839002732) (lf 12685058197) (lf 12685058197)) (lf 7852564549) (lf 3277173)) (node (node (lf 88520954929301) (lf 8265069196502723313736) (lf 88520954929301) (lf 88520954929301)) (node (lf 15772278987) (lf 104466222563378) (lf 15772278987) (lf 15772278987)) (lf 8389500973) (lf 1135014319085289502)) (node (node (lf 1368103) (lf 12617580552) (lf 1368103) (lf 1368103)) (lf 64327135043605) (lf 13724936101521842143284) (lf 6346436645261274316816)))) (node (node (node (node (lf 1597575) (lf 9298113855443775946768) (lf 1597575) (lf 1597575)) (node (lf 97318121824393) (lf 1062937482385784844) (lf 97318121824393) (lf 97318121824393)) (lf 1777875) (lf 2023655)) (node (node (lf 1155085) (lf 1008898681950502940) (lf 1155085) (lf 1155085)) (node (lf 16040419471) (lf 765702107344224292) (lf 16040419471) (lf 16040419471)) (lf 778271) (lf 3326223)) (node (node (lf 6493974569610265067656) (lf 9298086841542593069086) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 17047216286) (lf 1044938478649671716) (lf 17047216286) (lf 17047216286)) (lf 16040911047) (lf 878288798956634136)) (node (node (lf 1302559) (lf 1728700) (lf 1302559) (lf 1302559)) (node (lf 8191291231262545068174) (lf 1098986073969557572) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 17114734831) (lf 1144024269602144328))) (node (node (node (lf 4630683653) (lf 1143997876691763224) (lf 4630683653) (lf 4630683653)) (node (lf 1053936882281627786) (lf 8707655913298387664908) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 5973286937) (lf 16980599019)) (node (node (lf 94567463469188) (lf 1135006070465789980) (lf 94567463469188) (lf 94567463469188)) (node (lf 11879686313) (lf 1062942981286101034) (lf 11879686313) (lf 11879686313)) (lf 1013431976446263456) (lf 3309867)) (node (node (lf 46731190509573) (lf 9371720700947792756776) (lf 46731190509573) (lf 46731190509573)) (node (lf 13893181639) (lf 1044938478783889446) (lf 13893181639) (lf 13893181639)) (lf 132506789388489) (lf 109964249595932)) (node (node (lf 1008894837821472912) (lf 747685508200841224) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 5436416017) (lf 62129454063665) (lf 1144046259834699888))) (node (node (node (lf 11208302727) (lf 9297933715856727310360) (lf 11208302727) (lf 11208302727)) (node (lf 95119232770189) (lf 792721504877281294) (lf 95119232770189) (lf 95119232770189)) (lf 614427) (lf 1139548160517701820)) (node (node (lf 13892837519) (lf 1080987063388209180) (lf 13892837519) (lf 13892837519)) (node (lf 133052920774802) (lf 107764757299268) (lf 133052920774802) (lf 133052920774802)) (lf 1925315) (lf 3178857)) (node (node (lf 253975) (lf 9298167914032467279916) (lf 253975) (lf 253975)) (node (lf 128106595131529) (lf 97868346441776) (lf 128106595131529) (lf 128106595131529)) (lf 16040943819) (lf 810737553727979550)) (node (node (lf 88255274378863047984037892) (lf 8560036922513145774088) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1080987069898670280) (lf 1085498367650955440) (lf 927820693310242832))) (node (node (node (lf 7379382255801213173892) (lf 9372026936926361485336) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8707709974640019669132) (lf 96766955749396) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 6510321749) (lf 3285391)) (node (node (lf 97316511015053) (lf 9297933719155262193694) (lf 97316511015053) (lf 97316511015053)) (node (lf 103915996881045) (lf 846768000416923684) (lf 103915996881045) (lf 103915996881045)) (lf 16443580645) (lf 3219847)) (node (node (lf 10805780629) (lf 9298167932724164952142) (lf 10805780629) (lf 10805780629)) (node (lf 7315529797) (lf 1098982774629367858) (lf 7315529797) (lf 7315529797)) (lf 139104396091565) (lf 878296496611885096)) (node (node (lf 1384489) (lf 12751798280) (lf 1384489) (lf 1384489)) (lf 121510330671253) (lf 139104664576213) (lf 7379472327789397770256)))) (node (node (node (node (lf 1335443) (lf 9371954874934276915216) (lf 1335443) (lf 1335443)) (node (lf 11879653541) (lf 6493992581253686394892) (lf 11879653541) (lf 11879653541)) (lf 1777815) (lf 2023657)) (node (node (lf 24740957921293) (lf 900814488306286620) (lf 24740957921293) (lf 24740957921293)) (node (lf 855780697633505422) (lf 882795697656070180) (lf 855780697633505422) (lf 855780697633505422)) (lf 1826975) (lf 3195173)) (node (node (lf 7674638256168252833928) (lf 9371900839435329765406) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1663171) (lf 882809991575666724) (lf 1663171) (lf 1663171)) (lf 1908841) (lf 1008913529116033048)) (node (node (lf 105014166282391) (lf 1827006) (lf 105014166282391) (lf 105014166282391)) (node (lf 1712209) (lf 15570813032) (lf 1712209) (lf 1712209)) (lf 17114718415) (lf 1135020368882270286))) (node (node (node (lf 13221568645) (lf 8264852997332330070040) (lf 13221568645) (lf 13221568645)) (node (lf 59926672416811) (lf 104466222252044) (lf 59926672416811) (lf 59926672416811)) (lf 14564368537) (lf 2072701)) (node (node (lf 9961376916589078724614) (lf 1008916274136809500) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 16174686353) (lf 103365905481776) (lf 16174686353) (lf 16174686353)) (lf 942183) (lf 3244337)) (node (node (lf 83418980840616371454885892) (lf 7822320301741961707564) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 57729796874309) (lf 12752044070) (lf 57729796874309) (lf 57729796874309)) (lf 16175145129) (lf 116561319460892)) (node (node (lf 123156108083344) (lf 882793497022201864) (lf 123156108083344) (lf 123156108083344)) (lf 62127843385361) (lf 132507192107217) (lf 6198790635077291409424))) (node (node (node (lf 13356032135) (lf 8855247886883911794712) (lf 13356032135) (lf 13356032135)) (node (lf 97318390243469) (lf 765699907515662356) (lf 97318390243469) (lf 97318390243469)) (lf 1810643) (lf 69827176546398)) (node (node (lf 26939175854093) (lf 1144046255204073500) (lf 26939175854093) (lf 26939175854093)) (node (lf 64324987412501) (lf 114361961283664) (lf 64324987412501) (lf 64324987412501)) (lf 8929278100447367282850) (lf 3342697)) (node (node (lf 10671546515) (lf 8855364995867386429492) (lf 10671546515) (lf 10671546515)) (node (lf 128107668906121) (lf 1044939578966605872) (lf 128107668906121) (lf 128107668906121)) (lf 9224444023324234301610) (lf 927848736225869854)) (node (node (lf 125905692598437) (lf 8560081958509419560968) (lf 125905692598437) (lf 125905692598437)) (lf 1080987069898621072) (lf 16577880243) (lf 1134986279256293392))) (node (node (node (lf 7379454317793767399556) (lf 810734797835190300) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11879669903) (lf 1098981673104474132) (lf 11879669903) (lf 11879669903)) (lf 761941) (lf 3211529)) (node (node (lf 114909770817679) (lf 7822230222052832739358) (lf 114909770817679) (lf 114909770817679)) (node (lf 7919157270) (lf 846770199440212004) (lf 7919157270) (lf 7919157270)) (lf 15906676933) (lf 107212047613968)) (node (node (lf 14563877001) (lf 9298239993616737894484) (lf 14563877001) (lf 14563877001)) (node (lf 486439342660206660) (lf 107764891746372) (lf 486439342660206660) (lf 486439342660206660)) (lf 1135039063399415980) (lf 1008913530458210348)) (node (node (lf 26940786663433) (lf 9003074032256896827400) (lf 26940786663433) (lf 26940786663433)) (lf 9003002018649834406036) (lf 16980549813) (lf 8855211853688846254096))))))
set_option maxRecDepth 524288 in
private def p19746 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10fc1ff4c9b862a19a264cc49f08ca0c540d24bd1893e035c5e843f187c20fc264bc49f091a11140d784b2992b04c40b44c93893212cc2578c8b87aa06d2078c947191601940784c91814203c20c8c4870321323e21e8c26985f04e46174679800a1b4433c460983762b8a1ffc60907fd323603883d30239322e050880299130abc15687fe909b0184032884c82db05b42058166990f18944238c0c990b11642268192984f0f8c6134c838816102417f46178c2e14b43124b0596ca2c1416e8b54990314d42ba85d298ff10a4312853d06750fee19383fa8cf70f8c24786090cf530762f285ff0bfa24f460e8952984f17f46134c65886231921ffc3e3091e0ffa63ec57509bd066624b819898f70f8c1ff4c558912315263cc4950331197624a865c832302840c84c778bee137a63ac4910c521972639c06f00da008a638c59b18df186430d84de98db11646144c6b89320f3c22084ae98d3018c0b54c678c12123c32a4c65826605a2631c0b518c3028450d4c5f892e2ef262ec3d509690ffe0a183fe98b714542a24c59879a0e6a62bc53518a6137a62ac1310325314e2b886370ca1314627d81e6984f123c1ff4c1f819a06fa49ac93503312fd61f18bf494c70c4c56e493788fa309a497c6170c26137a1f9c3f3126e24b63168c288ddb1bcc37648e38922307a447c63b0c72137a423c3e70c72178a34dc3e30d351fbe1f183fe8eef0f8c1fd43f3911e0fcc5e288e28eeb15342de8bfc87e7223c3f78777108e0c0c0d6892d07e624bc09c892d0eea0c3c1658a63159e24c609282d08eef223c621892f07e71ddc3ba83f30c2a24c4312831507c61274333866b08c618ec31c850f07f613e426f4c4d82aa05a2621c483188524c621e8443125e2efc4984c47830a054c0cc4c43826624ce0c381928fdf300c47186150fde01fe24e83150b2e19aa03ec07d000e01fa3f7c2c90c2a1fbc60188e312662d6c61f8633062530fe24e83150ccd306624686549267127449983150cd530560a98c20981b14d46064be78a1e13d45f34c0382ae3082499c2b30b2e24ca49ac40b09490fce601893707e618cc49a85e5111e306462143f387e6211c61f8c03126e185424e8c150cca3134497888f188e17d4496813902ee2a02623cc03126e30543ba87770b36167462382d3125a313e1658b72989b300c49b87750eee312e2f986011867166c2ce84de87e705941f9892f0c0a0c1a1f9c431189624d424083e10bca30cc1f94c4b82ca31262ff8306988f17d430184de988b165c3324c438c4e190a61ec615093a17c42fd863318793106315864296df0b2c5b74c3f982a2b7261ec6651877162c2c884de987312542524c03911e300c60cc483091224bc2fe89349807223c60c88470bca300c49a85fd0bfe24bc4968c1d87c204e421883f2980717946014c19911e17942258303125a30e449784830272306460e88e31262127c0d78c07180624d261cc5e50bfa24d461bc4891805309624c8c24818b063406281a2986b0b2c5e64c338266223a618c431185f0f841f94c2d8862054c09a8168983711dc60d4c2b8c5230a260dc135183530a624a860f0cb9309e21a84a4984b10f424584b2982712646094c23866e0da2610c497183f06240cc4c1d8906306e1f0842d07e5306624185e5030a300c49a85ff125a305e09c8192982b304449a85ff061d304e2218c06982318fc1894c0f8a1e1992606c615093a14b426f863b0b161992605c3e30c0214a426f4c098be217ec26f4c07891a12ca602c49d0c2a199a601c6290c85160e24c85828d4f06340d241d78072075a28ec06b0d4e1bd433e451b8a3a146c214405f8396147402f4c01808202da5ffc08d015d2ff627a857c97f703dc05740b989fa195205ac0b5001202e25fcc54b17ed12b620d841d09592fde043823297eb122c1ff4bf38d621a72366c6d10d992fc6355869c97df0494020814697db0c641f783249777073c5dd4beb8106037c0544be9887610a25f3c5bd0a89017e02f81f48db71bcc36d46898dee1a22375c6b50a2e2f7a337c66f000919c633886eb0bd52f960e4804705ee07b2378c6990de61a2a33dc43b07fd196633d86f08ca7194c2318658865f0c6c19746ef80be10a2372c50f0a891b2e36586e50ddd19de36586770dde17aa133c1c90086099c0f246ab8dea1a9a33ac1c90096141c0f545178cea1aaa1c9c31d00b60e4c28b833a8aa3153c2a884748d531aa4359c6f70d652f8e18d804b0a0e0cb234dc43d080119ee33d869a8d631bd43584be18aa615f2346c6d10d191b2637986c88d430724025850703d1157637986a0812b157404a82368b07122c21c84b08aff15fc262858297bf071402881f297bb13fc3284bdb809e142c0f944ad893212b4332846f0729273610081f913992f6624c844309652f5e24d8bd08aaf023412880ae8aab0d541a484288a5714a42d0436b831a008a1b2c36b08360d92294c5570aaa11d225cc52b097214a21c0c36d07012a7e54f821f15852f56504821f141d2f4e24c83c317a30cdc1cd4bcf8916123448e4bcd830e0c225e5c093046d2f26284854b0b112f1e0af818b035503be15983bd014203ba5e2c497030a2ef25e1c5730af2137a5e0c2cb05f90b8e16582e2977f1244216847709492ef60ab81989777049416a4bb98382075a5dbc0410161) (ReplayFast.packedGroup 6 0xdb422d4cff8662322267ec477085a0fc267dc1ab01ab034c06a802299f316643704cf78c6633d630a866499e714ec26f4cf18a0e0cba677c33707b9166e2ce859b181133b6211839c99d701141964ce98b320e52673c089016533962fe8776987f18cc61f4ce38a8614ec1964ce1808202ba636cc6d18bd337e00c81468eff17943bf438b86620e2a66ec03f0655336e04480b699b3123466bc443095d0e660688398823b034408e4cd58b320e62669c15f0045333e314865c999b11c41ce4ccb990a190a664c315108d331e21a832494cf0c8c5334cc58a060cb2661c443096d32fe22b838a997b057c0954cbb82660fc2339c6790ce532e627c832c996f023405b4cb58096141c0f64ca58c661992644c36d071131f63bb87ef028a0cb262ec37f08aa191262cc04906590fc619183f098af161c1c44c518a860d92623c4f9065130be19b8360939b10f44e64c0b807e2fde27f832c97b713f427f862508460d824e6c48b095d24d61d2856706fd1bde2968c568deb17cc60546f3890630ba24bc497188d1b9e2488934854f0a9c64446e1893631620ebc4f303ad1b7e0e18bf68dab07fc4e644a984062f6a0cdc49703350c9624884a883e7070c0f94233838a08ca18cc3190649076e0e081da8717124c1c544a78922129a0cec4970339197e24a865e8713124c1c441d9838207620eac1c103a9001637980048d331bcc34c46818de61a02363c6f70d8d1a7e37b869e8d871b0c37346d18d861b7a367c6c30d9d1a5636886948d071b4434144c18dea1302337c6f50cdd1b4e37a86e08d1f1bd434744c18da61302339c6d5098100163398004989310d4251c491094531160ae81a48cc3125433043fb891e0fea30dc49d0c35309e2248cb6983b0f1465a46a7893e1a9a498c1cf12612fe60e28bf883db07240f641eb839207aa194c31b0651178e1f385e2979707345e5412b87d204aa0f3c1c903cd07a60e481e883cb07240f241f5839607d225ac499096912ce24c84b28963126425844af893212ba201c3e308050ff61f183fc88030f8c2004373863e0dca195c31b06550cb618d832c872f126c1cb44b7893212da19dc31d067508de0e682368733126c1cc439589360e521cdc49b07350e7624d839c8cdb12743364665893a1992334c49d0cd10b5e0e782d685ab073c16a42d1839e0b42169c1cf05a506a624f81a88347127c0d141a5893e06920d3c49f034d199e24e86668cd7127433548478c66301230cc619108d02560e68094978f127c5e341ab893e06aa607c3b90ace2eba4acc337078e0da24a9c57f129b159c5774941888e24f629e8624926f00ec03a43fb87c6181c1fd461b8c36303a479c49b066e10a2471c20315ed031624f80c48833179c20c47fd8932111c1e784b68f0712246204571891224ca20cc4890c85059e15f81be81e30fcc20c87fd01e210f422184470ae103c607881670c66185424e86650b0a1ff420c83f30f060abc471848d095e0e7c62486250ca2147c2b085b891c7059c20c86330ffa214c621894d0bfa123c6138655109b0bbc18347838f0625523fec4190ffa10ac65747fd88fa1244499812d184e24dc5df88508f03054c471477d8392314220cc1670c66301424e86150cca0a2c1f98ca508320abc5ad441981e2059c3198c05062a2f1447a416787e61df420c843d0886111c0b3857088331df41f98781125a21644ac8c07178a23e40d8880300c2330c20c816c8f07123424c84af180e21543c187ff00c2330c479894e8f0706c41e888f5197e250a3c0c491199224dc42c477f825a1fba3bec77d030e24b44ac8c9718be23e23bec44b08fa33244998bbf083304b442640f187e603c420c841d089610f422184470ae2059c3198c448ae325044a68cc510a5059e6648cc681e332ac1f980f1198224f43c0885319821dfc3be81550ae21ff40308cc3129a309c09681668ae314f41e982bf0bb2175c2ba85710b26137c60486130c491e0623e8cc910b210d43c087830a7a055460e86170c4a184c4a98803177b01840b5495387a60afc65d85d90b1e31f24a3c575197124f60788cc1060624f46668958927b0c0c23e8cc9127a24cc0968139109b309c4a940f187e603c44a383f3177a32f424683f3093e12bc62e839f19960ab44268c9099971f043fb843700ce05540b54bbd9282214c0338cc311e625324a3ccc9128e2164663806711e7309c096816c81e30fcc66588f312b2126424684af073e0f5407848f39996061c24a8ccf11e6126424684af07aa02d418b8bbd0142329451f4bbd977a1f8a479c18711e6334624a8bbc999f332c64b8303199b328449c4ccb999610cc6574ccb928e33263168caf08121972663c859128e254c662c067198704cc0b64cc1891a31aa65fc43700ce054c0b54cbd891a324a62ec48d18b903c640182ad01e2200a65dc3d3057e175c2ea8537197315c426f4cb782ba06b40388180996b16645e84cb385de0c3a603c499180d326e24e8597193532c624e8c44995f11f4252c491094932b62488936995718cc654c49d0c2a3112653c54d0af93296181830e987330e463cc40b18f1328e1878652994318b461a406f835a057424f82bf019a04740d1806d00de062c1b54c9f835a057424f80cf079a068c23885990731317624c81b118b9327624e85950cca108c0688c5887ff)) (q (ReplayFast.packedGroup 6 0x8ec58e43e186da0f8228ec1c3009e147270ac1991c2711643224e11878e2f5a206c36d08b610346444e0f808637aa706c51b03e918f626c84d7063e18f2705c04b19e138262df86649c0f140c1944e0585e6380e02381ea998b10e45fa8cc519e5351e2638d469c03154c11b4dff839207341374cb986a232e26fec50103d537ee03389ee9bf309ac2bf4df784c215fa6fac4c709aa15ea6f9c50103d937c60688bd69bdf158413a4ded8cea0d926f5c50503d537a6319865687330f342cc83989bcf141c6854de583a62c72677c36719de0d92064c3370191378e1d988108f7f0abc15987be9bc30a9c15483f29bbf0abc15583f28c83159c32048bb863a0f9421440ad9bbe0e8c45d40ab815602b40114ddf87420ecc4634a8596ea2a1416f8b9c823b0afc1e6811c9bbb35b40f385050ca1376e4fb8b9f04122c9a197c36906c613e41974dd980a600ec03c4813877a0ee41d2881287c30f8423f845a9bab1cf439f8022987f1db43b780228963301c20e8c3e873703442cf839a88e30f2c258841b083e0e5c23881a287e311fc1f84c318bce30c26a4c4851a9132560aa8c9497b713d45ed4dcd8aa637324b8c3b912e136261028d889a7b08ec69e4d6f893a375268bc2171a2d274604689d083af00f46b741c18382075a679c43919e534e617d8d3887f710ec1fd43898b0e0e2432f4be987c62fa26ebc36d06fd24d61b68485126937561f2831d089618542144dd38bfe194a688c43508621e8a5a4c43909161dda57cc31f063a0f2c068839693bf0c7c26b84d907ca008400e818f0c7b18f423a49d7844207a24e2c4730cad1b564e289df0daa2be410289d6948329045a44795873e34841d183b30f292cbe18d831d00e211241b14b07879a0c7c18e8d1093bf27144ef8b0703f62cba690c31b063a34826e0c2231b81374621e83fc9b9f04d4098873e9b9b094c2be4dcb8f2e0c8c3d440c981920dc41cb4dc99af615ec2a786649977121c21b8cba985f0f146174cf389160ff2323c53319e51906320844d0c8d371e0038011016537160228dc389fe0cba2c9c5930b1e137a254c55f09bd070e0e184a89a2f041468b4d5f9abe148a6bbc0431aed370627d8da9808607a24c6cda9131936fe34c86b49b7b13ec1148daf807a07a210ec21d1b5d36ee34186a29b7313342be4db78d1e03026c2c23d1b0936d628c81f49b670d7403c4da9860636a26d8c69d0d622fe26d7c51500ae07d26d6c549046536ae1c38bc89b53126424f81b89b4f0134035406981ba01340344bf197e2365a6a1cd430151369634680a89b47013c6ca4da18d7a0ad26cfc087046536762a582329b3716b46ccc5090a49365e0288d958a1a07ca6c9c0510a1607ca689c42d1a25364603586810d7d363e0f98d8d8a4a362e36886ae97e72fcc11944b3888a12ca6c4c23b1b0f00ac5dc4d618a1235826c2c0851afd35862738d611b0700c45dc4d8186a62f8a6bfc54b056a34ac1194d7d810a08ca6b4c03b01e635a24b8c3a3076625c26bdc54d0af5339621e848f19c935d627a84fd0c490ea621983a909452cce5198b03049a2d621abc03f09f20d5c1964af58aa6140412c857c93a3095c02180b6938f003400d80b68a0713fc2818652938b271c1038201041627124e3c9c7041207f44e849e593ca2d6a4e3caf5138d279658e8247148d274e4f2820903fa274a4f2cb3303f6279258acd751639290658a824114812f766bd8bdd145e090c5104bdd848a2f726bdca45163209045a64d79803a003c05b4b47970a2d1c1228a3e9aef14040f44d75948e09045a74d738a0a079a5eec24d15fd181e247860717ba1dda549c2dd152535c604a855917972f2c23a4af584062bd26b7c22103c935b628081e6808301040a64d6b891e15d430386509ad302240584d678bb20e442e94d65808e100a22ac04700960ff21c4c45507110dae3bb836b0fdd04963f78777024a0dae0248146835310ec1b441a7808201141fe41619ab606a40d3816106d5032e637866a818f031c06580229a63010c6984c718cce31c43344d63898e0b4a6b0c5251abf1b443524d5d925a20da6a0c0731a8131d63078c749ab7062c0af81a4997b062c65e4d598a4a01ac6abc6830db935561c883dc986304d46184d5388de19a26a8c5870cc1334e0b08cd298af0ed41b6833118ad353e06681a89a9b11041e883689a9711041e884b69a93159c31586449a8f13542be4d4586e611d2618c4811861350e2ae868a9a8315041e983649a7734ec6a18d411681350e11d8247145d35061208a329a772c0c69d8afe9a7f08ec1248b4c9a7b090c5ac4d3b847a288269cc0471a6f14140f6435986b20d2c21445118a2614442144d35838a08ec0eb4d33972a2dcc16e8b1c9a63140413581ec9a5f0f2425a4d2d888212ca695c6b30d7934a60c384890329349e19b83c506d134961e084a69a47061c0ca407f8c2a01fa0a7c6b10465052e0a7800b02953486223853d06c1347e02180ae9a3b035c1ce44198c52106268dc5990bad346623084ae9a2f015c49b4d15863e11d2689c477094534462ca83949a1f179c6204d0d8a1e223a61cc1891871342e02181ec8d9f1b3c3524b6996d20fbc53b41418fde1ddc328814117ed34260c28198831b0cec21440d3831a034c0d14d078a060ca2682c3370729340e18280f09a03) (q (ReplayFast.packedGroup 6 0x34dc30581f7009600f429f83eb158626ec56284e506860c6473184b887eb283c1208a990a022afc11c8d650c9a0fd426a85809acb08e42808be514c235941768df29acb2b2c6b2804b15860fbc742c0a303e10fd65f282f91a6e182c74283f508a93afe11c80b49d7b08e475d80b51d7134de17c8d369d773aec1258245155d3aee55b823d158d3ae65078a17047e283268cc4410786346468246cf89e60c6436781c09acb012c6b24cd399a610a2643c615190d3ade2478c8f0bfa3394328804917ed31f624584390c0a2d247578c7c9aa71894323c647060d33b66a98cec9d6b00ec03b80110161388624380a11c413ace2fe8e7c9d6306cc6094c7b8c0a31ea0c8c12d03213a760ae81ad018a3a74639470b82ba06bc3854e3d830a38f2294c5290c8d3abe27c86249c0714147014e478c2a391c5ec4ea58a1a152c75245b98ace16e236fc6ab0d622f7c25e86de9d5b08b42a241f383e6362c2914eab89ea15ea212c31501ae19b42378473073a10940d54e7d984a05dc5fa4e5988222eec2f08474979703541498d5a812b02542a98bca9bdb17f432a4d9f91ee2f144544d3f91f60c8c47f4b6396be2d8c2d28b6083b307f40ec4afd848a2bf269ec1cb039a0a82581c43718992bfe57f8d3f1a7a2d0257fcb03163208fc57f45c58b8a0bfa3bec2230ef932662c68d04982f0f4c29e8ded0da92f36036807102ea063240cc483182d0e4e225861502ba127c0d784b308be118c232842919ea0e4c0d146cb835e1b2a40bc02909c60d0c1f783191cc6149a403c17d02e610a20ebc25d03ad1fc6276824d1b051f9e1dc84a68fb318ac5e647c58aee39f2386c409094907c60f88c030fcd1c2e64c84b28c2304c4260c60f1cb107c60f8892d103107c666481f1102d0bfe606863919e907c63ec8489030e18ac385870d186a1e0c18583090c8a201c2a482cf09d217ac18183010dd21f143f884c102aa07c430882fe97e318ac61a459b8c2a166c6524b7197222c741218b4e8cf32fe433c86b68dd704d41f841a5834a307c0d544a98dd61b7a235c6150cd511a61f283e708d211ac25445ef89de17ba58dc5491b3d2c361a883288d97111425b45ef87de2fb436585ee8cef0fbc33b8bec94ff107c02e405f821a02d202ec05f03ea017421441d997e207620edc24303b5022e04581a294f30044004807894d729e45358b1b05be2c3253ccb7114f20b7453f4b7185c20b6c5b84ea98022002403a41db89da076c34e86b10a921b7a09ec121027900d627882e1006a07626ddc02d1b7601aa753c4e703b11abe35786b91d4b07cc00182329d4711cc0d54ea187a211042574e9f836612ca634c43718d13a7607e86598316068a067c3cb019d17b609083ef0bb604f432c85ec966307ec1028b309d2f29a416d8ad299df3a5c67783de9d372c7454082db16e53a664f7834317153a5e223844307bd3a561b7839c902316dc1a28810976716b42d98bb29d270b444988127030136ee6dd81c086cf19d40f584fb06cd377e0e48ddf03d53a465b38b3f040207fc0fc8b9f13ee2c9c01e8e8f89f607aa6b5c3e907c605322eec5dd05a531de2478d6b18ee1942701c2fb1c053a36026802701ba01aa745c4e10a160d142d885249d1305ec03a4e6d84762ac2726c3af1ce12cce5998e6c98f710fc63d455b8ab608da4c8c411132131062448571188204b47264e878b2a33da742cdd10c153a0e1038d8296673a0c599824714893a0e1268249146539b658c8e6d1665146e28d818c9d0318cc60c4e7f8576164c2e94e7d861a374a73dc4790776129a73cc49308f2340273bc48f0c661942238c123028d033e0678471036211842328397084a068a73ac3d5198539ce319859f19e931e629c8531111d06260c48c79064939c623d84a688e306c42384bdb888e2f6a1f8c42f07e137660798dd898ff185c63f4141891e05021c0c3a1070133b6676866a85d70bac2ee860a9cdf09d46fe826e9cdb092c5104cbf8c521912208c3e907ce0b521c4c661081e0e220cec53f060d066e29e8364817b02f40ce819b082232fa29bc4351c6d0e6e1e3839a81930f1c064452f8a6e14bc26f4d1587ca3452735c3c1064939a631585690c89399e15482ad07e539961d687c29cc71b1c36c4e618a821a8272fc10b0212176267cc33719f13976006801f028d100e3f7840308762f8a64ec6331939396e00584c705a93966642865c9caf09345634e558d861aba729c04703c939464e18aa703f62ab2727c69f03b139362f28bf49c9707fc6d1439b866e0e6a724c8b9026a235267cc0d119f1391e2318666868f0cc41d083469c8b13fc27e87769c5738ac25a841d1c87118c6584de1890e029e05381949bbf132401142a7854e37846ef87f29c83027c0ca44ad895a16541e4846108c60e5421186649c7f122471ec0a1032933fe1d08cfe9c7712046204e39817a066a71bc47b094938d636186a486eb0dd43224e3386222b72718c59f07b531762428c5c9c5f16642e94e2d87a61762715c3d5096d296651c89e101ba2962714c25717fd389e27f83289c4b0c5c711cb7915120b6c5934e21874e0e0270fc0bd0312066a70ec23106152fd621c8bf486c7110419b83c306c5386e21c81a7198934be344867e895b16541e48d2f095a12ba61dcc3b0cc9386619085e51691160e1e585829c2f) (ReplayFast.packedGroup 6 0x55441c8c430ff631a449f48398fa231a444f40bd9072215c09888ed01b606d40ab8d09088a1234257839f017a22846368e7311551fd618187f491db20e442b88ed178a23be41381b30fa123b660a88389153123447748399072215c09881b51a0621f241cc131091a20e475088ec9073215c0d9883910fa04c419e88a911f218cc75b8cbb11e122a624688a911ea23be2218c92915333641e58c5711dd215e60981309003200c05088aa87eb0c5c571413187ea04c44ab43f587ea294c42b46cd864238821fac13112ae0fd473d88008287050c20043f5915204c44ab847d089604c44ab84a5094e10cc4a2807107720e8c4ad86cd129504c61fa88a911ee20040d9813091ef22a406d893b0d2e23da1fac8a908861fdc19e8c2512a20c8c5068ae7134633741fa81809277250c0d7813190ae04c460a88f6826329540d88801026205b403083f3060224ec1658155192a102417e4a5582622c0c3fb4131825a04c4099893b12a218145fa43898b0e0ec41c44a53995a22a250cc567197d1ff60ae80cd03451fde3fe87f692a7161c30786608ffb34b43fe848d1432254c6a5894292a7168c24689529433168c246857f129a22a23feca190ffa229a50cc7fd1a9602d463087fe928702d463088008fef250c3fb8c63113d250e6098e75128a254c4a14a15836239d2506c85712a232ec4a246ef82a631a206cc0150036036469e451b8dde146a505c00d1cba3312501c9cd17ea2d240248cb893830d741ef49bb85f235ca4dbc0170042058c45d49b582aa31a24d5c61508d6343433349a380920caa40bc1b31ce91b3629e8d268d8f05545de46c5803a00840c78d148d5b35b46b986528d2f121c71e4677984a322c4e643f5888a05cc0ae8c071b3d0bde0288bdf017e1a5435642678a9a17042be417588ea18cc29540c189f233aa012c02502ea091411f8abb0472030454d8ad707ea2afa060c0c104ce284c5ea86a084cf0bb468582670a0e2a7a060c2f71532282406080b48a4f015c68b817f1c1912fe28585268183138406d810501ee04344da8a531542021c02685b10cee2a941c38bc9097e030233bc9b514a60d143378287152919be28582030a4f14946c58bde85ef0bdc55344bf8d861a5a17bc2ed05ee2b0c6f38a0e804b05d4122823f157608e456e8025154e0bb417b8a0f18b62b1217bc2ed043e1df41338a1483db0714043804d0cdd02be275856f0bd9017e3698588804b2b740ba8245047e2aec11c8025067a0d0c19f805f05da02bc13381e5007a268a057c21f044a26ea02fca99141226d402f822b007602ba0ebc1070169017e082810d1381009656e8175048a08fc55d8239004a017c54c8a0f0086099c69b82d905ee2b2c0f68a6080bf009456e805f03ae0ba6176826683af05d456e802500be13ac122856104720ba456481e503ae079c50c8007008e268c2618a0315721b1435581c303ea282a174c2d905ee0be450181ed1431017e0ba8245157608e4504837700be2a82079c2030ced00b608280b4804b13ac0ba8245157608e40fb82e9004a00b407989b70a16149c50489b5020a339c25f8a528a4f03cc4db850b03ee13ac122823f044212fc4d540f383ee13ac122823f153226ec10880f31556142c25fc4b917bd0ba60ba823f15760ba428584bf1532083c55544bf843e2aec174850b0a12295a174c1f715ba13ac0ba8245047e2aec11c82e9097e2a6450780f3008626ac69b8acb102e149c53086d905ee1b1a25fc2e9141a05d41228239097e083450586cd14a912fe55d82e9141a294c1428a9485d307dc25f8175048a2aec11c8bdf14be1b7434182e9136e013403580db152e083405a8a08952f02d450542e983ee05d411f8abb15322aac174821101b6369c4dd4a5f83ee13ac2934a57952a0a1c55249b794ae26dc10689b494af085c1108a94897f13ac25f4a0d83ee19dc0ba8245047e2aec11c89ab01e608845048a53137300ec0828ce681e708e454c8a0f14ae00f407949ab847226d44dd89a313561b360218ae48cef142c1a184eb038612fe2b58d8c83db00dc2758ab90bde19dc3668569097e1b742904175956207b455984eb15762a5c2b0823905da2834112821f044e26e475d8aaf156a05d475c8a5f15512836176826706fa283252fc6d914be010c3634ab9806e2fb20f6cabb152e012c11c850703da0bb455846c78d8e00b41a1831907d6053400c8c0082eb08e455d8a970ac23aec75c8043155e2ac469b8ab909d205d436686dd1551316e27d8d0a955307dc107822715522ad428583430b6614920bac02904722aec54b85611d763ae40218ab11a6e2ae42748bed0686089c55a40f381e6339a057ca79015d015602a817500e92ff630f842897f707f428580511b1d086610c8c5a95cb02245fd4abb84862aea564c2391ae614146858ac9043e3aea564c21f1d712af61f78ae493af172c5fe41f38a1607ca338c03d13ad138e21186248973362c29343f5843e1a82174cebf1d7a08e45578a0f04822afc54c850117ca298401783f50c9e15fc2c085a30a9a2b2425c8acb1aca2f8c350804b19e20cf42a081f71be60fac56282d905d2138c2848abd0a4a176c33886d89acb08e455f8241153214045f28a61005e193c2bf858109722b2c56183ef1d0a090454c8abf047214045f2869a897313542d182f91ae6)))) (q (q (ReplayFast.packedGroup 6 0x6cc0d788ef178a1f8a2e2c305017a18fc06d8e67180624ec0d787550ea624b447c84b906262d6c2e282c8927702f431f8a62926b18b4386c70d0cb923de60880bc91db13e458648bb8402364a42cc4bd0465215e3588dac90ab00f41128e8890a3089c747403f807e370a427c4e703fa142c29248398226041c13948158b863552408c5cf095d1ffe08a84ae8f730134071806a8f6f14346cb8e550b111ed65ac8a33048a2d023d7c7af048e092c11e8b008f5f1ebc512823b14611ebe11f824914391ea65f18e030eed1e9e1de83b9101d1aa62a58da30d5208ca3d2c02701d201aa194c3291a0e3aba3d1c5c71aa917be01b85ee8e4f109c53f46cf81da2042034c02700d1095612a8726888b07dc222403980721b3a3d0c2471d051e7e11f8b1a8973185425c436f86de32623cecaf902651e5e12f8dc08f2b09ac6bb4793960e04ca21fc13318fd1036249840c828310fc0a0463d87ca18f2056c4a101591dee2458e1a835301146e281a917ed1dce124824b14111dbe16d82df16591d7e5b48b6c8e4f0bb4393475d952629ba39fc3a310291c9e0f381e5098a002411b472589da361a212c59f0849035e18a859f01ae33b238fc59f02ba0c5406b84250356108c66643fd883a329217dc77705f60ff2306c15d0c191c1616a8e9a888b1114033870889d313a4382471d8862313238cc3151c8d1c5e007801d01611c462428a188df306b40ae83151a9d18360d68d4e8b430c6c4e68ba906461cfa274c4450e3112065a78b5b047e2e4223dccf31a722d22222c06300c21dea0cfc19f0e82122424184e8833f11ec3d041758516199a0a8c4730ca104ce0998c0302e904ce0a88133088a1204425819f0f661d041818ca10f15067e42581af1826067c3a78c2b0e95067e42581af18261684614831b001e00743db8a15033e309438880b11b96028450945a18c5a18ac3dc44818e3e1c8c50a871507521be2222c1510266111438f84810df206c46098d490e49120638a871b0e3a11de2418188888b168c0a8844509ae134442585a108ee24b43d94477835e304c42584770f721d3c240812d0ae1120660987b9063633cc3d4830309021e4a23bc1af0b0e2bc20bac1510266111418f83e50042007426887670e2e126423b876b0c1a12340c786c502ea18cc39387728c1b0544099860d0e2d1c9e18b85871745183600b801d001e008461f876708ee35243b544818902343a23bc8170e061cac1d4c487031302846914151888a183439383a9063605443b78ce5177e1d8a0a8c4450c1a1c9c1d481890eba35bc0a88c208313111430687270752062461c83ad0f2a11dc3cf475d89420c6c3dc8ce50f390ea6601847b0752129c726875d073e2cbc38147278266183460187168c1b04cc222860d10961c9c66487248e4f212c3938caf0e291c9e38a84050c56061c73c460d826611143af860d125a1c9a306c44b08f60ea424f815d1176183431584a71c9a0e7c32e8711165e1e5a3d0c47d08ee1cea3afcbbf0ebd1e7e18d87a519ca1ed23cdc6150f361ffa0cfc3cf1a4104ce099819e8f3b1ecc5df87a8833f067c3ccc92d0e9d067e0cf8c430ebf24b418d87a919ca1ee2274c31b0ebd067e0cf862b09d230ac29b87b289d3059438d8c290f51067e3158c4318521d3a099c19f182a1cac099876f0636310c2b8878309d21d8a099c72b093a059418d800f004218cc67286c50ec605242468133037229a23afc7af19ca1e8a39dc31b001e008400e80171baa33943a544e9825a179434d419f89d2310c0cf875f09d2310c664874a833f13a430a87ff0f36067c621874a833f18543ff84e9063610c471d8c4d07de2b9c0cf8b9889d31cec30a87990ffe1cfc0c3879b0f4e18ac24487d91a5231543c1830b0c8a0b3c04282450a9213a40a7c5eb029e1ba23cdc847033e304a3ccc73b0f463444657873e8ebf14dc3a0473b8c2a10f424e88bb063633940b2800f00421d7c0a383110e760ff23afc43d0c2a181418087770802213439dc46315ba067c333471b8636003c0108cf3169218140a344458636111438d875f0e7620e42b88c430f311d7e3cd84450e3610d4657873a888b1d7c42787a10f3a1e6c0d7844502ba1264609879f11761834667484f8ebe212e0ae8d6e8ebf1cec5e2875e8f3b212c3af815d1ade1e843ce831b19ca30ac3cf484b978a1cea0a1c60502851e663cf8ce50f31050e21f81428fff126422188ba8f3b12843ff879507721e7241cc31b025a04cc67987988fff1e64689879a8ff711944e247f984ba26ea3e0c48f0eed1b3636186b88973110c31242eb864624d2137c50505d508ae61a8139190908561798bb704dd07ae6b181ea832324b445540bd826202f40c881c38362304a0c8c131017a33643fd8cc1078606443e888a711420e2466488aa8323304c0d787fb198233641e187c1067a03c42a181910ffe1fe466489531005064607880b503221b3415981c3199220020e1c1f7149a28e410a821f045628ac51389a90a16139c25c81c28d9b33244ae419182aa30a4632845903220e244a786cd19c906464a48191191d1f0605a87c1104e215442782b3014228e466488590b0e292c1458a4e8ff7304c0d787fb104e03c442b88510602212c0a58139061e2a023fdc1550ff6215c078883890af0c046728c8f009217f45fb8ca28ff7) (ReplayFast.packedGroup 6 0x1854332859f05561d5c0c282f71c721e1a3abc22b0ead1c0e1818311056620a430a809f0cca0a2c5ad42f7830a206214cc1370bce2f14181809f0e160a6475887030e020aae30a844b0eb6123466c8c130cca12742cd8c33097219441f3830502e60d645f342998c2a0c0c04f866510520c4414a829d05320a2c5ad8b3914b62d3c15582af00a2021c17b80bf097a1a4435982328eb735d424685fb0ca11c8e2cf813318651c865e287e88ccf223c67a45e79432199c3908bc50bcd1c8618a88288ccf0c0c09b45e7845624020edc1390bce1d6a09bc83b141e310c09b818703b6317c42041db8e461c8430a8315084a20a433586670196161430184b918f2218a09bcc43026e06d45ec846319ea391c1458acd05662f143de413798860c5466488290c2a19ac3df82d9144a04dc5c38b6706260a04146828704c609745a88a5d167e2e840ed8b268f7f0c043df4a2595120bbc5c34a0f9886283c2418a17178a20fa507c83b062a06fc571483b9076283c50fc1b10e31218e4328cff10c528762238624941f120c50b8a0e943310b424184a4941f20ec621886f1a923324438483b941e310c5e28187143233641e88a13103220ea50cc483107e285e21684a49427123467b86330bfe12e4328830117cd283e5e28c43108628366a488408feb062c020413d9b5a36fc09e45638fea34b20a7c489030e18ac5068c350fb20c2c69487830c8a0b3c2a480850ac6053a506c4891cd119ce30a86319aea37220dbc1b715b9114649688d4866b31b44be415988a218c43398159066a1052504c09f19e9271664184a49377247c4d1cc2b123926660dd8adc932b0e740994195832a191404b8dee92c710d44b18c2891ff325447f4963889a12924b0c5991a31102e657840b0f5310245e044498a7a01c4224440388060bee5f182fa880711543d48deb08050f361e68961058e14fc68d4961993e0c1a471c8e3139125760218e8e92b727bc58e8209171d25665238b91048a2d3a4abcc090ca525461e685d482ff05fc5e6494f9b6a0a7a4a5caf305c229a24a4c57519ca24bc024894117ed25160d483648023001c00880b69287013c2858d5890ff0c7c43f493f96b61ed63da8b4e927b2d3c70b8b5a872b0c7418f8395026524ee18e831f02660f3467444e38836138a47cc5f709bd23d6046823691df16144848cff122523962c985d28bef123c31a85f70ca921fe18e887f0265164e2cc81330b250f8624983e08f6b08f4523423f8f6a08fc472823d148923965a6823f849608fc517485b8032216a43fc3cd072d1ebe006801f02991dce0098007029908ee11d808d048d035606a8160847700943b9823b158d1dce0128ab6847708ec55142478f5e1dcc5518247142d1ebe54c8e57141d1e363d7878d10fe093457e487f943e090c516485b801602da04ac64b0129119e01e81e488bb1174233865088e300242388d4487fb0ff460347f387760ee43f9419388ca064a414c615013e199a224c44912b10e0e1de856707051f8e61e87768f1b1ebc5848b43048228da3bbc4470c2a24f23adc48919951d665a48c5917e91d4e1e48cc28d53111c18382f10c4919e627382091771198e02781fb00d5190e2618db88a3b080c28e463b810a07ec12086a88bc717c42f1451d804e147231cc4fb044615122d3c50104d22f9222bc23f01c61e7c69582b48707115c1c1459d9ad227ba27bc1871c7d032e31c863b1866032a259c43906d510ae04b856104e5107e3a989d48013002466f41c7887a071c3008624859b05dc53541c789f213dc3bb416f863635bc0b78dd0834b002c03c409f813e18cc3f188b7083e0c545e28904813f027c31983110de9064e0d784b2813f027c3f1863306222f14321409f8c660c4431c82d30fc6107c5b981c70cc62e4c4cc89950326189c231887f0eb212240c382cd034a3a7c3f2842b12060acc5ad8195050609f4144809d013e026459c8b4f14b6014433c442b895a340447e41a58fc621fc244875b0eae18cc18886631726064c31c862712022b740dd81a512060c1460682bf11ca2e3c0bd8b5b041627ba0d2c1a5094d107e3198311170d06962d3864483271f8c2ce81a5105221740c38caf177e10ac0c9885a834b1f8c2ce84730a6e305445989011886061c18a81a512c2107c0c9459d8fc618cc188859d0c87300c5c3831510fd167631983110b3a190c37ac315170d190e2318443095e2f6431983110c7606d408a8b5b0c86198c5c946438b4616a42d68b911d562e3a2cec4430fc6118c2ce885f00fe324a2cec44308c61f8c477807f08e6118c24e878d0f1e0c5423586431886167437a896291df324c6018902900706e456e4801862a06d23a9c753166d1dfe63981808c8f0a6c59c46438c7218ec32384b883271224313846303261dfc32147f59d4206d23f1c63905a618cc1888c4e8eab011c74746638cc62e1a3a9c20915ed171605e863f0b8a06cc53145c58b8a179422587530c2a1d543fb8bd9096e0cf42318665196238c23aac0bd035e1e0c601887c8ea71d4c3aa81af11f22f1445547558ea602d44008a1a8ea730ac05e45c58b8a02f43a987d1102e352445347538b8a1d4c3fb833d178a1d541c987e3100632843fa47e38b8a1d4c3fb833d017a2f143aa8393102e30ac6a4895c8eab171405e87e3102e352447a475382ca)) (q (ReplayFast.packedGroup 6 0xf744ba83a715bd076e034881d014e01fc40d40a181420e0c71f4069925a01a20accc85029f1974209840902d104be0d687fc80d301a409781b1184904be0348a150082287c4c081c3014e260a034c04100d204bc0ac814f0307323c096847d1265053e0c18303029d072e1d184a6830732b4436415992fa04de647812d090e24ca097c069025e04dc0d68e32829f25f42058964825f01a40978487060632b42488879030e18ac657840508b60dd4694412f80d2121c4c481870c56378416c804106120c2c69487830c8a0b3c042856d0bd6215c3744069999201a204dc6330c2a127c1f1843d091e17f46478ce50c0e1954312831b18b20bbc2aa815d029d01a603f818300d20c4406686f9062a2f1c168809b025e0294205885e825f2dbc42e409b995a0c4404d8d4916de25a204dcb6f12cd01a630a84250df201a404d80a510ea21940c3862b1cf2101465740a5890e1f9a04dc8711a9221ba034c615084a0c546568487013626144ba81870c5637844aa806905720c2c4c98d290c8a08c4176842a8137181421e84870c2a35243d587ad12ee061c249836d074a348c499809b014a04b409787ef0802118c190866d06fe16142b28c89081a101c20783330c5e05620cac3970265060e02081830df20654656886a832b32b46a48868830701044bc80a712f5053e72e809f0c2a24c4332843d07c6127c312836b0c320c1c0c58528826f04dc656840b10c104de4c48bf112d5031e0e581cd053d029e020814e80df04cc063406989263402020c069008201bc09b80a703062f14650881709060fac3f280a1032a330466c88fb1a7e0f241c088fc832b30ac4824183814e04dc020868e826f010409b80a7178a08ac48340a7860601be0208069026e1d5c037818311522efc0534183978a060a037c13700d201043ab849700de22a40dc83f4830730ac421406f808201ba078cc2b124501be615875a808301a409b818300de11dc07880410606325c5df8ca1101106262c9831f1a3a04ca078c30302ba06b406283050896127c06682bf10fe068c646846508da11cc1e68189061e03c435687fb0caa15d470085f10c3a34ec28d89c70b260a820c4c15d089615dc32885fb0be2188426d8e7e80830c0c64b8041085a0624115880c831305740d68305018a033415f887f034611942398189061e03c46ee87fb157e2a6c7008e6c831315dc32885e50bf617c431086f30f2239fa037c1830f7e060c034813703122efc188806f07c2120c0ed8629030e390420c89390576061c70e819480df01bc1f0c989194225a2037c15d08960fac0ed84190f161e24404806f035a033415f8e9d0346045c3fa818083130c0c0c1c069026e210450a8183188611dc66c83c90f961f0c0c3862d07c1060e0348841142a04dc6218183090630ac0c487c8830728540c14389876e0e220c1c3a90f95029e0c38483194221743e280a710a504e629e8447185d01a6385813900d204dc0c18c9706061ec43c38c6d12051ec65e28928830701a409b892d0f7904e60348137027220ec1818483142e1e1c4b3413980d2310c5df886e80d311dc0344041903e25ac09c881912d61ecc3d8844b07d605740d680cd034603142328473031631cc17181810bca010432a8703061d01a6385813700d2060c7588c97060621cc6508c6d0fc921ce5e287ec830701a409b8873177e060c4048ca1103d060e0c188190d1f2f143474819978a24920c1c15d035a03340d18183103224b44b54873860601a2347cbbf0f0e2402034c70b026e21046218cd9182621cc0da810b022a044407f831716ce27dc5258a5d055e013404180690cfa1a3c5e280be90e7070c49687ca908304dc6218bbf125a21ca385c70b121a04dc420490d8e1604dc315890d1852061c40c830312d9243609b870b18561ef2385cd490e1604dc241818910ef24b441047bf835e1efa433c1930345218e1de838980ca3242077c60f056623a41c489170cc216141de80ef192202ec0328bd3121d05b6030816c8eaf2f143ab4841925a262a3f4c27f169d076e0ed896a8e4306fc56e470b826e1c8438587e903660c5c56a883986060c42385c72110721c2c3f48c6d177e248a385c1370e421fa46a48bc50e1520e639087e9107120ee5df8986907304dc5e28bbf12491fa60d687bf860638ca390c7bf0e4230ac62188750fd231b442147e9819e254c43347bf826e1efc62188788f7f04dc6a487bc8e4324b409b87bd1a921c823decc4310ed1e1e09c84c08eb7310c421475798862112390cbbf13111c2e490892918ea249a381c15d035a03140d18465031619543288c7304c6045a334cca50ae631ba14cc66b0cd2109c7514137826e0a64305c30305ed136e26d83eb0996182c0e681c9001a006c38584db07d6132c30587af039a0724006801b0bb21c0c13980b1035a20e40c0470b8aee193405b8d3b01e11c0e0e681c901e2271c3c6469792b60fca1f3c1330896185424e853d0c42303464383e702b60b420c6c17b15b9056e009815b0319179e1388e0f04e90a6609b82990886185403f8e4319250bde04f8ca885332f1409b807f177e310c41f4137826e179c14c82f70d2e0c0c04f870b120604e43b58769055615c449342f78e160c0c39081b31a962f14481890d02720fc214cc1370bce0c0c14c87030e16127404f848d0d8a) (q (ReplayFast.packedGroup 6 0x15ac05e41f38b6613840f94025804a2b6a08ec239023a10e424589cd184a0f54085811505450bbe0ff8afa854708e45998d3b1c8a2f8211ac235129e0a8a057cb5705b62c2a01bc037015d0bb61be8b90859f26c454180e914090ab6031806510910a86286858882c700dc0b1410182021e8a14fc5ab1b5508c621087268457080c74540a5863a029210ac02b0cf107be30985e28397139c3d041c7808a32e20c4c3c506dd061e2c8858b0b2a04cc26f418599ee162c2c88e87026630220c1c2ef042905be0fb8e9082c713bc2f6414589ce2fea09ec1cd179504de1c387b68247037c4d6411d996a11ea077c31500d1032e17782f117e9031665e815d035a03143bf40a5899213640c4409b863a0c7c4ca4069819631c2020ce190c81007e0208069003e026c05280ef178a047473e86010be617f42f289cd079204cc1cf848b18d60c0c40b8123060a30dc48788e900ca0ab4648411d978a0472091c13d0e02185404f8c3a823b122c6358303102e0c1417b87ed122223ac156838881df2f1407780a5023a0c14473411d814a205c0f88c2b055a2f3c6358389121103be0528bc50c16247a052c677115202945e289a2814b110c6498463195219dc5e2891e813b176c2f4409b803e0274034809b178a02940778eb3045503be2458c7b0ed61da430a809f1cfa312c33240a5814a0474759892b0c1e354448b8123027a0c1407741238366160a08ec0a5091618fc27b8e9f0279029673e8615091631ec04f866502b22f640b78c410eda312a04dcbc5003e027424583e3093201a404d8c1319b217f46478ce50ac602940da84b30092056418383cb022a048c5fb832d19c6130c2958317014e240c6508928814f2d8c5d98b9e8137029c04e801f0e36122c0348c25139a158c0da8a0b023a026c30a809f038e199462587588137026c422411d9856210c30889048137241c1e8809b1221029e04e801f00d202963028bf5028a2d242458443184a27342b181b50216044408a8cb905f62fdc18082ef04f2047204ec01f013a01a402080a5178a04dc3b087630c660aaa052c04100d2007c04e8bc5182606d466c83cb091a158c48d883d1212244c0528c57123d02964848437142623fa04ecbc500d2010448d80a71239007e034801f014a02745e28c8f025a058c1ff8159030606142608770830b0ffc67285fd060a19d418d843d0c2e123c6298c8f129205dc63b845d08de11cc72c831701e1060e0ac8c8f025a13044834163837232ac1fa40f195c22a7416e8ad0813b007c0528069008202745e2847d01e2247c3078c291cf611640f886611bc2129c2c288f1073e0b142bb85d481e31d843b18cf71d0e1f8c47740a580d2007c02080a501e2060c0ac8c8f025a2f14260892482b3339418d8c8f0bfa123c21e83e3093a185467b86331cee071c312854d0c3624c42f184df1cba0c140b8855517cd03c604e8bc508fa0562052c0a5030603c20acc7e7123504de496891e81e30c0c052847d030a246c41e83b91891029605280f1178a0ffc647812d124a056441f40f1814a0cd448c40a58c66027464782ef18cd007e00f8069014a04dc5e280f105ee39ec09e40f185ee03c209ec7ed18561faa052c069003e010409e8303178a029432d829f01e102965e281bb014a058c0c38e7b0fd9061e302843d07c6263430a8777136e0264180861700fa017411881ca82c7181421e80f10eca1d9c30a80990c2e072a052c0a5123104765998696803f2f1400f4099887a180429a8624803f01a40c38099026e058c00f80f108fa0c1415082cf11d227140f784a5057e10cc08e890e859f11f4314870c8543102c483429f98560a820c3c303013201a409b816382c62f1400f829f030d0a864b18842853f007c6568c2b1089058e0348099026e007c5e280f0803f007c17b411d80e2305a00fc7930c2a127421e83e30c0a0c0431287770c2e0c0c29a81b903960054006801f00f6058c08e843e8463072472887508397223c658413780d204f409b8bc5039508ae4948c2b124d076e18b8b868397072c2058902839735242058904830f210c4b1892a81e303c4492413d860601a409b813d030b061423e86e6827b04f46568a0c827b32b44214137978a01a449180a7124102660348041026e026404e8bc508fa26ec50485950396244a04cc04100d2026209bc069008202745e280a5923a0c0c29b883c813302645e28d49123502765e28918813325ec052897e80d301040348099026e027204cc069013204f40ed83a9030e21da0edc099188204f20c3c3151052181450184b8827b0104034809d875207c204dc4371929026649680690082026409e81830136027209ec1f1199239ec4be409980d2026409e81871cf6102c181880c830f01a404c813d1cf6208429b87ca827b0264034809d8752207a04cc069013204f4181847d00fe1c7c18a8187081634944af83af0139061e205880b100a0eb404e413d837e185403f8315084a04f41ee83bb15bd04f630a8425062a01fc0df83dd15be32b473287c681431864391409980fe076c034804101420c0c38f8315013226144bb83b1013b0c441ee8b808133059431581870912348c7208c35013202743ec830b0ae204f432240a180d206fc0ed8615062a1094050898512ee0ec41ee8ade8143122430a8425062a01a40df81db0142) (ReplayFast.packedGroup 6 0x2d3c2408549013a0cf42108b8f0bb2138425e87f304222ce2210cb8d172208a61ab8256813b128402f8b8d084211b202fcb5b00762e440838d81171613ac7148b4f0902027419e835d00be2e3c52d85b3097e2ce402b885515b902760838b9107be0f641c2848714b638bc2d182290a16170c02b809c8a1700ec0838db288db0eec23644f997c6095e1bb8b8a80bf2e445c784e116b616cc021808901f202cc12b8b4f0a9212f459c829b1726174c6cd850907ba1b5c1c2805e897b142c29286d10d5d11de7258e5505410a3e725828f167103d67258b3908ee038c15a40c196b62e445c6842b06ee1ee45c58a5b01822b745c785d901ea1b3a1f0c27b167108c658e89ef132e266c0fb895b03f6173c59c83dd07be14543118231066e2ff21a4c5a51b310cbe58d8a5a84572c744f7899b073e0ddc5c58045045607dc4ad81fb01820d541a48b39065e1454118861f17d108ae27689ef00561c9435186a50d061b441dd83e109f22e3c1a285b10456149459c850909790f864f78ceb067a01ac026804f07c112f61438b9284670ad435f86bb0db61ac411984bb097a14920a2c145167115b61dd80a888fb009c346868308fa02a22b2c02706fe34bc3dc4285963a291c4f7802709fe0cf42b1828501d22e341e2835109ce2e3a2b1cb1d13de08e41208267169e2e4c2a9827f1b9a275c52d85a3171e256c27385091d1a355c2924285948e020c58e802701521a2c343855d0d021ac410a8b8f0ac6296c14286631671158e2e58dcd169e2c745238e8d17f207ec1b78b928a5727bc013833d163a09342958b5b01ce081439286a30d1a155634180a9000601aa295cb1d049a27bc013833d00a212841bd8b8d06a22e3c4ad82150d461a341bf8a5b02022e4c2d28d608a432d3c042852b14b603f427b8b930b5a14246ce86b50db61482295c4e500662fac34585298d920c6668983188a37125c52345178a020984338450d8396081c35186a50d1a1b445f58d9b14b62e4c07e84f78b7e3552277c4ef03fa0f32277c54b17e6070226dc101050e296c59c81fd0dbe1a740e044c184161b6c3408d9b00d61ee45c9804f0967191c52d44a7948e2d6c0738033163a279410281c11b761a8c0018da4892f0de45c643c58106014425083c5171e085434e86a30d621a341bf8a5b020209fc5c98d9d169d0f162e6808300a212844cb899b09ea37345a783c501521a2c2ae8d8703ee07ec59c85150462187c1ac43c581b603741ee8a5b07220f12249c28514b510e658e81c1039610e2248c48307bd12266ce8b92890f00f40298d67045201e2241c11115b911f600187a488f7082c0738d85169e009c1a184e51b36250c36e8b390d063a3423bc28f14b511b61dc8de2880b044c1ef43ff8b460144250837b171a173c2e38b93080a0e141ec82c5058e0df45c58be307fd10162a38b8f0a1227bc1be8b8b17c62c744ad824d0e4a017c34e4083810a020c202445b89420f7c22cc37b171910e60fc8b8f043b087459c4421971a2e442ec8377084110b627f8cea88570d141a08b8f084303045c5441b94b603d456e4419821e2b72209c37b06f22e446058b8a881f040c56e440d8afa154c49e440b82162b72204c11515b9101e1fa8379172200fc5c54097812e2e4413c80ed86fa03b2202c7e914b50ffe58e824d0d2d0fd61bd837d171a0d4c5c543e194b60f361428b38878b0a145c9863b16710ebe3e7882500c62242117c61f00b908865c88b4f0a9207dc11c822f0442085c5c78277167235a428584a914b50e263ee88c100c620ca1bfc08301ba02a214cc08914b503b65f18b8a8187296c36f8b38813b2e4c59c85470f6d0146076805106fe030c56e81af075e2d6c1e2809d14b60e2417e83150b2e0a621e2c3af16b631ac1e78463171a326c07282fc8713038c06f8388875f2b740d782bb057a02d452383af013a296a1d8c37917150ebe1d8807d13de03741d743b198d60f3c60e8463171a326c07087e10fae18b41c3865e875f1eec3ea80670f9d0cce0bd81be80a303b41bf8051018706c456e405180a22d6c37a80c305660bf649687e080a30144061cb87062a24b446f405195ba014404ec1a1170d014656e81af14b6065c37a8b87051609f41418b93169e2ce42a5808700a214341d780c3017e161c6a4809d03ee0adc19984a8813b238441b81550592227418382390d8e0b642ff8bf9081210c45ca86b505fa1bb404e43af8a961a4c34885170d66365411981f7075308e416443979d322e3a1c4c9ef1d6a291a1c1c15d10cd0dfe07686f506d724b446d42fb874a0ed44b741db83f62ce2076c2fb01da076a185c39901a2166437084610836324a0edc30b05f6076c17b8303182a20c2185c2fb110e03b60ed8443195203ae17b84630606324a072c0eb01ca03b418542fb85f60dac401837f03b50e06440832311090dfe24686331d02195c27e8c1319b2211c67b85f1036a042c6538723051637fa1bac32311890dbe1438b3886d7076c17d899b0c660dac740848d0d8a0c0c15585fd0bba1cc40e487af1d350dae6018886866702d40518a4685f7300c17d8333110d0a8e2bf82a317210cce444833311150cd66a488328667159c5c88615088618c217dc2fb11ba30ac46f42fb9a920bea185ca5b0b3a291a17dc8e118da222a151c2a3114e15bc46e42a38ace))))) (q (q (q (ReplayFast.packedGroup 6 0x27bc5ad8b1d040a000402884a10006291c4f280e70f9e020419e84a71716017c5c6847d07721a8c3ee81cb0a822e3a02fc33d06a2017a040c05108f21f541d980058866128a001cb1d16b627bc0008051016a08e4002833d01022e3407283a307721f5c3ee833700062512040cb1d16b6128414c805f971e0a8410a400596b627bc0008051000a2e34072842b0fa900164f784a105320a3c5c740019722000452384590002291c5c88081000a2c746c0805e800b014400280810002291c5c883f5094208445c78113080a168c2e38b93011207dc0c6807c811314242708d5f0fe1020600284090102000452389ef004e00145c88097067a022452d80dd0dfa0df45c58351171e02740fb86a10cea08e412782f305ce0dfc5a78a8116e61a1c09081ec813b138406e80271d1a1f3c33f820d0d122ce41bf856b128502264f7800501122e3c04e8203079902760028b9101020004523837d1716141c025809d0472087c0f4409d812e0cf45c88089171e13840028051094204045c983490dae1b4c28485a50a8e02741ee83850b110276002809d057a0fca04ec2bb0009025e0028001148e2e4402884a107fe0f7a044c0050002291c5c880510b9e116c1a8805e8103000452380051722014404083ff0812116a040c001148e2e44295805f86fa2e2a002c001148e2e4422c800500be120c4f7405f800a00045238b9116b6092c02f8081067a0df45c58351171e082c014c0290aca296a040c001148e03b45c8405f948e009c5c88b5b04962c7410287f100af1a8c346837f14b600a607f8adc800b00045238b9108b200144f78001148e00a413c8d8105da2e2a014c00513de00045238b9116b6092c02884a10fa2037c1be83f514b62e2c1ef83d906ae359a002c001148e2e445ad824b004e039c1bd87d1171a0df404b827517160cf41a88b8f0b66138410589430fba2ce414885d280032e440288001000a043407b8105171a296c4f7802913a2097c3cb8b4f171e13842d883450cde2ce410686a104ad00a658e822b0472090c5a7808d016e011412b400580022e4402884a1016a094412f8b4f163a00146b4803b044202c40148b8d00ae017c5c781fd06de085a02fc2291719015e1dd87ce805302cc02b4005816a097c58e8251169e08e425089ef04562e3411887250d3a1ac419780b50472097c58e87250d3a1ac43558251169e04045c98ea507990006000840f000235a401d8b5b1722014425080b501620234047827100be02745c680e50b6a1f741d18cd50fad00065ad8b9113de03044e88043169e02042058b8d0b6a00045c7820b08ae106a000cb9116b601444f780c113a22d3c02180810816071427d800103ee07fc7478b3905b20bd41738e050ca62dcc54081210052022452d804d0f3e021c35a8699000a04ec29b874881130a6c044400197222d6c4f780c113a22d3c24080430102102c5c685b501b6115c52d808905362ce402784f9056a0cf435f86bb0d021ac403580011b5902265c88b5b171a16d402885d507460344464408180a2128405880810112296c071804d0f3e1adc34a80bf032e2662060c9ef16b62e4458e802b040a092439286a30d0603d42058b5b01820cf410ec7b9083503d64f78b9116b62c7412482050e4a1a9436886a30d0600ac02884a1016a09c404680b1008a2e2c1bb8b8d01ea2e4c10e8b8f0b663a6442787b9096508762e1881507be296c19e87b881eb27bc12482050e4a1a7c35e869d0d5616a407a421789ce2e3452d8b930b560e1c2a58bc90dc61b6c10b81f7031a3aa210bc5090f6e149459c833d042e29e202ac25b169e08e401d899713360d5c5c5821d172616f4236834f06be12a40fb861f00a912a61ab8b8b077212a210ec5af095207e410e405580aa10a2254cd350d3e0eec6d04039963a2d6c01d84a1073e041c2438b8f040e12f45ff8b4f127a12a45c985bf194e0f7c2bf8503067a00e225ec4a1020e121c5c78207073e08e412d8b4f09522e4c2df83df067a0d4c01cc039171512a62438b8f09ce081c254833d06a6366c5c586d90d3e34d2254c487171e16b410383d918160e145c58bc91c6a34d2243c5c9138110862df8ca6881b2c7427389ef009a2d6c102802b17163a643dc8dbb0cfa1a1449e86ab0da222ec6cd835b96720a445c942c3963a2d6c27a85c9038e15f46538b8b0aa62e4c2798b4f127a36c46c44003867a081401585a30b7a15045c983f304b62d3c6bf82b500063642150c4e7040a00ac35186a50d061b443dc8d9b14b613dc5c9428f963a139c4f78b5b040a00ac1ef85bf172610b45c58e991b361b5c36c86dd0d561a7c34181c10f7224f41478a5a85332c745ad84f50b920a6411c840c8533071c5c584a10b920f7c19e839f040a00e66898038816707dc082803b132e266c1088b8f03fa2ce402a852680af00ec0828557169e090c276854904222e3c02b833d06a62e2c26d81c117261a94368834880af08445c7803b020a155c5a784050b8e2e4c28480b31bb201e452d805709522ce2059c03b020a155c5a7821705862ce405984a9053108462e7835d080902760fb803b132e266c0838e29169e02745c782011672015c02a807906b6383204ec549020e0d7428583df07b2376402b85a30b860e1452d8b3917261e7c36682a080bf2e445ad84a100be2e342da803b1c52) (ReplayFast.packedGroup 6 0x442808033000600f401cc22503d100ce0018051094212440008003002200d45238259169e021411c8d81171600cc0138b8f00a212842d185bf1726367435b86b90d1a1b0c02f8bc901b60e141ec403584d6075a013c011000600046de835704d62e2c28d80010022000c6de826b148e0d5c5c5803300a21284243835d01b6015a008cb5b0006000458e8011171a009c52389e500620de45c5835718162e3c19e85b70396081c6b086a30d4a2e4c34686d117d6213c259402796b600445c680e5163a000c00080511ad200ec52d8027171e139c2db820700520cf401a80b5016e01cc06480b2806b08e412d8b4f010e0ad435f86bb0db61ac442c852480532d6c5c68b8f0b6e000c000805118162e2c19f88c11a3602b2013c00300222e3458e8b5b0002014420780550169004658e8b5b0006000402884a10072291c4f2803100220cf41ae8b8f09ce1432008cb1d00a2000c0008039148e00c44f28b5b0942302c5c584390d461a345f58a5b01fa0ccc56e4003800227bc001802704c200445238029171a03a404b833d092e2e2c3508223041a2e3c28e8b388053000400180270a0209842e68df70afa153c01a8409005100d67058c67196900a600180010b9a009c280826100a212846fb864319de18fc11186390efa07a4350833d05b217fc0238b8b172a17bc54040118a0209841338b9313a2010c3ca879700222d3c57281f7041a2e3c5c6854b14b62ce42d58136804f000c4f7800100a22c740148b8d006a291c0138b8f008a0a141d8402793de00a45c68035148e03a4001800101062c741a28379004e2e2c27f8562808b172c27a82191b9a11b459c8b4f0c762e4c3ba82c117cd00d60148b8d13de2c7401580030002099405a80db01ee296c0268035067a012c5c7895b06ca01ac02284ff0cfa02dc13386d3011a2e4c14f8b4e8097296c5c6800100a2172c3ba8b9317ae0e1c1dc88c8806b00040018265016a00a45c689ef00a210ac1dc88c10b960b1c4ad8890805327bc58e802b000600042e68011148e00a419e8285171613cc1e282390482158c6a38b4f09fa13d413f8b95171e256c52d8e8d0cfe1a7c753803505b234cc5dd8a808053000c00085cd00a2128420483de804f00ac6a182148023043413280b4800727bc000805116b6000c0088a4700522e3404b8027171e0d9410585b70636382c21d8c2306d20ce4025808f0102154c3da404b812e0cf4073823908fa0222013c9ef00060044523802900022d6c0258119004e02743da80911c0102760148b8d16b600040138775172616bc0018011148e025c24b88a71cc22e2a013c9ef00060044523802916b6039c01380010a02072411c825900be125c5a7868717160214358831b1c1636745c985bd0a1e35ec2fb8bc280972e3404b8b5b01ce000428081c900a21bfc1bc83a307722e2c3eb87dd1c16012c1aa81890a8216f42978dfd03d234142fc825908c20dc40c187ee812f2f8c1d8402993de2d6c0088a4701ce009c0018001013a0cf40548b8f0416025c1e98af5127e00a204bc9ef16b6000c0088a47004e039c04e80a9171e082c19e80010a0202fc3e884210f6a2e4c2a980970b022e2c7058cb505e619ea05fc0e7004e000402884a10472096402f8565169e1a1c52d80850d6213dc24440a9867a0e7c523800100a217241a88af517162d3c49f808501521a2c34386c90d6235f425d8318813b27bc5ad8011148e039c0138001000614045f18b8b00ae2e3c74c84e509821a2c02f84211726025e2d6847a80bf08e412c80a9010a2d3a02bca470002014425085c915ea0f5c5a7893f010a02a434386b11b3a2e4c5f3839103ee084c061401180062d6c4f7800113a209ac0218d310f2a2d3c6bc8cdb14b6004402b8b8d00be0d940d48e0b0672023c2a6854f0bae319c6fc408f8a02072447c858081030e8c450405f8eea084c5c98b390b5e152c1c3847680af000c000826b081602d2008c003000209ac02180b7011e02d44f7805108162e3421583b9015a0e64460400396b627bc58e82050006036c02b833d00be2e340088a4713ca11f435181cb1b06025c5c7401193de000c02b805f067a2c745ad8011171e0d940228081047232dc49e4081840a00ac04082148023017c5c68b5b163a0814000805109ea027411c893d138e216c0088d79011a154c011857d008a350467c80b38746224a04ec33d163a081401580811b0e025e27886211729020635186830439017e19e80db16b62c74102802b0002017c52389e5094e2e2c1a88b8f09ce072c26086a30d16155202fcb5b163a081401580f914b61ee433e867f0d0a1aac34f86d100be2e3c27382151176366c1ad893c80bf2d6c58e8205038e0b0c5c582390381015e00189ef00ae2e3402f89e5148e036c5ad8b1d040a0144040847d0772022636082b481030ecc028405f80ae2e344f7805108560ee405688c11a36015c5c689ef085601441dc88c116b62c74102853f1121015e00189ef16b62c74015800100a2128402f8a4713ca02045c780570395020602884a10002000c02f89e5148e27bc5ad8b1d040a00ac27a80571b0607040ea84f117160b645ca8e2717ee31642f9800b0e09017e06d89ef085a03e452d805f081a2e3a02fc04d085a2e2c5ad8b1d040a172416183d70472096c1c281c1169e1a740438db68007)) (q (ReplayFast.packedGroup 6 0xe8403389f8816b3a842318ca9004d025601384ad0266020c0cb8597088603dc65482ff08c6204406c40838106309405d863f091a0c3469684b5017a0e7c04a83d5079602d444288890702220c23f80fe816b009c04184b10175025604180bb180e105c0138633061a126424683fd1ae2107425a8d2d016a38c431f830d017a009c319848d1c12171c04a86508177020c61280270c2a2f6407b8cc308c619942e181131a960f2c05d88851116222444082eb1105044e22180270106330c07b861517b2118c33285c30ce6161461288ed0176222c44487cd0ace044c1c08baa8227330c1cf851f0a8621ec15885b881771c640134083804e020c05d848d02033a8450940bb810606c4394872b004e222c05d80f68107009c041848d0c660c3407b8cf70bfe1dd43284083804e03dc041888b0e561ca405dc0651a922222041c027019603dc0d780bb0202044c6a48082822706bc19a81af02aa352446884310d8e05ac44c85430711040603f80268177009c06580f70fbe234c41a8431136a230c2a186c71135025617c878c80cb303417882e50c3101860cb8120807f01841d780651055009e00f8027007e123475881c31d4202ec41b888d118a054c21b8095020205a205dc03f004e33641e5844303863ac42468c931d4231b405d410f826a2a2a04ac03f1826009c66c81150216070c186831711ee123424c899d14962d9c125823d174202545a840bb911203a462b8882807f00fc4968122807f009c49688e1102e285433b883711aa30c445c8301113a00fc462837500ce044c18588cc807f110c50a88170cee0f5473a853d06021aa421183611a9a00fc0878e2c804f009c49680bb192e300c44640bb925a20dc01381550fc202ec45c81010f5205a2080c12d191e392207ec62d026a053a05dc027017618fc18680b5017a028c1548a3906020b2205dc02719b20f2449687e1119a03f441b8c97017503f60138cd9079224b44668cc1118a1f8407e88b90196040207ec063086e1bac46a85fd01f9046e05189a8804f009c08d812391c2352446f4027804e1f84020cc2b0fbd009e02080270792273408d883711aa048c4628375076e2ea47058c4719ba0c145948bad13fa082444e412387921d4c221853d02f6308a013c041023620dc46683a706da009c05dce1f1119009e3658027079e02ec1c588c482430c0c0da411b9856010441c8834822710dc1a34105824626a2020c311125a1f8447081050082237a082c92d0fc205540828c69118904163f08c6b0916040618088d5113a10c4363406182ca01841d740ff8ad6375a07ecb4906420d1a07dc01f119503e600f88dc81ef0bc425c40c7818e08d401140f5803e2212076c01f0f9903a600f888081cb007c3ea40df9582284407389bc81ab356c06a40dd8ad206642278e128193007c15782b30f9d01062b383bd0082317432088d507de1c72020c01f00821c441de87e08083159c0208c5c8187007c44e8c2b1135030639f881a815302a44d2402d8b3e04cc0e6802c817f25c44b983a112e902e60dc811a816f185450e40b3824e0b42056c3b905f502a64ed82411391016602c8360813b057c32c4097863a0c7c0ca409180160b42047cb17148609045a5408d8af219a2044c24d148d021e11c82368003007c0004085970203a451f4083803e1f72035c03d1bd5017e30a817519e9015e0ae81aa80ab007c44c4051803e235a026ccf70516211a025c4fb0dc9000e26c831f0e46000a022c3bf0f4d00ee01d8b89068a27aa01dc33f068227b201cc44b060d00ce019841e806b2c4c5c2824d147d00ce01981fd04062722019cb1713da07ec59b402f8216118c257402d852a01a2014c49f19a5009e0d7838280231454311822e80070c744ca40018002000c0088517002200040018027148e2c740148b8d005a00bc0198241169e09fc52d80e106f22e2c27f826717262f5c1c384190fad00ce0178029171a00b400880010006009c523805101020de419b83bb080e0ee45c587d1064e229c07d82670dc100be0148b8d163a00040018011004e291c018808300a208e4129856d169e1a2c343855d0da60de45c58357171e139c6c181fd16720a1c5c9829f092500b600080030022009c2098a4680532c7400080030022009c523805109420e7c2e68113080a00a42bf802d0fa209045a78dcd07f6344c0f8402d8022000458e8003004e291c051802900060144250801100021734202835317160d341088b8f02260f741cf8027148e020c1528561114e00b42c285ba805b15fc5c9802d073a3a54230846f017215f2016c27f09de2d3a014c00300a2128400880010b9a10141a98b8b04222e3c273833d073e009c5238031010608e41298b4f09b62e4c2778a5b17f214a435a402784ca00b2008c003000201445ad80110a0200f40138b8f00662e3407285b7006a00a40f480730fba0e8c2eb85990fad00a600880290066000c0008035067a146c5c58e0b07d6291c5ad8027171e2e342db80e5007a140411c8259169e021411981f71cde0b6470282e715022dcc017812100be1bc409f40358052291c0198b8d0826000a014c033004e0044001800104d61e540148073016900ce0018011007a0004280803900660cf400180111b022e2c0008035148e009c5c784e5073e2d6c02884a10472096429040338002) (q (ReplayFast.packedGroup 6 0x4e204ac7810043000c010401d80060074010c01f0e29007604d801f0e8a025c091809b012a007c3a2813b1b9e1ccc0328021002e003c00e8dd50006050c0da80bf091a1e6c32a874f0c4e30a205fc74509ae132405f874a82871d1418d84d70992304c3a5857b0ace2af457641238136025400f87450276373c39984d7099217fc3a58123017f15ec2b380be8247026c04a801f0e8a04ec6e787330bfe000c0df87450e96135c26481228277026c001871b012d026e00f86fe812b025400f816d0e5d025e07b819f086a0f042514095800604cc0078017012a01dc223854302760e7c1e180f7033e312204ac01f000604cc18d800f0042007400b8095037e1c6c1b18dd507e21cda04ac00302660c6c0078021003a005c04a871b06c605246ea8a670e6d02563a280f7033e3492001c4d909ba132404a809705b2007c37f874b0006067c07b8d2518561d143a781871411000e04b8095003e1d2c007801d002e04cc01082d900061c5c26b84c9004e1d4c0af87450af6159c1828b591bbe026c0ad4097812a000c09984d70992007c3a58733012e1d4c3a281238af6253204bc021003e005c007801d0636050c6ea8bbf01ed025600f8003182603dc31f8bbf0e75000e001884b003e1e62001c1bb0e2e009c099849b001e135c26c802109a2132400b809707920f0c25580030af615f404a812304b20b5c3628649059a0c140fa80790a8a1b54181877882471c5c182800f060639ba04ac4c902661c5c04b83c909ae15ec2be83c3004e126c00784d907ca008418e8261056e0c0c16a8123100e187453587070f1e1e1439980950ef1000e38b8027001e008400e80170006026c0ad83050606377a001c717004e003c010801d002e05a400186570ca6156c2ff8279060a377a001c02702d2025c26e816b000604cc24d89de82d704cc24d8021003a0e44149846b031e18f204bc0270266135c2648097072a33642cc8297051a15ec0b4c23f04ea02020b1c1f10e1e33f4384415f8dfe0acc3a2415b84ee2f740404131859605ac25240cf8c6637b205ece97154d020600f8081114a02f431f802702be033c1ea82a2819f020445280cf004e2e32067c081114a057c098887d0362033c3fb88a1075639d4453413182be04c44538817182a209a098cd49017902060ad80810772229c0b4813102c606420b4ce3702be10d421988270892227a0b1c15f193a02020adccc702c622ac0b48e71026205645df815a82d7113c226830882d30c0c41341638cb606420afc16310fa057c3e885c5104e06d437787f682c7057c05e8163185622aa0b1c15f004e1bd20afc7d11cf622920adc01f1145055600f874282a7007c398414d840e272a04dc28104fe026a044cb9101122c72068c435086620aa037c0d100dd0116022846d101e0ed440d413f803e22e2082c455034e09e2022c3bb008a0edc4b940e394b2041407180e7140104ee18e831b06c1024604881ea826f04ec09b8b3105dd04ee09b89cf03f2276209bc9e116622c2a093c0130349000e26480028177112c0c286151d0e02ec312411d858a0472091c021063633940a6411d8a7a38b2008c21b002100de16f8036817f009c5c840ad815a02fa022c0db0089044e013811c82030b7c0b140ff80ca0c3a07dc0650621029626e80a481f318d40f740d9804e3a02065cd6b08e102ee29683e6812b0ac4431407b87d2056a032c303004e01ec00f8831012a0194664802700f6020e00f836a80f70c0c03d80651992020c05d407b803e01940658c8f025a24b403d40cb977e114205dc01f177e221460a882e810701941868cb3191d01ee00f8837086a3132032c0270196019404180cb00f602ea041c303003e020c065c07b004e036461580ca81ef007c3a040d9860601ec63a801f0a6e20da065c01f11b502ee00f88e08107258c41a407b80f6020c0138064810701ec00f8027060620c40418095982a221a041c07f00f6009c6a4805080f70c0c00f8095010601ec05ac835182a222a03dc07b0a6e007c04ccbbf105d020e00f80950106222c3c08834812b0c0c04a407b860201ea04ac01f00fe1854212809501f220d407d83ad198d025603f8083803e14dc19a407b8c2a181421e80990eee2134172840106360cb40068c8680cb007c46c4027803e009a030c2390625009e03d806519b20f2c0308027013e33d42c2848d1d423a7c041882b19fe20b2041c07b00ca123474f8ea103860184013809f19ea161466c83cb02b2020c60a882301d21bac07a4083915a33fc457407b804e01840328cc90932123404f86c5182606d4155806798061ca2032c31100c30184609806100ca352c033802719860f2c5ec846319ea161403d80831a920c0c04a407b918633fc465406780c2019401383d51c55019603280610106009c221867306062f642318cf50b3e01ec4a6806680cb01840138bd901ee330c23185c319e901860138065091a040403040658106009c0328061036603dc0658313088619cc15c807b090a185422180b5065202542b38bab017620ac191882e8177054c70a40b587a20e6c2a180950ace2ebc5b583a5055e224a04acc15106501ee60a883480c3018404140679192387c3ee40658106065c01384ad026602540d983d50cee02d4221861501ee0194194853f002a003439a873d0e721cb4389807b0646) (ReplayFast.packedGroup 6 0x22cc6a488b701b2061e0338138819f007c106801f030a005c0678186830b007c0c2401d85ee00720c3cd49116d061649688b88237233c64788d8821f07bc49b40ed840207ca067c48f019d036e3c68190817718cc0c28cf50c2a18942de865300ca02ec0ce40bf81b600fc03e89e103323afc08d40b598560f3c6608041003e009c4b088cb074e2e32020c0b5032a0f3c072801f0df6009c02087bb18561f7c0c38e07017e07c42ff83230fa6052c0874041816a007c0ca83c90fae0f3c07283310082039464b818701da07c40ab842f0315065600f80b519b2010205aca1507aa205c66c8c2b003e02d20c7c50109f6174205fc443004e02fc32986170c6a054a0c5c18b08a633420c5c4950c1e10520bec1990b9a02220bacb33032905be245802719e61dec6628be31666020201fc0db003e00fa0b5c51b17150016225815900ca019c07d85f10bf6188430e8175108e05ac00280b700ca376c0d9816e814f080c10089dc800b00a40328067004e051c0c180a7000a1822053c0a7133e267428c805c82d703ec032806702d605d609c831682d705ec0bc806502b201ac2ee801715a22a7416d8a6482b30c142f281590bfa03ea0acc017004e007c60188871046306c07a403980721892094c1f70daa05e418340b7803e02ba041c0b7010502be601887a815b005c0328991131e0b744d0409b80ca04a4168408d815e29da014c09b005101ce031817700ed00a601480fa80c7018c58880ad16f900a603980290386019403380170c9a023408cc317174a2c9c16e8b78811b063c050808c822f2dd416e8b9c816f02dc59282df161d02de17082db16ed020e53d8a6d05ba2a1a039c02903860194033801708221774168893105a600640948df50bc2193c039831700e101ce24e808d0b3e05d2038cba5164e0b84544405192962a9a014c0fb00e201440e1806500ce1934325864f031e07140778073093e01940338017004e020c0df80b708220b4449882d30032002c0c585df08ea05f40148373071a02e65948bb105c22a3205bc027037e005c1658b7d162205dc056c2e114f9020e00f81ad198e3572039c18f00ca019c07780b90c9619340388051035206f404180cd022e05ac1838073040e0c92041c01f05fa11e4692407181f6063c032806701de020a028cc03015a01c41cf80b700a20eec08c8bd101d9046602883a30776007c05687d680a3007c0568159016e300c00f8027077a0e9c02888c7183a221a05bc01f015a009c05b8119076e22fa08cc0ad004e02dc00f87da816f0eec1d980e4815b02dc0388027003e300c04d8051074a0ed405680cd118e384445f40ad873e009c0568df11215026e04d80fa816f03ec038806500ce02341dc80b880e301c405b8083804e020a05bc0b70b3201c41dc8182816f01c405b80fb0173026c0c140b78772009c00f83a5118d02b61d2821280e3165c2cf802700e213f427a80b7015901c62cf859700ca019c0778069053a0e7c0d481bd004e02b4060811900e202e2109c02718062452108c0bd002d065e0738a0482b3009c3ed413f8aa6065a00bc13f004e019400b413f81f611e40328159126a04fa0acc06502b2019400f820d977e22c2103c01f060a0342102c2f305ce32f20fdca3d140e0b7c52841f994ee2d5c16f8b6c830724b40c14105847223d2040c1050101047608e8080818f031c04041ef8472371a0f6c2391b5d07ae11c8da883d308e472941e7847233820b5c16b01010236046808083cb179c04041e18472119a0efc2391a3d077611c82a683af08e457241d5847226e20e7c2391ae5051e0a38080815702ac04041cb847235b20e3c2390d4107162b98080838709a404041c183ba02020dec263010106ce12e8080835309b404041a78472079a0d2c23903c9067e162808083330aec0404197847216020cac279010106461398080831f15e4040418d83be02020c4c1e1010103fe11c80fe830f009c2fe8ce50a061d620c1c01f11bd05d623a855106e503ce59a89e916fe2e0c0798b84818b007c3e740038006031206ac00301a9031e00180c68053000c014416d8006199a077c00301dd05ae0018702811b000c04641638006255a0b0c003125d057e0018cfa80d3000c03441538006251a0a4c003135504f6001813c828f000c73f4143800631e2055c003015504ee00181608273000c2cd413380061bda091c00309bd008e001802281ef051c0a580490f81030640980f7074e204c06040f792ea0eec39f40bf804e3062052c00300ce354a04dc5770101019e0a98067039e03ec6274077954e2b4c16e8af280cf019c496807680cf332400f8066812f0adc04040958162056a03bc01f0e99018e3b7875c804309c457f8080803b007c45a4017803e22ca007c10d02b5001615c80808007005c07b8003001e007c3a283b90c7e344c39d4003802e003c26484d70af603dc0cf80030266007c3a2874b0772303c1e380050e6d005e3ce8002801f24ec001c00301ee026c00e809702660f2400f8737076e1682001c0030a6e0082001c01f00060fac39d40038942000c0078017003a025c03b80210636018c38481f102c60c8c09a89fb0e0e111418084e880c7025400e8063014a1d8a031c0210942000c0078017003a025c03b831b017e018c19189bf014a06f205fc01f003a1cdc04bc1330636)))) (q (q (ReplayFast.packedGroup 6 0x335c0c7862508ca0a2c2138034803b00f403e8075079e110402c401b807e0afc15e80950b9a006c5ed807c803700fc04a84ff0b9a172c0cc82bf1d7e00b41b280251482023c00e801b007602a4141808501c9009601f809509fe17342e58365005a09ec019801d803e0102008c01d004a005424f8037005a00fc2628199002202240828b70802300b458e82d9057e066415e85cb0b822e3c5c98031002200aa01bc01d057a0c1a00ec025013e00b40cc82bd01860c0c6f2801c804b0af40cc802d007e1404282802502ca071c18180cf03d200da012c167004900d62658307040a078c0af4025857a0664016803f002a14042658035060e078c06a827d004900d60cc82bf005a00fc00a8501098a057401a80d3010e2562021c15d03460a2462240358086077c0eb808a802b00d401f802d057e066400a8501031e3afc1408096802b00b415f81991d7e00542e58088802b00fc01a8199057e3afc00a802d09fe05aa00ac02d002a174201ac5cf0b9a0c5c01f84c3005a0afc0cc82bd006a071c05081e1034a001c0fa80f281430c0c0da8ad4806b3afc01a409f807e00b426184c70996054c2628162806f2e445b98b95171600dc5404097862e2d1a018ca47162a2c7413f827b0062139c52d81d9167100fe01f80a08057168c2e585c117262e3c28484e7021e148c4f786d90056393a008c02d03a20afc0cc82bd0b46265c008807d067a14f45c7809703fa0f8458a409783aa345c0a28a5a802307444ad89ef0022076a01fc03f03a2025c01682bf033202bc04f4041857e0af415280bf0f9d00fe0508097005a0afc0cc82bd003e0104496800d1d7e1f8405180b5144217340e381ed0606066c01f89a4816b028c2b78b1903d62912020c01f005a02bc00688e1057a0a9402080b5060602fa057ccd90b9a374a050c097005a0afc1818720812f066415e81a7012e00b415f81991d7e05f45c64097857a066415f802d003a069c04b809f9d7e2c5409f8088812f00b415f8199057a2c740e9801f0f9e007c1cf8cd9057a0eec44b4095857e066475f8081805a02240cc4079857e3afc0cc406996562bec10189ce80bf07ec1228bb516f60b7c5484053968a29cc16f8b528097019c0b08038805f112c74982d105a617740938613128100b607f8198804324b400f87e08037238c10481fd13a90056140815a801b006c00a800f001a017c231809f17b2180c07780528037003c006802108c633d4040802108c633d4602802f001e009c016801b039e0a540f2401b8042122c017801b001e00b41378505002a00340138305009600741658ace805b00bc010846319ea301401380a0804300bc007800d004e00b4010806900f202062fa86030e4501e614a882880d32f6400a86150cd633d418a80538242027a016c00f05ea282400782f50a0a2f640178015001a009c01681691c1e0c14025402d8a0a00b200dc027003500be007800d00a6110c017404b81de06d2017c1390ce50056017844300a6012c3398015001e009c24e848b139a18147508e9f00d20f2c04f811302de05a467a80810ab2032a017ca1f0886014c0258673002a009c0178175004201a42318c05052a33d2034c44317b2042c257402f801e00342828069005e0a5467a82f5013d00be007844300a6012c3398015004e05a417a800f1c1e0c1403c83d10216041c0078e0b004e188400f8ad9003a270c5738343005d01e60078e0f1c16009c661810318a2007c00e802f0c420e5a025c00f001a04e2017c0e9117a30b4415401b891a37a200ac443002a006c2574015822a006c5ec400f801e005400dc46300bd0056007801508861ffc5ec400f804e003425c80150886014c06c8673003618540078cf508c6050c04a809f17b212bc63e81b10222042c476817509f6381400f802f18062222017c01f005e01e400f875f055e02ba017c01f1a9220d2007c027001a12e4221805301b219cc00d802f004205a427d800e805f12e4006802f09f6012a017c44300a6036400a8673004e05d414a8e47005e301203cc8bd1bf62252025c2950291006e1808227045a14cc29d882900420a540b640158972036400680530886009c03c801b044e14cc29d814902da0a5400a401b80f2006c25c8097012a012a04bc079003612e4025801b00a6110c23184af012e118c4008bd88097014c0138c0519ea2f9c02580a1852a008204bce3108d501e600d805f08c602545ec807903690256181809e80f3110c257805301ae0f6a00dc4b9001a050c02f8053097214e4298800d029205b414a8543088603643398027004205a4007c0eb05ce0282006c0530886009c0e481cd00ce003c00d867302b6008400681091a95006e2ff80d8801f019c0e681c900a6110c0138a13001e00563398020801f019c50981cd0392014c2218027002a006c0d884b70ce6003a00dc393003e1cd438989b50df500360e681c9001a006c3398094802b019c50980270886014c0768155039a072400684cb0c2a007c3948735002a19cc1968c7d02b61cf42b383b5064604345d34015803e019c509802700a603b40aa81c9001a134c2658015012e1514396807912b5025e0ab80dd012d03b600f874681d7383c4ae84b880a7110c654807f01d5008e0298022809f013c07640b38c4602cc21440cf834a396c0d3401d830a00740c2801f019e) (ReplayFast.packedGroup 6 0x160068027000606e4002800b191e018401481590366070434d8ce3001d001601380030372005c002815900a100160138003037210f400b8065000a2b9c672806100520564577807706fa2fbc50d400b804e000c0dc85a700ca087c005800f841e089400d400d804e000c0dc80fb087a000c00b80650bfa123c67281250cea01da005c04710a1001e0338161024618940528513100d00161fc83f7024a01da001c007000601942ee4003800e0c1400185e5004e03ec2fe800d000a004402a8025018a007c6928e6b07da2252002c00d000e0c140058e03089601940358003000a05740c080fb0ff20ba403381390306008415780e303422d9a006c007060a188400580fb0be2019428281a70052019c0a3400b801a000c0038621060a004c0bb817b01f617f42fd85f1004e06ec0328067002e03bc00f800f1c4600c4141801700d2274c00582db03fa2a3a009c2110056001a007c02900ca019c00f8147002e060c04682af0061003600180070c420c14032806700c219342fd85f1001e05dc00e800c801f001c030864d060a000c0078247000e018432683050006003c00b823b03ce02f2006c00f002e0774046400b93a60b6c5388209135d000e07d8007060a112c03280670016380c00180048017112c003800b001a005c306802b1c4900360328067062e00ac001400b800e01940c34005800e03fc002400781f6001c4238065060a002c12a8091001a00a400c8013002e2e945bc82df1511004e0bb8c45007d001e03283050016001c225802704aa024400680290032004c0bb81790eaa011c01c84e306ce185418b812f0029004e182800b04aa0194048800d005200640d98007002e07e40098183062e04bc064401380ca002c182809101f2112c033861519ee189427d8722801b0ba400b8065039607a4016400b81fe02b400383050896005c032802700521174005801300460574031800d05a6131c26a861300963ab44798359184e030405c4023802e01940bb893100ed004e026802e801b0c14225806509861334288804a8017005c039802908ba02b400383050896005c032802705a624c426384cf09aa184c02580b300ba15141a7834b026e02e400883b900a9001e182844b00ca019c00b86170176001c07f802f0052002c24f815d003e0064011800d034605dc0bd8c8f00c600c41688137002607d2003c30505d20194033844b0176185c07f8029000e00dc00581b308ba0064010815d0046068c0bd80e2805f0c5c00b8065023224c40384023801a01940338293053a174c64085d50c3e11a40198428801700dc0148019188a05dc005401988ca0542005c3050c7e0194033844b0176001c010803700460574014845d0c2e005c647808305a6026c20882d1005e131c26a861303560064005817b009625042148329016200cc167803b05c22e5c5248379173500ee58f8a2306f22c82011c15d02ca0194033801705d219d404881b3008632f401d817b007a1a9c011813a8077013c029805701ce00ea02bc9f113ea04044f1405394920b7c51d404f9362065c53a404382ee05e406f403780ca019c22580bb060a001c0108017004e06ec18b802f15c203c456882e903660b7c06f817914c9001e014845d00ca112c30b811d000e03e4309863505a2194403d84610731001e0328067005204740cf844b01760c1400b82d3009e010c03680070ee60504247840308e604bc18b80b7160a00dc08b8b22806f082c0a64007808601b4003819f0052013c18280650072109c1698067023a112c05d8017191e000c0c0832b062e397c542803700a6082c05b405396c228d41be8b5c806f00dc4d3837d13e1010e0cf8029009e01941698067089602ec30b8305002e07d402c865108e604bc18b804300a6020a021c06502f202dc09482e90cea015c0214059860a112c30b81f5033e013c03282d300ce02ec00b8465025e0c5c02c8083025202da02cc06500ce112c05d830508ca04bc18b861703ea067c014804f05d219d40298179008602dc02bc0a713e607fc5af405380ca019c22580bb060a04bc18b819f0052013c01c84270ba60b4c095858f0096062403780c6809f01941698029023a067c22e8067089602ec30b8305002e187c099853508be11842318465091e048c0978317009e01ec0bf8053087e02ac0b98171023e020c2e182550abd014e00b8065000e1dcc7478082809f16344a84045831a0582021cb3b167a0df45144041803e005c01388db106218b407e814f025a046a01fc01f180624b4446403b96ca0b7c5aa4035803e00d201bc9ff13660b7c4f340359806208c09a80f48067016c1ac838f067500c60138897177e2252016c05f00a500561ef801480571794096802585c6005a00ec00d11c9006e5668aef15d62ab402789c2802b01145744011803e225a007c3a9001b00540068501007d0036007801b04fe09f401682bf033200fc00684c5010e024c02b8998801f005400e803f00221414007401d805a0afc008807f036d006e0cc802d057e3afc4ac401580f202042e685cb005a0afc0cc82bd162a09fc13d8b8f148e2c745c68a5b167203840fe80c4801b0034008c0150022006c0d781930085006e15e8199057e00b40088025079e006c0e3803f09f6007400f892d13de231415687e0804b00fc00d84fb0a0a004400a82bd0886)) (q (ReplayFast.packedGroup 2 0x323c672804900ca000c21e80f700120014033800d1ab6003c5db813d05120c1c052804501b5003e0668004801b000c0138c1e8017000c013801f001a003c38e800b11a90036001801f004e0034007c09910610036032801f002e009c09a8e490017258c46740058006005c0328027037200140a5803514d1) (q (ReplayFast.packedGroup 1 0x323c2fe80f70012027424780ff0052194431a863719ca18fc00f83e3093e005c003832700820344098400981f6002c24785fd01fe00a432886350c6e) (ReplayFast.packedGroup 0 0x8005000e0c54001400780ca20a4001c00500ca000c005843d01f6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19746 : (runProg 6 (evenMask 217) (s19746,get4 s19746 0) p19746).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2168 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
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
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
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
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [30, 33, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h27 h29 h30 h32 h38 h64 h78 h87 h91 h92 h93 h96 h102 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u28 := (R u92 Z1413 92)
  have u31 := (R u32 (R u29 (R u27 Z1573 27) 29) 32)
  have u160 := (R (R u32 (R (R (R (R Z1648 u16 16) u28 28) u30 30) u31 31) 32) u64 64)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u206 := (R u160 Z3614 160)
  have u208 := (R u160 Z3615 160)
  have u210 := (R u160 Z3616 160)
  have u212 := (R u160 Z3617 160)
  have u215 := (R u160 Z3619 160)
  have u216 := (R u215 Z3620 215)
  have u164 := (R Z3660 u216 216)
  have u166 := (R Z3679 u216 216)
  have u167 := (R Z3688 u216 216)
  have u170 := (R Z3715 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u176 := (R Z3764 u216 216)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3832 u216 216)
  have u209 := (R u210 Z3861 210)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3879 u216 216)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3886 u216 216)
  have u136 := (R Z3395 u211 211)
  have u140 := (R Z3434 u209 209)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have good : Claims4 f s19746 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4811,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z996,(R (R Z6900 u64 64) u128 128),Z996,Z996⟩,Z2205,(R u124 Z2986 124)⟩,⟨⟨Z194,(R Z5064 u78 78),Z194,Z194⟩,⟨(R u87 Z1178 87),(R (R (R Z7264 u30 30) u64 64) u128 128),(R u87 Z1178 87),(R u87 Z1178 87)⟩,(R u45 Z2335 45),Z3353⟩,⟨⟨Z389,Z5242,Z389,Z389⟩,⟨(R u124 (R u92 Z1454 92) 124),Z7419,(R u124 (R u92 Z1454 92) 124),(R u124 (R u92 Z1454 92) 124)⟩,(R u113 Z2555 113),Z3982⟩,⟨⟨Z613,Z5859,Z613,Z613⟩,⟨(R (R u38 Z1965 38) u166 166),(R (R Z7770 u30 30) u31 31),(R (R u38 Z1965 38) u166 166),(R (R u38 Z1965 38) u166 166)⟩,(R Z2785 u102 102),Z4366⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4903,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1027,(R Z6937 u30 30),Z1027,Z1027⟩,(R u107 Z2234 107),(R u124 (R u92 Z3093 92) 124)⟩,⟨⟨(R u38 Z262 38),(R Z5095 u78 78),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R u87 Z1197 87),(R Z7301 u16 16),(R u87 Z1197 87),(R u87 Z1197 87)⟩,Z2435,Z3491⟩,⟨⟨(R u1 Z414 1),Z5303,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1731,(R Z7462 u31 31),Z1731,Z1731⟩,(R Z2649 u60 60),Z4106⟩,⟨⟨Z758,(R (R Z6710 u64 64) u128 128),Z758,Z758⟩,⟨(R u38 Z2050 38),(R (R (R Z7814 u31 31) u64 64) u128 128),(R u38 Z2050 38),(R u38 Z2050 38)⟩,Z2834,Z4672⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4933,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1101,(R Z7003 u30 30),Z1101,Z1101⟩,(R u107 Z2273 107),(R (R (R Z3180 u30 30) u64 64) u190 190)⟩,⟨⟨(R Z323 u23 23),(R Z5161 u78 78),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1239,(R (R Z7335 u16 16) u31 31),Z1239,Z1239⟩,(R u49 Z2505 49),Z3550⟩,⟨⟨Z500,Z5476,Z500,Z500⟩,⟨Z1850,(R Z7569 u30 30),Z1850,Z1850⟩,Z2673,(R Z4172 u78 78)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z6773 u16 16),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z2069,Z2870,Z4736⟩⟩,⟨⟨⟨Z158,Z4990,Z158,Z158⟩,⟨Z1134,(R Z7176 u16 16),Z1134,Z1134⟩,(R u109 Z2315 109),(R (R (R Z3236 u31 31) u64 64) u191 191)⟩,⟨⟨Z357,(R Z5192 u78 78),Z357,Z357⟩,⟨Z1327,(R (R Z7375 u16 16) u31 31),Z1327,Z1327⟩,(R u49 Z2523 49),Z3818⟩,⟨⟨(R u107 Z556 107),Z5638,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1884,(R Z7663 u31 31),Z1884,Z1884⟩,Z2734,Z4230⟩,⟨⟨Z928,(R (R Z6828 u64 64) u128 128),Z928,Z928⟩,(R u45 (R u43 Z2103 43) 45),(R u113 Z2937 113),(R Z4767 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4833,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1005,(R Z6917 u16 16),Z1005,Z1005⟩,(R u43 Z2213 43),Z2991⟩,⟨⟨(R u65 Z221 65),(R Z5069 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1182 87),(R (R (R Z7271 u31 31) u64 64) u128 128),(R u87 Z1182 87),(R u87 Z1182 87)⟩,(R u45 Z2339 45),Z3373⟩,⟨⟨Z393,Z5279,Z393,Z393⟩,⟨(R (R (R (R u29 Z1489 29) u30 30) u31 31) u157 157),Z7430,(R (R (R (R u29 Z1489 29) u30 30) u31 31) u157 157),(R (R (R (R u29 Z1489 29) u30 30) u31 31) u157 157)⟩,(R u49 Z2576 49),Z4016⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5868,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z2017 u167 167),(R Z7777 u30 30),(R Z2017 u167 167),(R Z2017 u167 167)⟩,(R Z2810 u23 23),Z4450⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4908 u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1031,(R Z6951 u31 31),Z1031,Z1031⟩,(R u107 Z2241 107),(R u45 Z3108 45)⟩,⟨⟨Z268,(R Z5100 u78 78),Z268,Z268⟩,⟨(R u32 Z1215 32),(R Z7307 u16 16),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R (R (R Z2460 u16 16) u64 64) u176 176),Z3500⟩,⟨⟨(R u65 Z449 65),Z5309,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1778 u102 102),(R (R Z7478 u64 64) u128 128),(R Z1778 u102 102),(R Z1778 u102 102)⟩,(R Z2653 u60 60),(R Z4122 u78 78)⟩,⟨⟨Z775,(R (R Z6730 u64 64) u128 128),Z775,Z775⟩,⟨Z2054,(R (R Z7822 u64 64) u128 128),Z2054,Z2054⟩,Z2844,Z4692⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4951,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1108,(R Z7014 u31 31),Z1108,Z1108⟩,(R u107 Z2277 107),Z3189⟩,⟨⟨Z330,(R Z5174 u78 78),Z330,Z330⟩,⟨(R Z1253 u96 96),(R Z7340 u16 16),(R Z1253 u96 96),(R Z1253 u96 96)⟩,(R u113 Z2509 113),Z3635⟩,⟨⟨(R Z507 u78 78),Z5488,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1866,(R Z7599 u30 30),Z1866,Z1866⟩,(R u49 Z2688 49),(R Z4183 u78 78)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z6784 u30 30),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z2083,Z2878,Z4749⟩⟩,⟨⟨⟨Z162,Z5043,Z162,Z162⟩,⟨Z1139,(R (R (R Z7187 u16 16) u64 64) u128 128),Z1139,Z1139⟩,(R u109 Z2322 109),(R Z3261 u128 128)⟩,⟨⟨Z366,Z5206,Z366,Z366⟩,⟨Z1338,(R (R (R Z7387 u16 16) u64 64) u128 128),Z1338,Z1338⟩,(R u49 Z2527 49),Z3842⟩,⟨⟨(R (R (R Z588 u16 16) u28 28) u140 140),Z5645,(R (R (R Z588 u16 16) u28 28) u140 140),(R (R (R Z588 u16 16) u28 28) u140 140)⟩,⟨Z1888,(R (R Z7672 u64 64) u128 128),Z1888,Z1888⟩,Z2749,Z4238⟩,⟨⟨Z932,(R (R Z6848 u30 30) u31 31),Z932,Z932⟩,(R u109 (R u107 Z2141 107) 109),(R Z2969 u60 60),Z4780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4872,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1018,(R (R Z6924 u16 16) u31 31),Z1018,Z1018⟩,(R u43 Z2223 43),(R u43 (R u27 Z3019 27) 43)⟩,⟨⟨(R u65 Z232 65),(R Z5079 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1187 87),(R (R Z7289 u64 64) u128 128),(R u87 Z1187 87),(R u87 Z1187 87)⟩,(R u45 (R u43 Z2383 43) 45),Z3384⟩,⟨⟨Z397,Z5284,Z397,Z397⟩,⟨(R (R (R Z1568 u78 78) u93 93) u96 96),(R (R Z7443 u64 64) u128 128),(R (R (R Z1568 u78 78) u93 93) u96 96),(R (R (R Z1568 u78 78) u93 93) u96 96)⟩,(R u113 Z2603 113),Z4048⟩,⟨⟨(R (R Z693 u16 16) u142 142),(R (R Z6530 u64 64) u128 128),(R (R Z693 u16 16) u142 142),(R (R Z693 u16 16) u142 142)⟩,⟨Z2032,(R (R (R Z7793 u30 30) u64 64) u128 128),Z2032,Z2032⟩,Z2818,Z4466⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4916 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1042,Z6967,Z1042,Z1042⟩,(R u43 Z2246 43),(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R Z5121 u78 78),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1220,(R (R Z7323 u16 16) u30 30),Z1220,Z1220⟩,Z2483,Z3517⟩,⟨⟨Z471,Z5322,Z471,Z471⟩,⟨(R u43 Z1789 43),(R (R Z7511 u64 64) u128 128),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u124 Z2662 124),(R Z4138 u78 78)⟩,⟨⟨Z812,(R Z6756 u31 31),Z812,Z812⟩,⟨Z2059,(R (R Z7842 u64 64) u128 128),Z2059,Z2059⟩,Z2852,Z4706⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4960,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1124,(R (R Z7036 u64 64) u128 128),Z1124,Z1124⟩,(R u45 Z2307 45),(R Z3205 u128 128)⟩,⟨⟨(R u87 Z336 87),(R Z5179 u78 78),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R (R Z1301 u91 91) u93 93),(R (R Z7345 u16 16) u31 31),(R (R Z1301 u91 91) u93 93),(R (R Z1301 u91 91) u93 93)⟩,(R u113 Z2513 113),Z3756⟩,⟨⟨Z512,Z5497,Z512,Z512⟩,⟨Z1875,(R (R (R Z7611 u31 31) u64 64) u128 128),Z1875,Z1875⟩,(R u113 Z2713 113),Z4190⟩,⟨⟨Z883,Z6794,Z883,Z883⟩,Z2093,(R Z2887 u128 128),(R Z4753 u78 78)⟩⟩,⟨⟨⟨Z185,Z5049,Z185,Z185⟩,⟨Z1143,Z7210,Z1143,Z1143⟩,(R u109 Z2326 109),Z3320⟩,⟨⟨(R (R Z379 u16 16) u136 136),Z5216,(R (R Z379 u16 16) u136 136),(R (R Z379 u16 16) u136 136)⟩,⟨(R u92 Z1346 92),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u92 Z1346 92),(R u92 Z1346 92)⟩,(R u49 Z2531 49),Z3848⟩,⟨⟨(R u92 Z594 92),Z5798,(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R u109 Z1931 109),(R Z7703 u30 30),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2762,Z4250⟩,⟨⟨(R u27 Z945 27),(R Z6856 u31 31),(R u27 Z945 27),(R u27 Z945 27)⟩,(R Z2177 u170 170),(R u124 Z2973 124),Z4793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4893,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1022,(R Z6930 u16 16),Z1022,Z1022⟩,(R u107 Z2227 107),(R u107 Z3037 107)⟩,⟨⟨Z249,(R Z5084 u78 78),Z249,Z249⟩,⟨(R u87 Z1192 87),(R Z7295 u16 16),(R u87 Z1192 87),(R u87 Z1192 87)⟩,(R u109 (R u107 Z2409 107) 109),Z3415⟩,⟨⟨Z402,Z5298,Z402,Z402⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7457 u30 30),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2614 113),Z4060⟩,⟨⟨(R (R (R Z747 u16 16) u31 31) u143 143),(R (R (R Z6599 u30 30) u64 64) u128 128),(R (R (R Z747 u16 16) u31 31) u143 143),(R (R (R Z747 u16 16) u31 31) u143 143)⟩,⟨Z2046,(R (R (R Z7802 u31 31) u64 64) u128 128),Z2046,Z2046⟩,(R u87 Z2823 87),Z4652⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4922,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1095,(R (R Z6981 u64 64) u128 128),Z1095,Z1095⟩,(R u107 Z2269 107),(R u109 Z3143 109)⟩,⟨⟨(R (R Z299 u78 78) u102 102),(R Z5126 u78 78),(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨(R u87 Z1230 87),(R Z7330 u16 16),(R u87 Z1230 87),(R u87 Z1230 87)⟩,(R u49 Z2490 49),Z3525⟩,⟨⟨Z478,Z5438,Z478,Z478⟩,⟨(R u107 Z1818 107),(R (R (R Z7538 u30 30) u64 64) u128 128),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u124 Z2668 124),(R Z4162 u78 78)⟩,⟨⟨(R (R Z826 u78 78) u96 96),(R Z6766 u16 16),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,(R u38 Z2063 38),(R Z2863 u184 184),Z4732⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4965,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1128,(R (R Z7117 u64 64) u128 128),Z1128,Z1128⟩,(R u45 Z2311 45),(R Z3210 u128 128)⟩,⟨⟨Z348,(R Z5185 u78 78),Z348,Z348⟩,⟨Z1307,(R (R Z7365 u16 16) u30 30),Z1307,Z1307⟩,(R u113 Z2518 113),Z3794⟩,⟨⟨(R u43 (R u27 Z532 27) 43),Z5502,(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨Z1880,(R Z7656 u30 30),Z1880,Z1880⟩,(R u113 Z2720 113),Z4203⟩,⟨⟨Z907,(R (R Z6805 u64 64) u128 128),Z907,Z907⟩,(R Z2097 u102 102),(R Z2892 u128 128),(R Z4762 u78 78)⟩⟩,⟨⟨⟨Z190,Z5056,Z190,Z190⟩,⟨Z1147,(R Z7239 u30 30),Z1147,Z1147⟩,(R u45 (R u38 Z2331 38) 45),Z3325⟩,⟨⟨Z383,Z5221,Z383,Z383⟩,⟨Z1351,Z7406,Z1351,Z1351⟩,(R u113 Z2551 113),Z3976⟩,⟨⟨(R u92 Z605 92),Z5853,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u38 Z1956 38),(R (R (R Z7711 u31 31) u64 64) u128 128),(R u38 Z1956 38),(R u38 Z1956 38)⟩,Z2778,Z4264⟩,⟨⟨Z990,Z6863,Z990,Z990⟩,Z2201,Z2982,Z4806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4812,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z999,(R Z6901 u16 16),Z999,Z999⟩,Z2206,(R u124 Z2987 124)⟩,⟨⟨(R u1 Z195 1),(R Z5066 u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 Z1179 87),(R Z7266 u31 31),(R u87 Z1179 87),(R u87 Z1179 87)⟩,(R u45 Z2336 45),Z3357⟩,⟨⟨Z390,Z5243,Z390,Z390⟩,⟨(R u124 (R u92 Z1455 92) 124),(R Z7425 u30 30),(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,(R u113 Z2556 113),Z3984⟩,⟨⟨Z618,Z5862,Z618,Z618⟩,⟨(R (R u38 Z1967 38) u166 166),(R (R Z7771 u30 30) u31 31),(R (R u38 Z1967 38) u166 166),(R (R u38 Z1967 38) u166 166)⟩,(R Z2786 u102 102),Z4368⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4904 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1028,(R Z6938 u31 31),Z1028,Z1028⟩,(R u107 Z2238 107),(R u124 (R u92 Z3098 92) 124)⟩,⟨⟨(R u38 Z263 38),(R Z5096 u78 78),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R u87 Z1198 87),(R Z7303 u16 16),(R u87 Z1198 87),(R u87 Z1198 87)⟩,(R (R Z2457 u16 16) u176 176),Z3495⟩,⟨⟨(R u65 Z437 65),Z5305,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u38 Z1742 38),(R Z7463 u31 31),(R u38 Z1742 38),(R u38 Z1742 38)⟩,(R Z2650 u60 60),Z4108⟩,⟨⟨Z772,(R Z6715 u16 16),Z772,Z772⟩,⟨(R u38 Z2051 38),(R (R (R Z7816 u31 31) u64 64) u128 128),(R u38 Z2051 38),(R u38 Z2051 38)⟩,Z2840,Z4676⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4935,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1102,(R Z7004 u30 30),Z1102,Z1102⟩,(R u124 (R u107 Z2274 107) 124),(R (R (R Z3181 u30 30) u64 64) u190 190)⟩,⟨⟨(R Z326 u23 23),(R Z5163 u78 78),(R Z326 u23 23),(R Z326 u23 23)⟩,⟨Z1240,(R Z7336 u16 16),Z1240,Z1240⟩,(R u113 Z2506 113),Z3613⟩,⟨⟨Z501,Z5477,Z501,Z501⟩,⟨Z1853,Z7574,Z1853,Z1853⟩,(R u124 Z2674 124),(R Z4174 u78 78)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z2080,Z2872,Z4744⟩⟩,⟨⟨⟨Z159,Z5025,Z159,Z159⟩,⟨Z1136,(R (R Z7179 u16 16) u30 30),Z1136,Z1136⟩,(R u109 Z2316 109),Z3252⟩,⟨⟨Z359,Z5193,Z359,Z359⟩,⟨(R (R (R Z1330 u28 28) u30 30) u154 154),(R (R (R (R Z7376 u16 16) u31 31) u64 64) u128 128),(R (R (R Z1330 u28 28) u30 30) u154 154),(R (R (R Z1330 u28 28) u30 30) u154 154)⟩,(R u49 Z2524 49),Z3821⟩,⟨⟨(R Z559 u91 91),Z5639,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨Z1885,(R Z7664 u31 31),Z1885,Z1885⟩,Z2745,Z4232⟩,⟨⟨Z929,(R Z6831 u31 31),Z929,Z929⟩,(R u109 (R u107 Z2129 107) 109),Z2942,Z4769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4834,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1008,(R Z6918 u16 16),Z1008,Z1008⟩,(R u43 Z2214 43),Z2997⟩,⟨⟨(R u65 Z225 65),(R Z5071 u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u87 Z1183 87),(R (R Z7277 u64 64) u128 128),(R u87 Z1183 87),(R u87 Z1183 87)⟩,(R u109 Z2356 109),Z3375⟩,⟨⟨Z394,Z5280,Z394,Z394⟩,⟨(R (R (R (R u29 Z1490 29) u30 30) u31 31) u157 157),(R (R Z7433 u64 64) u128 128),(R (R (R (R u29 Z1490 29) u30 30) u31 31) u157 157),(R (R (R (R u29 Z1490 29) u30 30) u31 31) u157 157)⟩,(R u49 Z2579 49),Z4025⟩,⟨⟨(R u109 Z657 109),Z5871,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z2018 u167 167),(R (R (R Z7781 u30 30) u64 64) u128 128),(R Z2018 u167 167),(R Z2018 u167 167)⟩,Z2815,Z4452⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4912 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u92 Z1032 92),(R (R Z6958 u64 64) u128 128),(R u92 Z1032 92),(R u92 Z1032 92)⟩,Z2242,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z276,(R Z5101 u78 78),Z276,Z276⟩,⟨(R u32 Z1216 32),(R Z7308 u16 16),(R u32 Z1216 32),(R u32 Z1216 32)⟩,Z2476,Z3501⟩,⟨⟨Z455,Z5312,Z455,Z455⟩,⟨(R Z1779 u102 102),(R (R Z7482 u64 64) u128 128),(R Z1779 u102 102),(R Z1779 u102 102)⟩,(R Z2654 u60 60),(R Z4124 u78 78)⟩,⟨⟨Z776,(R Z6732 u16 16),Z776,Z776⟩,⟨Z2055,(R (R Z7829 u64 64) u128 128),Z2055,Z2055⟩,Z2846,Z4701⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4953,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1111,(R (R (R Z7015 u31 31) u64 64) u128 128),Z1111,Z1111⟩,(R u124 (R u107 Z2278 107) 124),Z3193⟩,⟨⟨(R u87 Z332 87),(R Z5176 u78 78),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u29 (R u27 Z1255 27) 29),(R Z7341 u16 16),(R u29 (R u27 Z1255 27) 29),(R u29 (R u27 Z1255 27) 29)⟩,(R u113 Z2510 113),Z3637⟩,⟨⟨(R Z508 u78 78),Z5492,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1869,(R Z7600 u30 30),Z1869,Z1869⟩,(R u49 Z2694 49),(R Z4184 u78 78)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z6785 u31 31),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z2084,Z2879,Z4750⟩⟩,⟨⟨⟨Z164,Z5045,Z164,Z164⟩,⟨Z1140,(R Z7193 u30 30),Z1140,Z1140⟩,(R u109 Z2323 109),(R Z3262 u128 128)⟩,⟨⟨Z369,Z5207,Z369,Z369⟩,⟨Z1342,(R (R (R Z7391 u16 16) u64 64) u128 128),Z1342,Z1342⟩,(R u49 Z2528 49),Z3843⟩,⟨⟨(R (R (R Z590 u16 16) u28 28) u140 140),Z5646,(R (R (R Z590 u16 16) u28 28) u140 140),(R (R (R Z590 u16 16) u28 28) u140 140)⟩,⟨Z1889,(R (R Z7684 u64 64) u128 128),Z1889,Z1889⟩,(R u38 Z2750 38),Z4240⟩,⟨⟨Z933,(R Z6849 u30 30),Z933,Z933⟩,Z2155,(R Z2970 u60 60),Z4782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4884,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1019,(R Z6925 u16 16),Z1019,Z1019⟩,(R u43 Z2224 43),(R u124 (R u107 Z3028 107) 124)⟩,⟨⟨(R u65 Z237 65),(R Z5081 u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u87 Z1188 87),(R (R Z7292 u64 64) u128 128),(R u87 Z1188 87),(R u87 Z1188 87)⟩,(R u45 (R u43 Z2393 43) 45),Z3385⟩,⟨⟨Z398,Z5292,Z398,Z398⟩,⟨(R (R (R Z1569 u78 78) u93 93) u96 96),(R (R Z7453 u30 30) u31 31),(R (R (R Z1569 u78 78) u93 93) u96 96),(R (R (R Z1569 u78 78) u93 93) u96 96)⟩,(R u113 Z2604 113),(R Z4050 u78 78)⟩,⟨⟨(R (R (R Z694 u16 16) u30 30) u142 142),(R (R Z6569 u30 30) u31 31),(R (R (R Z694 u16 16) u30 30) u142 142),(R (R (R Z694 u16 16) u30 30) u142 142)⟩,⟨Z2041,(R (R (R Z7795 u30 30) u64 64) u128 128),Z2041,Z2041⟩,(R u87 Z2820 87),Z4468⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4917 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1065 u23 23),(R Z6973 u30 30),(R Z1065 u23 23),(R Z1065 u23 23)⟩,(R u43 Z2247 43),(R u109 Z3134 109)⟩,⟨⟨(R Z296 u102 102),(R Z5122 u78 78),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u32 Z1221 32),(R Z7325 u16 16),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R Z2484 u128 128),Z3519⟩,⟨⟨Z472,Z5323,Z472,Z472⟩,⟨(R u43 Z1801 43),Z7517,(R u43 Z1801 43),(R u43 Z1801 43)⟩,(R u124 Z2663 124),(R Z4140 u78 78)⟩,⟨⟨Z821,Z6760,Z821,Z821⟩,⟨(R u38 Z2060 38),(R (R Z7850 u64 64) u128 128),(R u38 Z2060 38),(R u38 Z2060 38)⟩,Z2853,Z4708⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4961,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1125,(R Z7053 u16 16),Z1125,Z1125⟩,(R u45 Z2308 45),(R Z3206 u128 128)⟩,⟨⟨(R u87 Z340 87),(R Z5181 u78 78),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R (R Z1302 u91 91) u93 93),(R (R (R Z7352 u16 16) u64 64) u128 128),(R (R Z1302 u91 91) u93 93),(R (R Z1302 u91 91) u93 93)⟩,(R u113 Z2514 113),Z3765⟩,⟨⟨(R u43 Z519 43),Z5498,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1876,(R (R Z7632 u64 64) u128 128),Z1876,Z1876⟩,(R u113 Z2714 113),Z4194⟩,⟨⟨Z894,Z6795,Z894,Z894⟩,Z2094,(R Z2888 u128 128),(R Z4755 u78 78)⟩⟩,⟨⟨⟨Z186,Z5050,Z186,Z186⟩,⟨Z1144,(R (R Z7226 u64 64) u128 128),Z1144,Z1144⟩,(R u109 Z2327 109),Z3321⟩,⟨⟨Z380,Z5217,Z380,Z380⟩,⟨(R u92 Z1347 92),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u92 Z1347 92),(R u92 Z1347 92)⟩,(R u49 Z2532 49),Z3854⟩,⟨⟨(R u92 Z597 92),Z5807,(R u92 Z597 92),(R u92 Z597 92)⟩,⟨(R Z1939 u102 102),(R (R (R Z7704 u30 30) u64 64) u128 128),(R Z1939 u102 102),(R Z1939 u102 102)⟩,Z2769,Z4252⟩,⟨⟨(R Z959 u23 23),(R Z6858 u31 31),(R Z959 u23 23),(R Z959 u23 23)⟩,(R Z2178 u170 170),(R u124 Z2975 124),Z4795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4894,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u92 Z1024 92),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u92 Z1024 92),(R u92 Z1024 92)⟩,(R u107 Z2228 107),(R u107 Z3042 107)⟩,⟨⟨(R u38 Z256 38),(R Z5086 u78 78),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨(R u87 Z1193 87),(R (R Z7298 u16 16) u30 30),(R u87 Z1193 87),(R u87 Z1193 87)⟩,(R u109 (R u107 Z2419 107) 109),Z3418⟩,⟨⟨Z403,Z5299,Z403,Z403⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z7459 u30 30),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2616 113),Z4096⟩,⟨⟨(R (R (R Z748 u16 16) u31 31) u143 143),(R (R (R Z6600 u30 30) u64 64) u128 128),(R (R (R Z748 u16 16) u31 31) u143 143),(R (R (R Z748 u16 16) u31 31) u143 143)⟩,⟨Z2047,(R Z7806 u31 31),Z2047,Z2047⟩,(R u87 Z2828 87),Z4656⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4924,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1096,(R Z6984 u31 31),Z1096,Z1096⟩,(R u107 Z2270 107),(R u109 Z3145 109)⟩,⟨⟨Z300,(R Z5158 u78 78),Z300,Z300⟩,⟨(R u87 Z1231 87),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u87 Z1231 87),(R u87 Z1231 87)⟩,(R u49 Z2491 49),Z3545⟩,⟨⟨Z480,Z5441,Z480,Z480⟩,⟨Z1833,(R Z7539 u31 31),Z1833,Z1833⟩,(R u124 Z2669 124),(R Z4164 u78 78)⟩,⟨⟨(R (R Z827 u78 78) u96 96),(R Z6767 u16 16),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,(R u38 Z2064 38),(R (R Z2864 u64 64) u184 184),(R Z4733 u78 78)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4985,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1131,(R (R (R Z7144 u30 30) u64 64) u128 128),Z1131,Z1131⟩,(R (R u45 Z2312 45) u173 173),Z3211⟩,⟨⟨Z353,(R Z5186 u78 78),Z353,Z353⟩,⟨Z1315,(R (R Z7366 u16 16) u30 30),Z1315,Z1315⟩,(R u113 Z2519 113),Z3795⟩,⟨⟨(R u107 Z542 107),Z5504,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1881,(R (R (R Z7659 u30 30) u64 64) u128 128),Z1881,Z1881⟩,(R u113 Z2725 113),Z4204⟩,⟨⟨Z908,(R Z6809 u30 30),Z908,Z908⟩,(R Z2098 u102 102),(R u49 Z2902 49),(R Z4763 u78 78)⟩⟩,⟨⟨⟨Z191,(R Z5057 u78 78),Z191,Z191⟩,⟨(R u87 Z1175 87),(R Z7240 u31 31),(R u87 Z1175 87),(R u87 Z1175 87)⟩,(R u45 Z2332 45),Z3326⟩,⟨⟨Z385,Z5238,Z385,Z385⟩,⟨Z1353,(R (R Z7410 u64 64) u128 128),Z1353,Z1353⟩,(R u113 Z2552 113),(R Z3978 u78 78)⟩,⟨⟨(R u92 Z608 92),Z5855,(R u92 Z608 92),(R u92 Z608 92)⟩,⟨(R u38 Z1959 38),(R (R Z7729 u64 64) u128 128),(R u38 Z1959 38),(R u38 Z1959 38)⟩,(R Z2781 u102 102),Z4280⟩,⟨⟨Z992,(R (R Z6868 u64 64) u128 128),Z992,Z992⟩,Z2202,(R u124 Z2983 124),Z4807⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4831,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1001,(R Z6909 u31 31),Z1001,Z1001⟩,(R u43 Z2210 43),(R u124 Z2988 124)⟩,⟨⟨(R u1 Z200 1),(R Z5067 u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u87 Z1180 87),(R Z7267 u31 31),(R u87 Z1180 87),(R u87 Z1180 87)⟩,(R u45 (R u38 Z2337 38) 45),Z3359⟩,⟨⟨Z391,Z5245,Z391,Z391⟩,⟨(R u124 (R u92 Z1459 92) 124),(R Z7426 u31 31),(R u124 (R u92 Z1459 92) 124),(R u124 (R u92 Z1459 92) 124)⟩,(R u113 Z2557 113),Z3988⟩,⟨⟨(R u45 Z622 45),Z5864,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1996,(R (R Z7772 u30 30) u31 31),Z1996,Z1996⟩,Z2787,Z4436⟩⟩,⟨⟨⟨Z35,(R Z4905 u78 78),Z35,Z35⟩,⟨(R u92 Z1029 92),Z6942,(R u92 Z1029 92),(R u92 Z1029 92)⟩,(R u107 Z2239 107),(R (R u124 Z3099 124) u128 128)⟩,⟨⟨(R u38 Z265 38),(R Z5097 u78 78),(R u38 Z265 38),(R u38 Z265 38)⟩,⟨Z1201,(R Z7304 u16 16),Z1201,Z1201⟩,(R (R (R Z2458 u16 16) u64 64) u176 176),Z3496⟩,⟨⟨(R u65 Z440 65),Z5306,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1755,(R Z7466 u31 31),Z1755,Z1755⟩,Z2651,Z4116⟩,⟨⟨Z773,(R Z6722 u30 30),Z773,Z773⟩,⟨(R u38 Z2052 38),(R (R (R Z7817 u31 31) u64 64) u128 128),(R u38 Z2052 38),(R u38 Z2052 38)⟩,Z2841,Z4680⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4936,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1105,(R Z7005 u30 30),Z1105,Z1105⟩,(R u107 Z2275 107),(R (R (R Z3182 u30 30) u64 64) u190 190)⟩,⟨⟨Z328,(R Z5164 u78 78),Z328,Z328⟩,⟨Z1243,(R Z7338 u16 16),Z1243,Z1243⟩,(R u113 Z2507 113),Z3632⟩,⟨⟨Z505,Z5479,Z505,Z505⟩,⟨Z1856,(R (R Z7587 u64 64) u128 128),Z1856,Z1856⟩,Z2677,(R Z4176 u78 78)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z6779,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z2081,Z2873,Z4745⟩⟩,⟨⟨⟨Z160,Z5038,Z160,Z160⟩,⟨Z1137,(R (R Z7180 u16 16) u31 31),Z1137,Z1137⟩,(R u109 Z2317 109),(R Z3258 u128 128)⟩,⟨⟨Z363,Z5195,Z363,Z363⟩,⟨(R u92 Z1334 92),(R Z7379 u16 16),(R u92 Z1334 92),(R u92 Z1334 92)⟩,(R u49 Z2525 49),Z3823⟩,⟨⟨Z565,Z5642,Z565,Z565⟩,⟨Z1886,(R Z7665 u31 31),Z1886,Z1886⟩,(R u38 Z2746 38),Z4234⟩,⟨⟨Z930,Z6834,Z930,Z930⟩,(R u109 (R u107 Z2139 107) 109),Z2946,Z4771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4837,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1016,(R Z6919 u16 16),Z1016,Z1016⟩,(R u43 Z2216 43),Z2999⟩,⟨⟨(R u65 Z226 65),(R Z5072 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1184 87),(R (R Z7282 u64 64) u128 128),(R u87 Z1184 87),(R u87 Z1184 87)⟩,(R u109 Z2358 109),Z3378⟩,⟨⟨Z395,Z5281,Z395,Z395⟩,⟨Z1563,(R Z7435 u30 30),Z1563,Z1563⟩,(R u49 Z2588 49),Z4027⟩,⟨⟨(R u109 Z659 109),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z2023,(R (R (R Z7786 u30 30) u64 64) u128 128),Z2023,Z2023⟩,Z2816,Z4454⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4914 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u92 Z1033 92),Z6959,(R u92 Z1033 92),(R u92 Z1033 92)⟩,(R u43 Z2243 43),(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z285,(R Z5118 u78 78),Z285,Z285⟩,⟨(R u32 Z1218 32),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u32 Z1218 32),(R u32 Z1218 32)⟩,Z2479,Z3505⟩,⟨⟨Z459,Z5314,Z459,Z459⟩,⟨(R Z1780 u102 102),(R (R Z7488 u64 64) u128 128),(R Z1780 u102 102),(R Z1780 u102 102)⟩,(R u124 Z2659 124),(R Z4126 u78 78)⟩,⟨⟨Z808,(R (R Z6747 u64 64) u128 128),Z808,Z808⟩,⟨Z2057,(R (R Z7836 u64 64) u128 128),Z2057,Z2057⟩,Z2847,Z4703⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4957,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1114,(R (R Z7030 u64 64) u128 128),Z1114,Z1114⟩,(R u45 Z2300 45),Z3202⟩,⟨⟨(R u87 Z334 87),(R Z5177 u78 78),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u29 (R u27 Z1266 27) 29),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u29 (R u27 Z1266 27) 29),(R u29 (R u27 Z1266 27) 29)⟩,(R u113 Z2511 113),Z3639⟩,⟨⟨(R Z510 u78 78),Z5494,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1870,(R Z7601 u30 30),Z1870,Z1870⟩,(R u113 Z2708 113),(R Z4186 u78 78)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6788,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z2085,Z2882,(R Z4751 u78 78)⟩⟩,⟨⟨⟨Z172,Z5046,Z172,Z172⟩,⟨Z1141,(R Z7194 u31 31),Z1141,Z1141⟩,(R u109 Z2324 109),Z3263⟩,⟨⟨Z372,Z5213,Z372,Z372⟩,⟨(R u92 Z1344 92),(R Z7393 u16 16),(R u92 Z1344 92),(R u92 Z1344 92)⟩,(R u49 Z2529 49),Z3845⟩,⟨⟨(R (R (R Z591 u16 16) u28 28) u140 140),Z5649,(R (R (R Z591 u16 16) u28 28) u140 140),(R (R (R Z591 u16 16) u28 28) u140 140)⟩,⟨(R u45 (R u38 Z1892 38) 45),(R (R Z7687 u64 64) u128 128),(R u45 (R u38 Z1892 38) 45),(R u45 (R u38 Z1892 38) 45)⟩,(R u38 Z2751 38),Z4246⟩,⟨⟨Z934,(R Z6851 u30 30),Z934,Z934⟩,Z2168,Z2971,Z4783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4885,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u92 Z1020 92),(R Z6927 u16 16),(R u92 Z1020 92),(R u92 Z1020 92)⟩,(R (R u43 Z2225 43) u171 171),(R u124 (R u107 Z3031 107) 124)⟩,⟨⟨(R u65 Z239 65),(R Z5082 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1189 87),(R Z7293 u16 16),(R u87 Z1189 87),(R u87 Z1189 87)⟩,(R u45 (R u43 Z2394 43) 45),Z3388⟩,⟨⟨Z399,Z5293,Z399,Z399⟩,⟨(R u87 Z1618 87),(R Z7455 u30 30),(R u87 Z1618 87),(R u87 Z1618 87)⟩,(R u113 Z2605 113),(R Z4052 u78 78)⟩,⟨⟨(R (R (R Z695 u16 16) u30 30) u142 142),(R (R (R Z6597 u30 30) u64 64) u128 128),(R (R (R Z695 u16 16) u30 30) u142 142),(R (R (R Z695 u16 16) u30 30) u142 142)⟩,⟨Z2043,(R (R (R Z7796 u30 30) u64 64) u128 128),Z2043,Z2043⟩,Z2821,Z4596⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4919 u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u87 Z1071 87),(R Z6974 u31 31),(R u87 Z1071 87),(R u87 Z1071 87)⟩,(R u43 Z2249 43),(R u109 Z3137 109)⟩,⟨⟨(R (R Z297 u78 78) u102 102),(R Z5123 u78 78),(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨(R Z1224 u23 23),(R Z7327 u16 16),(R Z1224 u23 23),(R Z1224 u23 23)⟩,(R Z2485 u128 128),Z3521⟩,⟨⟨Z475,Z5325,Z475,Z475⟩,⟨(R u43 Z1802 43),(R (R Z7531 u30 30) u31 31),(R u43 Z1802 43),(R u43 Z1802 43)⟩,(R u124 Z2665 124),(R Z4154 u78 78)⟩,⟨⟨(R (R Z824 u78 78) u96 96),(R Z6764 u16 16),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨(R u38 Z2061 38),(R (R Z7851 u64 64) u128 128),(R u38 Z2061 38),(R u38 Z2061 38)⟩,Z2856,Z4716⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4962,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1126,(R Z7054 u16 16),Z1126,Z1126⟩,(R u45 Z2309 45),(R Z3207 u128 128)⟩,⟨⟨(R u87 Z343 87),(R Z5182 u78 78),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R Z1304 u91 91),(R (R (R Z7362 u16 16) u30 30) u31 31),(R Z1304 u91 91),(R Z1304 u91 91)⟩,(R u113 Z2515 113),Z3773⟩,⟨⟨(R u43 (R u27 Z522 27) 43),Z5499,(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨Z1877,(R Z7635 u31 31),Z1877,Z1877⟩,(R u113 Z2718 113),Z4196⟩,⟨⟨Z904,(R Z6797 u30 30),Z904,Z904⟩,Z2095,(R Z2890 u128 128),(R Z4759 u78 78)⟩⟩,⟨⟨⟨Z188,Z5052,Z188,Z188⟩,⟨Z1145,(R Z7230 u31 31),Z1145,Z1145⟩,(R u109 Z2328 109),Z3322⟩,⟨⟨Z381,Z5218,Z381,Z381⟩,⟨(R u92 Z1348 92),Z7399,(R u92 Z1348 92),(R u92 Z1348 92)⟩,(R u113 Z2549 113),Z3866⟩,⟨⟨(R u92 Z599 92),Z5843,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u38 Z1953 38),(R Z7707 u31 31),(R u38 Z1953 38),(R u38 Z1953 38)⟩,Z2771,Z4254⟩,⟨⟨(R Z986 u91 91),(R Z6861 u31 31),(R Z986 u91 91),(R Z986 u91 91)⟩,Z2195,(R u124 Z2976 124),Z4800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4896,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1025,Z6933,Z1025,Z1025⟩,(R u107 Z2229 107),(R u124 (R u92 Z3082 92) 124)⟩,⟨⟨Z258,(R Z5087 u78 78),Z258,Z258⟩,⟨(R u87 Z1194 87),(R (R Z7299 u16 16) u31 31),(R u87 Z1194 87),(R u87 Z1194 87)⟩,(R u109 (R u107 Z2420 107) 109),Z3488⟩,⟨⟨Z404,Z5301,Z404,Z404⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R (R Z7460 u30 30) u64 64) u128 128),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2617 113),Z4100⟩,⟨⟨(R (R (R Z749 u16 16) u31 31) u143 143),(R (R (R Z6626 u31 31) u64 64) u128 128),(R (R (R Z749 u16 16) u31 31) u143 143),(R (R (R Z749 u16 16) u31 31) u143 143)⟩,⟨Z2048,(R Z7810 u31 31),Z2048,Z2048⟩,(R u87 Z2831 87),Z4660⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4931,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1098,(R (R Z6991 u64 64) u128 128),Z1098,Z1098⟩,(R u124 (R u107 Z2271 107) 124),(R Z3153 u93 93)⟩,⟨⟨Z309,(R Z5159 u78 78),Z309,Z309⟩,⟨(R u87 Z1234 87),(R Z7332 u16 16),(R u87 Z1234 87),(R u87 Z1234 87)⟩,(R u49 Z2495 49),Z3546⟩,⟨⟨Z483,Z5442,Z483,Z483⟩,⟨Z1837,(R Z7542 u31 31),Z1837,Z1837⟩,(R u124 Z2671 124),(R Z4166 u78 78)⟩,⟨⟨(R Z828 u96 96),(R (R Z6771 u16 16) u31 31),(R Z828 u96 96),(R Z828 u96 96)⟩,(R u38 Z2065 38),Z2867,Z4734⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4986,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1132,(R (R (R Z7151 u31 31) u64 64) u128 128),Z1132,Z1132⟩,(R u109 Z2313 109),(R (R (R Z3234 u31 31) u64 64) u191 191)⟩,⟨⟨Z354,(R Z5188 u78 78),Z354,Z354⟩,⟨Z1316,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),Z1316,Z1316⟩,(R u113 Z2520 113),Z3799⟩,⟨⟨(R u107 Z545 107),Z5505,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1882,(R Z7660 u31 31),Z1882,Z1882⟩,(R u113 Z2726 113),Z4220⟩,⟨⟨Z921,(R Z6821 u31 31),Z921,Z921⟩,(R Z2099 u102 102),(R u113 Z2928 113),(R Z4764 u78 78)⟩⟩,⟨⟨⟨Z192,(R Z5058 u78 78),Z192,Z192⟩,⟨(R u87 Z1176 87),(R (R Z7247 u64 64) u128 128),(R u87 Z1176 87),(R u87 Z1176 87)⟩,(R u45 Z2333 45),Z3351⟩,⟨⟨Z386,Z5240,Z386,Z386⟩,⟨(R (R (R (R u27 Z1383 27) u28 28) u31 31) u155 155),Z7411,(R (R (R (R u27 Z1383 27) u28 28) u31 31) u155 155),(R (R (R (R u27 Z1383 27) u28 28) u31 31) u155 155)⟩,(R u113 Z2553 113),(R Z3979 u78 78)⟩,⟨⟨(R u92 Z610 92),Z5856,(R u92 Z610 92),(R u92 Z610 92)⟩,⟨(R u38 Z1962 38),(R (R Z7732 u64 64) u128 128),(R u38 Z1962 38),(R u38 Z1962 38)⟩,(R Z2783 u102 102),Z4350⟩,⟨⟨Z993,(R (R Z6873 u64 64) u128 128),Z993,Z993⟩,Z2203,(R u124 Z2984 124),Z4808⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4832,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1002,(R (R Z6916 u64 64) u128 128),Z1002,Z1002⟩,(R u43 Z2212 43),Z2989⟩,⟨⟨(R u1 Z206 1),(R Z5068 u78 78),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1181 87),(R Z7270 u31 31),(R u87 Z1181 87),(R u87 Z1181 87)⟩,(R u45 (R u38 Z2338 38) 45),Z3372⟩,⟨⟨Z392,Z5246,Z392,Z392⟩,⟨(R (R u92 (R Z1460 u91 91) 92) u96 96),Z7429,(R (R u92 (R Z1460 u91 91) 92) u96 96),(R (R u92 (R Z1460 u91 91) 92) u96 96)⟩,(R u113 Z2558 113),Z4000⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5865,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z2006,(R (R (R (R Z7775 u30 30) u31 31) u64 64) u128 128),Z2006,Z2006⟩,Z2795,Z4442⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4906 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u92 Z1030 92),(R (R Z6945 u64 64) u128 128),(R u92 Z1030 92),(R u92 Z1030 92)⟩,(R u107 Z2240 107),Z3105⟩,⟨⟨(R u38 Z267 38),(R Z5098 u78 78),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u32 Z1212 32),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u32 Z1212 32),(R u32 Z1212 32)⟩,(R (R (R Z2459 u16 16) u64 64) u176 176),Z3498⟩,⟨⟨(R u65 Z446 65),Z5308,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1771,(R (R (R Z7467 u31 31) u64 64) u128 128),Z1771,Z1771⟩,(R Z2652 u60 60),Z4120⟩,⟨⟨Z774,(R Z6723 u31 31),Z774,Z774⟩,⟨(R u38 Z2053 38),Z7819,(R u38 Z2053 38),(R u38 Z2053 38)⟩,Z2843,Z4688⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4937,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1107,(R (R (R Z7008 u30 30) u64 64) u128 128),Z1107,Z1107⟩,(R u124 (R u107 Z2276 107) 124),(R (R (R Z3184 u30 30) u64 64) u190 190)⟩,⟨⟨(R u87 Z329 87),(R Z5173 u78 78),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1246,(R Z7339 u16 16),Z1246,Z1246⟩,(R u113 Z2508 113),Z3633⟩,⟨⟨(R Z506 u78 78),Z5480,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1859 u164 164),(R (R Z7597 u30 30) u31 31),(R Z1859 u164 164),(R Z1859 u164 164)⟩,(R u49 Z2682 49),(R Z4182 u78 78)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z6781,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z2082,Z2876,Z4747⟩⟩,⟨⟨⟨Z161,Z5040,Z161,Z161⟩,⟨Z1138,(R Z7181 u16 16),Z1138,Z1138⟩,(R u109 Z2320 109),(R Z3260 u128 128)⟩,⟨⟨Z365,Z5202,Z365,Z365⟩,⟨(R u92 Z1335 92),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u92 Z1335 92),(R u92 Z1335 92)⟩,(R u49 Z2526 49),Z3825⟩,⟨⟨(R (R (R Z586 u16 16) u28 28) u140 140),Z5643,(R (R (R Z586 u16 16) u28 28) u140 140),(R (R (R Z586 u16 16) u28 28) u140 140)⟩,⟨Z1887,(R (R (R Z7666 u31 31) u64 64) u128 128),Z1887,Z1887⟩,(R u38 Z2748 38),Z4236⟩,⟨⟨Z931,Z6835,Z931,Z931⟩,(R u109 (R u107 Z2140 107) 109),Z2965,Z4778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4871,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u92 Z1017 92),(R Z6920 u16 16),(R u92 Z1017 92),(R u92 Z1017 92)⟩,(R u43 Z2222 43),(R u43 (R u27 Z3018 27) 43)⟩,⟨⟨(R u65 Z227 65),(R Z5073 u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1186 87),(R (R Z7286 u64 64) u128 128),(R u87 Z1186 87),(R u87 Z1186 87)⟩,(R u109 Z2361 109),Z3382⟩,⟨⟨Z396,Z5283,Z396,Z396⟩,⟨(R (R (R Z1566 u78 78) u93 93) u96 96),(R Z7436 u31 31),(R (R (R Z1566 u78 78) u93 93) u96 96),(R (R (R Z1566 u78 78) u93 93) u96 96)⟩,(R u113 Z2602 113),Z4032⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R Z6346 u64 64) u128 128),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z2029,(R (R (R Z7790 u30 30) u64 64) u128 128),Z2029,Z2029⟩,(R u87 Z2817 87),Z4456⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4915 u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1034,(R Z6962 u30 30),Z1034,Z1034⟩,(R u43 Z2244 43),(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨(R Z294 u78 78),(R Z5120 u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u32 Z1219 32),(R Z7320 u16 16),(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R Z2482 u128 128),Z3506⟩,⟨⟨Z460,Z5321,Z460,Z460⟩,⟨(R Z1782 u102 102),Z7507,(R Z1782 u102 102),(R Z1782 u102 102)⟩,Z2660,(R Z4128 u78 78)⟩,⟨⟨Z810,Z6750,Z810,Z810⟩,⟨Z2058,(R (R Z7839 u64 64) u128 128),Z2058,Z2058⟩,Z2850,Z4704⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4959,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1122,(R (R Z7035 u64 64) u128 128),Z1122,Z1122⟩,(R u45 Z2301 45),Z3204⟩,⟨⟨Z335,(R Z5178 u78 78),Z335,Z335⟩,⟨(R u29 (R u27 Z1267 27) 29),(R (R Z7344 u16 16) u30 30),(R u29 (R u27 Z1267 27) 29),(R u29 (R u27 Z1267 27) 29)⟩,(R u113 Z2512 113),Z3641⟩,⟨⟨(R Z511 u78 78),Z5495,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1873,(R (R (R Z7604 u30 30) u64 64) u128 128),Z1873,Z1873⟩,(R u113 Z2712 113),(R Z4188 u78 78)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z6792 u64 64) u128 128),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z2092,Z2885,(R Z4752 u78 78)⟩⟩,⟨⟨⟨Z178,Z5047,Z178,Z178⟩,⟨Z1142,(R (R Z7201 u64 64) u128 128),Z1142,Z1142⟩,(R u109 Z2325 109),Z3317⟩,⟨⟨(R (R Z377 u16 16) u136 136),Z5215,(R (R Z377 u16 16) u136 136),(R (R Z377 u16 16) u136 136)⟩,⟨(R u92 Z1345 92),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u92 Z1345 92),(R u92 Z1345 92)⟩,(R u49 Z2530 49),Z3847⟩,⟨⟨Z592,Z5797,Z592,Z592⟩,⟨(R u109 Z1930 109),(R (R Z7697 u30 30) u31 31),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u38 Z2754 38),Z4248⟩,⟨⟨Z936,(R (R (R Z6855 u30 30) u64 64) u128 128),Z936,Z936⟩,Z2175,(R Z2972 u60 60),Z4784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4892,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1021,(R Z6928 u16 16),Z1021,Z1021⟩,(R u107 Z2226 107),(R u124 (R u107 Z3033 107) 124)⟩,⟨⟨Z247,(R Z5083 u78 78),Z247,Z247⟩,⟨(R u87 Z1190 87),(R Z7294 u16 16),(R u87 Z1190 87),(R u87 Z1190 87)⟩,(R u45 (R u43 Z2395 43) 45),Z3390⟩,⟨⟨Z400,Z5296,Z400,Z400⟩,⟨(R (R (R Z1621 u91 91) u93 93) u96 96),(R Z7456 u30 30),(R (R (R Z1621 u91 91) u93 93) u96 96),(R (R (R Z1621 u91 91) u93 93) u96 96)⟩,(R u113 Z2613 113),Z4056⟩,⟨⟨Z724,(R (R (R Z6598 u30 30) u64 64) u128 128),Z724,Z724⟩,⟨Z2044,(R Z7801 u31 31),Z2044,Z2044⟩,(R u87 Z2822 87),Z4620⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4920 u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1093 u93 93),Z6978,(R Z1093 u93 93),(R Z1093 u93 93)⟩,(R u43 Z2251 43),(R u109 Z3139 109)⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R Z5125 u78 78),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R u87 Z1228 87),(R Z7328 u16 16),(R u87 Z1228 87),(R u87 Z1228 87)⟩,(R Z2486 u128 128),Z3524⟩,⟨⟨Z477,Z5326,Z477,Z477⟩,⟨(R u107 Z1815 107),(R Z7534 u30 30),(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2666,(R Z4156 u78 78)⟩,⟨⟨(R Z825 u78 78),(R Z6765 u16 16),(R Z825 u78 78),(R Z825 u78 78)⟩,(R u38 Z2062 38),Z2859,Z4720⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4964,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1127,(R Z7056 u16 16),Z1127,Z1127⟩,(R u45 Z2310 45),(R Z3208 u128 128)⟩,⟨⟨(R u87 Z346 87),(R Z5183 u78 78),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R (R Z1306 u91 91) u93 93),(R (R Z7363 u16 16) u30 30),(R (R Z1306 u91 91) u93 93),(R (R Z1306 u91 91) u93 93)⟩,(R u113 Z2516 113),Z3793⟩,⟨⟨(R u43 (R u27 Z531 27) 43),Z5501,(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨Z1879,(R (R Z7642 u64 64) u128 128),Z1879,Z1879⟩,(R u113 Z2719 113),Z4202⟩,⟨⟨Z906,Z6801,Z906,Z906⟩,(R Z2096 u102 102),(R Z2891 u128 128),(R Z4761 u78 78)⟩⟩,⟨⟨⟨Z189,Z5053,Z189,Z189⟩,⟨Z1146,(R (R Z7237 u64 64) u128 128),Z1146,Z1146⟩,(R u45 Z2330 45),Z3324⟩,⟨⟨Z382,Z5220,Z382,Z382⟩,⟨Z1350,(R Z7402 u30 30),Z1350,Z1350⟩,(R u113 Z2550 113),Z3868⟩,⟨⟨(R u92 Z603 92),Z5845,(R u92 Z603 92),(R u92 Z603 92)⟩,⟨(R u38 Z1955 38),(R Z7710 u31 31),(R u38 Z1955 38),(R u38 Z1955 38)⟩,Z2775,Z4256⟩,⟨⟨Z989,(R (R (R Z6862 u31 31) u64 64) u128 128),Z989,Z989⟩,Z2199,Z2978,Z4804⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4897,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u92 Z1026 92),Z6934,(R u92 Z1026 92),(R u92 Z1026 92)⟩,(R u107 Z2230 107),(R u124 (R u92 Z3087 92) 124)⟩,⟨⟨Z261,(R Z5093 u78 78),Z261,Z261⟩,⟨(R u87 Z1195 87),(R Z7300 u16 16),(R u87 Z1195 87),(R u87 Z1195 87)⟩,(R u109 (R u107 Z2421 107) 109),Z3489⟩,⟨⟨Z405,Z5302,Z405,Z405⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7461 u31 31),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,Z2628,Z4104⟩,⟨⟨Z756,(R (R (R Z6628 u31 31) u64 64) u128 128),Z756,Z756⟩,⟨Z2049,(R (R (R Z7811 u31 31) u64 64) u128 128),Z2049,Z2049⟩,(R u87 Z2833 87),Z4668⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4932,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1099,(R (R Z7001 u30 30) u31 31),Z1099,Z1099⟩,(R u107 Z2272 107),Z3158⟩,⟨⟨(R Z321 u23 23),(R Z5160 u78 78),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u87 Z1237 87),(R (R Z7334 u16 16) u30 30),(R u87 Z1237 87),(R u87 Z1237 87)⟩,(R u49 Z2496 49),Z3547⟩,⟨⟨Z484,Z5475,Z484,Z484⟩,⟨Z1849,(R (R (R Z7545 u31 31) u64 64) u128 128),Z1849,Z1849⟩,(R u124 Z2672 124),(R Z4168 u78 78)⟩,⟨⟨(R (R Z829 u78 78) u96 96),(R Z6772 u16 16),(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,Z2068,Z2869,Z4735⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4987,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1133,(R Z7175 u16 16),Z1133,Z1133⟩,(R u109 Z2314 109),(R (R (R Z3235 u31 31) u64 64) u191 191)⟩,⟨⟨Z356,(R Z5189 u78 78),Z356,Z356⟩,⟨Z1317,(R (R Z7371 u16 16) u31 31),Z1317,Z1317⟩,(R u113 Z2521 113),Z3800⟩,⟨⟨(R u107 Z551 107),Z5634,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1883,(R Z7662 u31 31),Z1883,Z1883⟩,Z2731,Z4228⟩,⟨⟨Z922,Z6824,Z922,Z922⟩,(R Z2101 u102 102),(R u113 Z2934 113),(R Z4766 u78 78)⟩⟩,⟨⟨⟨Z193,(R Z5060 u78 78),Z193,Z193⟩,⟨(R u87 Z1177 87),(R Z7263 u30 30),(R u87 Z1177 87),(R u87 Z1177 87)⟩,(R u45 (R u38 Z2334 38) 45),Z3352⟩,⟨⟨Z388,Z5241,Z388,Z388⟩,⟨(R (R (R (R u27 Z1385 27) u28 28) u31 31) u155 155),(R Z7414 u30 30),(R (R (R (R u27 Z1385 27) u28 28) u31 31) u155 155),(R (R (R (R u27 Z1385 27) u28 28) u31 31) u155 155)⟩,(R u113 Z2554 113),(R Z3980 u78 78)⟩,⟨⟨(R u92 Z611 92),Z5858,(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R (R u38 Z1964 38) u166 166),(R (R Z7769 u30 30) u31 31),(R (R u38 Z1964 38) u166 166),(R (R u38 Z1964 38) u166 166)⟩,(R Z2784 u102 102),Z4352⟩,⟨⟨Z995,Z6879,Z995,Z995⟩,Z2204,(R u124 Z2985 124),Z4809⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19746 ok19746)
