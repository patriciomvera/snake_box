import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s25484 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195235) (lf 57349) (lf 57349)) (node (lf 128655344107691) (lf 1966192) (lf 128655344107691) (lf 128655344107691)) (node (lf 131405532684431) (lf 104463537258516) (lf 131405532684431) (lf 131405532684431)) (lf 140203907735787)) (node (node (lf 2885902347) (lf 9371720687753653223440) (lf 2885902347) (lf 2885902347)) (node (lf 132504104607889) (lf 131953878499386) (lf 132504104607889) (lf 132504104607889)) (node (lf 9076798002143725928598) (lf 1044938479052324906) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 17114800375)) (node (node (lf 6493974569610265067656) (lf 113260301500446) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 138551351550124) (lf 9371864826031473524794) (lf 138551351550124) (lf 138551351550124)) (lf 1827023) (lf 1148555359906676926)) (node (node (lf 105563922088080) (lf 7084387486198430908456) (lf 105563922088080) (lf 105563922088080)) (node (lf 13893165191) (lf 6125057697579801018376) (lf 13893165191) (lf 13893165191)) (lf 108807751488355205487820840) (lf 3244337))) (node (node (node (lf 2483134469) (lf 3375473) (lf 2483134469) (lf 2483134469)) (node (lf 97318390292645) (lf 116560715481146) (lf 97318390292645) (lf 97318390292645)) (node (lf 15101173905) (lf 792724804620124198) (lf 15101173905) (lf 15101173905)) (lf 1657386792662138928)) (node (node (lf 5167521805) (lf 123154966773776) (lf 5167521805) (lf 5167521805)) (node (lf 1499191) (lf 138551887888456) (lf 1499191) (lf 1499191)) (node (lf 16711950553) (lf 12752224318) (lf 16711950553) (lf 16711950553)) (lf 16712114409)) (node (node (lf 188435) (lf 138549069316126) (lf 188435) (lf 188435)) (node (lf 140200686117051) (lf 9372081006510169096264) (lf 140200686117051) (lf 140200686117051)) (lf 1990887) (lf 3227913)) (node (node (lf 1324087979945549830) (lf 102266124582956) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 128107668906181) (lf 747685508469276684) (lf 128107668906181) (lf 128107668906181)) (lf 8855486620552901755048) (lf 3440961))) (node (node (node (lf 1006706695) (lf 3219847) (lf 1006706695) (lf 1006706695)) (node (lf 130303739076749) (lf 123158993305676) (lf 130303739076749) (lf 130303739076749)) (node (lf 1744981) (lf 1062946279820984368) (lf 1744981) (lf 1744981)) (lf 16846315699)) (node (node (lf 9961593089371192508422) (lf 9371783738148436525072) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 16711688375) (lf 131956428636256) (lf 16711688375) (lf 16711688375)) (lf 1810587) (lf 17114816755)) (node (node (lf 1269787) (lf 9371846796239801221150) (lf 1269787) (lf 1269787)) (node (lf 175926223028272) (lf 122606956314666) (lf 175926223028272) (lf 175926223028272)) (lf 15638241445) (lf 3473689)) (node (node (lf 26940786647049) (lf 139649520484396) (lf 26940786647049) (lf 26940786647049)) (node (lf 42336231399437) (lf 846770197829599244) (lf 42336231399437) (lf 42336231399437)) (lf 15772246187) (lf 3342667))) (node (node (node (lf 4899020807) (lf 86871082516496) (lf 4899020807) (lf 4899020807)) (node (lf 62126769446929) (lf 102266795671606) (lf 62126769446929) (lf 62126769446929)) (node (lf 778263) (lf 8707628904894762926116) (lf 778263) (lf 778263)) (lf 139104933028053)) (node (node (lf 79724190736521) (lf 94568603549726) (lf 79724190736521) (lf 79724190736521)) (node (lf 105015911276715) (lf 9371846809433940754486) (lf 105015911276715) (lf 105015911276715)) (lf 8389369941) (lf 139104127525053)) (node (node (lf 156136825323532) (lf 109962437656616) (lf 156136825323532) (lf 156136825323532)) (node (lf 117111747322053) (lf 1540179) (lf 117111747322053) (lf 117111747322053)) (lf 15638257863) (lf 3195173)) (node (node (lf 128104984289445) (lf 9150512896649229615148) (lf 128104984289445) (lf 128104984289445)) (node (lf 121509793800333) (lf 10738581518) (lf 121509793800333) (lf 121509793800333)) (lf 139104396091597) (lf 3539285)))) (node (node (node (node (lf 1106053) (lf 3178857) (lf 1106053) (lf 1106053)) (node (lf 1417261) (lf 102266795671606) (lf 1417261) (lf 1417261)) (node (lf 16174932173) (lf 130851816718356) (lf 16174932173) (lf 16174932173)) (lf 9372026984762366017742)) (node (node (lf 11476770955) (lf 105562780467216) (lf 11476770955) (lf 11476770955)) (node (lf 1080969475564830864) (lf 112163071557696) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 8120901717) (lf 1044938479454978096) (lf 8120901717) (lf 8120901717)) (lf 16577880247)) (node (node (lf 12013707411) (lf 136350046027806) (lf 12013707411) (lf 12013707411)) (node (lf 69823350956091) (lf 9298167921729048674362) (lf 69823350956091) (lf 69823350956091)) (lf 1585320401457348696) (lf 3187075)) (node (node (lf 1315075283132653572) (lf 8855301938875533361192) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 57729259986953) (lf 6494001586253917896712) (lf 57729259986953) (lf 57729259986953)) (lf 136904835915977) (lf 3227955))) (node (node (node (lf 4630814725) (lf 3506545) (lf 4630814725) (lf 4630814725)) (node (lf 103915460059301) (lf 138550948364346) (lf 103915460059301) (lf 103915460059301)) (node (lf 16174882961) (lf 792727003643379754) (lf 16174882961) (lf 16174882961)) (lf 16175194345)) (node (node (lf 95117487743115) (lf 139647641436176) (lf 95117487743115) (lf 95117487743115)) (node (lf 11437512784544503578646) (lf 131955086458956) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 761883) (lf 15973449838) (lf 761883) (lf 761883)) (lf 2056315)) (node (node (lf 3691241495) (lf 7527091324072197799966) (lf 3691241495) (lf 3691241495)) (node (lf 105015911309471) (lf 9372026976508780085344) (lf 105015911309471) (lf 105015911309471)) (lf 7315726437) (lf 3244301)) (node (node (lf 100066833784966) (lf 131952938975276) (lf 100066833784966) (lf 100066833784966)) (node (lf 15638012041) (lf 855771899526365196) (lf 15638012041) (lf 15638012041)) (lf 7449976939) (lf 3547567))) (node (node (node (lf 2617434119) (lf 3441021) (lf 2617434119) (lf 2617434119)) (node (lf 8707709976289488486540) (lf 123159127523406) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 134705007206597) (lf 107764757299268) (lf 134705007206597) (lf 134705007206597)) (lf 68727329415253)) (node (node (lf 927820697673220230) (lf 8855301925681393827856) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 136352328237224) (lf 136355548954736) (lf 136352328237224) (lf 136352328237224)) (lf 1728715) (lf 16846250171)) (node (node (lf 483355) (lf 8265096195010743402526) (lf 483355) (lf 483355)) (node (lf 12953575585) (lf 129757338665068) (lf 12953575585) (lf 12953575585)) (lf 16443547845) (lf 3391773)) (node (node (lf 97318121824421) (lf 7600878308063751618604) (lf 97318121824421) (lf 97318121824421)) (node (lf 12249052438445024641036) (lf 8707655913298387664908) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 68727060930637) (lf 3457357))) (node (node (node (lf 4899282953) (lf 7084306408210998558736) (lf 4899282953) (lf 4899282953)) (node (lf 11216124835161333661712) (lf 116560447045686) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 103367511432038938879508502) (lf 96768029491236) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 1135043461982863572)) (node (node (lf 9731956873) (lf 7379472335485979164702) (lf 9731956873) (lf 9731956873)) (node (lf 9224227824150620029098) (lf 9371954895824997842998) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1024093) (lf 1139548160517701820)) (node (node (lf 105014166282395) (lf 138549740404776) (lf 105014166282395) (lf 105014166282395)) (node (lf 117111747289221) (lf 15571083368) (lf 117111747289221) (lf 117111747289221)) (lf 16040911015) (lf 3162407)) (node (node (lf 11879653513) (lf 9150593961442522431532) (lf 11879653513) (lf 11879653513)) (node (lf 1695823) (lf 765699907515662356) (lf 1695823) (lf 1695823)) (lf 9298240007368016167116) (lf 3539287)))) (node (node (node (node (lf 1204359) (lf 3342697) (lf 1204359) (lf 1204359)) (node (lf 24741897609229) (lf 116560447045686) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893181585) (lf 792723705108496420) (lf 13893181585) (lf 13893181585)) (lf 1144046262788341966)) (node (node (lf 11476885643) (lf 138548129792016) (lf 11476885643) (lf 11476885643)) (node (lf 1378164161762451474) (lf 131954281152576) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 794713) (lf 8707718983484380266544) (lf 794713) (lf 794713)) (lf 2039929)) (node (node (lf 172037) (lf 102265185058846) (lf 172037) (lf 172037)) (node (lf 34638576148511) (lf 9372080998813587701818) (lf 34638576148511) (lf 34638576148511)) (lf 1013431976714764448) (lf 3285391)) (node (node (lf 125905692598437) (lf 8265042157312772997160) (lf 125905692598437) (lf 125905692598437)) (node (lf 12101460469257547055112) (lf 96766150443016) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 136904835899561) (lf 3359035))) (node (node (node (lf 13221568645) (lf 3375481) (lf 13221568645) (lf 13221568645)) (node (lf 130304812884139) (lf 116561118134336) (lf 130304812884139) (lf 130304812884139)) (node (lf 1080987069697327248) (lf 1044928582776586282) (lf 1080987069697327248) (lf 1080987069697327248)) (lf 132507057856689)) (node (node (lf 918813498284261508) (lf 7600878292670588829712) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12282388647) (lf 123159127523406) (lf 12282388647) (lf 12282388647)) (node (lf 1007691) (lf 130857453863016) (lf 1007691) (lf 1007691)) (lf 8389615675)) (node (node (lf 12282224791) (lf 9150404802561591132190) (lf 12282224791) (lf 12282224791)) (node (lf 864796144299327646) (lf 103363220496392) (lf 864796144299327646) (lf 864796144299327646)) (lf 7852630117) (lf 3408145)) (node (node (lf 126456052375686) (lf 100067101294636) (lf 126456052375686) (lf 126456052375686)) (node (lf 5302214667) (lf 10738565132) (lf 5302214667) (lf 5302214667)) (lf 16040960235) (lf 3293509))) (node (node (node (lf 11208302727) (lf 3359103) (lf 11208302727) (lf 11208302727)) (node (lf 26941055115281) (lf 138552693194836) (lf 26941055115281) (lf 26941055115281)) (node (lf 9002984002601856041108) (lf 15570567272) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 68727329300565)) (node (node (lf 9346855575561) (lf 9371864802941729341456) (lf 9346855575561) (lf 9346855575561)) (node (lf 34638576115755) (lf 139654889193596) (lf 34638576115755) (lf 34638576115755)) (lf 2056347) (lf 1711436586065756268)) (node (node (lf 12550660251) (lf 9298239963929923944478) (lf 12550660251) (lf 12550660251)) (node (lf 12953460897) (lf 14966620196) (lf 12953460897) (lf 12953460897)) (lf 7449944167) (lf 3522845)) (node (node (lf 11879653543) (lf 9150422824656682041388) (lf 11879653543) (lf 11879653543)) (node (lf 15906480331) (lf 1062952875548573708) (lf 15906480331) (lf 15906480331)) (lf 110016824881924623630630988) (lf 3440975))) (node (node (node (lf 900799099506311300) (lf 94567664025616) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 97318390276241) (lf 138550679928886) (lf 97318390276241) (lf 97318390276241)) (node (lf 2023641) (lf 127554355527716) (lf 2023641) (lf 2023641)) (lf 2023543)) (node (node (lf 88520417976457) (lf 9150359766565317345310) (lf 88520417976457) (lf 88520417976457)) (node (lf 9224227823600260169882) (lf 8265042167208377647162) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 14832804045) (lf 14093884496544902529118)) (node (node (lf 8191210140627843104918) (lf 112161460944936) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1026937276696404100) (lf 720654014831771656) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 1908841) (lf 3326247)) (node (node (lf 8560081976655523119240) (lf 1490998) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 12322920488879339945998) (lf 1062937482922655764) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 9298240007367613317292) (lf 3375457)))) (node (node (node (node (lf 1409359877) (lf 3309933) (lf 1409359877) (lf 1409359877)) (node (lf 59926672416805) (lf 139650191573046) (lf 59926672416805) (lf 59926672416805)) (node (lf 15101173961) (lf 1062939682751217700) (lf 15101173961) (lf 15101173961)) (lf 62129856946225)) (node (node (lf 3020005387) (lf 105562780467216) (lf 3020005387) (lf 3020005387)) (node (lf 102266796662930) (lf 116561655005256) (lf 102266796662930) (lf 102266796662930)) (node (lf 15101272277) (lf 130853695766576) (lf 15101272277) (lf 15101272277)) (lf 1693419988264484952)) (node (node (lf 116558232961156) (lf 116558836432926) (lf 116558232961156) (lf 116558232961156)) (node (lf 11732417495893935570974) (lf 8265060189303468556360) (lf 11732417495893935570974) (lf 11732417495893935570974)) (lf 1892581) (lf 3514795)) (node (node (lf 1026915284316102788) (lf 8855446054063609479208) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 128106595147973) (lf 720657313635139596) (lf 128106595147973) (lf 128106595147973)) (lf 132506789159081) (lf 3326271))) (node (node (node (lf 11074183301) (lf 3473785) (lf 11074183301) (lf 11074183301)) (node (lf 103915728511117) (lf 138551887888456) (lf 103915728511117) (lf 103915728511117)) (node (lf 942163) (lf 103365905481776) (lf 942163) (lf 942163)) (lf 7852679219)) (node (node (lf 918828891648401540) (lf 7527109330774125920272) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12282290327) (lf 123159530176596) (lf 12282290327) (lf 12282290327)) (lf 1827037) (lf 17114833147)) (node (node (lf 153937533648916) (lf 9371783745845017919518) (lf 153937533648916) (lf 153937533648916)) (node (lf 1144019321196298398) (lf 103363623149582) (lf 1144019321196298398) (lf 1144019321196298398)) (lf 6778560549) (lf 3522833)) (node (node (lf 57727112241189) (lf 123156845821996) (lf 57727112241189) (lf 57727112241189)) (node (lf 13758980235) (lf 8707601870102859120652) (lf 13758980235) (lf 13758980235)) (lf 16846282987) (lf 3375433))) (node (node (node (lf 13356032135) (lf 3473791) (lf 13356032135) (lf 13356032135)) (node (lf 62125695672337) (lf 139653010145376) (lf 62125695672337) (lf 62125695672337)) (node (lf 729111) (lf 846768000416923684) (lf 729111) (lf 729111)) (lf 139104933028083)) (node (node (lf 1224988445433233416) (lf 92369580261406) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 105016045559987) (lf 9371783759039157452854) (lf 105016045559987) (lf 105016045559987)) (lf 6510321741) (lf 139105067245805)) (node (node (lf 156132396138508) (lf 1376296) (lf 156132396138508) (lf 156132396138508)) (node (lf 46734412128261) (lf 103365904850992) (lf 46734412128261) (lf 46734412128261)) (lf 7986798631) (lf 3473695)) (node (node (lf 15637749927) (lf 8265060173910305767468) (lf 15637749927) (lf 15637749927)) (node (lf 15906480325) (lf 134149814779916) (lf 15906480325) (lf 15906480325)) (lf 139104396091627) (lf 3391829))) (node (node (node (lf 900812294115631236) (lf 8264916043329066860560) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 132503030833297) (lf 112162668904506) (lf 132503030833297) (lf 132503030833297)) (node (lf 1728663) (lf 8560081975002093977638) (lf 1728663) (lf 1728663)) (lf 7986896951)) (node (node (lf 11879456909) (lf 100066161770526) (lf 11879456909) (lf 11879456909)) (node (lf 139101174472877) (lf 7600977394952135344186) (lf 139101174472877) (lf 139101174472877)) (lf 778319) (lf 115457101795695841518534718)) (node (node (lf 106113677910161) (lf 136350717116456) (lf 106113677910161) (lf 106113677910161)) (node (lf 13893181639) (lf 765699906710355976) (lf 13893181639) (lf 13893181639)) (lf 66528037642313) (lf 3326251)) (node (node (lf 1342130966025822218) (lf 1671244) (lf 1342130966025822218) (lf 1342130966025822218)) (node (lf 16040714383) (lf 8781442893991406600212) (lf 16040714383) (lf 16040714383)) (lf 69826438324303) (lf 3490145))))) (node (node (node (node (node (lf 90117) (lf 3228003) (lf 90117) (lf 90117)) (node (lf 128654404575370) (lf 2031736) (lf 128654404575370) (lf 128654404575370)) (node (lf 8781650092016033906830) (lf 107762072190996) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 140203907735783)) (node (node (lf 5033517067) (lf 1179664) (lf 5033517067) (lf 5033517067)) (node (lf 864788446778294416) (lf 136351925076026) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1777753) (lf 1062952877561839658) (lf 1777753) (lf 1777753)) (lf 16712130791)) (node (node (lf 3422724115) (lf 116558836432926) (lf 3422724115) (lf 3422724115)) (node (lf 1564735) (lf 9298086856935755857978) (lf 1564735) (lf 1564735)) (lf 2089183) (lf 1148553160883421374)) (node (node (lf 123156108132496) (lf 8264979106917989695528) (lf 123156108132496) (lf 123156108132496)) (node (lf 1035941177416278150) (lf 6493992579054663139336) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 108807456308923179341512744) (lf 3309873))) (node (node (node (lf 4630618117) (lf 3408241) (lf 4630618117) (lf 4630618117)) (node (lf 103915728511147) (lf 123157785346106) (lf 103915728511147) (lf 103915728511147)) (node (lf 16174915729) (lf 103365234393126) (lf 16174915729) (lf 16174915729)) (lf 132507192107241)) (node (node (lf 42334217707533) (lf 131951059927056) (lf 42334217707533) (lf 42334217707533)) (node (lf 34638307680295) (lf 139651399532616) (lf 34638307680295) (lf 34638307680295)) (node (lf 16711885001) (lf 13154877508) (lf 16711885001) (lf 16711885001)) (lf 16712114393)) (node (node (lf 253975) (lf 139648580960286) (lf 253975) (lf 253975)) (node (lf 106115691372703) (lf 9371873843126332932172) (lf 106115691372703) (lf 106115691372703)) (lf 1990891) (lf 3293449)) (node (node (lf 1324114369164148775) (lf 105564659515436) (lf 1324114369164148775) (lf 1324114369164148775)) (node (lf 128106595131529) (lf 765699906978791436) (lf 128106595131529) (lf 128106595131529)) (lf 9150634525732254580904) (lf 3473729))) (node (node (node (lf 2617319431) (lf 3375485) (lf 2617319431) (lf 2617319431)) (node (lf 6936768500368374268044) (lf 138552156323916) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 64327135043605) (lf 11812470832) (lf 64327135043605) (lf 64327135043605)) (lf 9224480056519836713138)) (node (node (lf 87420906365067) (lf 7379562399781945344016) (lf 87420906365067) (lf 87420906365067)) (node (lf 16711606441) (lf 136354475212896) (lf 16711606441) (lf 16711606441)) (lf 1827019) (lf 17114816747)) (node (node (lf 253979) (lf 7822338308443889827870) (lf 253979) (lf 253979)) (node (lf 175926223028272) (lf 116010289201200) (lf 175926223028272) (lf 175926223028272)) (lf 16443613413) (lf 3490073)) (node (node (lf 57727649128485) (lf 6863008545114027376684) (lf 57727649128485) (lf 57727649128485)) (node (lf 59928551710733) (lf 8707628891700623392780) (lf 59928551710733) (lf 59928551710733)) (lf 1941613) (lf 3375437))) (node (node (node (lf 1140924421) (lf 7379409277394614468624) (lf 1140924421) (lf 1140924421)) (node (lf 11215908654132547092496) (lf 109963377180726) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 974919) (lf 846773497975144484) (lf 974919) (lf 974919)) (lf 136905641205973)) (node (node (lf 88520417992845) (lf 94568603549726) (lf 88520417992845) (lf 88520417992845)) (node (lf 105015911211163) (lf 9371864823832450269238) (lf 105015911211163) (lf 105015911211163)) (lf 761941) (lf 1139548161054703836)) (node (node (lf 1302559) (lf 113260972589096) (lf 1302559) (lf 1302559)) (node (lf 125908377215173) (lf 1728700) (lf 125908377215173) (lf 125908377215173)) (lf 15638257831) (lf 3227941)) (node (node (lf 11342749833) (lf 9298086849239174463532) (lf 11342749833) (lf 11342749833)) (node (lf 130305886822541) (lf 846773496498749454) (lf 130305886822541) (lf 130305886822541)) (lf 139104396091565) (lf 3359063)))) (node (node (node (node (lf 1138821) (lf 3211625) (lf 1138821) (lf 1138821)) (node (lf 26941055131685) (lf 109963377180726) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893214353) (lf 134150351650836) (lf 13893214353) (lf 13893214353)) (lf 1144046262788374758)) (node (node (lf 13624254603) (lf 112159850332176) (lf 13624254603) (lf 13624254603)) (node (lf 1466419) (lf 113262583201856) (lf 1466419) (lf 1466419)) (node (lf 729173) (lf 1062952877964492848) (lf 729173) (lf 729173)) (lf 17114783975)) (node (node (lf 12013723795) (lf 138549069316126) (lf 12013723795) (lf 12013723795)) (node (lf 35738356211743) (lf 9371954898024021098554) (lf 35738356211743) (lf 35738356211743)) (lf 1585320401457348696) (lf 3227907)) (node (node (lf 1315106069726691365) (lf 9150449844055423057960) (lf 1315106069726691365) (lf 1315106069726691365)) (node (lf 57730333745221) (lf 8560036922513145774088) (lf 57730333745221) (lf 57730333745221)) (lf 136904835915945) (lf 3277107))) (node (node (node (lf 9463472261) (lf 3178869) (lf 9463472261) (lf 9463472261)) (node (lf 95119232770189) (lf 139650460008506) (lf 95119232770189) (lf 95119232770189)) (node (lf 16175079569) (lf 801734202898137130) (lf 16175079569) (lf 16175079569)) (lf 132507192074417)) (node (node (lf 95117487743109) (lf 6863008529720864587792) (lf 95117487743109) (lf 95117487743109)) (node (lf 11437512780695877238806) (lf 136353133035596) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 680011) (lf 16376103028) (lf 680011) (lf 680011)) (lf 8523849851)) (node (node (lf 10671546515) (lf 7600878300367170224158) (lf 10671546515) (lf 10671546515)) (node (lf 140200551866551) (lf 9372081019704308629600) (lf 140200551866551) (lf 140200551866551)) (lf 7852597349) (lf 3293453)) (node (node (lf 126456052383911) (lf 136350985551916) (lf 126456052383911) (lf 126456052383911)) (node (lf 8560262138234951729288) (lf 882793497290637324) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 7315742795) (lf 3178821))) (node (node (node (lf 4765048839) (lf 3473789) (lf 4765048839) (lf 4765048839)) (node (lf 8707709974640019669132) (lf 138552290541646) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 9003002018649834406084) (lf 1540256) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 68727597867109)) (node (node (lf 927828394321764490) (lf 9298023783451228373008) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 16644571318) (lf 139654083887216) (lf 16644571318) (lf 16644571318)) (lf 2056403) (lf 2072701)) (node (node (lf 3959676955) (lf 9150539910550412492830) (lf 3959676955) (lf 3959676955)) (node (lf 12953559217) (lf 1310803) (lf 12953559217) (lf 12953559217)) (lf 16443547813) (lf 3440925)) (node (node (lf 11342766245) (lf 8264961094718503436332) (lf 11342766245) (lf 11342766245)) (node (lf 12249124496039062568972) (lf 96766418878476) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 68727060930605) (lf 3490125))) (node (node (node (lf 79791760605864921497911300) (lf 8264898028930557345808) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11216124835161333628944) (lf 123157516910646) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 1777875) (lf 1044938478649671716) (lf 1777875) (lf 1777875)) (lf 1117027414004498644)) (node (node (lf 97317584773263) (lf 7527046288075924013086) (lf 97317584773263) (lf 97317584773263)) (node (lf 9224227824150620029082) (lf 8265006138411358617658) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 15101305045) (lf 9335178535360133824700)) (node (node (lf 105014166282391) (lf 139649252048936) (lf 105014166282391) (lf 105014166282391)) (node (lf 125908377182341) (lf 720652915320127496) (lf 125908377182341) (lf 125908377182341)) (lf 16577781927) (lf 3211559)) (node (node (lf 15637815465) (lf 9298167914032467279916) (lf 15637815465) (lf 15637815465)) (node (lf 61028197556295) (lf 792721505279934484) (lf 61028197556295) (lf 61028197556295)) (lf 9298240007368016167084) (lf 3359067)))) (node (node (node (node (lf 1204363) (lf 3178861) (lf 1204363) (lf 1204363)) (node (lf 59926403964965) (lf 123157516910646) (lf 59926403964965) (lf 59926403964965)) (node (lf 16175079631) (lf 103365100175396) (lf 16175079631) (lf 16175079631)) (lf 1144045712696983758)) (node (node (lf 13624500363) (lf 139647641436176) (lf 13624500363) (lf 13624500363)) (node (lf 1378164162030886930) (lf 139650862661696) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 8120901705) (lf 8781505959779352690736) (lf 8120901705) (lf 8120901705)) (lf 13872496543863466164312)) (node (node (lf 696341) (lf 109961766567966) (lf 696341) (lf 696341)) (node (lf 69823216705591) (lf 8855446067257749012544) (lf 69823216705591) (lf 69823216705591)) (lf 843877) (lf 3293443)) (node (node (lf 125905692565637) (lf 9371846801737359360040) (lf 125905692565637) (lf 125905692565637)) (node (lf 12101532535098123534344) (lf 12617580552) (lf 12101532535098123534344) (lf 12101532535098123534344)) (lf 128108474212521) (lf 3391803))) (node (node (node (lf 10000375941) (lf 3408249) (lf 10000375941) (lf 10000375941)) (node (lf 130303739125901) (lf 123158187999296) (lf 130303739125901) (lf 130303739125901)) (node (lf 1080987069697294480) (lf 1062942981286101034) (lf 1080987069697294480) (lf 1080987069697294480)) (lf 16175177905)) (node (node (lf 7527046280383705464964) (lf 9297978747454954586128) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12282388631) (lf 131955220676686) (lf 12282388631) (lf 12282388631)) (node (lf 614427) (lf 130857722298476) (lf 614427) (lf 614427)) (lf 8523833459)) (node (node (lf 12282159239) (lf 9297978755151535980574) (lf 12282159239) (lf 12282159239)) (node (lf 1144019871287689398) (lf 14966390792) (lf 1144019871287689398) (lf 1144019871287689398)) (lf 7315693637) (lf 3440913)) (node (node (lf 1384489) (lf 102266124582956) (lf 1384489) (lf 1384489)) (node (lf 12175328513094859710474) (lf 6272631652368769122316) (lf 12175328513094859710474) (lf 12175328513094859710474)) (lf 16846266603) (lf 3342661))) (node (node (node (lf 11208351879) (lf 3383707) (lf 11208351879) (lf 11208351879)) (node (lf 62125695672361) (lf 139652204838996) (lf 62125695672361) (lf 62125695672361)) (node (lf 9003002017000365523092) (lf 15839002732) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 13724936103172250681444)) (node (node (lf 26939175854093) (lf 9298239956233342550032) (lf 26939175854093) (lf 26939175854093)) (node (lf 11585104751532957909018) (lf 7379535399074901999670) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 9224371956932425629850) (lf 1711436586065756252)) (node (node (lf 12550627475) (lf 9372026940224896368670) (lf 12550627475) (lf 12550627475)) (node (lf 869299194305052832) (lf 14966636582) (lf 869299194305052832) (lf 869299194305052832)) (lf 7047274567) (lf 3359007)) (node (node (lf 97318121824393) (lf 9150485875051465343020) (lf 97318121824393) (lf 97318121824393)) (node (lf 13758980237) (lf 12617613324) (lf 13758980237) (lf 13758980237)) (lf 110016824881924623630630956) (lf 3457359))) (node (node (node (lf 7379454313395251101828) (lf 94567664025616) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 132503030833321) (lf 139650191573046) (lf 132503030833321) (lf 132503030833321)) (node (lf 1777815) (lf 129753378816036) (lf 1777815) (lf 1777815)) (lf 8523817079)) (node (node (lf 97316510998665) (lf 9297933719155262193694) (lf 97316510998665) (lf 97316510998665)) (node (lf 106115557187757) (lf 8855337977568157040698) (lf 106115557187757) (lf 106115557187757)) (lf 16980353237) (lf 14093884496544902398014)) (node (node (lf 8191210140627843104910) (lf 116559507521576) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1026937276964839556) (lf 846754804398145544) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 66528037642343) (lf 3162411)) (node (node (lf 1400875) (lf 1523770) (lf 1400875) (lf 1400875)) (node (lf 12322920488879339913230) (lf 10738630676) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 1957999) (lf 3408225)))) (node (node (node (node (lf 2483101701) (lf 3342701) (lf 2483101701) (lf 2483101701)) (node (lf 59926672416781) (lf 109963645616186) (lf 59926672416781) (lf 59926672416781)) (node (lf 16174915785) (lf 1098968479770247204) (lf 16174915785) (lf 16174915785)) (lf 62129856913457)) (node (node (lf 5167489035) (lf 109960827043856) (lf 5167489035) (lf 5167489035)) (node (lf 133053390700723) (lf 123158724870216) (lf 133053390700723) (lf 133053390700723)) (node (lf 14564368585) (lf 1062952878098710578) (lf 14564368585) (lf 14564368585)) (lf 1693419988130267224)) (node (node (lf 116558232961156) (lf 123155906297886) (lf 116558232961156) (lf 116558232961156)) (node (lf 11732696719070832541726) (lf 9371864833728054919240) (lf 11732696719070832541726) (lf 11732696719070832541726)) (lf 1925349) (lf 3547567)) (node (node (lf 125355601207428) (lf 9371954888128416448552) (lf 125355601207428) (lf 125355601207428)) (node (lf 13490512009) (lf 8707529812508821061644) (lf 13490512009) (lf 13490512009)) (lf 136904835670185) (lf 3350935))) (node (node (node (lf 13221666949) (lf 3506553) (lf 13221666949) (lf 13221666949)) (node (lf 130304812916909) (lf 139651399532616) (lf 130304812916909) (lf 130304812916909)) (node (lf 679955) (lf 855780696961564720) (lf 679955) (lf 679955)) (lf 16577896691)) (node (node (lf 1171471) (lf 7600896307069098344464) (lf 1171471) (lf 1171471)) (node (lf 16577388711) (lf 131955623329876) (lf 16577388711) (lf 16577388711)) (lf 1810643) (lf 16980599027)) (node (node (lf 1261056275651919880) (lf 7822320294045380313118) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1581121) (lf 14161182740) (lf 1581121) (lf 1581121)) (lf 15906709733) (lf 3375385)) (node (node (lf 26940786663433) (lf 131952938975276) (lf 26940786663433) (lf 26940786663433)) (node (lf 1053955576194228362) (lf 90169349013516) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 16040943819) (lf 3408201))) (node (node (node (lf 1122313) (lf 3506559) (lf 1122313) (lf 1122313)) (node (lf 35737416572945) (lf 138554572243056) (lf 35737416572945) (lf 35737416572945)) (node (lf 680007) (lf 8560036937906308562980) (lf 680007) (lf 680007)) (lf 136905641320661)) (node (node (lf 1225005488064806924) (lf 7379454321087469649950) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 138001394393267) (lf 7527172402059630149686) (lf 138001394393267) (lf 138001394393267)) (lf 8389402717) (lf 139105067245757)) (node (node (lf 1279072873453092876) (lf 100066832859176) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 11953940561512800755716) (lf 122608164405296) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 6912794663) (lf 3490079)) (node (node (lf 128104447402121) (lf 9150503889449974857772) (lf 128104447402121) (lf 128104447402121)) (node (lf 13758931085) (lf 738678309348737038) (lf 13758931085) (lf 13758931085)) (lf 139104127639725) (lf 3424597))) (node (node (node (lf 1006739467) (lf 8855211853688846254096) (lf 1006739467) (lf 1006739467)) (node (lf 106114751733905) (lf 113262180548666) (lf 106114751733905) (lf 106114751733905)) (node (lf 1827015) (lf 12617826342) (lf 1827015) (lf 1827015)) (lf 8523800679)) (node (node (lf 97317584773257) (lf 102265185058846) (lf 97317584773257) (lf 97317584773257)) (node (lf 105565801365676) (lf 8265060181606887161914) (lf 105565801365676) (lf 105565801365676)) (lf 1040479) (lf 140204578824383)) (node (node (lf 123705863954577) (lf 138549740404776) (lf 123705863954577) (lf 123705863954577)) (node (lf 15503794375) (lf 792721504474628104) (lf 15503794375) (lf 15503794375)) (lf 66528037642281) (lf 3506477)) (node (node (lf 102815948431499) (lf 1687630) (lf 102815948431499) (lf 102815948431499)) (node (lf 131405532717255) (lf 96766955749396) (lf 131405532717255) (lf 131405532717255)) (lf 69826438291535) (lf 3514795))))) (node (node (node (node (node (lf 90119) (lf 3309923) (lf 90119) (lf 90119)) (node (lf 1053944578930204810) (lf 2064508) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 13893214409) (lf 127553281785876) (lf 13893214409) (lf 13893214409)) (lf 132507192058063)) (node (node (lf 9597722763) (lf 100065222246416) (lf 9597722763) (lf 9597722763)) (node (lf 1080961228892078224) (lf 139650460008506) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 6510288981) (lf 12617859114) (lf 6510288981) (lf 6510288981)) (lf 16712130743)) (node (node (lf 10134659219) (lf 123155906297886) (lf 10134659219) (lf 10134659219)) (node (lf 35738356244535) (lf 9371873833230728282170) (lf 35738356244535) (lf 35738356244535)) (lf 1826975) (lf 9408965512754617893054)) (node (node (lf 123158188531870) (lf 9371783751342576058408) (lf 123158188531870) (lf 123158188531870)) (node (lf 1646665) (lf 8560027915313891016712) (lf 1646665) (lf 1646665)) (lf 136905372803303) (lf 3326257))) (node (node (node (lf 2483200005) (lf 3457393) (lf 2483200005) (lf 2483200005)) (node (lf 97318390292621) (lf 131953878499386) (lf 97318390292621) (lf 97318390292621)) (node (lf 16175079625) (lf 1044926383753330726) (lf 16175079625) (lf 16175079625)) (lf 16175194349)) (node (node (lf 5167751181) (lf 136349106503696) (lf 5167751181) (lf 5167751181)) (node (lf 30239992635415) (lf 116561923440716) (lf 30239992635415) (lf 30239992635415)) (node (lf 761931) (lf 15570796648) (lf 761931) (lf 761931)) (lf 16712016089)) (node (node (lf 188423) (lf 6863008537417445982238) (lf 188423) (lf 188423)) (node (lf 140200686117047) (lf 9372026965513663807564) (lf 140200686117047) (lf 140200686117047)) (lf 133056612319460) (lf 3326217)) (node (node (lf 1324114368224616454) (lf 116559775957036) (lf 1324114368224616454) (lf 1324114368224616454)) (node (lf 15638143177) (lf 792721504743063564) (lf 15638143177) (lf 15638143177)) (lf 9150666052579047833768) (lf 3506497))) (node (node (node (lf 4764803079) (lf 3391869) (lf 4764803079) (lf 4764803079)) (node (lf 8707709976289488486564) (lf 139651667968076) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 102762089264516544363790356) (lf 1062947379332612146) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 2007157)) (node (node (lf 87420906365063) (lf 7527136352371890192400) (lf 87420906365063) (lf 87420906365063)) (node (lf 16711688361) (lf 138553498501216) (lf 16711688361) (lf 16711688361)) (lf 2056415) (lf 17114816699)) (node (node (lf 221203) (lf 9298077834343338311710) (lf 221203) (lf 221203)) (node (lf 21475369008) (lf 122607358967856) (lf 21475369008) (lf 21475369008)) (lf 15906676933) (lf 3522841)) (node (node (lf 57727112224777) (lf 7379517379178834346028) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928551661581) (lf 93467883945996) (lf 59928551661581) (lf 59928551661581)) (lf 68726792478797) (lf 3391821))) (node (node (node (lf 2751602697) (lf 92368640737296) (lf 2751602697) (lf 2751602697)) (node (lf 11216124835161333661736) (lf 112162400469046) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 581655) (lf 8560081973902582349860) (lf 581655) (lf 581655)) (lf 139104664461525)) (node (node (lf 97316511015053) (lf 6715389548831227346974) (lf 97316511015053) (lf 97316511015053)) (node (lf 138001528610987) (lf 8265096208204882935862) (lf 138001528610987) (lf 138001528610987)) (lf 8389369933) (lf 1139548161054703804)) (node (node (lf 10551960965571011592206) (lf 123156577386536) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 117111478853765) (lf 1540191) (lf 117111478853765) (lf 117111478853765)) (lf 16577847527) (lf 3309861)) (node (node (lf 15637749925) (lf 9371873825534146887724) (lf 15637749925) (lf 15637749925)) (node (lf 130306960629901) (lf 12617629710) (lf 130306960629901) (lf 130306960629901)) (lf 139104127590573) (lf 3424599)))) (node (node (node (node (lf 1204357) (lf 3228009) (lf 1204357) (lf 1204357)) (node (lf 26941055131661) (lf 112162400469046) (lf 26941055131661) (lf 26941055131661)) (node (lf 15101190345) (lf 747687708834709540) (lf 15101190345) (lf 15101190345)) (lf 1080995317913796814)) (node (node (lf 11476787339) (lf 116557896908816) (lf 11476787339) (lf 11476787339)) (node (lf 32439284424723) (lf 116561118134336) (lf 32439284424723) (lf 32439284424723)) (node (lf 6510288969) (lf 12617908272) (lf 6510288969) (lf 6510288969)) (lf 17114783927)) (node (node (lf 1220629) (lf 139648580960286) (lf 1220629) (lf 1220629)) (node (lf 69823350956087) (lf 9298239979323086733370) (lf 69823350956087) (lf 69823350956087)) (lf 1585320401457348696) (lf 3252619)) (node (node (lf 10773348923201055662084) (lf 7527172394363048755240) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 57729259970569) (lf 846773496096096264) (lf 57729259970569) (lf 57729259970569)) (lf 136905372803301) (lf 3309875))) (node (node (node (lf 10000343173) (lf 3195253) (lf 10000343173) (lf 10000343173)) (node (lf 130303739125925) (lf 109964048269376) (lf 130303739125925) (lf 130303739125925)) (node (lf 1080987069697327304) (lf 103365502828586) (lf 1080987069697327304) (lf 1080987069697327304)) (lf 16175194289)) (node (node (lf 112711552835717) (lf 7379517363785671557136) (lf 112711552835717) (lf 112711552835717)) (node (lf 11437512784544503480342) (lf 138552156323916) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1007699) (lf 127556100358206) (lf 1007699) (lf 1007699)) (lf 8389615731)) (node (node (lf 12282159251) (lf 7822239229252087496734) (lf 12282159251) (lf 12282159251)) (node (lf 140200551866527) (lf 9372081028500401651824) (lf 140200551866527) (lf 140200551866527)) (lf 7047258181) (lf 3293455)) (node (node (lf 126455112851590) (lf 138550008840236) (lf 126455112851590) (lf 126455112851590)) (node (lf 1663051) (lf 1044923083876270092) (lf 1663051) (lf 1663051)) (lf 7315742763) (lf 3195205))) (node (node (node (lf 9597689991) (lf 3506557) (lf 9597689991) (lf 9597689991)) (node (lf 8707709976289488437388) (lf 123159530176596) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8117540287063797563540) (lf 1062953976402378814) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 68727597867093)) (node (node (lf 927828394321764486) (lf 9371810759746200797200) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 16644489384) (lf 138555109113976) (lf 16644489384) (lf 16644489384)) (lf 1728667) (lf 68727732084845)) (node (node (lf 10671579283) (lf 9371954882630858309662) (lf 10671579283) (lf 10671579283)) (node (lf 12953559201) (lf 1826976) (lf 12953559201) (lf 12953559201)) (lf 15369543845) (lf 3473693)) (node (node (lf 92919941079177) (lf 9150404810258172526636) (lf 92919941079177) (lf 92919941079177)) (node (lf 12249124504285601153036) (lf 882808890453426188) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 62129722466349) (lf 3359055))) (node (node (node (lf 92918464454789) (lf 8855193839290336739344) (lf 92918464454789) (lf 92918464454789)) (node (lf 91882494649641645356941328) (lf 131953610063926) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 1827033) (lf 1062952877159186468) (lf 1827033) (lf 1827033)) (lf 1135041812513980628)) (node (node (lf 10805715087) (lf 7600833264370896437278) (lf 10805715087) (lf 10805715087)) (node (lf 9224227824150619963546) (lf 8855301948771138011194) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 15101305037) (lf 1139544861982818492)) (node (node (lf 105014032031887) (lf 102265856147496) (lf 105014032031887) (lf 105014032031887)) (node (lf 1026937276964864197) (lf 846753704886501384) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 15503777959) (lf 3227943)) (node (node (lf 128104984289417) (lf 9298276000423524368428) (lf 128104984289417) (lf 128104984289417)) (node (lf 12322920488879339946054) (lf 103364831641620) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 8855504637150434525356) (lf 3391835)))) (node (node (node (node (lf 80273610948740) (lf 3195245) (lf 80273610948740) (lf 80273610948740)) (node (lf 59926403964941) (lf 131953610063926) (lf 59926403964941) (lf 59926403964941)) (node (lf 15101190289) (lf 855774099891798052) (lf 15101190289) (lf 15101190289)) (lf 1974385)) (node (node (lf 1155085) (lf 100065222246416) (lf 1155085) (lf 1155085)) (node (lf 102816619585683) (lf 112163608428616) (lf 102816619585683) (lf 102816619585683)) (node (lf 729161) (lf 127555160834096) (lf 729161) (lf 729161)) (lf 1693419988264583272)) (node (node (lf 10000416900) (lf 112160789856286) (lf 10000416900) (lf 10000416900)) (node (lf 69823216705567) (lf 9371954901322555981888) (lf 69823216705567) (lf 69823216705567)) (lf 876647) (lf 3326211)) (node (node (lf 94569275629700) (lf 8265060171711282511912) (lf 94569275629700) (lf 94569275629700)) (node (lf 12101532535098123517960) (lf 127552476479496) (lf 12101532535098123517960) (lf 12101532535098123517960)) (lf 136905372803273) (lf 3162431))) (node (node (node (lf 11074117765) (lf 3424633) (lf 11074117765) (lf 11074117765)) (node (lf 103915728511141) (lf 131954281152576) (lf 103915728511141) (lf 103915728511141)) (node (lf 1080987069563076752) (lf 1098971778305130538) (lf 1080987069563076752) (lf 1080987069563076752)) (lf 16175145137)) (node (node (lf 918828891648401546) (lf 9371765723749927010320) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 16577388723) (lf 136353267253326) (lf 16577388723) (lf 16577388723)) (lf 1007643) (lf 8523833451)) (node (node (lf 153933104447496) (lf 9371765731446508404766) (lf 153933104447496) (lf 153933104447496)) (node (lf 9371810785588751548574) (lf 950340894631034892) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 7315693605) (lf 3457297)) (node (node (lf 26940786663461) (lf 112161729380396) (lf 26940786663461) (lf 26940786663461)) (node (lf 13893214411) (lf 6493992581253686394892) (lf 13893214411) (lf 13893214411)) (lf 15906726091) (lf 3162439))) (node (node (node (lf 13355835527) (lf 3408255) (lf 13355835527) (lf 13355835527)) (node (lf 35737416605713) (lf 131956428636256) (lf 35737416605713) (lf 35737416605713)) (node (lf 729159) (lf 15973220462) (lf 729159) (lf 729159)) (lf 13724918087124272316500)) (node (node (lf 26939175854089) (lf 9372080975723843518480) (lf 26939175854089) (lf 26939175854089)) (node (lf 11585104751532957843482) (lf 7527109351664846848054) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 1810525) (lf 1711436586065690716)) (node (node (lf 12550627467) (lf 9372080983420424912926) (lf 12550627467) (lf 12550627467)) (node (lf 1613893) (lf 122608164356138) (lf 1613893) (lf 1613893)) (lf 7047274535) (lf 3408159)) (node (node (lf 128104984289447) (lf 9298059827641410191404) (lf 128104984289447) (lf 128104984289447)) (node (lf 130305886871749) (lf 107761535320076) (lf 130305886871749) (lf 130305886871749)) (lf 110016382146554406048989228) (lf 3490127))) (node (node (node (lf 900812293645844612) (lf 6715389541134645952528) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 106114751766673) (lf 105565599039546) (lf 106114751766673) (lf 106114751766673)) (node (lf 1728711) (lf 846770199574429734) (lf 1728711) (lf 1728711)) (lf 8121147447)) (node (node (lf 9731940489) (lf 9371720695450234617886) (lf 9731940489) (lf 9731940489)) (node (lf 139101174472891) (lf 9298059835337991585850) (lf 139101174472891) (lf 139101174472891)) (lf 16980353229) (lf 14093884496544365527102)) (node (node (lf 8191210140627843072142) (lf 123156577386536) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 5302198343) (lf 720657313366704136) (lf 5302198343) (lf 5302198343)) (lf 66527500755017) (lf 3195179)) (node (node (lf 1342104577746755594) (lf 1572928) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 16040714443) (lf 90169885884436) (lf 16040714443) (lf 16040714443)) (lf 69826572574827) (lf 3440993)))) (node (node (node (node (lf 4630585349) (lf 3162479) (lf 4630585349) (lf 4630585349)) (node (lf 59926403915789) (lf 112162668904506) (lf 59926403915789) (lf 59926403915789)) (node (lf 13758963857) (lf 11007164452) (lf 13758963857) (lf 13758963857)) (lf 62129722695729)) (node (node (lf 1140957189) (lf 112159850332176) (lf 1140957189) (lf 1140957189)) (node (lf 133053122240658) (lf 131954818023496) (lf 133053122240658) (lf 133053122240658)) (node (lf 16711885013) (lf 12617924658) (lf 16711885013) (lf 16711885013)) (lf 136905775554793)) (node (node (lf 14228299908) (lf 131951999451166) (lf 14228299908) (lf 14228299908)) (node (lf 106115691405495) (lf 9371954905720602493000) (lf 106115691405495) (lf 106115691405495)) (lf 1990885) (lf 3178761)) (node (node (lf 125355869642884) (lf 9298239969427482083368) (lf 125355869642884) (lf 125355869642884)) (node (lf 15638012101) (lf 81373255860236) (lf 15638012101) (lf 15638012101)) (lf 9150666052579048063176) (lf 3375425))) (node (node (node (lf 13221798021) (lf 3539321) (lf 13221798021) (lf 13221798021)) (node (lf 103915460010125) (lf 113263388508236) (lf 103915460010125) (lf 103915460010125)) (node (lf 1745107) (lf 882802294725836848) (lf 1745107) (lf 1745107)) (lf 16846332147)) (node (node (lf 43432789811215) (lf 8264979093723850162192) (lf 43432789811215) (lf 43432789811215)) (node (lf 9076653868811560468630) (lf 136353669906516) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1810635) (lf 16980599019)) (node (node (lf 153937533648904) (lf 8855337962174994251806) (lf 153937533648904) (lf 153937533648904)) (node (lf 175926223028272) (lf 116009483894820) (lf 175926223028272) (lf 175926223028272)) (lf 16443580645) (lf 3408153)) (node (node (lf 57727649128487) (lf 136350985551916) (lf 57727649128487) (lf 57727649128487)) (node (lf 1679437) (lf 846767998806310924) (lf 1679437) (lf 1679437)) (lf 16040943787) (lf 3424585))) (node (node (node (lf 1140924423) (lf 3539327) (lf 1140924423) (lf 1140924423)) (node (lf 62126769446953) (lf 139654083887216) (lf 62126769446953) (lf 62126769446953)) (node (lf 974931) (lf 6494019616045590200356) (lf 974931) (lf 974931)) (lf 139104664576213)) (node (node (lf 1225005488064806920) (lf 8855193846986918133790) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 103916399583387) (lf 7600959378354602573878) (lf 103916399583387) (lf 103916399583387)) (lf 794717) (lf 139105067180221)) (node (node (lf 156136825372692) (lf 102265856147496) (lf 156136825372692) (lf 156136825372692)) (node (lf 11953940565910847266820) (lf 11811840048) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 16040927463) (lf 3522847)) (node (node (lf 11879653541) (lf 9298077842039919706156) (lf 11879653541) (lf 11879653541)) (node (lf 15906480269) (lf 792721504877281294) (lf 15906480269) (lf 15906480269)) (lf 139104396091621) (lf 3473749))) (node (node (node (lf 2885787659) (lf 9150359758868735950864) (lf 2885787659) (lf 2885787659)) (node (lf 132504104607913) (lf 116560715481146) (lf 132504104607913) (lf 132504104607913)) (node (lf 1630359) (lf 846773498377797674) (lf 1630359) (lf 1630359)) (lf 8523800631)) (node (node (lf 10805715081) (lf 109961766567966) (lf 10805715081) (lf 10805715081)) (node (lf 138551351550138) (lf 8855355991966666555450) (lf 138551351550138) (lf 138551351550138)) (lf 778271) (lf 1148555360443678942)) (node (node (lf 123708011454623) (lf 139649252048936) (lf 123708011454623) (lf 123708011454623)) (node (lf 13490512007) (lf 103364831543304) (lf 13490512007) (lf 13490512007)) (lf 62129453998121) (lf 3178801)) (node (node (lf 129205167038635) (lf 1736788) (lf 129205167038635) (lf 129205167038635)) (node (lf 113813078204559) (lf 855787293226024980) (lf 113813078204559) (lf 113813078204559)) (lf 13503584177088541573222) (lf 3539297))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3342691) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 128655344099466) (lf 2080894) (lf 128655344099466) (lf 128655344099466)) (node (lf 15101190349) (lf 129752305074196) (lf 15101190349) (lf 15101190349)) (lf 140203907735759)) (node (node (lf 10403029131) (lf 102264245534736) (lf 10403029131) (lf 10403029131)) (node (lf 1080969475564863632) (lf 109964048269376) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 5973385289) (lf 882808892869345328) (lf 5973385289) (lf 5973385289)) (lf 17114783987)) (node (node (lf 10403094675) (lf 131951999451166) (lf 10403094675) (lf 10403094675)) (node (lf 35738356244511) (lf 8855446063959214129210) (lf 35738356244511) (lf 35738356244511)) (lf 1843297) (lf 3162371)) (node (node (lf 123158188531856) (lf 7527136365566029725736) (lf 123158188531856) (lf 123158188531856)) (node (lf 57729259987013) (lf 90169080578056) (lf 57729259987013) (lf 57729259987013)) (lf 132506789404841) (lf 3162419))) (node (node (node (lf 4630683653) (lf 3482023) (lf 4630683653) (lf 4630683653)) (node (lf 130304007577771) (lf 136351925076026) (lf 130304007577771) (lf 130304007577771)) (node (lf 15101141137) (lf 11141382182) (lf 15101141137) (lf 15101141137)) (lf 132507192107185)) (node (node (lf 81000834017446539126980612) (lf 138548129792016) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 34638307581975) (lf 123158993305676) (lf 34638307581975) (lf 34638307581975)) (node (lf 1007709) (lf 15839232108) (lf 1007709) (lf 1007709)) (lf 1121531563521933528)) (node (node (lf 450583) (lf 7379517371482252951582) (lf 450583) (lf 450583)) (node (lf 140200686117023) (lf 9372026966613175435342) (lf 140200686117023) (lf 140200686117023)) (lf 1876069) (lf 3178765)) (node (node (lf 10847144912192706764806) (lf 123156845821996) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 14564270217) (lf 103364831576076) (lf 14564270217) (lf 14564270217)) (lf 9150666052578913616040) (lf 3522881))) (node (node (node (lf 2617368583) (lf 3416479) (lf 2617368583) (lf 2617368583)) (node (lf 8707655931444491223180) (lf 116562057658446) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 102762974726248130400632852) (lf 11946688562) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 68727597867123)) (node (node (lf 113810124972175) (lf 7600923328666862616592) (lf 113810124972175) (lf 113810124972175)) (node (lf 12886393000) (lf 139653010145376) (lf 12886393000) (lf 12886393000)) (lf 1826971) (lf 16846315707)) (node (node (lf 221195) (lf 7822347315643144585246) (lf 221195) (lf 221195)) (node (lf 12953575613) (lf 12617777235) (lf 12953575613) (lf 12953575613)) (lf 15906676901) (lf 3375389)) (node (node (lf 57727649128457) (lf 7527091331768779194412) (lf 57727649128457) (lf 57727649128457)) (node (lf 12249124504285601153092) (lf 846773496364531724) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 68727060930661) (lf 3440973))) (node (node (node (lf 4899086345) (lf 6862945479326081286160) (lf 4899086345) (lf 4899086345)) (node (lf 11216124826914660876304) (lf 113261912113206) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 974871) (lf 8707655926492527198244) (lf 974871) (lf 974871)) (lf 1135043461982863588)) (node (node (lf 9731956877) (lf 6862963501421172195358) (lf 9731956877) (lf 9731956877)) (node (lf 7010609527555859234970) (lf 9371900852629469298742) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 761933) (lf 1139548161054572732)) (node (node (lf 10551960982613777399830) (lf 131952670539816) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 125908377247941) (lf 1827004) (lf 125908377247941) (lf 125908377247941)) (lf 16040911047) (lf 3326245)) (node (node (lf 128104447385737) (lf 8265096202707324796972) (lf 128104447385737) (lf 128104447385737)) (node (lf 8707854107422429315212) (lf 738678309751390228) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 139104127393965) (lf 3490135)))) (node (node (node (node (lf 1138823) (lf 3309929) (lf 1138823) (lf 1138823)) (node (lf 59926672416811) (lf 113261912113206) (lf 59926672416811) (lf 59926672416811)) (node (lf 16174932169) (lf 765702107344224292) (lf 16174932169) (lf 16174932169)) (lf 1144046262788374734)) (node (node (lf 13624270987) (lf 131951059927056) (lf 13624270987) (lf 13624270987)) (node (lf 63225878470707) (lf 123158187999296) (lf 63225878470707) (lf 63225878470707)) (node (lf 8120967257) (lf 8560145030894435418160) (lf 8120967257) (lf 8120967257)) (lf 16577781943)) (node (node (lf 172051) (lf 100066161770526) (lf 172051) (lf 172051)) (node (lf 69823350956063) (lf 9372026955618059157562) (lf 69823350956063) (lf 69823350956063)) (lf 193520556818520) (lf 3260675)) (node (node (lf 1315106069458231300) (lf 7600959370658021179432) (lf 1315106069458231300) (lf 1315106069458231300)) (node (lf 12101532535098123534404) (lf 8560081958509419560968) (lf 12101532535098123534404) (lf 12101532535098123534404)) (lf 136904835899593) (lf 3359031))) (node (node (node (lf 11074084997) (lf 3252619) (lf 11074084997) (lf 11074084997)) (node (lf 103915460059277) (lf 112163071557696) (lf 103915460059277) (lf 103915460059277)) (node (lf 1008919579920498832) (lf 882798996190953514) (lf 1008919579920498832) (lf 1008919579920498832)) (lf 16175177961)) (node (node (lf 774698310208405636) (lf 7527091316375616405520) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12819292339) (lf 139651667968076) (lf 12819292339) (lf 12819292339)) (node (lf 679963) (lf 129757942218856) (lf 679963) (lf 679963)) (lf 8389615723)) (node (node (lf 10671546503) (lf 8264961087021922041886) (lf 10671546503) (lf 10671546503)) (node (lf 140200551833759) (lf 950336496316022792) (lf 140200551833759) (lf 140200551833759)) (lf 7047258149) (lf 3375377)) (node (node (lf 1035927981128999046) (lf 139649520484396) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 5302231115) (lf 1062937482385784844) (lf 5302231115) (lf 5302231115)) (lf 7449960491) (lf 3227973))) (node (node (node (lf 10134560903) (lf 3539325) (lf 10134560903) (lf 10134560903)) (node (lf 1450033) (lf 131955623329876) (lf 1450033) (lf 1450033)) (node (lf 9003002018649834406036) (lf 12751994942) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 66528306045013)) (node (node (lf 1187857) (lf 9371846788543219826704) (lf 1187857) (lf 1187857)) (node (lf 1531963) (lf 139654620758136) (lf 1531963) (lf 1531963)) (lf 2056395) (lf 14020088513050675347548)) (node (node (lf 10671579275) (lf 9150666011339979096094) (lf 10671579275) (lf 10671579275)) (node (lf 106115557105825) (lf 122608164306980) (lf 106115557105825) (lf 106115557105825)) (lf 1892455) (lf 3490077)) (node (node (lf 128104447402149) (lf 9371765739143089799212) (lf 128104447402149) (lf 128104447402149)) (node (lf 12249124504285601103884) (lf 1044938477039058956) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 68726792233005) (lf 3408207))) (node (node (node (lf 756683911430455428) (lf 9150341744470226436112) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 106114751766697) (lf 136351656640566) (lf 106114751766697) (lf 106114751766697)) (node (lf 1777863) (lf 12617809956) (lf 1777863) (lf 1777863)) (lf 1135043461982748884)) (node (node (lf 11879456911) (lf 8264916051025648255006) (lf 11879456911) (lf 11879456911)) (node (lf 9224218816401005428890) (lf 7527172404258653405242) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 16980386013) (lf 2089087)) (node (node (lf 8191075032088930599054) (lf 109962437656616) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1026932878649892996) (lf 76974940848136) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 9076870068535266164902) (lf 3309863)) (node (node (lf 15637749897) (lf 9372080991117006307372) (lf 15637749897) (lf 15637749897)) (node (lf 12322848423038629232654) (lf 855771900063236116) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 9298240007368015970476) (lf 3318163)))) (node (node (node (node (lf 872488965) (lf 3244397) (lf 872488965) (lf 872488965)) (node (lf 26941055082509) (lf 138550679928886) (lf 26941055082509) (lf 26941055082509)) (node (lf 16174932113) (lf 882795697656070180) (lf 16174932113) (lf 16174932113)) (lf 62129856946281)) (node (node (lf 1140957195) (lf 102264245534736) (lf 1140957195) (lf 1140957195)) (node (lf 133603213631667) (lf 113263120072776) (lf 133603213631667) (lf 133603213631667)) (node (lf 991321) (lf 129754184122416) (lf 991321) (lf 991321)) (lf 1693419988264583256)) (node (node (lf 14228299922) (lf 113260301500446) (lf 14228299922) (lf 14228299922)) (node (lf 69823216672799) (lf 9298239982621621616704) (lf 69823216672799) (lf 69823216672799)) (lf 1594336947366314084) (lf 3350935)) (node (node (lf 125355869667493) (lf 9371864816135868874792) (lf 125355869667493) (lf 125355869667493)) (node (lf 13490512069) (lf 846754804666581004) (lf 13490512069) (lf 13490512069)) (lf 136905372803241) (lf 3211583))) (node (node (node (lf 13221601413) (lf 3449251) (lf 13221601413) (lf 13221601413)) (node (lf 97318390243469) (lf 138551351017536) (lf 97318390243469) (lf 97318390243469)) (node (lf 696403) (lf 11409817642) (lf 696403) (lf 696403)) (lf 1085498367919587504)) (node (node (lf 918828891447050372) (lf 7379535378184181071888) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12819292327) (lf 139651802185806) (lf 12819292327) (lf 12819292327)) (lf 104576584825608356753915930) (lf 8523833403)) (node (node (lf 1261056275651919880) (lf 8264979101420431556638) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1144019871287689374) (lf 122608164110348) (lf 1144019871287689374) (lf 1144019871287689374)) (lf 7852564549) (lf 3490065)) (node (node (lf 22542605918217) (lf 116559775957036) (lf 22542605918217) (lf 22542605918217)) (node (lf 15772262603) (lf 846766899294666764) (lf 15772262603) (lf 15772262603)) (lf 15906726059) (lf 3342663))) (node (node (node (lf 11208417415) (lf 3441023) (lf 11208417415) (lf 11208417415)) (node (lf 62126769446957) (lf 138553498501216) (lf 62126769446957) (lf 62126769446957)) (node (lf 974937) (lf 6494001601647080685604) (lf 974937) (lf 974937)) (lf 13724936101522781798484)) (node (node (lf 26939175837705) (lf 92369580261406) (lf 26939175837705) (lf 26939175837705)) (node (lf 11585104749883086422042) (lf 7600896327959819272246) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 6510321749) (lf 1711436585663037532)) (node (node (lf 837756402512576650) (lf 94569274638376) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 46734412161093) (lf 14161362986) (lf 46734412161093) (lf 46734412161093)) (lf 7449927719) (lf 3440927)) (node (node (lf 11342766217) (lf 9371846803936382615596) (lf 11342766217) (lf 11342766217)) (node (lf 130305886871693) (lf 129751768203276) (lf 130305886871693) (lf 130305886871693)) (lf 110016824881924623227781164) (lf 3375445))) (node (node (node (lf 900812294115631238) (lf 6862963493724590800912) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 132504104607917) (lf 109963645616186) (lf 132504104607917) (lf 132504104607917)) (node (lf 2023635) (lf 846773498109362214) (lf 2023635) (lf 2023635)) (lf 8523800691)) (node (node (lf 10805715085) (lf 1294366) (lf 10805715085) (lf 10805715085)) (node (lf 139100906021037) (lf 9371846811632964010042) (lf 139100906021037) (lf 139100906021037)) (lf 794719) (lf 14093884494345342271550)) (node (node (lf 8191210140077751713934) (lf 131952670539816) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12027736546106405347334) (lf 738678308946083848) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 62129454227529) (lf 3244331)) (node (node (lf 1342130966965354539) (lf 1638472) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 13893165199) (lf 93468420816916) (lf 13893165199) (lf 13893165199)) (lf 69826572574799) (lf 3473761)))) (node (node (node (node (lf 1409392645) (lf 3342703) (lf 1409392645) (lf 1409392645)) (node (lf 11068532859376786292748) (lf 113262180548666) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 16175079629) (lf 765703206855852070) (lf 16175079629) (lf 16175079629)) (lf 1657386792662171752)) (node (node (lf 3020038157) (lf 113259361976336) (lf 3020038157) (lf 3020038157)) (node (lf 133053390676114) (lf 136352864600136) (lf 133053390676114) (lf 133053390676114)) (node (lf 15101272265) (lf 1062953978281427006) (lf 15101272265) (lf 15101272265)) (lf 16712130793)) (node (node (lf 1237015) (lf 136350046027806) (lf 1237015) (lf 1237015)) (node (lf 106115691405471) (lf 9372026963314640552008) (lf 106115691405471) (lf 106115691405471)) (lf 1925351) (lf 3211529)) (node (node (lf 1368103) (lf 1409068) (lf 1368103) (lf 1368103)) (node (lf 13490495625) (lf 738678309214519308) (lf 13490495625) (lf 13490495625)) (lf 9150666052579048063144) (lf 3408193))) (node (node (node (lf 1105927) (lf 3187075) (lf 1105927) (lf 1105927)) (node (lf 130304812884133) (lf 116561923440716) (lf 130304812884133) (lf 130304812884133)) (node (lf 1990867) (lf 1044931881311469616) (lf 1990867) (lf 1990867)) (lf 16443662515)) (node (node (lf 9961376916589078724614) (lf 9297996761853464100880) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 12953510057) (lf 139652204838996) (lf 12953510057) (lf 12953510057)) (lf 2056413) (lf 16980598971)) (node (node (lf 153937533632520) (lf 9150485867354883948574) (lf 153937533632520) (lf 153937533632520)) (node (lf 21475369022) (lf 122606553661476) (lf 21475369022) (lf 21475369022)) (lf 15638241477) (lf 3424537)) (node (node (lf 57727112241161) (lf 138550008840236) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928551710789) (lf 6494019602851450667020) (lf 59928551710789) (lf 59928551710789)) (lf 16846250155) (lf 3457353))) (node (node (node (lf 2751537159) (lf 6346391609265000529936) (lf 2751537159) (lf 2751537159)) (node (lf 62125695639569) (lf 139654889193596) (lf 62125695639569) (lf 62125695639569)) (node (lf 778311) (lf 846770199440212004) (lf 778311) (lf 778311)) (lf 139104933028069)) (node (node (lf 1225005488064790536) (lf 9150341752166807830558) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 138001394393259) (lf 9298059833138968330294) (lf 138001394393259) (lf 138001394393259)) (lf 6241820749) (lf 139104664527037)) (node (node (lf 156136825372684) (lf 105564391079976) (lf 156136825372684) (lf 156136825372684)) (node (lf 11953940565911115702276) (lf 14966718512) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 16577798375) (lf 3178789)) (node (node (lf 97318121808009) (lf 9371864818334892130348) (lf 97318121808009) (lf 97318121808009)) (node (lf 130306960629957) (lf 103364831592462) (lf 130306960629957) (lf 130306960629957)) (lf 132507057823917) (lf 3490133))) (node (node (node (lf 2885804043) (lf 9297933711458680799248) (lf 2885804043) (lf 2885804043)) (node (lf 132503030800529) (lf 123157785346106) (lf 132503030800529) (lf 132503030800529)) (node (lf 2023575) (lf 8707655929791062081578) (lf 2023575) (lf 2023575)) (lf 16712130803)) (node (node (lf 11879587985) (lf 112160789856286) (lf 11879587985) (lf 11879587985)) (node (lf 138551150198956) (lf 9298077849736501100602) (lf 138551150198956) (lf 138551150198956)) (lf 1843423) (lf 1148555360443547838)) (node (node (lf 123708011454609) (lf 7379517376979811090472) (lf 123708011454609) (lf 123708011454609)) (node (lf 15503843527) (lf 10738532360) (lf 15503843527) (lf 15503843527)) (lf 66527500509225) (lf 3211569)) (node (node (lf 102266125508746) (lf 1835104) (lf 102266125508746) (lf 102266125508746)) (node (lf 131405532717199) (lf 12617678868) (lf 131405532717199) (lf 131405532717199)) (lf 13503521126143666995278) (lf 3162467))))))
set_option maxRecDepth 524288 in
private def p25484 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10f46af4e2d8a12048c3fe81670ebb1ea43ae4e2b89ba124428481391c531fd4713c8370e7d19fe341867f0a4938966698dd49b3b36740b34e23908e211436a4e218d56373270fc6bf0dcd38763ce87a510a61fec3a987f902ce12a42864dcd861a37346eb4d999b322142701c4fb09ba380a70dc503064e05c426886fe9c331b0c36085249c2f00cc08a8013016d385621f86c10c85378627b850a8eb71d6c6f083409c2710f4278844e9c2310f42274e0f86c2112a706c09502bd382e0af80950201382621e844a9c0f1fec3fc4d778b62188c6bb4e0582120a62701c4911c03378c2864dff829205726fec15d1bf71d2439e4d958286048c6ca816680f3335c09c407780ee002403c4df989de1b9a6d5c58d1b55352e2ae853b1a9537de05a8df581422f4a6f9c4590a1937be34085030cb2197c35c8dee9b63044c21b8db09be31ac43694def8dfa37b630086030a49379e27d8de69b7313ec6dc4deb8a0a0c8c6f4c13102e1379e28687f110a636e63a988511b7136ee2748dba9ba313fc6e84de5829e030c0b74dbf891610dc6df4de3867e1fe46f0c7fb0f49377e3f88ddd90a621426edc0d102b5376635f84f50bc21ba26ebc4fb0cfa0c343794dd589f619f418b86f29ba70ca40988cc29b770c3c6dd4dd1893a13ac2884dcf8de6373642888531b971e7419f4db389fe36ca6e4cce30da5371e42388449b8b13f4183814b02cd370e3ef87fb109a1b4a6e0c7d90f77211c3dd47db906e1f6a677c4e3086e12142238cef197936fe22381391b7b1f64423873c9b7713ec3558d97108a211c3aa88551b73059c23386f29b6f1b143408db58a060c8437f4db38942368a6d8c4470fb620dc3a5815c9b5f157437e4dad8da61434671cce3108936ae34085030b0a149436186010df936a605e80dc9b4f196432f85249b4b33940ae4749908e1d226d1c4ef0a2136863fc87fb1075367e1858cbf997e367619f8d9b8ea63666429879c9b2f1aac3694d9582ba364e3a98d9190a61d1a6c7c0290319363627883610899362e24b813c9b1302242f8476980d61da441f871c8adb15b42b584809b0f16f43054d858d8a360e34686fe9a9315b46a442c98592357615d8d47890215b46ae42c983560b243418d469b03147c6bfc051035935f601980b69af720ec3a1c7fb0e8535e629d859e9aef14ec2f64d7581ca02ba6b9c5b7011208cc1024d7184c6343668687609adf024426940b98a861b9a05ac0b5001602e26b6c4a30901343e2b485bd1a1e06c26b5c5b7040135a62a486669acf16bc6b04d658ac607546974d638aba182a6b0c07f03f1357e275844e9abb01640d64d5b811a080a6acc63f05391ec63f787b09aaf34b43af43d787ae0f942694d55811207fa2e9c6170ba5354e221835c9aa30c1c182890e9a9f1d8468682648ba716a42e94d4d893612026a5c6230b41352602c81ae9a8f15b4240480d905e20326a2c15502a600526a1c7770e1a340a383c707000d350602982030a3e06c269fc0d304c534f63b4883f1a771df413147878dc21b7404547459a4609aa1b9c3e306e50f7e29b844306bd0f561ef83d509a51c6e41f87868ddb1c6c3a246e58dca12fc3764d3980b2120269bc55d0b4134d62e982651a67343440a4d31806a08f40ca481b8b5a206a697c05303593436420877e903701f41e285d510261c263848d0c8e2f1c5c40d4d2d907e1da2695c03d0a9a066a3b6c8130ba91c36386876c900f145c38b8806880301542008567070534a62f48d278b6616d42694d2584ca348e3b4883f0ef934862a5863f033a003414e4d1f8ed61dd642087749a23072468f81990a32146c6884d1f8012002c0d6851f04051e2e2db82028e231c443c54d1d934609f44ab4d1b8ee61c9a68cc03d0a9a0dba68bc03d1a2b15341b84773907e1dca689c5b70bd934460d68d0f801e080a395c7ef0e551ebe41787ae9a1b1dcc0fc4d0b8c7e0a7a684c03d0a9a0662683c8170ec720bc3b14d058b82024c10248038e1a200c28b45f18b7a080a2f7c5ef0a3617c2681c047034934064298752819b151437140cb8196003c0664cff8c7e19aa67ec8a500ce2a7a49fc043127b15540d248db906a20dc3d045a78b4e236c49f857b127904ee232813a8f7f209c3df48df9226247c2bc891c8b4f169c46f857911b9169e2be857f129d16962d385190b4933ee27f843d093212025c2c1bd036a2e1267cc4ff094214421d0c089044a02ba1ccc3a10732120267bc5bd0c1933d62df82028c1333c430446c98d921b1c2924cf3829e0052678c5bb0b72134a677c7f319db211c3ec4ceb82b633a63ed88370e95339e26e815b0a1633963a48ce3908e1fca670c3af079130f660b81dd18791f565cf81dd17491c6638c87d499bf286c1968a3a88c3119c23086f299bb1b143804cdb8d7e1baa66cc6c50c820a7a308c5bd040d183e308851f0c1d335e3a988530e7533563798cd38eb61fec42d4cd189021a3c29242d382920b4a667c5c109a50ba616e809104090b9e17484d105cd33362a885af0bfd332e095814d02ed332629e859c998f098405080da997f13f40a18cbe998b176c2f28524998705440b84cc1892e1a5a65fc30b197532f627b848509ae143265dc12902cd32e626c83c88a1f13dc248850e8a131244284408b810e022c2694cb78072067265ac1090539) (q (ReplayFast.packedGroup 6 0x123c71f4815842a206a408c5391b1d20162748d968a1b13dc28645d38a52174a400c1bb17091fee0df893e87df13e41f74447886e111a379c4fb0de5059627e81648deb13ec37a46f189f61bc237cc4fb0df10fce27c83f287db13e41f643f189f20fc23dac7fb0f691cde3fd87368e9f1fec3a7470b905e1c2a390c82f0e411f9642087e48fff210441647ad90821eb23b0c8410ec11fbe42088148f93209c3e44735904e1cd23dbc8370f6d1f1641b88348f83211c3e0479b908e1f1225bc853096d1e46429879087671e6c1d947158f361c523f6c79b103d1fae3cd88108f671e6c3d9472d8fde1cb2391c7ef0e45145e41f851686ef20fc1bb4707907e1c1a3f4c83f10391e5641f87948a2f1ffc28b47e7900a145a3f2c8010a2d12de3f584b68f831fb425b44698fd211a23dbc7e508d11ed63f3846887671f041d943778f6a0dda38ac7b706ed001e38a80068e1f1c3c003470b8e16001a73cc6b7029639e20d3c555034d142e27b850a9e0f04a40b3c4fd02cd0ace2488de0821718fc08582b30539383e24d84f11c1d1bde27d86f6998319d46604e8589e63a126d7c5031b5d368e2818da287bf009c1ef4cff8a9633fa66ec50319b9190e21f86428a2313fc2884453887a114a226c43d0899114621e84508807140420147058a061c1237ec5030df91c06281870082eb14140ba416f8a0a05ba0b8c50502e105ce28281728dff140c37f47038a061c0a73ac3291ce93a0e35c8e829e0b0c947314e158d0e3852688c2211a21332e2828cca82ef14140bb437b86f61202781c16509660fba08cc01102313c060938e298922142627b813d1c52142277fc4a30b2b16543534efd805601ba77dc0fd00ed3b9e26d86ab0ce63b9a742c43d0cca3a126d7c68b1b5d3be6332865d1bd93bde35c8d829deb17647274ef38a020de42404de58a0a3792744c4f71d113bc62748dfe9ddf050c6f94eed909a1f2e3fd87ca8f9b1f3442647bb86ea33841c887bb0f8937062a085a08ff337041c7473f89ee14243fc87f50ff620dc41d873f1da5030e06180c50029397624b84e91cb93b4e24b80690afe3b4a773c48f1dcd3bae3588dac9dd337f409a4d7b827a35ec34c4ee79b8a1b4a772c42103013af627e8ebc9dc7138c0898dfe9dc3043409a4edf821a384276ec6bd0d76149276dc6730d311ef641b87bc888b10dc0898dff19d2111276cc73f106e1e8419f47a99d620cf23a8c7a90ea13b5e0348ed589c6044c09a8dfb1bfd3b4e759813c9c031adc1848e0108ae373a72bc4fb0d6e395a428c85309f621443794ed189fe368a767c4dd1bc1380626e84f7061238023c4c82f0f113b366d0869896df02845b74ecb8d6e13ec189867d0de53b2626e86b71bcf052418a8de708b2115c66a4ec7891e1adc18a8de69d8b19d434c4d838a0a0cbc6c14ec3886e1112760c0a102bd112e2258e0f06c617b275fce9706893af609181669d7713fc2888eb98856060275bc4e31d6b044c6df475b89fa1d6a759c4670d313ac63a4879e9d5f16c47274e7189ce39c2227c49d089d3ab626e814309fa0c3c3a9833e8e27001c3f787129d5713740a18e2d89fa38b2754c12302713a9e032813c9d4b220405089de9d4721d405089c6997713f418b8cba9cb7140c72d47318e921cc2750c7bf0e811f7e2738e8e8f9b1fec3ef47398f521ce2399c1351c4e1cca09fc8530f9904d609f845902693a7e3538e151b553a7625a84a702b93a6e1948e751ba63a6607681869d2f04e474ace270f41113e21e844e9c1f10f47074d8d887a3632749c37507253a463d383449d0313dc7404825904e2092747c0a102c13a3627a85e10dc53a2e34185850d4d3a260938e2a9d0f13d43714e8586c6112a741c5030d021bfa227c661089d39062458e409d03378c2864e69822605726cec4fd1b39371634b88459cd221126cdc30702460cfc6cd8dc49cff371c3cf4e7d9bf604e273dc6b71cf30c5466ac4fb19a939ae24b8e6a9cef125c2748437022619342238e539ca61a5a6e7c4fb1b9d397621b81131cb939d6282813102a205da739c579072539c6050815a9cdf0ed42694e6d8cba149271ec4f709b61aac71e4e6b827235ec34b4d85863a13fc6c24e69908e20ca733c74f0ff621323ecc6ab0ce610dc244864d0fb139962718113024636fa719ce330d25335666a81669cc71a34722c5031c89398625f84c105d5397e21b8e5d8c9a111a6e9c5051ba5396e1958d849cb313a424b864d1b61395e33983091b9d1d6e3ad81669cab0fe40654d999b320d026f4c4c1097237a23ecc4470fb21f7c42387fb1066215442686930de2185c3674e5399da20ca6d6c4f7091e136c6d64793908e1e4a3c7c8530f1d394641986968fc7214c3f184689c9f1a1c34585249bab12d46ea4e4d8c8a1a5a3d3c7a90f4d392e42c87d3904e1f4a724ccb91c8f12cc0af4e458d721bfa721c0670279390608981389be713f418b8df28a1b123c26e850c9c7f13dc33a86b7062638f63798ddf0a1938ee182833e9c73124c71bc5790d3138d621f84d29c67118c1c94e1f85ea387a718c067026d38be2ec86bd0dc536e62a081969b23050c355831502ba36446dc4e2582ba36444284cc38a0a330a6f9c6ab1c4a32ea285c48d0a15330e18f8cc2889f13cc22747538f3a1e9442987fb0ea61fe46f981669abf) (ReplayFast.packedGroup 6 0x122c08984e302fa05fc43e89d711e227347f789d093af05fc1a8834d058a255c439825f191921f630a89d713da21f447889df0bde02d47af89da93bf10644e9840700ce273c4f049d78c2a36dc4f7888111ea275c2f78ea5016a3edc4ef49d78832275c203806713ca273e1ba8f7a87670ecc4d249c78142025c1ad89a78f66001a1d9c9a3076617d62fa8179134d270e01a80ae934f0afc4ab89b9022632f43fa8e27026a019443945f59372044c41a812311c50ece4f589e71f9a268c4d38179197a1fd4713900d0226271c4e7900b09c61fcc67684470c8a1d243f884f7027204d408f8467024e048409280630766270c35f8151063e0bb40bb8d5b0b6e1b921d9cddd09c610dc0a486b702b612dc37880a1012e17dc2fa83b29a8302346a0500d9f0e21d24e3ccbd09c6044c3f98ced088e19143fa8e270f3605e44e3500b8fea389c3f987490226138c17a900a938f1ae41a681390dce049c27a8ea3138e207a7e6c1831372033c7e689a2a01737fc7c389c2a013044c41a49cf9f0e273a146c3130d6e052433e84fb024e044c271843702721cec39e878f1bba1f8c3a48ced05520ab437c815b1d860a34147804b0ab617d404e80970a6e3c52803c53b0dc940163228dbe9c4b05247128eca9fff044c22349c7896605244e182f51c3e1b9427a85c31d460f344e34fcd82263f324f5c9e71ffe269480289eb13d2044c801864d10661cf47ad5005997a1fcc4df900399da39744de5001822639427ffc9a51ffa0b044d14ffd934e3fee4d88ff982263a227e6cfcd10693fde08984e31feb050c6d2850e9fe71d240ae4ff199ca143a7f7c311105926be78289ae9fdb02241014feb9baa1fc277ec0511df903763fe873901b93f9e4d88123058a255c032813d0e7634047f34fe986923a0a7f3cf9113413f9623f81769fc704dc03389d49fc3170404982029fbf00d40ce4fdd8ce61a5a7edc51b04053f667c089c29d5f1ba42a18e451d5e1c027ebc5430cd53f562d885249fa736846604fd18af61a6a7e7c0bd02c93e060a58f809f9b049c091887502f223924f3c48b0922279a780c0651e013f2e3d987669f9315141b74fc7828632ea7e2c14302cd3f0e1c184809e4f02f47934fc18f8a1a627dfc7b710ad0fbe3a38d01027e0fbc0b24fbd80aa0e0a7ddc53d1992148629086669f7315241b64fb78b922f5a3aec75d10793ed66728de09f67381c6f04fb18c7a199a7d7c5e10bba0dba7d6c085015d3eae36287049e3f1d246e38f1e9f5312c41e64fa78286057277ac5dd1de93e961d784b69f470dd46ca482989ae12141ab88289f43014c0d8483f86ea20fa3b6c5170ed93e7e2d584b69f3b1ae47cdc6810df93e662e186e29f2f0a5c3214f958cfa3c821d9c3b3000d16462c885248fef1f4c3fb43ef88ca0fba7c9c5f31b293e46188814b1e0d3e3e2d885ec9f1b02841ab87ba9f170d543228e089f131cf47aac0a11ea93e1e0938e409f0b0cbc0b846f78fa6216437b4f838aba1832729ce53088d3e0618a8ebc9eff19142234f7d806e0dba3dac4fb024e19f43da885b0de1392e1f68e4b0de13dee09180bd026e389c79f4f798dda213a7bbc4671c513dd623f81709d8f3b1c22343918f7a0e4209dc3950726110c09d4f7386aa04342264f71892a191422983551e7b3cf41c84f6f8d1a0cbc3824e4d8246125c1d780bd02ca1d5c3ac87c51c4e1f4c09c83ef021a118c7268e109edb0f347b5c7c90e99166e2cd859106dd3da602680709ecf1aac7abc6731ead20fe05e883e9ebf17247af4f65865a3d827b1c071002204527b0c6c50dfd3d7e0508bd69ebb1aac3784f5b82723d6623386969eaf17dc3784f5589ce1d243cd815b1ea712cc1e44f51806602ba7a7cdbd02693d3625886f09bab34046ee8dd519753d2e2d485290b0617547a4c7ef10153d1e3558f458ce61bc27a1c15102ed3d0600981148be302342f84f3f8eae1f4441f4f3d88ca04f279dc46507213ce633986f29dbf191476f43ff99e20ffc1dd4f379d163b743734f35824e04f271ec6731c793cce1ba83ee9c6715e47194f318a8617aa420c13310813ca679487d699d713a40898ceb1cb93cbe091814302c93cb626e8de102863cae3f88f299a020592793c15b1b27364c0b24f259bbe37823eec3571d860f1c3e487dc90533b0c67687f31bc11fe626f83570ff23b0a38cc3ed0c3e1c644144e7386ea39ca00ac12b00293c8e3398f218d561bca78fce9d0da53c7642486d28cdf15241b746698cde14743344e518916193427084471b7e33b42338e509a1b0634686826c9e370ebc1f74f198ad206c278bc5c30dc9339e27381131c820d5c6734f158e261f9a789c68d0dfd3c4629f836e9e1f185c1f64eb39c4e1f1424b8eb31c813c362748df09e17125c0898e5d1d8f36f409b4e2b8f8a38ac76383550c8a114a784c03d1e0715340ce4e3f9c4e38fa77ccda11d9d3b1e2bc869a9c7f1fd47674e2b8f7a1f142bc838f08c61a6270ec6b90df936c677c86fc9b2b0ebc1f64d91827e0fb26c7c03b06dd1c2e38580a699cf36f47614b858bee0fb2385c70b0e5124fe01680310899214e1b38e08908f04342284841825a005241fc4f91e05112e21e844a906f13a46c8483589ee38aa417c4f71c3920b627e8d94904f138c6d8475389ee1d4a40fc4f719cd20760a58ec69037))) (q (ReplayFast.packedGroup 6 0x3f660d881f09faf05e418f835288fb05440b943ab88e611f41d5481f903e0a344ff4fcd82262fba55eca6f024e402455e4da199823684287481f93fa045c15f8fb70c8a3fe40898ff7121e143c3fa8e27026a2fcc1a8834d02f22fec372889501ae207c5ce83dd14c93ede0898cee9aaf355c0d24fa78a4619aa095c14d025605c27c6cfcb06b53dfe0958cc293931a5c42286d6903f121427180a11bc2207c3f984b30f3633b41e689c9088d271e04e89c69ef7160c0358f758e46203a7afc7f30a1d3d6e1fc84309e1f00ac0584e47892e3d6a55ace47079924c62f186e8851b3a3c15f817d11ca0a344fe48e5824e048c487428d8226138c21b82bf058a3a3c1a6834911ca125c0bf817d027236fc39d873d0c8a1934680874919da3b0c498890f10c224842778e1f0dca3c3c373891112461aa40a4828d09f612dc0ad891d0782178448a4931857e0b1408b8e8f06a20d341a4817f028605940ad8931112a229c7e384ef1e1e22a2498c0d317f523960bf817d157a239448f88a51262138c089873b0e7a050c680874902ca056c05e80a1156a101c5554931824e24c2787ce450d721a1c3738fd70dd11906320829c802b04bc00a4b85875e0dd45c247dd875e3c3c3ee40798226122c0a180789bb71ae46ed4f299e161444793c4711e2f11cc70d4f0b898212fc1938f751d6b0c9c37f4eaf822e2fca752c4710dfd3a3e4fe81171cf539f65658579154539ee0898bf29cf3138c735c1271d6939460a18ebc9c4b178c3724ddb8dce0d1c7224dc38b921ac436a4d93892e019c79a4d858776134a03cc12900f23c1a67ac5cf0da933ae239851099af178c12649ef8622248a4f6c9ed180227bc63e4c018416085c5e049ef84222f1a4f6cc6313cf279c62f49eb8416086464149e98426322a4f3c20d176d0466004811893cb00e44f1c54b03392786189831711f5277e2f182448ac315842af848093bb14f480349db841620424ecc547048206724ebc123024e29cc193890e93ab049c09c49d186ae3b0a4e7c7cd1b2d272e18b8a10937f125c3e28e270d32119c09c49af85d633d417349ab8016080a498c1231261268603f81f491eb08cc3c548f381123f6a478c4a9094e3352476c26f049923ae0938e6a893f127c28848e988e605c2473ca6f0c9a29c23bac7750efd23967c38a6e8137026c38948e1868e3002440c14910fb13a40af4879891e3ed242fc4dd1f4d20be1858129105e0cfa08ec11d134917d638b85d487670c5c755411d934604740be817f076626ec2fa885f11c613bc24589af10fa23843228e1f136621de33981231cf121d67138e4090bf1094245817d02fe138c20f841310ea217c47488eb11da019c7c6487590ee05fc43a4877884a122c089817d09c6273c47a88e511d21ae40938dbf19ce191474688ea8beb268c27185f510ee0b0443c88f311e221fe72e86ab0c9a370a43cc48b11c226ac32689ac90ef275c47145f58bea27742fa8877022623cc47a8e5d1b0a1f844d088e690ef050c4f5887e8beb17d44d588e30226138c4408ceb138117d608989de823b21dc4d189bf13a217d443c4117823a003408b48ef82923fca43cc9a31ff6272c66b88ef02f221e4093811309c60d347208dbf0e7a19143a486e50bc23a3c4ec49d38142207a4e8c3b3135126fe43b89e7134626bc4dc89bf09c6390471387f51bc121de4d189ad0226274443b8e5113d127461608ffc937f049c4d849a18ea23bc2470c143104d21de65e90030fe50ece1d989a4904b1ae417a83211d5e387a3ecc00b00e10ece4d183b30fb220940bf817d10ee26fc27788e10ce6050c0918e7b10e627543228e1f134126fe4df887d8916044c27784e3024621c44ea86451c3e0b044e889db1f02274c43e8756904b26bc43b47d993460ecc43b817d02fe1f6441249bf858223c23ecc4fb0226138c4f087d9137d278643b89dd858226f24eac1230286122c08984e31d8e111c3eb87e11a021d446ed8164904b2094471487d9c4e38c2412c9a30246050c27e848b0226138c43e887f13ca27bc34683250dfe1c0c35485f313ba27540338579026e1cec39e87411a021d24412816502b6034c31049dd89c610dc20c89dd081a02844f1815b075e273625b874690ff396443f487d8246122c08989a310fa0b044f689d11cfa3bc24e4c6451e2d21de4e6817d02fe278443a88e5022613bc27188771c4a239a43bc127200a387a43ac48b022613bc2718143024621d466b89c9138a019c76381370c8a389c70f87571fb121d643a867d197639ec3aa887719da3dfc70f49e18916044c27784e302fa273c47288f51fd223c433a89e11ca605243228e1f11cd273e0a189e1136127260918143139e10340ad8d931391278608984e31bfa3e1a4edc1430832276c20680a11e4e27826c9c0bd1b2533ae2458db71fcd220643a88811b6e3fbc43b49cd822605f40bf89cd13bf277c4f58cea99af3e1c66b8fc699d7394447949eb935a2796091814319d6397478580d11e51277e728887e939b05f40bf89cd091610dc4eb88f311ca1aac4ef841911d2101c47685f706ea1ed24efc85f11e618542f780b51ebe23aa4ebc48b0226138c0a1812313ae39f40ad49d78286275c09180a1139e37cc7e389dd0eae10647138fe2939f3a8c20c89c5080e019c4e789c893af21fc6f98874939b) (q (ReplayFast.packedGroup 6 0x180619381710982180232bc2bf06ee0c9c0b884d102ea03142e280c7098209ec1ca828d018601b42a981f10072180622684711c3517160d8868b0ad21c122a9c27b051a0afc036803d06d20d940f881b1085a180c380443986ee09ec1ca89ff0922063c14682c5057e29bc48783270a1e20d406187f5021a002403687c50d2e1a6432285710aa605c426084d11c22114c238803d0871154e004847308fe1144708803d097e10e60f88f190e090dde15f89f1058a280c13d839513fe124414681b3140e3a241bb83b19e6a389c6704377819e1104022c0190cea049c24884f709ba3684287810f10361fc43f987f50f1e37743e286990a5610e43db8553008a0e24035871d0e3e1c941bb87070ffe1fac0a383b10b061f047b386b30cad10e619d84ad08721bc45ae86010f021e2438685c48c03186c135418f872a27fc3e388eb031e23c4503418f8c020e544ff8cb509b61f1c47581290cea123c1468de10fe21fd468087c51c4e3e4434b90110c8a043472883031c9a20f425f8e130e020a341ca89ff0f8e123c4758675025232d426d8de10fea1fc46808e51060618047c88e4d107a27e40c78cb50d9609bc1a885ef133e173c6294e4d88e2126c37f86c51502209453b418f91d60a341ca89ff0f8e123c33a8129196a136c6f087f51c4e04f43f88d010f1e40447288303021a1f1434c85710d2e191c32586451f220cec25f86ff08e21a1c3458451031e153401e8525033a16f44f982f31829063e02d80191f2204a40b181b303e2067c155810305261c6c3af877d031e050c60e8c6902ca060c07b80d504c602945dd4601872a27fc65a84db0f8e23ac0948675091e0a347388de10fe21fcc3fa8d010f361f1471386970d32191432586471c9a404425f810d1ca20c0c37f870108e2180422889f91c9e0d8c04d89f69ce3123c2788de11c9b04a43f887f51a0220f47c884711ca20c0c37f8ddb8d8a27ca65aca05196a376c1ca8e378a1e27fa478c1290cea123c18b88f11fd637826edc8eb0fe236c66808e51062e281a65ac8eb02521f1c1ca89ff051a32d4670c7f50a1d32d627987c5107a330423886451bb529b63748db10dcd23ae15f89f0907b1f147138ff2904b123c77c8e368aeb126c7078d8d0c8a0434475409b8aea026a3e3c2c514051d7626d8de0872b0b14501828d201e05fc0be84eb09320afc41e810d089a38441aa86450eba243c4308127092e209448e8395122610642068915122e028427383af0f8d2096212841f0826244c48a8e4d122d1d760a1828d107a403c16282bf196a05f40bf84eb09320434226835514da3844322882519761d74660482589d61264086844d06aa05fc708817d14da191466084eb093211341aa817f02fa29b44418129072a125c418883b1a021d0c7c88165027a02f406a80d1104a2adc2068aa2904b13ac24c817f06920d448018bcb09d61264708844d0a9200dc1ed80b106de1034043882514f532d615f828d201e05f40bf84eb093220f4086844d06aa29b47088549200640543aa879b196a228c212841f0826227468c836f113e139c1d783c9078e00dc05285c311da21ca65ac7571c4e1d543cd8129196a33842498e42996b1064212840d155232d45594ce1953a107c2098a95152e32d605084e719c129b644a849711ca32d45368425083e104c5318a6514ce393603380a109ce1eea65ac49909d60e545318419081a29947268a66872b125c2bc8067027a3a841ca483d851a403c0bf817d058a0afc79f883d121e2254472901102861cec39e8d010e92059473880bd14ca101c533483d8c2a05fc0be834909d612648018675196a2184093849720221cec39e87410dda37743a487bf107a404c73889150832101c48988df122e019c7495013892e18540a084b50292244441289230d321bc446f85f7081a245a412c4eb104932d60a19012904b20943628cb505d5404e0bf8883025219d48098165017a404439e86ed0e9220f473889f90832101c71c8a96a0271d5c71390109e7f3cfc8098129092e04e439d8d01028640560948165202a02f444150159402104c4fd50138cea24744308425083e104c09384971226245448b81390142139c27c83750e761cf43f18749095e056a79fca6d121e225424b88e5084a104c09c8a6314ce389c1ba80bd1e7d404624b8138a01f0a34806c49909d614427f9c4971fe63302805c4b107d9401e3e28e389fe73b7c09c47c7879233043e287c6996b12642758fef0c7e32d47f9421f84b2172c10f48eb8cea23aa802c5430ccd3fa67048fe91c21400e1a685109ffb1b1437f8687053a0bac7fdc15103053fce333854908993fbe7088e0902123fa601d8114982b12fc26082ec97532ea460a87e718993f9e05080d8886710cc2188ef589363632735c4f31bb611c47084033806600dc22640c38256030a00ac01502dd36c635c8ef51b6133ce29d81f08187030c40f49d99e163ad4722844d1c221b041b58666903f04ac0ba8173025e33ca3f3c03513b10a3614687e7058a2b0c55c82bf14d6207c56284e10c9a39aa55ec08501911f9e3f382c5057e2af23f3c7e7103e27f415f8fe68fcf40044fe45c5852610ee3fd82aa8137136c24884f71c5204e400c838900c20e343f184ab08760f241e385c501361f9a7f3cff914e136d63628db49fc7160c7edc7eb0ecd) (ReplayFast.packedGroup 6 0x31bc10b8bd295573204635820b191127666358bcf042e32224ebc0ff18951e264eb87891782084c5db4789842a1e224ebcbd118da084464149a7837206f463148eb8a8e066243ec2d11909206e39c87fc8fff028406f47c78a96065a3c4c21d18bd1a2e01a81948c030a3416645c5808a0b322c9c31111ed03362798665019a38222bacde10aa733940af44f798d22eec10d8c7288930b4461b442d808a10b221cc5bd040110b67418f0505990e560df8c5686ef123c2bd8ecd1bc10d960ef819486c3151c0cb41618ad23e820acc159095205820cfc48f1bc1063e27985dd0cca1b8a036c3270185018e26c8de0808b01b4441839513fe143c3fa8e270fe6371c03680450922063c14682c5057e018c0938835027a04340cf891f19fa126c6c68aab01420d94228844d0c8a12fc26084f3159a3c34541831f1efe356417582f3016a2ec20cfc39513fe124428787f51c4e018c093813d00ce20d40868045031e0a346d0864506ee0d842288473033d0dde6d084910a1e1fd47138127027a019c41a810d0fe61e6c3a48913093615d41bb891486c30e544ff80631b4219140938835021a124428787f51c4e04f4022828d06c211cc709842d013e028406b89b504de310a216c39513fe018c6d08645051a049c41a810d06c211cc70980450922143c3fa8e27027a01b41b243b1806e0aaa1b2cbb1016a00dc13780b11886021406a8be086c30a341ca89ff008a018c248850f0fea389c093813d00ce36843228835021a067c70884c10a5605c2155c0850161067e66184dd08e2126c53b881b1c362a8a031c39513fe143c3f9879b0e921374022818f051a0b1415f8a6f121e067c53280a10556110426e850f0fe61fd40cf8a6500c604343fe87390f8a0d9426084f314e20d8453180671fce38a405d811f02dd0d8628787f51c4e1f14248849b08a2191434d86971dd615c42338a61027a330c02d83aa80c702843a480631ea9067e28787f51c4e1ef43e284dd09220d82022c18f072a27fc14682c5057e0d240228a6f121e05e444a850f0fea389c3de87c509ba12440cf8a6506c313c41b08365021a404409a846700ce1a5c53186451c1d0d86248835506c2298c0338f3b1c510d96248844d08a6126c3228a630d2e019c7bb419f8a1e1ff439c87f50f8a1fcc3a484dd09221104050809b06aa018c08683650c8a1a5c338867314e63d8437f86b914c2220453840639c4e40440ad89bf026a048409281470a5a018c033819e86cb114c22884c108e6126c0bb8a630176019c7f3409b8142143c3f9879b0e9213747244045831e0e544ff828d087a0b140938045123e14140bc88a50136054426e850f106a38a43f9810d19fa1e6c24d8d8d155602841b28e11089a0d542a48cb9075a134c35f8fb086cb0114162818f123e05e4452839513fe049c41a810d051a13747148cfd0936363455580a10a1e1fcc3cd874900b6026c1a4834d06a20afc2798e61182a0ddc1b284511ab218fc009800d1996199c05885930a96150c0f888ed1a810d96224836517b20224058437781421374322845105570d5472440c58922019c1d84045824e0d241a68351072a27fc248828d08820afc0d98da10a1e20d4036809b0c8a1fd4086818302a21f147138ec5027a15c402d80c5008a22a43628cdd1ffa3d8417685bd002211c43458e4f036211442a681f0818b0e544ff850f0fea389c6c9809b06920d341a8828d018a27da145c139085d067e4d3835c82730fe431b40c58fea1f142488ec50ae233043228675024e389c09e805b027204343f8878f0936363441e84511cc230541b2836305160aac0cf81f1033a08ac6fa89f88137049c036839513fe0a34162809b1506225c28784dd1b4220d43f987f50c8a04343a4879b1c4e364c53b849b1b1a114453c83550142392204dc12700da0e544ff828d058a026c45284dd0a1e20d40a487f3021a38a43a48cfd093636347608aaa813701b41ca89ff09220a3433a809b0a1e1fc43f987f51bba1d243e28e271d961a5c454864509ba05246c98aa31c1e3b04557409b824e0e544ff8491018a043477c809a818b0e544ff84911c7e404204dc39513fe124433a86970c8a0d341a8806d051a39ac28787f51c4e3cd428787f30e9228140a4887d191a035c441406d831e01b40bc88f680db0ddc377827b072a27fc248828d058a0afc04d811f08ce049c47289d702e205d453784c109a2031c06280c30a1e171403687f50f8a1a5c34c86450ae207c42a9836b8072114a04dc09b0ce20ddc15f82c5031e0dac193839513fe0a340618835021a3c5c4ec436b923e19d4487409b86ee0e544ff8491031e13dc14682c508720dac48f84dd1b42143c41a87f10fe61fd4086879b0f8a389c34c8f35085a126c41e809b0a570d1c625442d92260e245a587b6813714ac322891f097e13c42798ea5122a2484228864706aa026c4898411122e0ebc1e385c9085224721b5c37704f60a3416282bf064e10b4239847f025e39141b58601018601b432b81f10362171428c8fb11c2200ec7044657807200f422646019e160dda1b5c3771e160ddc193828d0186180429e836b1c11180614683271c8a0b14300803b1c123ec475a4601864e2762216c377064e0e544ff828d0cae030c1938175018e05c4268860106d20d9421686290e011806300810d1069)))) (q (q (ReplayFast.packedGroup 6 0x12a46f050ada15a429e19d90a6a15b0cec34890ab9cb60b2a7acc4591eb127461c7826113a142a627284b707861b527e0c4671f8135a62268d691c21429e17e8c4aa14b139436a84b1078d417e1aa905ea147310c5bf81c118390fbe3388f60817b02f41d783ef02bd42861308884a13f4154306509d9cb6285a84dc4e7014209840af8eb106890e3e2bc84930f8a0e3c2318e38a13309741a24f6d81423db476050978ce60c3c3558dcea12b0c3c50350938ce60dda848c30706162982847c3071501423639c87e0a1171a3c1bd50438456410a7d5c68d06563eaa844c54506d933d62728cf4a10f0e544ab50859cfe0cfa841c5c10775420613083449abf19344fe49d18f420d12419c4991abd1ede1c487b68da3170c36847f99ece2a2a26fc4df0af227443fc8ced08c620cc71c505f821a209a7c5c4990066353234dc84120be3bca1c7c7c50f7a1a6c7c5838ea0ff098452d43438f420d0a83ec30f145541ee6f686fca0f31a3437e507786aa19145c75075841631ba839c53b0b391da63fd80430ed141c652a825d12c935ee1878a58962b34046ee8d7a95d72c54575830f16152c561838315162941be5198307144541b628d85df040e091a835c5df0a96091a834c0352081148628c8520a0cf15b40d74e538912394a832c0390335326e0328c9aa0c70ea42d2506180724112084c109053d417e3478689198941760d481ab00ae15b26a6c4991abe19bc41344a58126081a1bec37d1a990f3e2db820487970f2c25283cea0b718542bd896e9e230e747884e5f8912397a82cc5470335415e2db85e8a0ab146c2918666a09341248025053809a01ba789c3251e2541461df84b6a09f1ac43558b0ea09b1a34381446d88da134a81dc63f2075412e2a1854508a5412628e85230bd1411e7f58394a08b151c0ce5043811202ca820c54b033540fe1a48c4aa07b0c0c216503b8a96199a201c40306f210d281cc0671ee140de0918fd09f4f146c7d3444b8936112a814c4d905652116422869492730c2c1838ad8924b24948148938a06b097412b89569b970c3c6e5902f9a0237748174fa98daa129c7d450338d1e0dfc67d50318b921b42817c30f1af73ce425a8ebc993f125c34c4c9b892e35ea168cc9f19060b4464d502d8a36147c2d15029860e40a2675c04d005601ca34ac69508ae1a6a0bac17302ea1304675502b89be2742814c305061224d20c5c1c30315350610e8d40991306f46444dc389ca370a760c4e71d813f4624b8ea698af125c7e847f9890e1fe2600c20d18ad27a610589e893cf30044f34ec5892e3b1279ac4971e6936ee0a18dbaa04f1aac6eb4b8181122e021b2c02f06c93e1604681fe9e5304c47c248278932209a742c17d1e51159e24d8e84880333ec1fbc3f70802159c212860c9a9b10f46a643ed86ea0fb21fdccfb0ace0fec30643ff89a6023c1ff502582a2141435f84f509a5316e1d78f32971f12642758e088a23128427685109717077c0cc480189a21ba21cac395171e200462d81c11715405e18a86f302cf119c0b342e385c6134a63cc3a30489319635f86e8971f0e545c78c65036e31e26efc4d70aa632f2640c49d08992da64f6811c96bf02940ac47a98f523b8a2d9cbd90bd216cc37e47dd86ea139c24a835702263b0c3fc87d7027e1f72413c4eb0899164600481148b17162c2c846d78916209a2dcc55d0b721492368c6d1094e1b5a5adc50f1bbe3b2a5aac4a7096a38b25a7cb5b169e2d521b9c0370a8a0dca5a0c1ff0402002c5a048f5811223d25a9c04719012d46028806e9667255c5a98b5f036a06ec0de8b511666405c5b44b4f84162d3a475c03511d52d0628d8198967f2cfc5a2820b1681408e2a09021806a06625a4cb3f169208645a2501d8ac606aa149c63905252cde59b901d169d407e0e1821712ad407610b8b5aa037158c15b81aaa033052c75e50178a82079c01781989ffb076c7fe50158a3e17b2691c20d1a45404e1d48072902b14cc40a500f8c72040c1484ffd8ac601440d74ff38b5a07e26bdc1231af5292e2fb8a4a9fd715a40d54fe780a606a27f1c5a90ba93ec602881a89f4301447bbc5630359334e66986f8924b0c3c18683091249379e27486b11bcd3cfe0218ea09e77074c78bc0510ad206b2785c3dd1eb53be62d781f8831714bc30d85511fc6062a766c61b1d6b15442c14ea5808e3a862ab81a49d13140428186230c1d39c62d78e28927b011c49e4e4d8b7a3932735c08d0c2139362b486129c93160c71fc7eb0ee138a603f8cb5996a098a6f1c5691a5d364e00d818c9b1b16dc1138d5a9a8314d40108d079a0e1752670c55119c1348e03e8cb899c314bc7f1802180420632660c39f1a3132e62d78267196b1dd40fc4c89808e1554640c2671a460692639c5130a2a1752635c7b30e49315e03e81f8855700ac07082aa97b316c42f4485b893a13cc3308e0890b314ec2a186a68fef04c4191817902e911562fb84550de2115c2318de10fee0fb222ac85910b61f4c70383ed08aa378237bc5f7170a19f437b4bbb89ba378c6f04b89978e318c10e8c8a874708041038089049900c6018853f07460dba5c1c5b70a8e08b42f64b81845600d405b49778a8a1524372496f92ee15e44b74395872a070c0de81c717010e561ca81c503722e225aecb5d19190e561ca8b8296bb) (q (ReplayFast.packedGroup 6 0x1c0a1f1d04b08a638441f1849b1ef944162b18d2ea20716b46b051018b4a14f4085863f0b3e158424d866aa1ff08242f650fd88e60ae46a450fb81f202d2164c2b9059135266a481af00ae120287cc00f001601ca611cc13187206d461150f7801e002c03750f58c323f8a1d2c6a5074a1692148c639052143ce3b8877921e3069400281f89c8712547214f4f864e10b25c2c04d15791f3e2e484e90d562e1471187ce988f3d3c67543c989ce20cc5c7810d06aa0f240ac4449989e112462350ef97260e346514e198022004c06440cb82c215a4065860f0c1a360c28d8e189967186c30e8cb29037002c40d50ed83520e5282cc10702ad0fc62fb83f09e57050c79582b29037023482c40dba052206c06d50eb8ce619d45394ce599ca3bc282dc02f12df15040cd457fa0b625bc2bf8a9ca1d313940508fb5110139b6279818f1cda1b8a873c041002e034403550e58a5a1fec1ad87ad0ed5438e0468206a1c31f843a88158976f0134038800b01912e265c48bb69fcb0ffc7f250df88b211941c949a58226269286ec5bf04092146355830f02861d6c1a0846710a10fc609f8ddd07e11386270858e990313a43a48dc71de219b46f84a938e8e210c7788f0d0cdb043454946678cda320433350db8386008260dc051039a01d25c4cc1b1712085c5e84c1b843a08645e34bb798da2edc5c44c1798362f9c2218c16a1b315b47e150d78d7237e286ac67d0559434e2df8200a1a313e426c8fa49e9b13cc35c86e288b7041c08a43f38b8a0b2a1f5c45b07d61f021f8c3f307e2118c7a6502b871a0d6a170c2e10c21409e27986611c3d36661868d99204d24e62db8d5a8b1f044c41645898b1e162470c48538cc6127442946018c020b2a492c9391249376617a8dd89f2f1a247cb4ceb890e40aa2e0c0e119d512962e084a48277125409d4ce78916339a763c48b1d8d405e1ec863696ab052c6ee8d010d6e405a094c12916a9433e1878a5290a321443ce5059849241641214bb784362eda85fc9e3217e0672862c6ab0da9194e862865299ab1a043538597058d20be248882e96ab19f466a4b15893a384a254cb550246123c3398b15095143361308a24a17b0d9c70c4a21860e288285cc37f1db91bae2f386eaa153136c3ae909799c61b5283ec6b1205f172c36a4f9984aa096c4ab4e6f8a0239ba740c369089938ae24785791d9e1fd485e8e2a9c8b0f4c2694e358f5a202a719c0671c6535ee3238806999314943648e3496971a34192870287230e442854a75812a05620b2c16513e928de3228fdc90633844229849b1a3112b660e81b5184d10766e78411946e0cfa0b2c165083a050c2088493212a12b42bc8e44895b10ac2568aca82cb10740b28d7b15211a660918d9c82cb14343fe87a70fea389c3f987490fe2340426e81430246362c53a8164895f36bc8398cc90dc5107634c84af083a396c5a58a90895f12bc34cc691059512be346841d0d721bfc1818e80895b048c24984fd0ce60c3c81784ad10621cec25784b51f321a62837c49309e638aa5a5cb4b20dd3f0610e8c409f33362c79c83891f7d3e4e3f687708cdf11343378e1094eb02ec02d8a749ccf3ecc3d24e45867e36747e087a08f6f00e40ca44ad8246124c27e8673205e0c3c66a88310e763af425686991b161edc3ab4e0d8c8a3e6253aca750689382e19f86731b9e28de3cf87491d391d4e3a9833e92730c3c49c44118822109c3488a372156372c5514a378822109c51b4b4b86060c1c83e8b479b4611c47224a938c8a20ca208c41113fd2a460918a8b82863672544c65d1f2d1c160dd8f3e882327dc8598a87140e10742478ecf0246104434bd00913f9104624787f51c4e3aa408687c50fe204fc35f84f309363bd470886450d2e19c423184111d560c0c38289f91f2627ea543cd9b13e529d61278e0a946f366c50d4a318d723a32517c5450a86382220ed097146e050c72c90971462403420e4a2d9de237ec754482589d2209220ed097083a28ca412c5cf21861fe673386d4883b209484b814309ba143c3f987490ff2383451781230fe234040b280bb0fea389c24b813d00b6312c080841d145a09c41804a2da19a28b2517c4230ff1209684b8a368ff328bc41290971512123c3ae87f51c4e1fc468087f30e92377426d90970d222a1c1658a911cb62a4c20887f8945f123c3ae909714ea28ba543c1431c1a42e2412c4db212e1a4427e8a8905962a1c0a1850f0fe229d45458a911cb620943398a929517105c72d8b4b15162a4c1d786ab096d29d63f98749028613f417e8a750d6222045a390a8a19b1a442d28c51219715e42bf8988a173050c091813d02ca016c05d81010c6609e485c89a29c5b0c4471650c98a3e17aa174c5b705d1431e3268eea9c5b136c716507fa0fe22424b4cd9f142d097612e8968a18b145c41550c389ce02940af50c19b3e284a85fc36708a542f608689bea1531fc43f98dc7215142ee1308340a173173c0528bae83f707ec17750b79d2a0d1285ac09f02bd41de12b83449f5300cc05843c7878e41dc3674f6b8b9213a4050815f0e9a1d443e4884f1f510f261d78f6b0791425e84b8a04a167123c1878673024640bc5aa84a98fe212a466a50ad891e1d7284bd0972159397e2708e5ea15b42b450350b1860e27ca857c367171d0e461c887f48953) (ReplayFast.packedGroup 6 0x1945b54a9586c21f1c3724a6d82fa374a407c7c706d606523eac1791e51163e271858e817b139c05e455f80ce157a3d5ceb920191c6e27986b914d9110e1468349201902fe0238d03017e1cb43b7435d87b63c4201cc0f906b9006601c8019042a083c8a882090886304c62491471871110e60e844317561f5468444439fbe34c42a68c3c86bb0f6c05a41d189020aec83341af8aaa160c71f8d028073006410a820f22a208246258039183a06bc5d2915b187d06be0ee81e11a622eb208dc7e90bfd00e66258019042a083c8a8820900720e340d7811b1a6206540178b6a8237077408d41af98222e7c5bb834b01f23b1a01ccc4b003208541079151007206bc6088d31174906be01c8c4b003206bc10a82091a620654888819700122dac28c81ad1742009e0df8026807300648a88039003a07441ae81e916ed0d760ee81d1841e304408dc1e316f500e600c820f22a200e42aa835d03ba454401c855503a2303201cc019041e454408d803906ba07740d7d1511839046e0d9811b0032083c8a88d03035e0d7660881cb184106be0ee8c1c823714cc3b5914d0ee100e60d98027003208541079151041200e408d81df173e2f6c01580f31f59046e1048c11174a2f740179156807308245bb8b7b16d62dc401a8d74804f15541c6801d0a6643943fd85cd1c910066616880f185e14cc1ae9151181e170c104914f004e078c0ee81e516f2450c6148c3100323ccc08d9158804f30d42998385032a34c40cb8009007200bc5d185190a822fa45bc83c51862110c01387ab0e3630d454a81bf183e06bc15082b1201e30aa54ac9711c1e25ca08dc80b17d200d408d4027804e354a407d151181e0f8601e82091e050d768a88c0f06ba07741f0411b8f5a046a1f0c35d22a2303c10483e103c230c21f0d151181e08243db915516f2454460782091a1230bc1c68be90d162e8c1e281950f8e30d42218a99152a13c41b5435da2a2303c2e1820922863ccc01a81950412454460785c322863ccc01a8c2913c630d4298915516f20f8465b85410a9a30c4617880f023700741c6835d205611041de811b002635f21f0c20922a2303c2e191431e6600d48aa8b7917d200646178d191a2a0f8485f40198412454460785c322863ccc01a8c2913c630d42988019101f1ec44079158a2b715047ef51598366072c0f28c1f186215541c6861d0b05006600c820922a2303c2e191431e6600d44f18c350a62354c1c681e5186145568a88c0f03c645528abc0e11f5945561049153805e0652763c1e90505013e027806e80e301c400780ae852715540238ec68207040c1494d75810a35d28a8c213186d453e10487c70a963f7c8a781dd2285453e0ee8f32a29b1eb43f5835b0b9a160a8a5c5551d8d2e2e0178b8aa29330b41088c12a28f07746845145a28a2e8c1058b9ea28b085c1068c0e9687082405a4b3d9686082c59e5143a286086c10a8c28a28730cc1068c409e672e945d7820f17452c8e59180d31e6545063d087bd1c4e437e86f8e42a27f096c4cb513d8e56029a228cd0908a144e60bd8dd2907b049c41e455389ba052404f855305653f2e7e588109d3f014c0644931a27233aa1b5c03d06d50c2e17c893080f30c2c03c430789c6044c183882c8eb71a0474f46f382861d6c1a084670f3a1e7c6ee87491d3a1bca7e9cfd3033d448627a91209d87044c761513b89e610f4227866110b61b8c01d83d51f913fc67f88dfea2731f5c09f8fa2a26f1a047b0513582fe33e2776ceed0da944ce076817699eb430c25a8cf49fff138c7ff4f1d8fb612d478e5131868a44be74a8134a25b028427584991d821d2c7138137021a24fc7c58b6c812f025c38387ab06bd44ae00780b0a253138c089815aa24f0bdc37347318e620562892c17d1da13dc63408f64939b13ec271843702923b8c35b89cc9dc33b847b8512389e6134a890c5e71a99447e0a1830f02be1d1c6808ddd1f8a119c79040bd8286028405e458b99e2162a2ddc5bb07750d0e7138342a23b14fc353511b87b60ec2878c3f90c1d41962a59064a05714b481550c98aae16bc8784d619a5a1dcc68185151ac13b1e0d28e3f0b013a4e2f18d4c9adf0cb474145e98a7617a26b6c11300d2311a102cd050b6e35bc1024c939ada2482648c08f0191323e6478c930c2e32426b6c64d1231318e6318c1098bb085462e4c9b8a324322631cc2904222e92446c8a518c62232636cd5f14090fd667883f50775318e32688a698bf0c3c0a186ab1b9e119c6ce47418af6326a2afc37509f2125421b811309c63b1c09b86450e761d043f187bf0ce23a4c2b886a68733396c86984390df90dc62af856107320dc424e85a493d716842cf86851ad927a662f89eb13d231f262fcc6318da083c62f4e5f818e1fda3e6c64d1e1a1f3472f511987ba02d20f0c1e11b71445e6c686e4a22b0c8421651138a060c94346848109961bfa888c23506c90b26164905c956b14d410e80208de313a405090c5109a1d3c3e58ab488c704fc6ee8d9508c61bc2817c4e9205d338e671806285a71ac41694e3d891e38f2887ce6706813ece22b8fb2a21b0c2419f510b8cfa0c3420e510989b612447338e3aa20f12445dd4d4d8d7e0bdc3744391891a0dd41c8493f89d624fc6a650d180c643443f8504b84ca1e043868ea49a87350c6b047038d02))) (q (q (ReplayFast.packedGroup 6 0xfdc25f8cf90d8a038c35c833b05fa13f430a85e902f61d6420c87d319421bec4f947d38606220c4f8911b174227da3acc88313f217243fc46fb860a27c22f4c4bf19f2038c36286b906760bf43618181084203fc64685e919521bec6a89091122117a630a86190c36329c2f48ca489fb128425f8cf901c61b1435c833b05fa1aa427e817b1402107c21289f3110627c44fc89f70292049c76344fd89d20cec0c08ebb019e03b42108427082a03fc07e908f123a28545408ab315522a7427e8f9102960ebc3aa87590e921e4c3e087d31102430c16a8b5916722cc47d1807b00d232e21fbd0fd01c7038c1fb8a02880327fc4f990c713f9038e268911d1e5204c419781770d8a1ae419d82fd0d861aa4200818721c603ac0718c8d09d227fc4f9850d0fe61d246e388810daa170c10d8d5f8492267a200d11d065e0fdc36286b906760bf436084bf080241343348d5f195544766ed8d9b11ed423e847891ca163061462543f7a23a1b14858911d06061c0c34686c309a2132c2818f29026205dc8a284a107ee12028a2c131060605dc74cc33b1d3142c685888f6a23b1b1435c833b05fa3284362832f150f2a1c47b511b91060984500504d893235a2200d04d026213440bb868d0d86100408b511785fa2ffa87ec33b05953b7e27486a9097e1d246e3815d1dbe1b4a333cd2b0a96199a872c10905791bee37d8ca091df23bc3cf4cf38a8e33ca43ec87d1939059e18781671e413ece30c908292d70cfc6e78fb30f49235e4b5831711ad436e1868a5c96a7034c5a94ff38c3216a41e285d49fcf06f449e478d8e561e32752cea50ebd3f5615b8fe69e7f07346bf41a38aae068a752c7731fe5347e29781b90aaa160a645c3bd1e1d10fe2ae843e98fb0e3486d4abb82262aea21fc43f0a763f52313c62718c316c4306446d80820354035446b88d611b25e1c5571d4a3e4c2ff4bb999162f1c10a8c7c97672ecc10b821b041a31825d9cbb31772082c5e14bb3841e08645d9460b9a32419470445018a32146c30543fd8a0211d41fe84d2866f0cc483c833685cb16bc79f8d1f03f10b8e17282e298c74514631423b84760a1a1b6c36d1f7244727a4c18306a53cae0918f2a9d3f021407383f91d3d174e29485510ba63d242c14f5b8c5a3d6a22fc47f21f90fae22f83ea80db05e403650db803a439240dc08510353cae26e8f2a989b00a46264b4184522d0285fc49713a9420e27490c49d87122c761493f893224fa1ccc68d073114e610b90da86bf14e41af501b841e440a7ffc0e722353e2e2458ffe983700bc60d4a8983b2406a174c6c7151108c611882e891d709044754e338126420a429c4f110a5356e697851f1ab5124e2498e3289bf122426f4f6d89e242fa544c6891511212e2758f8a86bf00a41af47f989ce212c25984b10ff23b02425c4e701420f347b687c9096a212c36a4f97828642d27c6c02b1f593a063638f9698ab00ac04480f5015d11463e38450989b14e47c68810988b14d40c64b9f8432086c5cf481f89e23a02151c4f505fd08be005808d103d053e7c2814e804b00947c2822e853314d46c9422f8a5600940a7c173029e07fa012c02505e614ac7358173029e18420c4c34702550096111823105e608a41178209184e14ac0958c4318aa0cec60e81b5004a2e645f88ab50c32353a012c557036a00940c4875f0ec234b43bf81a304ca0a8430c8299189a0a8c622447d863e031c23e4575891e13742ba511189de3a4a886c4711c39437e213818090af172465747d18fa2215c3df50678cea419a6e2c11508a521d63398dc510091d5e43a875699a70c5c33e8cd31f8d42de85b89d4a1b321d43d0508d89da05ec67c5087a0b6374a031c48d1f4604fc0315067824e1f8a82dc0ed1ce940ae0bf900c9cd313747344f578d6e3d5a778c10d0c8a3bc2807c52b06a5402e4f690869de313a47788751109e37c27efcd9f14293d8e1ab84449e6f0524781c0671dd136966428c8d041e329a3e6c1130f99346e41389e5171d018e3f8806289af135c0a481131b4a32f200fc6b109d2220477886d5003e01f40538d1b1fe53b1e7608dfb1c853ae627784a11d753a9e77187490f3e4432415c79f067d1c26089818517e5195632a8709105539860a18e499bfa3aa243cc14909ba21e40ae4e3f83ce416a085c179021519363268e64900313044004d7d8d7e35f2718c0691dd135f673086e89aa713cc7044d3985ea0bcc2f74d1581ee02d2468c0a5013e23423f6c7ed0ef1333e65183c517a52e2e1108b8a989316b46004c3d92de4104353496180ca019c4b0452b869214aa2cbc5970c6d2dae2fb8c54935f12745b5429d935e080c291829c8217054435f8cc3063e0bd40b982eb05da042c7eb4c359c0e143a41dcddd0e923a746eb4839865a2d1a257c6b9095d1efe1ba85f720163d123a1c0670af238e441c883b0f7e1d0c86f46539ffe3b0c29b86529857044c615419d80160672618c5c90d5643142fb846310851bc62e486f0985f0c3c2c74c2b892a38c2614c65713c5307e69c90d88fff044c0338ceb211a1ffa607cccf05e130360ed8fa097bb00b47b14bdb824e2eb67718bab9bf639025d1c01d20552e8609383431c852de62818feb20ba132c7cd4b77856e3faa5b8c491024e3a9a5b5c85b0cc213cc4bb8f368217042c88b4a998142) (ReplayFast.packedGroup 6 0x3e7c36a46438fe640a2301c17b110d17a62748dfd2021177e5d98c6718fe08445e4405f82b2057409a8017028e0514032805f0e1516e6050874f0f963d4c760459589d202842e4802d1d81164e1018fe1040205542694589a22a080229fd1431e6511de23b8fe489970ffc0bb44bf89461a042ca444989d23c7a200cb8f1b1e20ca1fbcce919d50eae1a68c4286e312543de8e271e790b5e02683f901d20b5a1b1c6171fc50c96299802306b50c4630b8f4a85af023406442d18a5e07140c642918a324052133c6590c8508fe00b87688453039455e414b8a8e08fc65b412f841e035480d877504cd00b625984b51dda0f3200fcb3907ee376c0a4801f1d0a052c016849d0ff227fa016cb39003e3a144ff8b3902961a0400f802d064e04bc1fb8ddb029213a436186c509a2133c35484bf0922143c5dd87f30e92371c734815f20fa37c436a8aa5012a26dc32285c30452128c2c486a684530f9c68b824d048e438c1a681728297007c59c8e851bb60fdc0a582290292143c3f987491cd227f2114cac30f9a2ae20a5c01f16723a144ff84bf003e00b459c832707ee376c0a484d102961fe4239849b02e205e44528e2b1135052e0a484e9097e1fe4241849b1bc21fcc3fa87491b8e1ef4713815d1be2043481c89f6805b2ce47428327005a0fdc6ed814909d212fc560850f0fe61fd43a48dc70f7a389c0ae8df1021a2aec32287f90df6126c0bc8a9d2072228a00fc229005a2ce41fb8ddb029213a4168817f003e246c188850f0fe61d246e38e691be224643228370803f033c0a484e90d52048c5008325029612445dd850f1e5a1fc43f987910e92371c0ae815f20fa37c400f8111021e01ec16b80a70f1a0a42192c17f13fd0c4635484bf123a247c48d84970f9a2eec6d68919122a19147078e2b12250b46168802d1672376c1fb86c1189e011414d8b4b0582280425f88f71406256424b87cd0af628b44fe884518a2043432285b90a7e114a168c52b167108a647b84bf0d721b041fb822905a20fdc6ed802d06062ce4274858f20321d546e38df10c8a0dc44fe42d189d223dc181882d0b1e3aac08689ff209a27f2114c22916720fdc6ed81490d821ae425f88f71106048c27482bf0582256450180651fa239647748e2713fa04343fa904d1c6d08a66ed82290537164c4f8422996721d64627412f96720d2c59c810986a2312a071c4991fd101b643e8ca0805b2ce401685e907e62ce401683270e06181c2f486811d0a376c1fb80e30d821b0c35c86c509a2133c25f8dab1bda01b40848045025e2ce401683270c5a1c0a097c7d505360d4c0978201023a08a42a1854b13d108a608e82010d4e11cc0bb819313da0d8416841939f5a002455e412f8faa13a42ef8c790cce34ac3538483094610bc1f3809511021d2c3a48e270fe6378455c8f8714d5042625f8681167200b419387030d82181c6f687d5022e01b436285e905361ae426882ff04ee0b147f5834d1e4e386c0b980250eb604bc55e906a805b0fdc6ed802d0622042424e88e511ee05240c98fc51dbe1d52084c117167204240168ddb0452243c48c859302262ff4089834917d904260848311805a0fca084c10916721b0425f86810faa37b41a3870282132ce40168ddb022e042214fc0291a19042608482298326163c4fe4193862227c2084c90f1232164c08988e0805b2ce45a5862d16720c9436086c5021204cc5a58603097e1ae42398ded058200b46b48363035a04b414f8ddb01c61b0c200819305fe0d341148448832715042a381330c2a0d4c1688209032621041d5881b191a2f9463d8b93194a035464442d18402065408e82d1006a2ee410d820f1789100659c8b4b0d8237b4084847305821b0c25f86c50d72038c1fb8325026600b46b483630c0606b43148401072a25cc46c864d12f110061d5800b0056081c83682ff16d20d4a1d5c06f06fb10a403a4363851a2ce2016cb39057e2ce45a5860702121b046f6868d08e6043425f81170a7a04b408a802d0a060d8c2a483ab07ee376c0a484e912b238c44fb410991ee338c59c8b4b0c060c9434683f70d821ae436284bf0a06132c212840106fa126c6b48109057a01140d644018802280a265cce316722d2c30386031bb60fdc65c84cb090628b466cc11313f9132e192868d0996140c8898c1f07060af40088cd899730c9434686c10d721b1426584bf0a0632e45018b4b0be6125c6a889ff097e3bac85686450fe2114c09f89f713f642f47d189f89aa304345164ce385822ce265cc499209a307c8724845908a3c325ddcce31b852e862d28ca48ccf41943334b599b86007a59cc0e313e92cc60058f409567307c15e456d8ada0af23eac49d0fa91fe676f8f5e8fab14f433186a686e31a0426584bf0a0612747088e090d4e3fa4162803b0b1214f408283710b411f4e5ff834d17e501b636286c10bd20a6c19387031bda1b0c35c84d102f201b414081731e4e0d4c871875b05fe02ac8354759869a32820a5c14b1c5917a65a58607064a1a3426887d5026217a40bb8e1919b11bee26884bf02e204ac2398fe88a7b14fc29e8e088bd304c415e8177057e378a1b1c519099612fc7f48e09002204141b18fc289fb12441828bba87ef1ae450240e38d72281407189f10d8a0fdc27e85e9221227fa2f4d10714fd13f618289f287ef)) (q (ReplayFast.packedGroup 6 0x178c372800d0cc20fca0abcd6b21a61ba2043c4f30d761974373400d801a0f3c1a6828106920afc10285e3010e055c17382b10745130663a820b18ed0e8e07b80fd0c5e402a0abc15709e6021c1e7834d06921afc10285d90bc60afc21e800d0502080c0aa808905d6164c1588b371665021e10285e31ad6021a103cb310026002c2798fe90f9a126c7e44087840a17842f1815709e600341e7817902fe0d347828281010e081c4f68314840f385c1f14087840a17642f085e3079e055c279843d001a05e41a682810db2267c04389ed169e022c2698417077508161e7815709e600341a682810dd21afc35e83a3040a03dc4f64205848a267a0abc00d079e0d34140833b02ae047407b8cd682af0f3c21189fd02f227e447b80a5040d021e10484c1099a131c2688801040a27b404386c302ad081e0a18123175644a2006c3cf01ee0a041e785750bc60d343728249057e4104005800d08521b7c37082070c2218da103c34d0bc61b8412482c1205a081a370c31d1af91b7e6858d4d058213cc67f4575879e0d342ba420d841a2f4a36ecbb90dba1b7c1068bd08dbf320c36ec21b041e2f02361c00d016d12a601580b6879f0b041e7832306063c1421589ff11ee281c2548a02833b067408b4575857e2a5229fc43d224512b68518956879f0a041a982f90296267a1bec9571886309c1b981bd1b7231421b9c4ad18850c564dc89c113663b2447142319aaa07fc7c28101001e002c1be419d9dba39b20c4c81b0a7d052e1a5814b04621b0c1a682f505f2062408b89fd02262fac18a819d17cd0c5610b8219173235cc5f841899a0a10f4279885b089e3c245989059079e43745a484d282970d3411882f903120d2c631853f1e12052c42d8cd917d22fac1068b98831308c40c481490d860d3417a82f9008a0d1c1a582c11a6210b459f83730dc21b7c36e857516ae1e1c3c98be907c6044c48c8315157d15d636e86df0dc210b4698818902921b0c1a682f505f221f459e83150f0e1e4c48783e313c23f3448c4373803223844528c4084630d34022834b04620dcc00c853f11ae23821b9c2310d8623a448f834b008a06240a4834d05ea2d0439f809506e640342ba891a86e7045c42242318d8623a41a682f505f21b8436f86dd06e634141e7823100262cc42358fe9108b39ec48c437385f201141b086dd0dbe1b8436188e906960d3417a8b3f18c630dc59e87870f260f8c1b98845123123a61f98f0506960d1c0c48149069a0c5450348e1803230ca43ec34d03e6006443e853f11af310469888a58416306243ec1f30d860d3417a82f90dc21b7c36e8361167a318c59f87870f260f8c55f8373108b044c60b820b17d51e4e82c83d71c2d0c5635b8f81062a1d5461d879305aa0834107820b17511dd63ba897c903706746aa873f8e7e2e7c60c8217175d1cfe6088fc117491b0e295834b03120d3417a82f90d861cfc0a789ff029213742878b5b0fe627c43a48de91cd205740af90c313fa043404a914313f2318c36f836b1ed91cfe7a78a068d87449424c8473008a05c40a084ef093e256466c89fd13ee01a42718ee88bbf039c88c42a39766177a0cfc09102dd062617a82f9069a206c488887d14fe13747a78a85108a29e415181891506067c3f887f30fea37743a48e27114a29f446b815d021a3bd453b873f0d85235e0a084b51bd63ce4530830311d220f2452ce691f0e05046f58a6083130bd41a6881b03122442422c2f5069a206c488887d14fe3d3c54288a515060626422834d09e6198424e81891fd1229626e819f0fe21fcc6ee87492186050425a8deb06263ce243ed1250932211608b8e7b14f9206e17a8143069a211444b887d10361d5468087490fe2430c53c842114fe137442f810d0a1629dc77a8e6914f921f617a834d108a225c530887d014a29e42108a7f114a13741608a83033e1fcc3a4885f021a3bd453b88d708462a0246bc10d033e41bc3fa48a585ea0d34422889710fa029453c842114fe3fdc53e487d94c23c14542814310fa29f4271815f0e8e04fc6ee88a514fe13bc2158415226a109c5408a7b15061efc53b48a58286377a43ed00d058229fc2ba8a82908b050c04f887d14fa403453f84dd02be1d1c3a48d010fe6206c4228a6090fb050c271815f0e8e1d2c6808e271036298443e8a7f09de127c53b8123185521f6271815f0e921fcc422c19f05822a0a40dc1431f8e3c1c81e8a848aa70a844f0855313811fe62798f091852354a3e6c4f308a5067610081ff0a3606723e5cc291c11188e2d886231ac5177e2ef87cb043a31723e5cbb504262efa189c9f3062627c22a9ca8514e6154c4f747c1862a281a3c6c07d1d4a2ad2057c013001a02ba2a9c17902fa22a42a98ac68eeb3b2446c476d843a2f2a3b4c5851b4d1d6612784f70432085c5eb47119662116c6c2470f98a60d3c64b470ba21a3b4206ec0dd0a1d1906173864105d91bae35f84f50dd51c0e00f8f128cef0e3462846758d02007c37f45ab91ae256a21dc34b1895059e298876c821f0c3c79086770cf6117435584fb09d2050c6dd8851021e447c3aa8dc70f82420c2d5853104360f0c3b6410f8286059a081c6751b423b140878f3500821c3c38987110ede040c21d46fb942e3a0c50c402d8b9200b2361c04512b91b0674e86d48d5f05ec6d9464d8d5e) (ReplayFast.packedGroup 6 0x44da2d1c5990b461d44427890b11f6370c48345a39dc623ea2ccc14309c6122c0898e488b2b138c56983571d85161e1de82aa89b305240af449fa1be127a169c14921350a3e27481490d620c1426c8e3b0f3a1e7c3c887491b8e0b4c16a88811e1a1b5414785ad00fa171c32a4577a1023ac42ca453d8fa21ef429e45758156120229ec49700ce39ca26cc4e920fa39fc83b44d5801244aa266c2f31895131e34088590b65036e05080da8807100c21844c19b8e1d2467a414f8be6334a00cc14f003112ee20380c88723019c1c844b9829242d2256c27705f20d4a255c2f70dd5129e6cf8a1088fb3f44233837688ef05e423e446f861a124419f846f1b9911d604f815888df129c73343fd8d8a11ba04bd0810f461cd43d08e2704c2019c1fe8e43026a037c1b8857702420494088809688df0544282832d1eca11dc66e44639e8e3a4442e43fd80ce45041a243cf849a090c517905685c738cc17140c38646030a1e3c4eb09323eec29e84008747392c25587b486fb17dc35584e50b920ebc23187c310860f1a1afca4b14bd0bbe32b860b208220c2156c499209228bc200423180ce083639980de838b13b473740ab80aa11d426983fd192102a67e5835e804b0f6c4134015806a25ba009cb9318de0714652400d801a0094140801305f2178c12480ab0dca277c6a684f3051a4102006c281004a0be400985e3049203dc140802505f2004c2f18249015602a4400800d06a60e8c073801506710096012899e823b17742f0885b0cfe00ec77f8fc8804b052c08e8025006a080682289e30dc9009608e802501ee304a0c4c745127900960128013023a01140c48201041603dc6164201804a0a04009800d023a01140c48aab0a5e27a42ee85c3012a108c30a80cf040203d45c6801b085610a420b862501ee3df41a98303190e0e341028991131e26344bf83af09b2049c1e687c30f1e0ab486a86711c3a264a102c0430aaa3dea100c281037207142608fb11719062614089570312080464a81c501ea2e42100c1c3038203d45ca4189850231c463481c701ea2e1a08ec11d00260a044f6899e823b004c140811d0dba267a08ec11d0a962a5401285d9051a072c31280870ff2149423784710add047678486e520c204720abc6bf05dd047654a87cd051903066468093841a3212048c0c10e5a1e0a03acc8520ea3232012c013050218bc01280f701ea456c03a89e9095901d631789dd051a161c2798edd0dd1009631786e50852004c00682810dba01d4350802503ca0b32012c6e513ba009414684cd12ae158c1b940258dca1a844ee84f3004901d6140862f00261b7437289dd001a0cec08e84f30cc200963748edd0b0e0b32009c025002601d41a6817f02f21b94048911500c613cc26340918026081414084d5012201d410284231a29024603a834d13ba081419d8157023a004c3728281171210a404985750a3e133203ac42b00260094102800d050201d417a80630dca12e425d84f3051a18044b28a950d421a8c1e7905d18aa0df203ac2050502055c1184013840a17642ee8025001a0a0419d820111ea080c17a86bf001e002c009809100ea05fc1a482eb1ab21b9c279828d023a06a40cc8965031218bc4ec4189934e2ef463b821718b1055e27982050312055a0ffc0891ae643743744189840a3414279842303121b6c21481fe831313cc102818884630a3411845898d7e434a254c089095115d6372854b0a4a161c2a9c9ab0331024e29189ab13c501d61408353040a17842ec8203012610a403a828d09e6081c36c865c86fb1cfc1be41ff8cba07fa0c4ce2f04010096102802503120bd46b54189840a00946b580250bc217742ec84290c5e105c7198553021608142c4800d05020a3403a835301fa06247558203001e002c0cc90ed0b5501d610188f50692003c005808d00ea04022a9c6bf040a13cc32e8202831317642ee85e10c02246447289151d6e19fc67386451dfe244a012c205001a0a0401281890aa60bd4372833b1d560c0c6be83531a4203dc2ba4553831200940a184dd092208142a98de10fe61d240ae814b1349154e1028189004a003414086e50c8a39940b18eab060610b41a9855314d115d65c4811c83130814279806302ae08141a684f300c60a046aa8189133d00961028281004a13cc0318d050aea0d342d1843903fe08c431b8599084619760058091166211ac33745a3840a13cc03190d28aeb13cc0ab806385ea3192012c2050502018c37282f5004a135621c8636804b018c3728117069a21141a682f5040a00341408f85004a3ff46aa810080c70a04031851b0a3e16f431b8429099b0a3435085a280c7081400684cd09aa080426e82811fae376403144d585ea0802031c063125913363228fb6840b003414085e305f21b9432282051fae376488891151a9a07f426a84f3098e13342ba8e7900c7191414089431fa6252c3b486370852105c2f9893b00c6251a2bac2f90bc61b943228e650766294a266c6e50c8a13345738e65126913363728645099a3edc49644cd8dca191473289cb1d55131e0068a590c8a131c4a48e79125d131e32284c70eaa33b47c58a4c898f050c65d8a12879f411c31b43a385f2178c372800d1bde1c6c300420585f200341408205051a0b342f186e50d4218dc2de861118f2002c820420585f2))))) (q (q (q (ReplayFast.packedGroup 6 0x119c86c40c794020cec063818500f21b2c03080eb0ca627fc65e87fd0f4e3fdc0898441022e1b0c47c825b068903ae52c8ff71219031e03085d900c2281c220811700f21b2c089865301d60cec4f88e751ba6061c0638cbd0ffa1e9c3f987490226138c74e8e69213212cc22a82c312c503ae19d8a131cea374c0c380c701d6183c52485f717f20b0c83845d98df6176438386c3997a1fcc3a48ee3141232f43f987491dc61ff43d390990d851c1e7538a228df7018437d80790d96194a37dc113024e20d452c46f382263e1c23acdfb08e91bae5ce8bf5180e1e345fb46e1973a2cec72280b48dbf0c3418488aa8b47049c2d18bad20120c3458546d9861e1bca12dcbed05ee0b0c81a409d84b60272361c2c312b91ad635587470ea21b0a33dce21115507ee3cf908080f307ec03c8a010226220c35a82c312b1111e271844680f307ec03080790cf62cb450a830d1f0e389c3d0907f0679194e27d8437024e122c33e8f870e761f8c186878f21aa156c73c82a90c721cf46768ddd09c6194c6eb467b83f601e40308a5f0cf6098450b8343861a0d0c7c346b580ca44bc840467b9166193618685a288eb11d44cf407980c201e450a8e2114b901e60fd80790c1609846cc89f08c173884442407983f6018450c80791125111e36b8f1d1f1501e6089848b00f10276032913080bb1bb43a8815d02b2051c0a2809d0e26049402e813686570c2451142d5830e312a0fdc6d91d4e044c0fd86b50db20b54586841514961084213832a85ab1aac27d80cf09c610dc089848b088e192436f81491dc60c244e6860b041f11143a387490ea21e446ee879f109e0b54790834121061934107867b077e059a36fca2509c6105450f84211862287236cc6b503f6018427186d91622122c2228421148a0d5c2138b208db31ad40fd806109c610dc36c8b0f209e0524771848b0e8e1d442228415109e2c9c21086d509f2414459246d983f61ad40308a2b1dc61d444278dc30842291235ac1fb0d6a1b6452b86db997a1fcc3a48ee314511b6636c8a551c02289236cc6ab019e138c3058a23197a1fcc3a48dc71cd2420c25985c908aa28742058a1e8c171aac2718ee306121d1c3a8860b0d8737744278fb30de9135e58884d716551ad603081fb0bb3296426b8a2a8b332c2c58e8ed7133507ee2cc806114be30bc2ec4133826621046a281fa8bb31ad42ec9139121616662ec86b50d861662223c9cf088d1b0e62f913911ed16662ec80610d6a166489c890c8bb3176450246c1824e339a2ecc6b509c617643558dcd142a10542108a0f186228322ecc061084228642ec90db0b45176652285c90bb11aee710890e8d6b018435d46538d6a194a35dc6bb185e281a35dc8f7210e27c4358c1270b4640241868ac68b47044c24585a28d470bdc712466f89ea04ee09d82fb0dcd197e0508731198d0a1e17b8286860f23bc1a040618cbe0184337830706762ce46c1466f9cb6197a183c909060e289a32fc06121f919662718e411b7a3b0a32ac32d19b911fe7b2832d08fe3d0a303cc21187e06fc5bd458f805643e4058419f8c2239ac0cf44bf848a005412442af848a41a4124406180c20abc25f446588823362157c6750606163c23286070cae0abc32a86450dae0524488465589421d6a303c4650676128466a86451f1639e43f087510ca9119633a83030b1e0cec59c8f9b0be6104c25086811eca396c66a86451f163adc73c86d70fae119449584b31b2112fe25f8441022e0cec0b18708897f19d425f832f11ed12fe337833b167201847cd86a3097e197c32c8dec897f0cec59c8f9b0c0e17cc25f8a310226122c27186b11bc240243f88465024e04fc5338d9514c91ac65588a9b12622a9a351c1130676110408b91168cdf110408b868106763d94384465d9b921d72305c6b102920d043ce879f0f221d246e382d520fa2d62030c06106761104089860b03023aba305c6571ee2182c50a8127175a289232bc32f0ce9182e7b88113091619d418185a30c1642ec3cf87490cab3b8c504460b8916044c2d1888480f3275474a908080c301e403085dd9ee21abc0bd90a686572c0c57a893115fd04ee2f38e8680c301e4195848b0226018409d850f0fe61fd43a48e271dc60c6e4ea8a088277284c0938bad14450186089848b06561bbc19689ff0a1e1fd471389d5142a1bec7db84e30a1e1fcc6768ec30a6e044c24587f51c4e27543fe87a70f7a371c3a482cf02c6033c3778e9d1cd2056481786d5028a051c01185c9014e1ca439387af0f2a0d6c030813b0c3a0c6c1a0406180c21c1a2ecc1130916138c4ea873d0e92371c360432b93fe143c3f98749065e04c4734814122663ca203cc079065617642108e830606163c47f432b80f21774195842111fd0cae2ee832b0226122c482850f0fea389c4ea88f886570cec0c285dd0226033c37784e308820a8408b891b0a1e1fcc3a48ced1dc63b0c5f6860b05fa1c9c195879506362fba305cbed02ba056418081470046082405345dd82461d5c72883030ce901e603c8e830606163c2ec8427082a241c48087dd11f91766089833b0b8f11040c28eae8b473b644ea40798b4601e448581130916138c2e38e9d1cb6241c47c85c913aa3de436a45c78e96389c4ea8e5b11f101e603c85a289c31914818407980f2427427085ab8606) (q (ReplayFast.packedGroup 6 0x143c3f98dc702e219145428df115a105c624e86850a0a10f4098848109e2383c7f486a7002215842058382828b191458a407981d6051403c4147828e360c4f84145803e12746c1850f0fea389c3f98dc70e920514322814714e23c34530414789fa27ca0a2c49109ba13c4708810d028901e600f8d8314d629fc5608079158905166ff831a81d7001c4fe409d813a02b654284fd14e502765858b2b16522ba403cc007051d01a67b88a0680c3349c2f5405fa2720b2a011c4f91f49001e501811300f2008c003833b1d72171a003c02300c201a461780790046017c00382c3083e245446c8d6d084a244a003c07900be107c01186bb000e24ca02fc0231236017c70140698916044c2718e611245001e003894480bf0c3c47b405d81420272011c0790046017c25084ef084a10ac20f8061022602b402e8685058601a43228f8b0fc21d447718a790fbe22dc6b6886680d33a2c353858d0c5e3b74371405d80c201e402e81130826109403480eb0142001c87081130b2a33ac4e683af15b903ae0758bdb0d8222da075c48b09c622b47b188aa80d3044c20984a1084a107c271806901d62b5479b8ada81d7049c5ed8aef0abe2be2034c8af17b622e202ec425083e017416180eb00d101760898425083e01745808bdb15c502b608984ef084a10ac20f850508821afc8888151133e045c0a280ad0586051c05286e0828f22747cc809f041a019c032898c815b267c05a86bf022613bc2718147000e02b40ac8b350e961d3426987db0f920eb47c58e0d0799051e089889d04b6027c12a820d00ce2b6a0a2c441022e10ac888899f083e02d408988d1173901a60348b00813b0fdc0ac405f80f2008c02f84250882045c161842b083e0274089841f0d0a1104250836d18060d5c4fb409d822625c404e889c81d72a8c6b6897c818f2b8c3ef88b480bf01e4011842b083e0184212805f00f2107c21584250226031c5328a63188e019c44a40c79c42001c52140ad814a3a8a02fc113148a017602e80a102b21d2c71387db1f0e33ac570405d916a1b04467402380f2018401180c709c61104089805f00ba33bc65e86450fe61fd43a48ced1c4e37fc7618f8706aa02b40a28131028e267c2f18117180e39a40ac8141078a05c407541478226138c65e87f30e9237fc0ac80a51439051656a85950fbe10a445540ad89ea17840a38e8c80bb017402f4069932e3b5c58d405d80ba044c034864519dd01a6342848b09c60b0c77f80691f6a3b8a034c11309c6261457b8069026a389c3fa850a80bb122c08984e3015a05140a48bdb088a2b8c1ab89d300ba2b820a2cff915b102b62f0820f14e5017e0a2805f015a191436b814914fd02b61118441022e02b42f186850916044c271833b1dfe0b0c1438239139a11141df83c117e22e6c07b818684732bc46b68982815b044c19d82fb17fd017e22081170446044c271833b077a08ec17d8209015a19147c586d70fc20524376875100be0b0c4c140ad84120cec11d85e109ea0ef4098868502261b2c30a84e31d1a3bfc26784d105521d2c3ed8f8b1d860d5429b842307ce061c11e8239015a2fc40b78be717d63da42eb8b75102e07043b18d9285531a1477f833b1bfe2bc421182c3030e22f403b806716e908ee089823b17d90a1e57d8b191dae2652111c2870bc2088a143ca6b17b6001c57d422394d6083e27a81131cf2049c7c386450cb21cf474683550e92051e2678a7507cd0516585814917b61b5c57486450d0a3bfc1618598818f01e401186bf08820cec0898117018e33bc5f98645030e3a34351905b197a1fd47138f870fe61d2419d81130882045c5f98187085205144148b5f1389051665e87f51c4e3e1c50640c786763a6c011806100f2031c1078a4114d6001e245811309f6138c21b8e79024e3e1c33e830d0d82196439d873d0dda11a429b83590f1e37743a482a921aa057474e86390096156c0a381450df2001c78a85f90e29083e35f8e8d0c8a39e450940c786763a6c52c8ff914e5017621488b48047018403c80c70446083c2d186db1f6e138c65e87f319da3b0c29b87491dc6044c3fa8e271b8e1fc46ee813f0ffa121435590831cd205641e281410966051c011805d026205c488784610dea086c09b8ff301ae44f440c417186760c0c0b88a1d0477108c0c3405d8c2a2b54211867b0812106c04f805d15ae2b4c40c83ed0bf21752107c06100f2031c111820f1d4e2c22107c6ab09f6185427184370916111c324832b14460524771820f1399088e26b848b14b21d743f987491dc628aa063c07900c2088c0638a04846b17e42fd8806818f08d4271833b0226122c223865113fe1d743f887f30ffa04fc3a48ced1b8e05740ac8ec3210612cc1e2823b030e374c063423b884627e211ac33b1d3629ca111c0610d61031e30a8885141a017404f88190812106c2ea8a0f141617e41f64079940201e40638061044636cc19d8181082a183c5038441022e119460485f713f5088e03c80c700c2110408b86af0676281c1a18465050e2ffc17d82090aea09845fd8289047608e411a822303661baa2bacea7110d0a1e220811708ca2cec35784ef094213fc35f8151050e1a1409884558aea39d2143c441022e0cec850811317f60a1c5ff4343a2360d0a12dc6bf09de39e43798645224d03ae089841d067e) (ReplayFast.packedGroup 6 0x3d3409d80cd1f1e176c7e482070d361c4204dca4d1206026c7568abe8137050c26e809b1d0501560118079000e01540b4816b02df1374227810d1fe905ae0b5828711f105ae034890c82d301a4227810d218224bc885894c80d3113c33084f3093a1a047418f9d0d723d343ea86a70dce16c46d7806904ce1492034c2d91c0901560348054829b1274331858d0d4d031e30f8719104612c47114079804601e44ff88f7212a3aaa03cc02313fe23dc03c85ab1d5501e619d807881370c0c3a9406980d2246203cc185214d01a64178a6880ab25246cf8ae48047001c19d807900d2128401184ef13fa198442d814d041e015404d841f082610947458e2f080225dc17d82c704e6184c0564055841e216c33084ef0a0a1a140988cfb0faa01541cb84008137083c227885b00760d54086833b029a198427784a10a0a0ccc08a8055002205c466582c71e2210347b486a71a3219c4341809b0362031c0f8824f02d20c2420e41698476285456a8f5503f5031e5658261018e05a457184e70cbe0c1c05d8303199505a61828aaf067a139c2dc87a4818f2c0405083c904622c142068af6813722a436f841c80ab198442982228047281403480c7000e01e402a833b004605a4212809b058601dc17e816e813705a419d814d00aa008c12d809a82d301540118169065627ca0b4c33b029a05a4640879f210229720b4c33b145605360b5814c804713ac21e84a10a0a0cec0b4841f084a104c0b580230d0a04c41618c1f05de01dc17e8893065631ec6378b93036e219a0b5c4eb09421a0432b87d5003e335432d907a82d30534449832b110d0536275843d0a0a1a0467c801f0cea1bf40b4816b19e20fec2694023883e13a445486ab1c4219ec36f8c81152622bc458814910aa008c22e8f20818f001c03c806900aa0cec17e8097822e33645ff4055940a27f4275843d018e12842828097083e1094209825b0d0a04c473a82c30faa33ec60f807705de100402a8645029a201442787a7068a093c1ca895884b738844f841719c32332a0a6c413084a1a742c2838319f5025e06389fd029a13ac21e84a10a0a0cec04b8131065239d4154823905b63fbc33186c9211640cc5db82c302df25845c94097818e38844fe814d142a1bc45068419012e282a0a6c60b02620ca427584a10a0a0cec11c8fef0c8a201442787a70257446c1a240c784b60c6c7b8812b15a2026e2098425083e13a4063810d104e2a8c5578ab706aa026a063c413084a107c0a6816f018e04d20b7c06502dd031e20f873d1c4e1d243d08159018e0d1405082c3227d0536551812709d2019c24a8e431dd242dc39d873d096604fc3a4815901422c8a095cf7115a23dc40a68f71025505be0338ae10586264a0a6c4e9159600b4557412b88320ef456580971545026e0508067092a1eea034c079000e01a404d81710256141419d818713fa10f424e84f30cc2113c42d803b1fd22cc422d8011020a05bc15e828e82571bbc282833b030e2ae421e849d09e619842278fe9166200440a68105025605bc19982bd81921a14240837f01561f5476e417186b2026e0348079000e05c404d42a982a214141a1423b861a0af41a04171841e05c419d81871ba628420b8c20f0475026e03c833b030e374c03482a901360cec0c38dd31425026e7108a5680d301e4003806906da026c4fe40ad889e19842798e2f023a165a04dc3ad075e0cec0c38171089e216c01d83550cc213cc24e843d0a0a02b4342813109023fa422d809b02de2abc0558e1910a642e2056c33b02e202b21d7c4dd067605c4227810d1fe223021d6c33b02e22962111c2230cdd0db6034835980f20cec0c390a686871a1422a431b9ee2224a016c0a1005a3daa12dcf7114a501e6003807904b642340bd86af0856403418d432b86123204415431b882a28fc52884e7149e30c452342c9861a1bda15ec79d10761e7a143c44f021a442a12dc00700f20a1c12d42398d0a127421e8238851f143c3f9874909ba113c0868dff08de282212dc25b1c060c244f9425b93fa096c227810d06560a3a12dc9fd158a0cac12d8645210a201212dc49d0d5613a427d833f04b6373c3ce879f021a11743a48dc71c2629fc5538881210605241e184b6850f01e41439087055311bc4f84287800e01e484389fd050e29aa147c41104b50a1e33e830d1c421074086844f1589096e6e7833f08ce115c74b423b861a380c55c407980f208ec0bd900c847b10f45178d28847701e400385dd14a5083e227866109e610f428281510d7e083c37386e305ee349c08e844a84730af416182c880f3281c0038079067627f40b8c4f30cc205c42274079800e0cec03c8657003e3e6c4fe849d19aa196c3318dec80f301e4075849d13fe27e4500850f0fe6371c3cd87490922281427085c92152429474e8355108d01e6846807884471af42278661093a10f47f481051dba19fc2b086a6841f14140a886bf227505c600f8d830d023d9470286fd093a10f428286a71fd23854163814d0b1501e62118078813b3bd47788e0e80f3001c03c809d067627f4227810d0276296426e850f0fe61d246ff8a2a8277198427a86b90275027627a85051ade054435f89fd087a198442d849d204a0f5466d82f71fde3f841788303067e1e94703850f14b101e6003806900f227f404e8a5909ba))) (q (q (ReplayFast.packedGroup 6 0x20cc826881f0d1218fc4208ab2827702b4008801f0d220cec3d58d83059504ae18780111c160cfc545810d0f42116441987c5146d047600884eb09322742056c11d015a04ac08ac011144a395c52e40ad8256047405681151452004472b8d9b148a2554169817b11a9045600884eb0932108420c8407022a395c59089d111a9045645f8b03162214f457a40ad822a05ac08a801109d6126419d80ad1cae366c5228dc310920e3c09d817b112504ee24f8940815b180c08a833b0302105409d80ad1509045600884eb0932108420c8407022a098484081690f3e1e84640838f15ed045600881151cae224a08ac8c1116e045445d412b94020cec09580cf0302053c0ce801121021e840a68579093213ac41e8e270f8a0b4c0678a43003e13ac21e81fb0c8a2e3c4198e0f01c60da422d8adf038a0cbc0b841fb8022391c0868ef51541067608e8a29029f04ac130811d0aee0d143cf8c81143a00440958261068a1e840a68579093213ac41e879f19020cec0678181023a1a4424c84ff087a007c5308a771ede1a340988e0f21163bcc84f412b829e05ec448811d0256053e08e8a86825705ec44b8c810f3e04aa0a6c7c5137e19b434a411d829a04740ce8a5b033a053c2758499021e2ab20cec14f140205ae2748261005a29140b4c0110ce613a41a284630f3e1e846e387c5218a185c64f414f829e296c008814f08322b4433987431471053e5008261080e1064275849900220d143ce87a11bba0e3c54b8f671545053608e814d11220cec08e814d030205ac447840d09fe1264275815102d208f40088691078e053c6578579113505ae08e814d111e04740a6816902d505be30e8ca482d7227c44e837d115105a620c84071146004444f88a91136045608a87d0829b05ec2108427082a03fc008869109d60f1c156814d0c1e05a44a88dcb165905a61af8c99196632c20abcf091a3505360a6891d015a2b2a0a6c011027602b45578e7d10ad04ee491891506fa245a08ec33b023a060427584ff087a0044348813b029a0b2a0a7c8a30b9222720a6c1510d8a39d41ff8faa8277060419686c502a213fc275843d09a639bc1db817101c614843068654823b05ec08e8d9f11ed047672d8421142e396c0bd84e90022285424b88f90286048c2f48d9d021a283418188330b9219141f789c8822b13ac24c838e81bf019c06f40af806600940578114821f028427390810f3e1e943a485b91ee60562083c1c507023512056c4e9028636ec3228833021a05743a380ad020d03f67728da281d702ac1db866519a1026e00f8d8280ab0f6465340238cca336a008ca03000f001c011805500220cec3d589fc80f3098444940118046015403c8011013613ac250833b01fa03ac330865b0cc6043c52e8cf90cea007c1618e5b066e060433382fd01ee10845ec80ff079e2e244d4410f828605a2083cddd021d03f6011805500f2004404d814301fa041c0b4866109d60cec52f8cf90586396c0c0825d01fe0bf4646410780f2015401180eb002103f6011805500f2004404d80fd0c8a198c0838dbb140d041e365868509d60cec67c801f1cb6060437e82fd08422f6465385c913f103f6274807900aa008c008809b028613ac25084ff067620cc086815d0e8e34040718fef020a08e41818ebc8137241c04d80eb0cc2242a075c68509d60cec806849f0faa06042108400819b1b24607852481371a14275833b201a127c3ea8181082a108404d890d11fa24043e788fe81371b2c342833b1cb616cc17e8ca70b9223fa008c05500f213ac011833b013603346d98661089e216c24f818101fe038c01d82c7084203f4008836f0b36346428c8fd8819b3f7c06689691b3e03ac3228dbb14e503ae6cf84e9028620cc086815d015a29ca066c675060632fc538833b09d6127c33a830319f2060407b842101fe1a043ea85b3087a105427f833105c632fc274882d021a209c68c8247054626c2056c30f0d6a214204dc05500f213ac21e84ff00460cec04d8db30cc2113c42d849f0302038c01d8069058e108420a80ff020e3f241b7859b2276146435f8609066a249448e8c8f196632b204dc023123a01e402a8023067640340c0809b019a248a04dc0ad013624ca066c33b201a060421084eb093e1a0433a87d506061004322890b067e1e7c6e390311229026e20a84270842026a056ce211241026e493892b0f9e24a203cc00700f2008c481809b219e2a4204dc9030286396c510869880f3001c2538023000e240a02ac02300f20154075849d09e61984227885b1c5e3a2c01d809b0d0a053477f8faf0339026e056809b09ba113c086849d0cc23a2c2798e2f00d2047473686bf124a20b2056c09b09ba12743308e8b09e638bc2278069023a39b435486bf124a25ac491409b893a198474584f31c5e113c19d891b00d226bc08e82c71cda1aa435f82fb04e602b4563814f14d5015603c8023000e015404d80cd02de23da066c09b120a050c19d80cd027605a4594413b889e216c01d8b311082116c33084f3093a3fbc19d8185120a050c066815702762bac34c413b889e216c01d866109e6127421e82e90275055e227810d02ad05a6187869882af2b1c4dc82570db104ee25582f719b6055c7e48cc5044e0b0c845907116890336227885b00761984279849d087a140c72d8f9d0d72) (ReplayFast.packedGroup 6 0x4868158861083e245415e803316dd04768758e76823305f4747817d2019045624a867d0bee0dd41d140fd97fe2f745c940cd800e28d2056c00713e9004671f8b92800f00440568123019a083c3fa8e271b161ff43d38345028613743f9874902be035c19d800702c606140b28882815b033405688f7003e03f40a340ad825a033447b80ad1cea374c0038e98815b02b44f8410f8a0a132a075c11317fd033600389fe815b11bc503408f971a03445f140798aae06947c985fc800f023c00389fd09c6050c0898dfd02b1017e05e89fa800f001c47b80790472017c2138a1b00be109c03c808f13fa44e43268a0a80bf023c4fe805f22360474441407980f21054008808f13fa08e405680cd0af23acc0a640cd815a08e402f8a24815b023c4fe8011021e19140898079082a017c0929139019a15e426f80ad1d66267c3e884ab147903363268a14817f15e406640ad802219cc056407980be004433986ef047201e444b8743022901e604789fd00be01e4008810f0c8a19cc09284ab2236220c3a187ff155101e60088673133e01e445180ad9c72236c83b405f8856017c0928425011e27f4377889b01d644444cf807984aa047202fc239024a10ac04789fd083e01e41ab805f112e044c056405f884a13bc35f9111133e02d40528bd51f72017a03cc08f13fa049444e8a7900ce044c88884750269017e84486e2800f048402f80bf024a13bc03c8427000e12bc04789fd0226237c08b8c04817f243402fc011024204942778079084e105402f812b0d72360c0bd84210e1604ec5a38da308e637942dd846b02da0b3c0cf8007095e023c4fe80cf186e31445f085730af602fc6138f19023239ea09dc08f13fa2f6c50a412b884e023c4fe801102563b8c5d6874b08ce401c51d412b80222c7c0898ee302d63b543a5838d137d017e03c817b024a13bc2138121000e017c35c8d83168e20e42578011084e05ec210808f13fa04ac628857919bd04ae50a8af30d822bf202fc079000e0cec02f8a84824310ac03cca0700f204ac09d81530292023c00389fd024a13bc19d8ef70302127c431812102d63b54257867682a704ec095808f13fa2f6c442413b912e04ae0c7812b011e27f409281531cc63bdc181813b0f51063e09590cd011e04744fe412b811e27f409289f30292054c090c6b909de41e431286e30c8a1b5a087c4e30256004203cc18f00f2267c12a888280f3063c08784e3024a004488882f70226048432290d700f229720c7c1531cb6043c08e88a882b3004424481131d5104960928a048257044c09041258476043a090cdbf08ce394a08ec0110226138c2448ebf068a119c09081250f3e1e84729874919da389c759864f02b208c409a838d138d043e04789fc819b17dc3108821027e37743df40ad80ce3e2409a408f819a02b404784eb084e12644fc810f110502b60568a87015a047409588f6823b001c19d90ab140d02b6008808f019a047405686ef0ce608e407587431c72225c3e28415029b1f4453d40ad815a12640a6817b1b46281a0a6c0cd011e02b424c84eb000e0cec0a68aaf021e22a208ec011023a19cc0c78415227227ec4fb89f9059227c20c7c9f700221d0c441411d89d60ff4503408f811e280207ec007067642aa066c41906761264056811d01fa03342108861025622a208ec0ad000e0cec08e814d9dee0b2a08ec01109d602b404780cd084210f4451889b115215e411c814d112e1f440a886bf1cde227a066c41909320cec06780cd03023b4405640cd82a6023c0568ef7019a045408e80eb94ee08e455140cd8262033c056849909d610f427f81510d7e39d419482e9204a03ac071408f867602b43d581531dee10ac066808f110e08e445440cd815a109420f833b0f56054c77b808f019a139c05089f3029208e426c874b1476019c781905f06e10336522823914f1023e09884130932107c2758425087a13fc0a886bf1cea0ca417484d3031e023c06683bb0a3e0ad47de8480857b2f7449f4033893213ac01980b11662212a156c6170ba50aa62ab85fe833b13240ce42a39926247a147c52906c50a1e1a583aa84cf084c3c642618f6e114212ec0ef1eb505ae271816a84b711e422f425780360b42123c3c5064908f60708f8c8477400400842399cae0042118c4e31d85089e2978538844700dc1ae420f8a1a0042003c691000d081e0778e5483f70ef489641c58d4244020cec4bd07e905c624b9066817f01fc05f416b891611120b4c551062105562748f96815b02b4806413b84c2241a045c08b1f5102b609d80ad025b00445038e5713e502b6502813b015a04b43228833021a05ac84a88f6825b04ec00880ad02d2125c43a9095124502b6096817b015a054c1948e75082605520a9c0110d2243f2096c15102f604b427580110d2204ec05684ff104e20cc82686450a4241542a486c70c7e33240a9830305e2104c7194153867e0044274879d0f3e37743a48dc71e461b4c52284b51d8222a2096c41f0159038e275849909fe10f47f780e31d0242bc0a9812d019905ae2748011067e1e743cf8ddd0e923c8c0ae8143124505a6008833f0f3a1e846808ddd0f8a3c8c7ac8fc51245055659881710b2203220a7c4eb09fe209c419814f06ce148482a8154819b0334347856c82ab05541dc8cc8829f13ac24c84ff087a)) (q (ReplayFast.packedGroup 6 0x340c02581a10ab20e4c3dc87e3054e0a9465082e11939046e02881db023506362b485bd07f239ac0b08e5b0c2500f687a8705051e14cc2988c7b194a328c65581cf007a41020b5d0ef174638d40b5418587b2328a0c0c939012505961e28ca302bb0e7468c415387d217fa09cc62902a5041e05a823718de089464282090a0e2e4c0ae82990ebe1dcc083910317c9041e05a8209046e31bc14c87670fd61d7c3b98d2d0a6a089464283b104ba328c6548165219210d463d83851aca05ac65240018a5e155468f8809101634b43b081a500020632001cef900060632075cb93194643bc00e852d08da3dd47664073836600ac5b18b6701ea410c64280eb194a06f463d8051009f013c039839b074e0742075c5ad01ea0ea408d8435085e170402886150c520fa45f28c7b1952406c3f682a8816732340158ca701ea33046518533208632146d280eb070a0ea40598ca517ca187480d81af0eee31ec40685830a9e3cfa075c02b01ea410c6428c8d194e10d421783e902722f94083901b194a18dc3bb86050e1a3cfc07541078c2a079c08d862900a2041c654411b805603d480940b3994e32942948c8d0c3a00d404280e7016608ac64285ad030231ec74f8ca90c6e3b342a8843110120fa408d41818aaa160c3f590f282f7039c145843482db00d421a8615025e410c642415d98de2e4c5b18b670366004c0db863518f610c421a8563074a096c1bc815d090105ae30b8eb482cb185431a862d194a32a41c68eb482bb0aec82e414f829e1752074c0e900e504e6017804d0272079c0394159839a3c5a0a9c55d03ce37020a7c5ad190905361048256818f01f403d80c71909051e2838434827715147be40fb81f6312a078c0f1189504d61e28134826f1a7c6a44135873e328a099cca7190a16b40d9820903da077c0e98ca5049631ec15585551a862f9208ecd2d0ee626840fa81f717ca001428a85af034a32a46f18c7a822b23d44758074820f31ec2d48bc281fb3c24651404b8ab6012c0d240eb9fce31ea071c0f116b9031e6c68be4817f0fe467b40af8056414a04bc5bf21c500460de81b5037632940088c6e81172044637407189ca4312019c51d0a4617aa012c025005a00cc04b80c713fd009602a802d00660824012810d022e2cc47a88bd3013e029404588a11152227483085e1083231bc45183d9080e03f444d821710b6227c05f8cfc804b082404b80251142027c5e980b51dea01c2045c209194e1b9410e808a80ab02bc01680970066015481589fe80ab082402a88a1013e2f4c05a807102663bd2038c8a11536019c5c9802b00e10156104815718de00945988f5117a6027c052821d0422015444e8ca7190a2e3c20f85b71e610096104815718de209c02a8bd3004a02d202ac09f014a087402a889c815f00b40198007151e02bc063811701d62a32063c20902ae038a057c209000e2264063809f17fe2f4c08980b5151a13b405740e3893213ac8068421085603dc07f80e2818f082408b815718de2cc40038f5117a6027c08a821d119a232c20c841f080e329c2748bdd1186232446383d921de17dc1ba80c6805b00cc016814b015900b6019813b13fe082418082ff005a29b416089fd0226138c24581170cd2302c1518143024605745f987470e9605fc1a78d011c4e22345fd8f2f01aa04da016c209060227f408984e30916045c083814711ca2fcc0bf834f005a2fec0a1815d0e8e1d2c6808e271e5e04dc06a81351151041e4fe8113022e19a408e8c0b11ce053408382a2829b27f40898117028f05f45f9411d95a20474567413b806627fc104812d060100b64908923005a218209ac8951dde229a030ca2f00c104ce5988f50825b13ac24c9002825708240a582fe81c70824071412582f2374a057c499015d0456003809f014a2312071cb8913da28bc689408b93ca31ba019c99f015a045450389ff0066022c092812b02c60b04071412b85f22812092c2f3012e409c502408b8066022c501887713e5038e18983391941022e17980972056126427582f309fe281444186bf224227e40458df4806700cc0a18df3058227c2019c03301c620dc4f940e38246050c086811313fa40ac0928833112e19144028843109a34043a78fcf1d8229ec2038a788067050c6f986ab09d204ac0ae882d0ea20c0c42788050daa0bcc3658a0313e231b4071902b13f2220c2e48033140104ae17981431be613a4365810d022627f481588330c8a2014421884d1a021d3c728815f060627c444180e3014227e2094c1091919041e0a181071baa1d1c74e4107862e04a2045c43d011500ce0678277084a323415e80331726035c5e940e389d213ac24c843d09fe038c3228805109a1d3c0ae810d209a3bd440f863d0c760a5c0a78133020e1202092cb551525045608a80ad13fe267c17c80970932449447b4115815a04544ff4121821a044c58a89fc823309d41798fd6822b04640928921124600b4430805d82fe40ac747402d8d5613a402e891d005a245420c84071226245c08a82c1121d017620f8915084a244c033812113fa044c02e412582fa374474741198232247c490892309d2049443f89fc824b247c274902b10c20494212891d005a24547078ef50c8a043422488551ece101448b4125a056218448f84e91226019c090891d005a14f448a8407122d) (ReplayFast.packedGroup 6 0x1e04386870500de32a2018c007043214d413287810efe1d8c38687ef1b2620446818b93194631cc1de803082b307ac008407b956a1d94391872b043a006c03d402184260082047c28b011d04d66b08d3a81d3022411589c2814f08ec61c404d809a39aa03dc07b01a2439c0538385077a10d2054c09f111d00866b0875f0531005e07c83f90325005600388c8802300846538c7b191a02a40088ca50c3a06f400a8017005e06644ab820517a609240ac8be505ae03a46548385026a05a2102cc8d194a06f405480150166005a0ccc02118f602a40088ca5002a32346538017005e08246d2821b033223cc5e94017991a06f4653861d000e31bc10c8957049a000413283850f0217043868fe717c9005664681bd194e187400389890a5215545c980150422255c0b88ca904422f4c12480d7002e16f4644820517ca43bc735854d21e2393c6da4221837a255c0218ca70c3a14a42aa80350456410464286e5195616b4879899d1af6452a108cc8d194e08246d2821b03472f4c4799020802b329c646861d042100460108c7b015232346538011002a2e4c0d189670c3204e465441a3802a2e4c6538c8d037e00444ab824d075203d4111858f19460ef40144015815232340088ca7037e001c0d1817119520aec1c2839d194600545e980d7052e31ac12341a781aa38a20d1cca7191a06fc0088957000e31bc12282990ebe1d84696877f0e0a32a42ae80bf17ca0354131417b995205c630c825482db157405f40a9991a329c30a80a90d22068c65286370aaa14a40de82930b022f944048d2d0ee605c40b682d7016632146248bd282e31fec5c940a98c2a323465381a3194a18dc2aa81bd015205b40598bd30436255c12482d716a62f92059c049016505b664681bd194e001c637821912ae091416b8be501ff34947f340a9991a068c65281bd194e14a42aa86151726084405480cf0852108c68c8ca321de03fa054c615034632942aa8c8d037a08445c98043194e14a45b08b65000e02a45e980d7002e086c437886b040a09b426e848f07121e046f0870d0fe205c40d340a9991a32940de8ca70a52155430a80a9070a106c2c18b810fd632146d282aa815300d46468ca5037a329c294855502da2f947d6817b041208ac1de80a882db06f411c816c84232e4c6538529191a001c63782190036095c4ab8d0d0ece093406a87eb17ca160c7ff90ee834732346538007034608445c98629194e32340df89570c2a001c65483a920962f9407485c1005e0932108c1bf0c2a09543148ca8837f082410d821917a6408c63741a3802232320a7c02f208103fe00e820481df34943fd402193ae084407f800705a22f4c163861501de1a4407f800705a22f4c63d8ca7004231bc0df8635194a1554294858110161fbc3d6814f05b621a20a7c529013e02840d1814e80431854348821d00420b0a077c0ff05a22f4c63d8ca705920b4c108810905b2033c003898b05c20a5c38e871f0f5a091c6518d09041208846428d6101de2f92169c2c901fe001c1688bd318f6329c637821d156a255c3b2872305a6033c13a898b05c20b6414bc043052d0b86003838521962e82169c211059303fc00382d117a60b24163c2790502268c0528423130d06fe30a8bd318f6329c5c980170c6a329429481bf04ee255c684809f21de08120dfc00712bd03fe0df8c4b01fe0b4a0dfcc7b037e2e4c07d82c705aa0b6e13b9152837f06fc16142d981f62e4a169c10905110b1e63d82c718dd065e0cb81950a3626aa168c0f905910b2e0038b128593083c16a42c783720b0e31a8ca480af015c4f542bd8ad23fac0d6800f1cb6184215dc5411a6d0aae2d690f28043155429785811fb60082154c5c1081e2e12047c08f178d0a9e72d8e6a854b0e64687423b84762f7a151c02f16a10a5e00b806a85170a2c5b680d316e50a2e06a80d7172d09566928704847703545be41378ac61a9409b404f80a200ac07a804e845314d46838298840f035468641d18e1a1fea026c62d040e02fc87885651ec900fe0268c6f006a08dc0e8804d18de08dc01f8b9301e6077c114403f809a31bc11b83bd007e31ec11cc3bd07b631f4651403f80b615a40e481ad1a1200fc65190ef174600743d9872500d6033c114c62d050901360fb8c85042608c45c98f3b18f606e479d8c7b0aaa07dc64282130b5a350c5f2804d07f208a2118c3bd04ae1d943d88ba307b6328a108c289041f0d4421d41f78b7a06820c2cc7d030907d61ec90ee83db185c2a885a91d42452c3b587ef0fca191c2e841d1836606520dbc3db02d72e4c0b58ca28347077c5c582210a9615346558ca307be1edc5ff41a1844a3fb20cfc23d17c9063e6958ca282b3034c6444049994e32941de83db009205641048d891b4905662948c8d0c3a0ef40ac8c7b037a15540258c8500df08ac6c440499946329c6528c8d16c22d94654806f18f6063c0de85510b5214a430e8169051e0e2c1c38813102e1c5c69687e90a2e20343c281a3034a17f433c86b30b02099418680491f7e3ce2037c0f5005e01440e6806e831f082462a8da481d301340744139875204e2054cc85009716b42fa90f2805331bc0148ca7191a086429a8571023631ec0da8c45189a02a43af8767090e34b438b90f51952012c12281ef12ad012e02d8b6116ca022416b8be5008e)))) (q (q (ReplayFast.packedGroup 6 0x2e4c43d8229077a37da014cc85000e329c0008047005232346d28049049200e46f18be5203601343b98ca50efa099413481c7019e3bf45c940398052329c6428047191a36940248249007216b40038b611952013465285290aa2013c4cc8d3504ca1e043be877f101a200c3f4811d0fde160c3568ccd029243d424690d0809f32340e38b93000203c4151404d8002011c01c8b6716c6012a024cd0919461a2c0264039805236946468047190a001c6538001009e092401c8de317ca406c3b9877d04ca09a406a8b930c520122027cc8d194e16b40038d09194614cc0278de317ca406c40a87790ee62f4c38b877d0baa09a41de80cf0169013e6848ca3194e18dc811804d902a2f4a025c54100224072023cca7190a000463782130052323412289570382070c5c98c0d194900a60848027800e000401381b3005207240e781cd1b4a2e4c4d1816d04922f9474f8637019900a60138ca7190a001c0008c6f0426268c125824503aa074c1398271194a2e4c5898231020d009e6428007194e00040138029191a36944d18249008e378c5f2901b0ee61df4132826901aa2e4c09c8049809201ca023c0270052001c6d289a3049200d46468c85194e2d845b28ca920821b94655803916262c5c26e86cd05aa033c134877d0ee63be40418081096e1fc42874039897e18da018cca51f422e4a014c027190a03340038ca700522f4c10a89a304f20b52014c23701f20a0a013cca7190a16b4003800118de084c4d1824b048a009c2b48f3b007206b40d58b931cb600c40098b77056218ac0368aec804f001c6428ca718de084c4d18245049614d42d68001004e17541de8029146900e6637800716ce2d8c2b48f3b035a06ac5c98031002618ac28080108063268c4c4822904f20ef426a4029800e32146538c6f0426268c122824b16ce2d8c13c84d51eee06a415b82b1009e01b417380131301009e6548ca70426204c40b87730ec6359c5f280e51aca0a2465282a904ae2e4a010c2bd082e393200bc4091c99005615381608023158c7bb805900ad00162b482bd1b0d000600881b3194e31ec0038017191a00140008bd304360054652861d01fe2f940598020802b329c6468bd3036600545f281e50043329c6468bd30436001c637824d156a17c43b08ca90efe186413240158436001c0d98d3f0f021d8c55a81e518dd0006646800718f6329c0d98015194a18740108be5004e0004074822b01c217c40bd8b928003329463d81b318de07c4070802b00020e147b44027836631ec6468ca50c3a00845f28209043208f46378b93004e03f2010c007031203fc06a820918aa2e4a00ac089191a329c0d980150c2a1864654855d0b7a02fc5f2802100de32341118ca3000e31bc40887610efe312c13180f701aa2e4c6458028804308241014015991a06cc0188be503ca04bc6374005802e32340038ca7002206cc6428da50b5a00145e9807d1802099c65a877318de035c3be8b9304ca079c0b74005802e36946428c8d000e31ec65380110366001465285550a52187401080ff00962e4c2c38be4800b005c002824503ca0042002c0171b4a32340038c7b194e00440d98005194a187401080ff033e2e4a002c0171b4a3214646801518f6329c00880050c2a18646548223194600e45f2808501ce0fe47a88433051900e66d28c85036605b46b08b930ebe079c04540058b5a001c0d9826500621e043be877f17ca1d8c38687730fde08f404281f91726001414c81a518de31cc01a83bd016d005e00a8c7b194e00440d9826f04f605646528017190a00dc5e980390c2e32a4026843917ca011c63781df172603444388ca70b961734448888b09ea018a023c0470aaa06cc6ab8ab4807306cc137827b006e2f4c13e80a9135100de2948d89016a0e8465483bd006e00ac0b5401798f6155413781b30072185c654801703ba31ba01fc03f0169005e2d682131a86005c5f240398a5209ec137827d036626a4109821518de2f4c0ef803500723eb40d78be4802f005c1338bd2802b001c63d8ca7002206cc0b48ca5002a323430e807917a6086c4d1824d0167078c0038b9301ae09b40e8878080f305a400a8011036601e4059807902d232946538015191a18740038c7b002206cc637821901fe2f9407082d480f305a46528ca7002a323430e8529000e31ec00881b3172607c40218035004208ac0748b810402033c1de818917ca17c431b8ca905962c5c2d4807903da3b9c8a54021994e323430e80071b4a03ba00ac01103d200445c981dd00422f4c0b48ca5000e329c00881b318de087455a89a30ece09cc138824b0e2e01ec5f2804d1952185c14780a1002900860b48ca5000e329c008802101e6077c01583a118de321410989a304e604cc01f8ca90c2e0332010cca50a5231ec0d98021046e00d46ba8be5007206bc30b8ca9007e43ea01cc03921dd00865c98ca518f606cc63781710c2e32a40fb803f04ba32140108be482e3033429481b304fe09cc05a83bd007e06dc654416d991a001c6538c851b4a16b40d34169800e05646468ca702d22f4c10d801113460794126416982b200440f28223194632340038ca7002206cc637821910221d843bf82631896033c0c3412f825e07bc5c9412f8432001c0b88ca90c5205b2018c007036600c463781e7172604bc06a8c8504d6) (q (ReplayFast.packedGroup 6 0x155c382876b0ede1dc43b087230fd6010c652861b04aa0124293854521de3b32021cc8d0376010c00380010a76012402680cf01ae2f4c1ee80468093000410485df00430084000402b98f6005400e8b93191a00040158ca50aaa01240dd8043000e000402680cf01ae3c2c5e9404d9a7a0692024c2090be201d43f38092805700ac000401d972632340dd800700022f9406a8049194a14ec00e8ca90e0a1dbc69687230efa012c13185a104120a441ee8021818200845ae4049991a2e4c06a81bb000e00047f3876f1a5a1c8c3be8263022a00fe1048b9317a62d748738d0921dd00760008be5191a2e4c6a5838501aa06ec0038001073a012c651871d0e3e1c8c00e8d2d0f5a1e0c68182630a2608241ad83bd1aed005663d8b93000206cc00a803f1b1a09ec1378c8503d632940248ca9009e2f4c06382e5013e0132027d119000101365c98001047e029487783d91115012600a803f000209bc13d90f11caa0fe47a78c9b0c4d00fe0008cf3191a00540d98c7b1726001c01f8ca503e21f9c5e980d7009232a4382861b0e89012600085b121e2393c00f903f0dfd00fe64681b30086001c000802b19521c143b5876f1a5a1d84391877d007e011c1ee8bd301ae098c1048180808f000421a8385073a328c00e806b01ae312c5e988f51a2a321412089db18dd00fe0d980cf01ce098c0f28b5c805716c41fc8f82802b00fc137827b18f62e4c00081eb194a00ac02380150bdd00ae5c98c7b007e07ac6528001008e09bc13d85ef00560a32023c3bd030900fe5f28c7b191a2e4c06a800119e606cc0038b6716c6011c162804919521c143b78d2d0e461df41318209009641cc64d829109ea0f7400b803e80970e141ce846d003a328a024c5b10c4615742ce860d080a2f64295842c808f31ec6468b9301aa06cc0008ca503e21f9c5e9803f047e07d45c1403f800e32140498134807b3f541a94039845a24e201bc5631af214ec2d084a30b6210fc744867f1a9100c61ee843480573e3c2b3843480532ef45e78b6d18fa2f32013c52f0036343200bc5b7002e35aa007c00f0fb1008611685b70aa5005e35f8592802b100c00a84bd099e02e200ac5ed0b6a100a009d149174d000600080130396000401380131a22005c00a85691bc600147f581ad0042003c308831d1cea3d2200ac0010026009c6888c8d194e32a430c801512ce000401380131a2232340148be5220a34bc6528519038e2e4c017819a8053329c0008027002634446468ca9000e00ac1158bd30052063a015cd11191a001c6ad8d0917ca328c0d180298a66186410d80d31fe634cc1344015994e34446468ca90c32001c31b9105037e00545f28b9301aa09a43c0877f0e1a1fbc01e83bd1702057466740179a22323400380170ad2378c0028f3f00de0a2c0108888802f34446468007194e32a430c8a35194e34446468ca90c32001c31b9105037e2f944d1822b17a6034c13487810efe1c343f78015172600f41de8164802b0ea460d4013805201140148c6f194e004c6468219004e001c00089a3049a022401885690c22005c6c3801508fe42c200bc1b3194e323410c8535000e18540c68be5006e0224308856900a200ac07a81b10162396c00b40318026001c6538c8d1952186451a8ca7002632346548619005206cc6378219000e000431b81db1726353c14c402998de329c0098c8d0432009c000802912ae09340188c8d043214d401c8ca90c32259a018cca7191a14d410c8039195218640038030806f00dc5c94029805231bc64681c103862e4c6528a8906a60ea477d402998de329c29a8c8d043200e400389a30052093201cc0070ad2378c0028be51afe18545c981c1006f006c1034029994e323410c8535000e32a430c8029131200c631b91050446046c5f28ca31726035414f4029991a07040e18030802731bc0138001002600dc2b4802904de09f41528d868053329c013803703ee2f4c10e80010ad2074c5c981d5194a06cc00380291346361c138801500f62f9201bc00103aa32940d98027194e32a42d48617006e00e4137827b007d00de00081d5194a329c65486170b5206cc013800700522c4c01b8bd3043a350467089a3077a0e141388146806f089407c8036805306cc003827f04e600dc01489a28027000401380130c5a0012009c109002500fe01b8029843a2f4a009c00712be32a40008ca716ce2d8c00986150c2e32942b1901d074a096c6ae4013800231bc0138007194e2d9c5b18029002635fc7d88d810ad60ae40d08d4717a608744d1803f01f60a2201fc279074e01da014c6350199009e6538b6716c600040138615005200fc646861d194a073c025403f8052009c30a8001021207244eb82888053009c30a8c85194e0004637821300523234122861d194a076400389a312ae07045c98ffd0582418a014cc6f004e18546538001005206cc0ea81d3194a2e4c30b8ca9008e09bc13d803f17a601ec5f283f90195011e63780010052074c5c98c85194e084c0ea8ca5000e268c12582710462041c5194029821232146538c6f0426009c30a80071346092c07c8288804f000401481cb005206cc0138ca7190a16b4003800118de084c29a8039191a000c0238ca8800709943c0877d0ec61dcc001404783ae06cc5c9816d057e05845f240398366074c137827b04fa) (ReplayFast.packedGroup 6 0x3a4c32284f3008d009e0228026806f01d40ff8b5c804f0064002801d110604c41918505004e0be42f182770dca200432282af02ee3edc04b84a50091009e2878037133d007600e8e75017600f40228026804713cc66280230a4900ae16085051fc21e2c101853f1f4e1b92013ca01004e256200ec03d000a0b040158a07140200e44cf81b300820be428787f30e921fc46ee87f5092213744f98a0302923d5c0ad89d313f602544fc84f50bce10141da83e711da27dc00e8d16808300e428787f30f361fc46ee87f50d961244086811313fa13cc3e289f314061adc339801d1e8a27dc24d8ef5089a38444fc83550c8a02841e582ad0d2500e628780378fe61d2426e84b913e500ae01e82c1005500c65658acf08fa25f2015c4dd0a1e1fd47138a01140611f44ac402780ca097c06e4005940a281c002803d005600c450183f30a1e1fc46ee8f471c7a19cc30a86ab059e1fd43e287f31b8e12440b184dd000e0a8473a831901761e5c3cc87950fde1df4013803713f2102403089fa806f143c3fe8739000e028406d80d900ca0992013c4dd004e365c4fc8059081227ea018c03d0056143c3fa8e2709ba280c500847d008a2562015c50f0fea389c16082c513e22dc44ac4005940a001400c802b110600dc28787f31b8e124426e8a85007243a40188f0d13fa2abc086864509e20274229840915460d541c88ab6806f27cc35586150a1e1fcc6e387490fe2377424884dd21d212e48628a0313f23d1c2d48409008217ec4fd402b807a00dc28787f11bba0b041898f9513e1001601e8a010a1e1fcc6e387490fea124402d8005150a2b4456790e91e1a2abc015864509e2383c00e8aa2800b281401c89fd0a1e1fcc6e384dd1b2e00144fc86451c1e13c45018e2b13ed00e628787f319da397401c8a8280b7016c01bc50f0fe6371c2488a8515a243a40188f0d006e2aba02dc2c100e500f64418019815a00f400c83270cea0fca01ec09b003302b4036801900e20fcc0bc8cc3023e11cc28787f51c4e12441408119058a402409e89fd00b609848518958803305e46f581410fee02ec1918de90582049428787f31b8e1fc409f8491082e003430a801915a22a1455b803900623c3401e89fd021a1914214845315460da462d8aae8033143c3f88ddd027e1fcc4fd84dd13e6280c50286b700423d1c00c85a907d617ec78d804080db02b4036806f021601c60398a0680df1fdc72f806e80db05e40368151063e11dc0b9806f9402143c03787f080db01c403683f280e727c45ad89f280e305e472f8a010c1e281c5b589fa80df02ec50383f113f501b64f8806d15962d6c540406d8a1e12443f98dc713e62d6c56880390062370c78689fd021a0514557406b853a1902030c0590d9e0a3c34940598c96191c11a40419b5a0104010405780b60002010c4db0041014e261819c80a30384057404f820642fa026c01b03f5012e23d80aa809314fc4fe40479f6e27f2021cf251d9501063238166807f13dc3ac876d0e1d006610480188073121401c403d82f2030a01cc113006100de3228120806333943ae402d89b61972015c9fd029239a2013c4c10c85008684b90ac803b019c3e287bd1c4e3b84249401b815a006c01080ad025a006c00e80ac80430d1c33a401d803e3c4c300401b8a0e00b200ac5070049004621e8060800b17240384003815a00060848b93000232340028003038e18bc6524003804e001430a8c8d002a2e4c003800100222f946f18ca90036033c06b8bd307ba23ac05a862f18de08241198ca50a5e000c642401b807a03b44324011804e001430a8c8d1726001c00080d5005632a4010826b0f021d8c390801d194a03ac80b803118de006c12b846d002200fa018c22d1a11009e0028615191a2e4c0038001036600c401b8ca9004e033c06b8bd307ba3ffc05a862f194608241198241194a14b4642800318dd009e01b8ca9002a00c402981b3000a18546468b93000e00040218ca50aa2009c00385af1a4609ac5e9877d010a039c3f48153019100de018804d002900c60d980050c2a323400a8b93000e00045f280d503b232940158ca901d60f6413587810ec61c840e58c6f0036089c2368bd300230e1409d4005991a00545c98001002232940e38045000a02ec6f1803d1952186c4cc803710da035c5e983dd11d634540188c6f04120e140c5403782f23cac46e4005808a32345c98011194a071c00a800700022f9406a80051952186c075826b0a8a1e043b1802107b2012c0004021991a000464280371a4623ac5e94005991a035402081c7000e15a40028c8500fe011c64680070002151c4758c6117a600841f48048804f321449c80390412009c637404d857e0582025c5b7170617b40a68c6e8093024469f404780ea31bc6b88256802300545b38b630002158c29d80110366167c1608136802300540088b928087076400a40118ac600445f281d91a5d00460088ca9000214ec2b18c8d000e03540ec85a100961c8c3c18263041200841ee88eb0bda16dc01bcc8d000e321403a8e7080232d9c5b1800103b214ec0088036802b000400a8633002a185463d8b93000e000464681bb008632a438282551a5a08243be826b01ae2f4c62583dd1a29010e00a802b8c4a000200ec62f00010056084801518f62e4c0038001191a06ec00e802b1952))) (q (q (ReplayFast.packedGroup 6 0x10f40018183002626b417a86bf09e61ba41a98b4d057e18c41b08017049e347417382b10095004e00285070306000c01c843d002a009417a86bf1bb213cc37480b5169a0afc1b080170025009600285070306312c15f8001050e25ec12888a68007000c18e8015057e0a1400285071e91000e000801505ea26b415f828712f6094412988d2800300e43658059057e0b040018033000a00542838957004e3c248a981950f6e1f1c229803509e226d401d8281004a0d340004025802a065401a8db922a63c2418e86cb020200f40128b7d1ab6181c0e38064807b0a1c5bf81c718a100ee2838183153221ca013c03d006600544ab87030582005428787f50f8a009c63781c3007500f61a5801505821c0c0198957069a143c60e8c430fea070c3e2803b937a27042478eda8067010c00182c10d9600cc01d82bf002a3c2473a8dd3063a0d846dc834d06a218dc2f88024807700ec0198e751ba60054283835116ba08f4000403b80660d346e94033857e00ca012c2e7182a0a540124033863a1c0c00a8507004e093c01d8183069a00cc000403b804e10f426d8015007609840ca87c7090600d41b5875d09e21fcc6e384c1155e431410d8bb08077009c127801506a62d3460e820b0432085c61b8c5300762ec416e82df21460f5c254403b89b625f48628c351099000e0028002804b40ec0124003857e000a012c36b1b89004678487ca800700c401280150a0e00441a68351000600ce8a980e280230b0401386cb00b2136c00a8c4b0022120c24d875d0b4a1fcc62887490b4e050c0af821b203e00cc6294011969a00541308c1d042e08641058bb118a630dc69c83e505ba0042019c361183900960128031802a267a015c9bd1376424c4e040258582009424d82bf0d96141c0c18c4b00b200541308c1d004e086410b820b18a62ec461b8d39006640141f283e301123d42012c50703060afc2d2806118a1008e60e8c53043a2ec200fcad1003329c41d98920802b011400a801902fe006c13a900e8033006400f8024803300c401c8019004600ea00cc2f90031008e00f802300562a0c0208ec9159d00ae00a8031003e00e40068005004600f4028802b15950146028802b1245014624784f31d923b3c3fa87c518ae191443c810d20de384424d8aa28063008c00f80590049007e4ac8703002a09d4166801f0cea3e6c1a38feb191a000463d81b5037a31bc71f8ca4802b01442838015088600c4216802480630144029801580a2005401880550e06256a02ac04500b5014e1468443058a008c029805480b7014400a80510036016c33a83491ba227f408b806c80b70a84166405389d610f400d84ff1d0a007c37f8701003a2cc482c84d319e2014c1e88e4f07a606444764051808a0144018803b804600ec7828025000a1dd44b6403b85f200ec16640518062008c022805912e900c602d82f9006200ee01c8019887a1274279866110b6113c04386e70dca3fa401d8cc5098a179c7e48105003100c6018824f00b60be4094403d80de2a12018c03100a2008c5418acf007a0092018c03100a20052018c05100620014012403183660b34028805b05f2008c0c180310bc612b437282b700d100c60388031004a00ae33984dd103a0ddc0154031804a13740d9850d0fea389c01888a880e32a14339806f126e2c1c3a088bc80df19cc26e8377150101a60d98c43184e0dcc0dd814f16fd014602d8f0500a201a401c406d82262fb202dc05b00da0d4400d8c4a80db016c00a805b00da1284160801b0366008c74286750d02007c5bc83490dfa144472a806f1106029c03b90f71e1e1094263824880df06cc308800b187a308a036c05100aa016a028c70300a1016e4ff802300b101460d982cc80470114036802305e609d418e805b00a2256202dc17f06a501464ff805b05e601b4011800d222a0b0409280510c8a124428787f50f8a015c037894f1fba254a037cc571211014602d80711c3d008e01183510999012e613806f03723072011c04512b2016c01191150029008e036831d05e60d4c02d912100e60b0435f804503063fec2828e7502620bb417581fd0c7e0ad41588051087a13cc011830b021e012c0e2856e80a318fc67f866b13ba17941ca8051049901ce036831d00b60bcc1a98e1f09de060c00289fe80e313cc01c406d80b60114166902700710156283805480b7016c036802480b70014036805500b60b040368a05140e23dc77789f080b701144ac804500da01c450384dd140619cc28683770fea28043e28e270852016a038ca0300aa23dc28687f51c4e40dc441406d9cb601b2037cc5106a23252036cdb70b8901960dd8c2480c315fc4bc8ac90afa2a7a02dca0312b23b4c4fb405789ba141c02b84910246142202cca050087010c024c00511ed010e02489f3000a010a024c9f31bce1c0c5034047800a23fa021c29b1d550106002891e807b0014764891e807327f408b81130fa500ae002891c804f0a1c09440198d060dea002c0ad000a0c9c33a801907e5007623886871ad1006638180058032001400e8027024e0fcc8138696804f00744f84019803a006402284dd092200ac28787f51c4e009c01c807314e500e6248804316e225f2015c8a9112a010c44b4027912e25b47808a60803b0c8c002801d004e054417a86bf1cea0bb4046802b0d46) (ReplayFast.packedGroup 5 0x27fc0078001001a004c01e802f0012002c06784bb011d003e056801513fe003c500841f00320074295817d006a05d2007c09f019e000400789f9168600742e6803b17a1003e12c80ad002a27fc04f81f3001e281410f84190ef627dc39b80de801f02b400a89ff09da13fc04f80cf0002013c3748419008223d400b89f700ce003c597401d800a0064056801513fe00044fc801d140a13bc35f802700c6150c2db90fe803b1b2c0114019815a00544ff88f7083e104c02f89f8800b00040a880ad000a14ac4ff8a6d02fa3dfc00c401b815a005600a80488033012c1178640802b000402b401381820092008cda90e5e340409f883e8003006c4ff800713ea001447b81430072008400080310296143c3f9874910be430c08689f9064236dc278801d1ec1000600288f7000200c40a58491002229c453981430d5600543ae802d104a29bc3f9864500561d24090885e802300c40a58047000a23dc01c84dd02860144568850f0fe61d246e384c110be057c00c8aaf021a025456784f1162a127400886450da2004a028c005076623da023c047000a23dc018814b028601444548df3114d014600288f702861374018809f02be36c43a34047800227c2010c0ad025600c200fc0310159005624786910dde19cc00a89f500a21aac3ae80210fe21fd43fe85c31bba1f143d38f5d193e0d142f985710c36093c31b8a00802b00c4377848f0002007c85680390d561fcc01684c10c8a0054029890f008e218470780c51225014e85687f30e9223c40aa889480a3248456890b31599008e1048022809f08242c4401184120042025c20900d5005e1048016808708240ab404184121e2a01fc20903c100f61049044807708246b5403784120d9201ac2091f0900ce1048284804b090c4cf4023819e008c4cf4019800a00560198025002a267c00c86ab0042172c2118a008033000400c802594be017452c8025000a248a012c00109b600544cf812305661fc43f987f50f1e1d243e28e2700b23cac0a1885f059e00945394033955e00cc02e8a408067011c015c00107662992013c01b1bf10096088815f0132013a011c3bd0146173c2f780b517a1004e00a899f00260d3c0114013802a00fc4cf400d8dba357a001c24b0f12267a000c00100b2000400a85071e0a000c00283148007000415f820f007213cc00a880f025600da000c013057e000c18e800105ea00543e3836119b6065c60a40038006000400680150582009c0128956804f000417a802706a22d9c03a8039002a10f4279801700c5009e17a8c4a804b1374015400180022812009c68d1b69000e18e8001002a0cec2838039000a)) (q (ReplayFast.packedGroup 3 0x7c06780010006001400488f7015a2d0c295817d083e0d4c0228032801300245008259000a002c20c89f700ce048c008840713f5002e00180cf168500260028003019e107c5a14005803627fa001c0ad002a27fc00289f3000627e427380a3000212e45d3874702fa340447b8f911ca227c438187c0800b02b400a89ff000a010c01c4005800627e400288f7017a27ec000800f015a050c00a89ff13ce10344fb81230ffe1254033804d13f9000e1de80cf0002006c4ff841f001200cc0018037007e0f840e4809f0051000e00d89ff083e280412c800f0002000c04f841913ee019c10683d9021a209c66c40098036) (ReplayFast.packedGroup 0 0x4441801b13fe001c02e89f48003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25484 : (runProg 6 (evenMask 217) (s25484,get4 s25484 0) p25484).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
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
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 29] [40] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 29] [40] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [40] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h12 h16 h23 h26 h30 h64 h76 h78 h87 h90 h92 h104 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u40 := (R u104 Z2049 104)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4369 u23 23) u26 26) u87 87) u90 90)
  have u81 := (R (R (R (R Z4370 u23 23) u26 26) u87 87) u90 90)
  have u33 := (R (R (R (R Z4371 u23 23) u26 26) u87 87) u90 90)
  have u97 := (R (R (R (R Z4372 u23 23) u26 26) u87 87) u90 90)
  have u14 := (R (R (R (R (R Z5102 u23 23) u26 26) u78 78) u87 87) u90 90)
  have good : Claims4 f s25484 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3767,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1090 u81 81) u87 87),(R (R (R (R Z5517 u23 23) u26 26) u87 87) u90 90),(R (R Z1090 u81 81) u87 87),(R (R Z1090 u81 81) u87 87)⟩,⟨Z2041,(R (R Z7271 u64 64) u128 128),Z2041,Z2041⟩,Z2815⟩,⟨⟨(R u1 Z211 1),Z4812,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1247,(R (R Z5604 u26 26) u90 90),Z1247,Z1247⟩,⟨(R u107 Z2241 107),(R Z7600 u30 30),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u107 Z3031 107)⟩,⟨⟨Z400,(R (R Z5228 u23 23) u87 87),Z400,Z400⟩,⟨(R (R Z1571 u78 78) u90 90),Z5731,(R (R Z1571 u78 78) u90 90),(R (R Z1571 u78 78) u90 90)⟩,(R u109 (R u107 Z2419 107) 109),(R Z3261 u128 128)⟩,⟨⟨(R (R Z824 u76 76) u78 78),Z5363,(R (R Z824 u76 76) u78 78),(R (R Z824 u76 76) u78 78)⟩,⟨(R u107 Z1828 107),Z6779,(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2650,Z3547⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3826,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1122,(R (R Z5536 u23 23) u87 87),Z1122,Z1122⟩,⟨(R u104 Z2090 104),(R Z7308 u16 16),(R u104 Z2090 104),(R u104 Z2090 104)⟩,(R (R Z2865 u40 40) u64 64)⟩,⟨⟨(R u14 Z262 14),(R (R Z4833 u26 26) u90 90),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1360,(R (R Z5623 u26 26) u90 90),Z1360,Z1360⟩,⟨(R u107 Z2274 107),(R (R (R Z7775 u30 30) u64 64) u128 128),(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R u92 Z3093 92)⟩,⟨⟨(R u43 (R u12 Z516 12) 43),(R (R Z5245 u26 26) u90 90),(R u43 (R u12 Z516 12) 43),(R u43 (R u12 Z516 12) 43)⟩,⟨Z1602,Z5816,Z1602,Z1602⟩,(R u113 Z2512 113),Z3353⟩,⟨⟨(R (R Z957 u17 17) u23 23),(R (R Z5420 u23 23) u87 87),(R (R Z957 u17 17) u23 23),(R (R Z957 u17 17) u23 23)⟩,⟨Z1877,(R Z6918 u16 16),Z1877,Z1877⟩,Z2677,Z3616⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3868,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1140,(R (R Z5561 u23 23) u87 87),Z1140,Z1140⟩,⟨Z2155,(R Z7339 u16 16),Z2155,Z2155⟩,(R u113 Z2937 113)⟩,⟨⟨(R Z323 u23 23),Z4858,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u92 Z1446 92),(R (R Z5643 u26 26) u90 90),(R u92 Z1446 92),(R u92 Z1446 92)⟩,(R u109 Z2317 109),(R u109 Z3143 109)⟩,⟨⟨Z618,Z5284,Z618,Z618⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z6244 u16 16),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,(R u113 Z2552 113),Z3436⟩,⟨⟨Z1001,(R (R Z5442 u26 26) u90 90),Z1001,Z1001⟩,⟨Z1950,(R Z6962 u30 30),Z1950,Z1950⟩,(R u113 Z2726 113),Z3670⟩⟩,⟨⟨⟨(R u12 Z150 12),(R (R Z4771 u26 26) u90 90),(R u12 Z150 12),(R u12 Z150 12)⟩,⟨Z1221,(R (R Z5587 u26 26) u90 90),Z1221,Z1221⟩,⟨(R u43 Z2221 43),Z7419,(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z2984⟩,⟨⟨Z380,(R (R Z5208 u23 23) u87 87),Z380,Z380⟩,⟨Z1503,Z5679,Z1503,Z1503⟩,(R u45 Z2335 45),Z3204⟩,⟨⟨(R (R (R u14 Z697 14) u16 16) u30 30),(R (R Z5331 u23 23) u87 87),(R (R (R u14 Z697 14) u16 16) u30 30),(R (R (R u14 Z697 14) u16 16) u30 30)⟩,⟨Z1768,(R (R (R Z6597 u30 30) u64 64) u128 128),Z1768,Z1768⟩,(R u113 Z2604 113),Z3489⟩,⟨⟨Z1028,Z5491,Z1028,Z1028⟩,⟨Z1987,(R (R (R Z7067 u16 16) u64 64) u128 128),Z1987,Z1987⟩,Z2774,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3793,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1095,(R (R Z5521 u23 23) u87 87),Z1095,Z1095⟩,⟨(R u104 Z2078 104),(R (R Z7291 u64 64) u128 128),(R u104 Z2078 104),(R u104 Z2078 104)⟩,Z2834⟩,⟨⟨(R u65 Z226 65),(R (R Z4816 u23 23) u87 87),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1252 u87 87),(R (R Z5609 u26 26) u90 90),(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨(R u43 Z2245 43),(R Z7655 u30 30),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u107 Z3041 107)⟩,⟨⟨(R u65 Z440 65),(R (R Z5232 u23 23) u87 87),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1576,Z5745,Z1576,Z1576⟩,(R (R Z2456 u40 40) u64 64),Z3318⟩,⟨⟨(R (R Z904 u17 17) u26 26),Z5378,(R (R Z904 u17 17) u26 26),(R (R Z904 u17 17) u26 26)⟩,⟨Z1847,Z6794,Z1847,Z1847⟩,Z2662,Z3557⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3831,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1126,(R (R Z5540 u23 23) u87 87),Z1126,Z1126⟩,⟨(R u104 Z2094 104),(R Z7320 u16 16),(R u104 Z2094 104),(R u104 Z2094 104)⟩,(R u104 Z2872 104)⟩,⟨⟨Z276,(R (R Z4837 u26 26) u90 90),Z276,Z276⟩,⟨(R Z1383 u28 28),(R (R Z5628 u26 26) u90 90),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 Z2301 45),(R (R (R Z7795 u30 30) u64 64) u128 128),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3105⟩,⟨⟨(R u43 Z531 43),Z5250,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1610,Z5865,Z1610,Z1610⟩,(R u49 Z2523 49),Z3375⟩,⟨⟨(R (R Z983 u81 81) u87 87),(R (R Z5427 u23 23) u87 87),(R (R Z983 u81 81) u87 87),(R (R Z983 u81 81) u87 87)⟩,⟨(R u104 Z1882 104),(R Z6924 u16 16),(R u104 Z1882 104),(R u104 Z1882 104)⟩,(R u49 Z2682 49),Z3620⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3876,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1145,(R (R Z5567 u23 23) u87 87),Z1145,Z1145⟩,⟨Z2198,(R (R Z7363 u16 16) u30 30),Z2198,Z2198⟩,Z2952⟩,⟨⟨(R Z349 u87 87),Z4864,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u92 (R Z1461 u90 90) 92),(R (R Z5647 u26 26) u90 90),(R u92 (R Z1461 u90 90) 92),(R u92 (R Z1461 u90 90) 92)⟩,(R u109 Z2322 109),(R u109 Z3151 109)⟩,⟨⟨(R u45 (R u14 Z628 14) 45),Z5298,(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨(R u92 Z1657 92),(R Z6280 u16 16),(R u92 Z1657 92),(R u92 Z1657 92)⟩,(R u113 Z2556 113),Z3452⟩,⟨⟨Z1016,Z5447,Z1016,Z1016⟩,⟨(R Z1965 u40 40),Z6978,(R Z1965 u40 40),(R Z1965 u40 40)⟩,Z2748,Z3675⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4789,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R Z1225 u23 23),(R (R Z5592 u26 26) u90 90),(R Z1225 u23 23),(R Z1225 u23 23)⟩,⟨(R u43 Z2225 43),(R (R Z7433 u64 64) u128 128),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R Z2995 u90 90)⟩,⟨⟨(R u104 Z386 104),Z5213,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1514,Z5701,Z1514,Z1514⟩,(R u45 (R u14 Z2339 14) 45),(R Z3208 u128 128)⟩,⟨⟨Z753,(R (R Z5338 u23 23) u87 87),Z753,Z753⟩,⟨Z1775,(R (R Z6688 u64 64) u128 128),Z1775,Z1775⟩,(R u113 Z2614 113),Z3498⟩,⟨⟨(R u92 Z1032 92),Z5500,(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨Z1996,(R Z7175 u16 16),Z1996,Z1996⟩,Z2781,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3800,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1101,(R (R Z5526 u23 23) u87 87),Z1101,Z1101⟩,⟨(R u104 Z2082 104),(R Z7295 u16 16),(R u104 Z2082 104),(R u104 Z2082 104)⟩,(R Z2838 u87 87)⟩,⟨⟨(R u65 Z237 65),(R (R Z4824 u23 23) u87 87),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1278 u17 17) u26 26),(R (R Z5613 u26 26) u90 90),(R (R Z1278 u17 17) u26 26),(R (R Z1278 u17 17) u26 26)⟩,⟨(R u43 (R u12 Z2249 12) 43),Z7663,(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,Z3052⟩,⟨⟨(R u14 (R u12 Z470 12) 14),(R (R Z5236 u26 26) u90 90),(R u14 (R u12 Z470 12) 14),(R u14 (R u12 Z470 12) 14)⟩,⟨Z1584,Z5752,Z1584,Z1584⟩,(R Z2484 u128 128),Z3324⟩,⟨⟨Z922,Z5385,Z922,Z922⟩,⟨(R Z1859 u40 40),(R (R Z6828 u64 64) u128 128),(R Z1859 u40 40),(R Z1859 u40 40)⟩,Z2669,Z3589⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3858,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1130,(R (R Z5545 u23 23) u87 87),Z1130,Z1130⟩,⟨(R u104 Z2099 104),(R Z7327 u16 16),(R u104 Z2099 104),(R u104 Z2099 104)⟩,Z2879⟩,⟨⟨(R Z295 u78 78),Z4842,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u92 Z1388 92),(R (R Z5633 u26 26) u90 90),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u45 Z2309 45),(R (R Z7847 u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u45 Z3115 45)⟩,⟨⟨(R u107 Z557 107),Z5255,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1619 u87 87),(R Z5993 u30 30),(R Z1619 u87 87),(R Z1619 u87 87)⟩,(R u49 Z2527 49),Z3393⟩,⟨⟨(R (R Z988 u81 81) u87 87),(R (R Z5431 u26 26) u90 90),(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,⟨(R u45 Z1905 45),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u45 Z1905 45),(R u45 Z1905 45)⟩,(R u113 Z2708 113),Z3639⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3880,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1213,(R (R Z5575 u23 23) u87 87),Z1213,Z1213⟩,⟨Z2205,(R (R (R Z7391 u16 16) u64 64) u128 128),Z2205,Z2205⟩,Z2963⟩,⟨⟨Z354,Z4882,Z354,Z354⟩,⟨Z1477,(R (R Z5652 u26 26) u90 90),Z1477,Z1477⟩,(R u109 Z2327 109),(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R u109 Z660 109),Z5308,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u92 Z1668 92),(R (R Z6348 u64 64) u128 128),(R u92 Z1668 92),(R u92 Z1668 92)⟩,(R u49 Z2576 49),Z3458⟩,⟨⟨(R u92 Z1020 92),Z5461,(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨(R u104 Z1972 104),(R Z7005 u30 30),(R u104 Z1972 104),(R u104 Z1972 104)⟩,Z2755,Z3683⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4799 u23 23) u87 87),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1239,(R (R Z5596 u26 26) u90 90),Z1239,Z1239⟩,⟨(R u107 Z2229 107),(R (R Z7482 u64 64) u128 128),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z2999⟩,⟨⟨Z390,Z5219,Z390,Z390⟩,⟨Z1518,Z5720,Z1518,Z1518⟩,(R u109 Z2360 109),(R Z3232 u64 64)⟩,⟨⟨Z773,(R (R Z5344 u26 26) u90 90),Z773,Z773⟩,⟨(R Z1781 u97 97),(R Z6732 u16 16),(R Z1781 u97 97),(R Z1781 u97 97)⟩,Z2628,Z3506⟩,⟨⟨Z1038,(R (R (R (R Z5509 u23 23) u26 26) u87 87) u90 90),Z1038,Z1038⟩,⟨(R Z2020 u40 40),(R Z7184 u16 16),(R Z2020 u40 40),(R Z2020 u40 40)⟩,Z2786,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3816,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1108,(R (R Z5531 u23 23) u87 87),Z1108,Z1108⟩,⟨(R u104 Z2086 104),(R Z7303 u16 16),(R u104 Z2086 104),(R u104 Z2086 104)⟩,Z2844⟩,⟨⟨(R u14 Z255 14),(R (R Z4828 u26 26) u90 90),(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R (R Z1301 u81 81) u90 90),(R (R Z5619 u26 26) u90 90),(R (R Z1301 u81 81) u90 90),(R (R Z1301 u81 81) u90 90)⟩,⟨(R u107 Z2269 107),(R (R Z7686 u64 64) u128 128),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R (R Z3077 u28 28) u64 64)⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z5241 u26 26) u90 90),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R Z1593 u23 23),Z5791,(R Z1593 u23 23),(R Z1593 u23 23)⟩,(R u113 Z2506 113),Z3337⟩,⟨⟨(R Z932 u81 81),Z5408,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1866,(R Z6901 u16 16),Z1866,Z1866⟩,Z2673,Z3612⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3862,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1135,(R (R Z5557 u23 23) u87 87),Z1135,Z1135⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z7334 u16 16) u30 30),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R u49 Z2902 49)⟩,⟨⟨(R Z299 u78 78),Z4851,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u92 Z1394 92),(R (R Z5638 u26 26) u90 90),(R u92 Z1394 92),(R u92 Z1394 92)⟩,(R u109 Z2313 109),(R u109 Z3134 109)⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z5267,(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R Z1624 u87 87),(R Z6133 u30 30),(R Z1624 u87 87),(R Z1624 u87 87)⟩,(R u49 Z2532 49),Z3399⟩,⟨⟨Z993,(R (R Z5438 u26 26) u90 90),Z993,Z993⟩,⟨(R u109 Z1925 109),Z6942,(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u113 Z2718 113),Z3652⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3884,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1217,(R (R Z5580 u23 23) u87 87),Z1217,Z1217⟩,⟨(R u43 Z2214 43),(R Z7402 u30 30),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z2973⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R (R Z5195 u26 26) u90 90),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1493,Z5662,Z1493,Z1493⟩,(R u45 Z2331 45),Z3189⟩,⟨⟨(R (R (R u14 Z692 14) u16 16) u30 30),(R (R (R (R Z5327 u23 23) u26 26) u87 87) u90 90),(R (R (R u14 Z692 14) u16 16) u30 30),(R (R (R u14 Z692 14) u16 16) u30 30)⟩,⟨Z1749,(R Z6457 u30 30),Z1749,Z1749⟩,(R u49 Z2590 49),Z3464⟩,⟨⟨(R u92 Z1024 92),Z5483,(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨(R u104 Z1981 104),(R (R Z7036 u64 64) u128 128),(R u104 Z1981 104),(R u104 Z1981 104)⟩,Z2762,Z3708⟩⟩,⟨⟨⟨(R Z193 u76 76),Z4808,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1243,(R (R Z5600 u26 26) u90 90),Z1243,Z1243⟩,⟨(R u107 Z2234 107),Z7507,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u43 Z3015 43)⟩,⟨⟨(R u104 Z395 104),(R (R Z5223 u23 23) u87 87),(R u104 Z395 104),(R u104 Z395 104)⟩,⟨Z1560,Z5725,Z1560,Z1560⟩,(R u45 (R u43 Z2393 43) 45),Z3237⟩,⟨⟨Z811,(R (R Z5349 u26 26) u90 90),Z811,Z811⟩,⟨(R u107 Z1815 107),(R Z6766 u16 16),(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2645,Z3525⟩,⟨⟨(R (R Z1065 u17 17) u23 23),(R (R (R (R Z5513 u23 23) u26 26) u87 87) u90 90),(R (R Z1065 u17 17) u23 23),(R (R Z1065 u17 17) u23 23)⟩,⟨(R u104 Z2032 104),Z7235,(R u104 Z2032 104),(R u104 Z2032 104)⟩,Z2801,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3769,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1091 u81 81) u87 87),(R (R (R (R Z5518 u23 23) u26 26) u87 87) u90 90),(R (R Z1091 u81 81) u87 87),(R (R Z1091 u81 81) u87 87)⟩,⟨Z2048,(R (R Z7277 u64 64) u128 128),Z2048,Z2048⟩,Z2818⟩,⟨⟨(R u1 Z213 1),(R (R (R (R Z4813 u23 23) u26 26) u87 87) u90 90),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1248 u87 87),(R (R Z5605 u26 26) u90 90),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨Z2242,(R Z7601 u30 30),Z2242,Z2242⟩,(R u107 Z3033 107)⟩,⟨⟨(R u1 Z414 1),(R (R Z5229 u23 23) u87 87),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1572,Z5736,Z1572,Z1572⟩,(R u109 (R u107 Z2420 107) 109),(R Z3262 u128 128)⟩,⟨⟨(R (R Z825 u76 76) u78 78),Z5368,(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,⟨(R Z1833 u97 97),Z6781,(R Z1833 u97 97),(R Z1833 u97 97)⟩,Z2651,Z3550⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3827,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1123,(R (R Z5537 u23 23) u87 87),Z1123,Z1123⟩,⟨(R u104 Z2091 104),(R (R Z7311 u16 16) u30 30),(R u104 Z2091 104),(R u104 Z2091 104)⟩,Z2867⟩,⟨⟨Z263,(R (R Z4834 u26 26) u90 90),Z263,Z263⟩,⟨Z1371,(R (R Z5624 u26 26) u90 90),Z1371,Z1371⟩,⟨(R u107 Z2276 107),(R (R (R Z7781 u30 30) u64 64) u128 128),(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R u92 Z3094 92)⟩,⟨⟨(R u43 (R u12 Z519 12) 43),(R (R Z5246 u26 26) u90 90),(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨Z1604,Z5822,Z1604,Z1604⟩,(R u113 Z2515 113),Z3357⟩,⟨⟨(R (R Z958 u17 17) u23 23),(R (R Z5421 u23 23) u87 87),(R (R Z958 u17 17) u23 23),(R (R Z958 u17 17) u23 23)⟩,⟨Z1879,(R Z6919 u16 16),Z1879,Z1879⟩,Z2678,Z3617⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3873,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1142,(R (R Z5564 u23 23) u87 87),Z1142,Z1142⟩,⟨Z2175,(R (R (R Z7342 u16 16) u64 64) u128 128),Z2175,Z2175⟩,Z2942⟩,⟨⟨Z328,Z4859,Z328,Z328⟩,⟨(R u92 Z1448 92),(R (R Z5644 u26 26) u90 90),(R u92 Z1448 92),(R u92 Z1448 92)⟩,(R u109 Z2319 109),(R u109 Z3145 109)⟩,⟨⟨(R u45 (R u14 Z622 14) 45),Z5286,(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R Z6246 u16 16),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,(R u113 Z2553 113),Z3437⟩,⟨⟨Z1002,Z5443,Z1002,Z1002⟩,⟨Z1953,Z6967,Z1953,Z1953⟩,Z2734,Z3671⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4775,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨(R Z1222 u23 23),(R (R Z5589 u26 26) u90 90),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R u43 Z2222 43),(R Z7425 u30 30),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z2986⟩,⟨⟨Z381,(R (R Z5209 u26 26) u90 90),Z381,Z381⟩,⟨Z1506,Z5686,Z1506,Z1506⟩,(R u45 (R u14 Z2336 14) 45),(R Z3205 u128 128)⟩,⟨⟨Z724,(R (R Z5333 u23 23) u87 87),Z724,Z724⟩,⟨Z1771,(R (R (R Z6598 u30 30) u64 64) u128 128),Z1771,Z1771⟩,(R u113 Z2605 113),Z3491⟩,⟨⟨(R u92 Z1029 92),Z5492,(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1988,(R Z7109 u30 30),Z1988,Z1988⟩,Z2775,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3794,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1096,(R (R Z5523 u23 23) u87 87),Z1096,Z1096⟩,⟨(R u104 Z2079 104),(R (R Z7292 u64 64) u128 128),(R u104 Z2079 104),(R u104 Z2079 104)⟩,(R Z2835 u87 87)⟩,⟨⟨(R u65 Z227 65),(R (R Z4818 u23 23) u87 87),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1254,(R (R Z5610 u26 26) u90 90),Z1254,Z1254⟩,⟨(R u43 (R u12 Z2246 12) 43),(R Z7656 u30 30),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u65 Z446 65),(R (R Z5233 u23 23) u87 87),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1578,Z5746,Z1578,Z1578⟩,(R (R Z2457 u16 16) u40 40),Z3321⟩,⟨⟨(R (R Z905 u17 17) u26 26),Z5379,(R (R Z905 u17 17) u26 26),(R (R Z905 u17 17) u26 26)⟩,⟨Z1851,Z6801,Z1851,Z1851⟩,Z2663,Z3559⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3842,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1127,(R (R Z5541 u23 23) u87 87),Z1127,Z1127⟩,⟨(R u104 Z2095 104),(R Z7321 u16 16),(R u104 Z2095 104),(R u104 Z2095 104)⟩,Z2873⟩,⟨⟨Z285,Z4838,Z285,Z285⟩,⟨(R Z1384 u28 28),(R (R Z5629 u26 26) u90 90),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u45 Z2306 45),(R (R (R Z7796 u30 30) u64 64) u128 128),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u45 Z3108 45)⟩,⟨⟨(R u107 Z551 107),Z5251,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1611,Z5868,Z1611,Z1611⟩,(R u49 Z2524 49),Z3378⟩,⟨⟨(R (R Z984 u81 81) u87 87),(R (R Z5428 u23 23) u87 87),(R (R Z984 u81 81) u87 87),(R (R Z984 u81 81) u87 87)⟩,⟨Z1887,(R Z6925 u16 16),Z1887,Z1887⟩,(R u49 Z2687 49),Z3632⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3877,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1146,(R (R Z5570 u23 23) u87 87),Z1146,Z1146⟩,⟨Z2202,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),Z2202,Z2202⟩,Z2957⟩,⟨⟨(R Z350 u87 87),Z4866,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u92 (R (R Z1462 u76 76) u90 90) 92),(R (R Z5649 u26 26) u90 90),(R u92 (R (R Z1462 u76 76) u90 90) 92),(R u92 (R (R Z1462 u76 76) u90 90) 92)⟩,(R u109 Z2323 109),Z3158⟩,⟨⟨(R u45 Z634 45),Z5300,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u92 Z1662 92),(R (R (R Z6289 u16 16) u64 64) u128 128),(R u92 Z1662 92),(R u92 Z1662 92)⟩,(R u113 Z2557 113),Z3454⟩,⟨⟨(R u92 Z1017 92),Z5449,(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨(R Z1966 u40 40),(R (R Z6981 u64 64) u128 128),(R Z1966 u40 40),(R Z1966 u40 40)⟩,Z2749,Z3677⟩⟩,⟨⟨⟨Z164,Z4794,Z164,Z164⟩,⟨(R Z1226 u23 23),(R (R Z5593 u26 26) u90 90),(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨(R u107 Z2226 107),(R Z7456 u30 30),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R Z2996 u90 90)⟩,⟨⟨Z387,Z5214,Z387,Z387⟩,⟨Z1515,Z5712,Z1515,Z1515⟩,(R u109 Z2356 109),Z3209⟩,⟨⟨Z756,(R (R Z5339 u23 23) u87 87),Z756,Z756⟩,⟨Z1777,(R Z6715 u16 16),Z1777,Z1777⟩,(R u113 Z2616 113),Z3500⟩,⟨⟨(R u92 Z1033 92),Z5501,(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨Z2008,(R Z7176 u16 16),Z2008,Z2008⟩,Z2782,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3810,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1102,(R (R Z5527 u23 23) u87 87),Z1102,Z1102⟩,⟨(R u104 Z2083 104),(R (R Z7298 u16 16) u30 30),(R u104 Z2083 104),(R u104 Z2083 104)⟩,(R Z2839 u87 87)⟩,⟨⟨(R u65 Z239 65),(R (R Z4825 u23 23) u87 87),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1279 u17 17) u26 26),(R (R Z5616 u26 26) u90 90),(R (R Z1279 u17 17) u26 26),(R (R Z1279 u17 17) u26 26)⟩,⟨(R u43 Z2250 43),Z7664,(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u14 (R u12 Z472 12) 14),(R (R Z5238 u26 26) u90 90),(R u14 (R u12 Z472 12) 14),(R u14 (R u12 Z472 12) 14)⟩,⟨Z1585,Z5779,Z1585,Z1585⟩,(R u49 Z2490 49),Z3325⟩,⟨⟨Z928,Z5389,Z928,Z928⟩,⟨(R Z1862 u40 40),(R (R (R Z6855 u30 30) u64 64) u128 128),(R Z1862 u40 40),(R Z1862 u40 40)⟩,Z2670,Z3591⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3859,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1131,(R (R Z5546 u23 23) u87 87),Z1131,Z1131⟩,⟨(R u104 Z2100 104),(R Z7328 u16 16),(R u104 Z2100 104),(R u104 Z2100 104)⟩,(R u104 Z2882 104)⟩,⟨⟨Z296,Z4847,Z296,Z296⟩,⟨(R u92 Z1389 92),(R (R Z5634 u26 26) u90 90),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u45 Z2310 45),(R (R Z7850 u64 64) u128 128),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u45 Z3117 45)⟩,⟨⟨(R u107 Z558 107),Z5256,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1620 u87 87),(R (R Z6028 u64 64) u128 128),(R Z1620 u87 87),(R Z1620 u87 87)⟩,(R u49 Z2528 49),Z3394⟩,⟨⟨Z989,(R (R Z5432 u26 26) u90 90),Z989,Z989⟩,⟨(R Z1913 u33 33),Z6933,(R Z1913 u33 33),(R Z1913 u33 33)⟩,(R u113 Z2712 113),Z3641⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3881,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1214,(R (R Z5576 u23 23) u87 87),Z1214,Z1214⟩,⟨Z2206,(R (R (R Z7394 u16 16) u64 64) u128 128),Z2206,Z2206⟩,(R Z2968 u26 26)⟩,⟨⟨Z356,Z4899,Z356,Z356⟩,⟨(R Z1489 u30 30),Z5654,(R Z1489 u30 30),(R Z1489 u30 30)⟩,(R u109 Z2328 109),(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R u109 Z663 109),Z5309,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R Z1675 u128 128),(R (R Z6400 u64 64) u128 128),(R Z1675 u128 128),(R Z1675 u128 128)⟩,(R u49 Z2578 49),Z3460⟩,⟨⟨Z1021,Z5478,Z1021,Z1021⟩,⟨(R u104 Z1973 104),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u104 Z1973 104),(R u104 Z1973 104)⟩,Z2756,Z3684⟩⟩,⟨⟨⟨Z190,(R (R Z4800 u26 26) u90 90),Z190,Z190⟩,⟨Z1240,(R (R Z5597 u26 26) u90 90),Z1240,Z1240⟩,⟨(R u107 Z2230 107),(R (R Z7485 u64 64) u128 128),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u43 Z3005 43)⟩,⟨⟨Z391,Z5220,Z391,Z391⟩,⟨Z1547,Z5721,Z1547,Z1547⟩,(R u109 Z2361 109),(R Z3234 u64 64)⟩,⟨⟨Z774,(R (R Z5346 u26 26) u90 90),Z774,Z774⟩,⟨(R Z1782 u97 97),(R Z6739 u30 30),(R Z1782 u97 97),(R Z1782 u97 97)⟩,Z2633,Z3517⟩,⟨⟨Z1042,(R (R (R (R Z5510 u23 23) u26 26) u87 87) u90 90),Z1042,Z1042⟩,⟨(R Z2021 u40 40),(R (R (R Z7187 u16 16) u64 64) u128 128),(R Z2021 u40 40),(R Z2021 u40 40)⟩,Z2787,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3817,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1111,(R (R Z5533 u23 23) u87 87),Z1111,Z1111⟩,⟨(R u104 Z2087 104),(R Z7305 u16 16),(R u104 Z2087 104),(R u104 Z2087 104)⟩,Z2847⟩,⟨⟨(R u14 Z256 14),(R (R Z4829 u26 26) u90 90),(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R (R Z1302 u81 81) u90 90),(R (R Z5620 u26 26) u90 90),(R (R Z1302 u81 81) u90 90),(R (R Z1302 u81 81) u90 90)⟩,⟨(R u107 Z2270 107),(R Z7701 u30 30),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R (R Z3078 u28 28) u64 64)⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (R Z5242 u26 26) u90 90),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R Z1598 u23 23),Z5795,(R Z1598 u23 23),(R Z1598 u23 23)⟩,(R u113 Z2507 113),Z3339⟩,⟨⟨(R (R Z933 u81 81) u90 90),Z5411,(R (R Z933 u81 81) u90 90),(R (R Z933 u81 81) u90 90)⟩,⟨(R u104 Z1870 104),Z6913,(R u104 Z1870 104),(R u104 Z1870 104)⟩,Z2674,Z3613⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3863,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1136,(R (R Z5558 u23 23) u87 87),Z1136,Z1136⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z7335 u16 16),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R u113 Z2921 113)⟩,⟨⟨Z300,Z4852,Z300,Z300⟩,⟨(R u92 Z1395 92),(R (R Z5639 u26 26) u90 90),(R u92 Z1395 92),(R u92 Z1395 92)⟩,(R u109 Z2314 109),(R u109 Z3137 109)⟩,⟨⟨(R (R u12 Z589 12) u28 28),Z5279,(R (R u12 Z589 12) u28 28),(R (R u12 Z589 12) u28 28)⟩,⟨Z1625,(R (R Z6230 u64 64) u128 128),Z1625,Z1625⟩,(R u113 Z2549 113),Z3432⟩,⟨⟨Z995,(R (R Z5439 u26 26) u90 90),Z995,Z995⟩,⟨(R Z1939 u97 97),(R (R Z6945 u64 64) u128 128),(R Z1939 u97 97),(R Z1939 u97 97)⟩,(R u113 Z2719 113),Z3653⟩⟩,⟨⟨⟨Z141,Z3885,Z141,Z141⟩,⟨Z1218,(R (R Z5582 u23 23) u87 87),Z1218,Z1218⟩,⟨(R u43 Z2216 43),Z7406,(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z2975⟩,⟨⟨(R (R Z377 u16 16) u40 40),Z5199,(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨Z1499,Z5672,Z1499,Z1499⟩,(R u45 Z2332 45),Z3191⟩,⟨⟨(R (R u14 Z693 14) u16 16),(R (R Z5328 u23 23) u87 87),(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,⟨(R Z1754 u33 33),(R Z6460 u30 30),(R Z1754 u33 33),(R Z1754 u33 33)⟩,(R u49 Z2591 49),Z3465⟩,⟨⟨Z1025,Z5485,Z1025,Z1025⟩,⟨(R u104 Z1982 104),(R Z7053 u16 16),(R u104 Z1982 104),(R u104 Z1982 104)⟩,Z2769,Z3710⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4809,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1244,(R (R Z5601 u26 26) u90 90),Z1244,Z1244⟩,⟨(R u107 Z2235 107),(R (R (R Z7538 u30 30) u64 64) u128 128),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u43 Z3016 43)⟩,⟨⟨Z396,(R (R Z5224 u23 23) u87 87),Z396,Z396⟩,⟨(R (R Z1566 u78 78) u90 90),Z5727,(R (R Z1566 u78 78) u90 90),(R (R Z1566 u78 78) u90 90)⟩,(R u45 (R u43 Z2394 43) 45),Z3252⟩,⟨⟨Z812,(R (R Z5350 u26 26) u90 90),Z812,Z812⟩,⟨(R u107 Z1818 107),(R Z6767 u16 16),(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2646,Z3533⟩,⟨⟨Z1076,(R (R (R (R Z5514 u23 23) u26 26) u87 87) u90 90),Z1076,Z1076⟩,⟨Z2034,(R (R Z7237 u64 64) u128 128),Z2034,Z2034⟩,Z2804,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3773,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1093 u81 81),(R (R (R (R Z5519 u23 23) u26 26) u87 87) u90 90),(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨(R u104 Z2076 104),(R (R Z7286 u64 64) u128 128),(R u104 Z2076 104),(R u104 Z2076 104)⟩,Z2819⟩,⟨⟨(R u65 Z221 65),(R (R Z4814 u23 23) u87 87),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1250 u87 87),(R (R Z5607 u26 26) u90 90),(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨(R u43 Z2243 43),(R (R (R Z7604 u30 30) u64 64) u128 128),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u107 Z3035 107)⟩,⟨⟨(R u65 Z434 65),(R (R Z5230 u23 23) u87 87),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1573,Z5737,Z1573,Z1573⟩,(R u109 (R u107 Z2421 107) 109),Z3263⟩,⟨⟨(R (R Z826 u76 76) u78 78),Z5372,(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨Z1837,Z6788,Z1837,Z1837⟩,Z2659,Z3551⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3829,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1124,(R (R Z5538 u23 23) u87 87),Z1124,Z1124⟩,⟨(R u104 Z2092 104),(R Z7315 u16 16),(R u104 Z2092 104),(R u104 Z2092 104)⟩,(R u104 Z2869 104)⟩,⟨⟨(R u14 Z267 14),(R (R Z4835 u26 26) u90 90),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1374,(R (R Z5626 u26 26) u90 90),Z1374,Z1374⟩,⟨(R u45 Z2299 45),(R (R (R Z7790 u30 30) u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u92 Z3098 92)⟩,⟨⟨(R u43 (R u12 Z521 12) 43),Z5247,(R u43 (R u12 Z521 12) 43),(R u43 (R u12 Z521 12) 43)⟩,⟨Z1605,Z5834,Z1605,Z1605⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3359⟩,⟨⟨(R (R Z959 u17 17) u23 23),(R (R Z5425 u23 23) u87 87),(R (R Z959 u17 17) u23 23),(R (R Z959 u17 17) u23 23)⟩,⟨(R u104 Z1880 104),(R Z6920 u16 16),(R u104 Z1880 104),(R u104 Z1880 104)⟩,Z2679,Z3618⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3874,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1143,(R (R Z5565 u23 23) u87 87),Z1143,Z1143⟩,⟨Z2177,(R Z7349 u16 16),Z2177,Z2177⟩,Z2946⟩,⟨⟨Z331,Z4860,Z331,Z331⟩,⟨(R u92 Z1457 92),(R (R Z5645 u26 26) u90 90),(R u92 Z1457 92),(R u92 Z1457 92)⟩,(R u109 Z2320 109),(R u109 Z3147 109)⟩,⟨⟨(R u45 (R u14 Z625 14) 45),Z5290,(R u45 (R u14 Z625 14) 45),(R u45 (R u14 Z625 14) 45)⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R Z6248 u16 16),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,(R u113 Z2554 113),Z3439⟩,⟨⟨Z1005,Z5445,Z1005,Z1005⟩,⟨Z1962,(R (R Z6970 u64 64) u128 128),Z1962,Z1962⟩,Z2742,Z3672⟩⟩,⟨⟨⟨(R u12 Z158 12),(R (R Z4785 u23 23) u87 87),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R Z1223 u23 23),(R (R Z5590 u26 26) u90 90),(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨(R u43 Z2223 43),Z7429,(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z2989⟩,⟨⟨Z382,Z5210,Z382,Z382⟩,⟨Z1507,Z5693,Z1507,Z1507⟩,(R u45 Z2337 45),(R Z3206 u128 128)⟩,⟨⟨(R Z746 u16 16),(R (R Z5335 u23 23) u87 87),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1772,(R (R (R Z6599 u30 30) u64 64) u128 128),Z1772,Z1772⟩,(R u113 Z2612 113),Z3495⟩,⟨⟨(R u92 Z1030 92),Z5493,(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1989,(R (R (R Z7144 u30 30) u64 64) u128 128),Z1989,Z1989⟩,Z2778,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3795,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1098,(R (R Z5524 u23 23) u87 87),Z1098,Z1098⟩,⟨(R u104 Z2080 104),(R Z7293 u16 16),(R u104 Z2080 104),(R u104 Z2080 104)⟩,(R Z2836 u87 87)⟩,⟨⟨(R u65 Z232 65),(R (R Z4820 u23 23) u87 87),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1266,(R (R Z5611 u26 26) u90 90),Z1266,Z1266⟩,⟨(R u43 Z2247 43),(R (R (R Z7659 u30 30) u64 64) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u107 Z3044 107)⟩,⟨⟨Z459,(R (R Z5234 u23 23) u87 87),Z459,Z459⟩,⟨Z1579,Z5748,Z1579,Z1579⟩,(R (R Z2458 u16 16) u64 64),Z3322⟩,⟨⟨(R Z906 u17 17),Z5382,(R Z906 u17 17),(R Z906 u17 17)⟩,⟨Z1853,(R Z6820 u30 30),Z1853,Z1853⟩,Z2665,Z3560⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3843,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1128,(R (R Z5542 u23 23) u87 87),Z1128,Z1128⟩,⟨(R u104 Z2096 104),(R (R Z7323 u16 16) u30 30),(R u104 Z2096 104),(R u104 Z2096 104)⟩,(R u104 Z2876 104)⟩,⟨⟨Z292,Z4840,Z292,Z292⟩,⟨(R Z1385 u28 28),(R (R Z5630 u26 26) u90 90),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u45 Z2307 45),(R (R Z7811 u64 64) u128 128),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u45 Z3111 45)⟩,⟨⟨(R u107 Z554 107),Z5252,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1614,Z5871,Z1614,Z1614⟩,(R u49 Z2525 49),Z3388⟩,⟨⟨(R (R Z985 u81 81) u87 87),(R (R Z5429 u23 23) u87 87),(R (R Z985 u81 81) u87 87),(R (R Z985 u81 81) u87 87)⟩,⟨Z1890,(R Z6927 u16 16),Z1890,Z1890⟩,(R u49 Z2688 49),Z3633⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3878,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1147,(R (R Z5572 u23 23) u87 87),Z1147,Z1147⟩,⟨Z2203,(R Z7373 u16 16),Z2203,Z2203⟩,Z2958⟩,⟨⟨(R Z351 u87 87),Z4867,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u92 (R (R Z1463 u76 76) u90 90) 92),(R (R Z5650 u26 26) u90 90),(R u92 (R (R Z1463 u76 76) u90 90) 92),(R u92 (R (R Z1463 u76 76) u90 90) 92)⟩,(R u109 Z2324 109),Z3163⟩,⟨⟨(R u109 Z657 109),Z5306,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u92 Z1663 92),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u92 Z1663 92),(R u92 Z1663 92)⟩,(R u113 Z2558 113),Z3455⟩,⟨⟨Z1018,Z5451,Z1018,Z1018⟩,⟨(R Z1967 u40 40),(R Z7002 u30 30),(R Z1967 u40 40),(R Z1967 u40 40)⟩,Z2750,Z3680⟩⟩,⟨⟨⟨Z179,Z4795,Z179,Z179⟩,⟨Z1227,(R (R Z5594 u26 26) u90 90),Z1227,Z1227⟩,⟨(R u107 Z2227 107),(R Z7457 u30 30),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R Z2997 u90 90)⟩,⟨⟨(R u104 Z388 104),Z5215,(R u104 Z388 104),(R u104 Z388 104)⟩,⟨Z1516,Z5713,Z1516,Z1516⟩,(R u109 Z2357 109),(R Z3210 u128 128)⟩,⟨⟨Z764,(R (R Z5341 u26 26) u90 90),Z764,Z764⟩,⟨(R Z1778 u97 97),(R Z6722 u30 30),(R Z1778 u97 97),(R Z1778 u97 97)⟩,(R u113 Z2617 113),Z3501⟩,⟨⟨Z1034,Z5506,Z1034,Z1034⟩,⟨(R Z2017 u40 40),(R (R Z7179 u16 16) u30 30),(R Z2017 u40 40),(R Z2017 u40 40)⟩,Z2783,Z3735⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3811,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1105,(R (R Z5528 u23 23) u87 87),Z1105,Z1105⟩,⟨(R u104 Z2084 104),(R Z7299 u16 16),(R u104 Z2084 104),(R u104 Z2084 104)⟩,Z2840⟩,⟨⟨Z247,(R (R Z4826 u26 26) u90 90),Z247,Z247⟩,⟨Z1292,(R (R Z5617 u26 26) u90 90),Z1292,Z1292⟩,⟨(R u43 (R u12 Z2251 12) 43),(R (R Z7681 u64 64) u128 128),(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,(R (R Z3074 u28 28) u64 64)⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),(R (R Z5239 u26 26) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨Z1588,Z5782,Z1588,Z1588⟩,(R u49 Z2495 49),Z3327⟩,⟨⟨(R (R Z930 u81 81) u90 90),Z5392,(R (R Z930 u81 81) u90 90),(R (R Z930 u81 81) u90 90)⟩,⟨(R Z1863 u40 40),(R (R Z6877 u64 64) u128 128),(R Z1863 u40 40),(R Z1863 u40 40)⟩,Z2671,Z3606⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3860,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1132,(R (R Z5547 u23 23) u87 87),Z1132,Z1132⟩,⟨(R u104 Z2101 104),(R Z7330 u16 16),(R u104 Z2101 104),(R u104 Z2101 104)⟩,(R u104 Z2885 104)⟩,⟨⟨(R Z297 u78 78),Z4848,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u92 Z1390 92),(R (R Z5635 u26 26) u90 90),(R u92 Z1390 92),(R u92 Z1390 92)⟩,(R u45 Z2311 45),(R u45 Z3119 45)⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z5257,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨Z1621,Z6034,Z1621,Z1621⟩,(R u49 Z2529 49),Z3395⟩,⟨⟨Z990,(R (R Z5435 u26 26) u90 90),Z990,Z990⟩,⟨(R u109 Z1918 109),Z6934,(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u113 Z2713 113),Z3642⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3882,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1215,(R (R Z5577 u23 23) u87 87),Z1215,Z1215⟩,⟨(R u43 Z2212 43),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R Z2970 u26 26)⟩,⟨⟨Z359,Z4903,Z359,Z359⟩,⟨(R Z1490 u30 30),Z5655,(R Z1490 u30 30),(R Z1490 u30 30)⟩,Z2329,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R u109 Z664 109),Z5312,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1731,(R Z6416 u30 30),Z1731,Z1731⟩,(R u49 Z2579 49),Z3462⟩,⟨⟨Z1022,Z5479,Z1022,Z1022⟩,⟨Z1975,(R (R Z7021 u64 64) u128 128),Z1975,Z1975⟩,Z2757,Z3686⟩⟩,⟨⟨⟨(R Z191 u76 76),Z4801,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1241,(R (R Z5598 u26 26) u90 90),Z1241,Z1241⟩,⟨(R u107 Z2232 107),(R Z7492 u30 30),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u43 Z3009 43)⟩,⟨⟨(R u104 Z392 104),Z5221,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1549,Z5723,Z1549,Z1549⟩,(R u109 Z2363 109),(R Z3235 u64 64)⟩,⟨⟨Z775,(R (R Z5347 u26 26) u90 90),Z775,Z775⟩,⟨(R u43 Z1789 43),(R Z6748 u16 16),(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2636,Z3519⟩,⟨⟨(R (R Z1063 u17 17) u23 23),(R (R (R (R Z5511 u23 23) u26 26) u87 87) u90 90),(R (R Z1063 u17 17) u23 23),(R (R Z1063 u17 17) u23 23)⟩,⟨(R u104 Z2025 104),(R (R Z7201 u64 64) u128 128),(R u104 Z2025 104),(R u104 Z2025 104)⟩,Z2789,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3818,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1114,(R (R Z5534 u23 23) u87 87),Z1114,Z1114⟩,⟨(R u104 Z2088 104),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u104 Z2088 104),(R u104 Z2088 104)⟩,Z2853⟩,⟨⟨(R u14 Z258 14),(R (R Z4830 u26 26) u90 90),(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R (R Z1304 u81 81) u90 90),(R (R Z5621 u26 26) u90 90),(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,⟨(R u107 Z2271 107),(R (R (R Z7704 u30 30) u64 64) u128 128),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3080⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),(R (R Z5243 u26 26) u90 90),(R (R (R Z511 u76 76) u78 78) u90 90),(R (R (R Z511 u76 76) u78 78) u90 90)⟩,⟨Z1599,Z5810,Z1599,Z1599⟩,(R u113 Z2508 113),Z3351⟩,⟨⟨(R (R Z934 u81 81) u90 90),Z5413,(R (R Z934 u81 81) u90 90),(R (R Z934 u81 81) u90 90)⟩,⟨(R u104 Z1875 104),(R (R Z6916 u64 64) u128 128),(R u104 Z1875 104),(R u104 Z1875 104)⟩,Z2675,Z3614⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3864,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1138,(R (R Z5559 u23 23) u87 87),Z1138,Z1138⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7336 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u113 Z2924 113)⟩,⟨⟨Z309,Z4854,Z309,Z309⟩,⟨Z1412,(R (R Z5640 u26 26) u90 90),Z1412,Z1412⟩,(R u109 Z2315 109),(R u109 Z3139 109)⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z5281,(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R (R (R Z1646 u16 16) u28 28) u30 30),(R Z6234 u16 16),(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R Z1646 u16 16) u28 28) u30 30)⟩,(R u113 Z2550 113),Z3433⟩,⟨⟨Z996,(R (R Z5440 u26 26) u90 90),Z996,Z996⟩,⟨Z1943,(R Z6950 u30 30),Z1943,Z1943⟩,(R u113 Z2720 113),Z3654⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3886,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨Z1219,(R (R Z5583 u23 23) u87 87),Z1219,Z1219⟩,⟨(R u43 Z2217 43),Z7411,(R u43 Z2217 43),(R u43 Z2217 43)⟩,Z2978⟩,⟨⟨(R (R Z378 u16 16) u40 40),Z5204,(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨Z1500,Z5673,Z1500,Z1500⟩,(R u45 (R u14 Z2333 14) 45),Z3193⟩,⟨⟨(R (R (R u14 Z694 14) u16 16) u30 30),(R (R Z5329 u23 23) u87 87),(R (R (R u14 Z694 14) u16 16) u30 30),(R (R (R u14 Z694 14) u16 16) u30 30)⟩,⟨(R Z1755 u33 33),(R (R Z6489 u64 64) u128 128),(R Z1755 u33 33),(R Z1755 u33 33)⟩,(R u113 Z2602 113),Z3467⟩,⟨⟨(R u92 Z1026 92),Z5486,(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨(R u104 Z1985 104),(R Z7056 u16 16),(R u104 Z1985 104),(R u104 Z1985 104)⟩,Z2771,Z3712⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4810,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1245,(R (R Z5602 u26 26) u90 90),Z1245,Z1245⟩,⟨(R u107 Z2239 107),(R Z7569 u30 30),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u43 Z3018 43)⟩,⟨⟨(R u104 Z397 104),(R (R Z5226 u23 23) u87 87),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R (R Z1568 u78 78) u90 90),Z5728,(R (R Z1568 u78 78) u90 90),(R (R Z1568 u78 78) u90 90)⟩,(R u45 (R u43 Z2395 43) 45),(R Z3258 u128 128)⟩,⟨⟨Z813,(R (R Z5351 u26 26) u90 90),Z813,Z813⟩,⟨(R u107 Z1819 107),(R (R Z6770 u16 16) u30 30),(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2647,Z3545⟩,⟨⟨Z1077,(R (R (R (R Z5515 u23 23) u26 26) u87 87) u90 90),Z1077,Z1077⟩,⟨Z2035,(R Z7257 u30 30),Z2035,Z2035⟩,(R Z2809 u23 23),Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3774,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R (R Z1094 u81 81) u87 87),(R (R (R (R Z5520 u23 23) u26 26) u87 87) u90 90),(R (R Z1094 u81 81) u87 87),(R (R Z1094 u81 81) u87 87)⟩,⟨(R u104 Z2077 104),(R (R Z7289 u64 64) u128 128),(R u104 Z2077 104),(R u104 Z2077 104)⟩,Z2821⟩,⟨⟨(R u65 Z225 65),(R (R Z4815 u23 23) u87 87),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1251 u87 87),(R (R Z5608 u26 26) u90 90),(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨(R u43 Z2244 43),(R Z7653 u30 30),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u65 Z437 65),(R (R Z5231 u23 23) u87 87),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1575,Z5743,Z1575,Z1575⟩,Z2435,Z3317⟩,⟨⟨(R (R Z829 u76 76) u78 78),Z5374,(R (R Z829 u76 76) u78 78),(R (R Z829 u76 76) u78 78)⟩,⟨Z1840,(R (R Z6792 u64 64) u128 128),Z1840,Z1840⟩,Z2661,Z3553⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3830,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1125,(R (R Z5539 u23 23) u87 87),Z1125,Z1125⟩,⟨(R u104 Z2093 104),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u104 Z2093 104),(R u104 Z2093 104)⟩,Z2870⟩,⟨⟨Z270,(R (R Z4836 u26 26) u90 90),Z270,Z270⟩,⟨Z1377,(R (R Z5627 u26 26) u90 90),Z1377,Z1377⟩,⟨(R u45 Z2300 45),(R (R (R Z7793 u30 30) u64 64) u128 128),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R Z3099 u128 128)⟩,⟨⟨(R u43 (R u12 Z522 12) 43),Z5249,(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,⟨Z1608,Z5849,Z1608,Z1608⟩,Z2522,Z3372⟩,⟨⟨(R Z960 u17 17),(R (R Z5426 u23 23) u87 87),(R Z960 u17 17),(R Z960 u17 17)⟩,⟨(R u104 Z1881 104),(R (R Z6923 u16 16) u30 30),(R u104 Z1881 104),(R u104 Z1881 104)⟩,Z2680,Z3619⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3875,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1144,(R (R Z5566 u23 23) u87 87),Z1144,Z1144⟩,⟨Z2178,(R (R (R Z7352 u16 16) u64 64) u128 128),Z2178,Z2178⟩,Z2947⟩,⟨⟨Z335,Z4861,Z335,Z335⟩,⟨(R u92 (R (R Z1460 u76 76) u90 90) 92),(R (R Z5646 u26 26) u90 90),(R u92 (R (R Z1460 u76 76) u90 90) 92),(R u92 (R (R Z1460 u76 76) u90 90) 92)⟩,(R u109 Z2321 109),(R u109 Z3150 109)⟩,⟨⟨(R u45 (R u14 Z627 14) 45),Z5292,(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,⟨(R u92 Z1652 92),(R (R Z6257 u16 16) u30 30),(R u92 Z1652 92),(R u92 Z1652 92)⟩,(R u113 Z2555 113),Z3451⟩,⟨⟨Z1008,Z5446,Z1008,Z1008⟩,⟨(R Z1964 u40 40),(R Z6973 u30 30),(R Z1964 u40 40),(R Z1964 u40 40)⟩,Z2745,Z3674⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4788,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R Z1224 u23 23),(R (R Z5591 u26 26) u90 90),(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨(R u43 Z2224 43),Z7430,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R Z2994 u90 90)⟩,⟨⟨(R u104 Z383 104),Z5211,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1513,Z5697,Z1513,Z1513⟩,(R u45 (R u14 Z2338 14) 45),(R Z3207 u128 128)⟩,⟨⟨(R Z747 u16 16),(R (R Z5336 u23 23) u87 87),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1774,(R (R (R Z6600 u30 30) u64 64) u128 128),Z1774,Z1774⟩,(R u113 Z2613 113),Z3496⟩,⟨⟨Z1031,Z5494,Z1031,Z1031⟩,⟨Z1994,(R Z7173 u16 16),Z1994,Z1994⟩,Z2780,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3799,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1099,(R (R Z5525 u23 23) u87 87),Z1099,Z1099⟩,⟨(R u104 Z2081 104),(R Z7294 u16 16),(R u104 Z2081 104),(R u104 Z2081 104)⟩,(R Z2837 u87 87)⟩,⟨⟨(R u65 Z233 65),(R (R Z4822 u23 23) u87 87),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1267,(R (R Z5612 u26 26) u90 90),Z1267,Z1267⟩,⟨(R u43 Z2248 43),Z7662,(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u107 Z3045 107)⟩,⟨⟨(R u14 (R u12 Z460 12) 14),(R (R Z5235 u26 26) u90 90),(R u14 (R u12 Z460 12) 14),(R u14 (R u12 Z460 12) 14)⟩,⟨Z1582,Z5749,Z1582,Z1582⟩,(R (R (R Z2460 u16 16) u40 40) u64 64),Z3323⟩,⟨⟨(R (R Z907 u17 17) u26 26),Z5383,(R (R Z907 u17 17) u26 26),(R (R Z907 u17 17) u26 26)⟩,⟨(R Z1858 u40 40),Z6824,(R Z1858 u40 40),(R Z1858 u40 40)⟩,Z2668,Z3572⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3854,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1129,(R (R Z5543 u23 23) u87 87),Z1129,Z1129⟩,⟨(R u104 Z2097 104),(R Z7325 u16 16),(R u104 Z2097 104),(R u104 Z2097 104)⟩,(R u104 Z2878 104)⟩,⟨⟨(R Z294 u78 78),Z4841,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u92 Z1387 92),(R (R Z5631 u26 26) u90 90),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u45 Z2308 45),(R (R Z7845 u64 64) u128 128),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u45 Z3113 45)⟩,⟨⟨(R u107 Z556 107),Z5253,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1617,Z5954,Z1617,Z1617⟩,(R u49 Z2526 49),Z3392⟩,⟨⟨(R Z986 u81 81),(R (R Z5430 u23 23) u87 87),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u45 Z1892 45),(R Z6928 u16 16),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u49 Z2694 49),Z3635⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3879,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1201,(R (R Z5573 u23 23) u87 87),Z1201,Z1201⟩,⟨Z2204,(R (R (R Z7376 u16 16) u64 64) u128 128),Z2204,Z2204⟩,Z2960⟩,⟨⟨Z353,Z4875,Z353,Z353⟩,⟨Z1466,(R (R Z5651 u26 26) u90 90),Z1466,Z1466⟩,(R u109 Z2325 109),(R Z3179 u64 64)⟩,⟨⟨(R u109 Z659 109),Z5307,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1665,(R Z6316 u30 30),Z1665,Z1665⟩,Z2575,Z3456⟩,⟨⟨Z1019,Z5453,Z1019,Z1019⟩,⟨(R Z1969 u40 40),(R Z7004 u30 30),(R Z1969 u40 40),(R Z1969 u40 40)⟩,Z2754,Z3682⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4796,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1238,(R (R Z5595 u26 26) u90 90),Z1238,Z1238⟩,⟨(R u107 Z2228 107),(R (R (R Z7460 u30 30) u64 64) u128 128),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R Z2998 u90 90)⟩,⟨⟨(R u104 Z389 104),Z5217,(R u104 Z389 104),(R u104 Z389 104)⟩,⟨Z1517,Z5717,Z1517,Z1517⟩,(R u109 Z2358 109),Z3211⟩,⟨⟨Z772,(R (R Z5343 u26 26) u90 90),Z772,Z772⟩,⟨(R Z1780 u97 97),(R (R Z6730 u64 64) u128 128),(R Z1780 u97 97),(R Z1780 u97 97)⟩,Z2626,Z3505⟩,⟨⟨(R u92 Z1035 92),Z5508,(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨(R Z2018 u40 40),(R Z7180 u16 16),(R Z2018 u40 40),(R Z2018 u40 40)⟩,Z2784,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3813,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1107,(R (R Z5530 u23 23) u87 87),Z1107,Z1107⟩,⟨(R u104 Z2085 104),(R Z7300 u16 16),(R u104 Z2085 104),(R u104 Z2085 104)⟩,Z2841⟩,⟨⟨(R u14 Z249 14),(R (R Z4827 u26 26) u90 90),(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1293,(R (R Z5618 u26 26) u90 90),Z1293,Z1293⟩,⟨(R u43 (R u12 Z2252 12) 43),(R (R Z7684 u64 64) u128 128),(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,(R (R Z3075 u28 28) u64 64)⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),(R (R Z5240 u26 26) u90 90),(R (R (R Z508 u76 76) u78 78) u90 90),(R (R (R Z508 u76 76) u78 78) u90 90)⟩,⟨Z1591,Z5784,Z1591,Z1591⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3328⟩,⟨⟨(R (R Z931 u81 81) u90 90),Z5396,(R (R Z931 u81 81) u90 90),(R (R Z931 u81 81) u90 90)⟩,⟨(R u104 Z1864 104),(R Z6892 u30 30),(R u104 Z1864 104),(R u104 Z1864 104)⟩,Z2672,Z3608⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3861,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1133,(R (R Z5549 u23 23) u87 87),Z1133,Z1133⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R Z2888 u128 128)⟩,⟨⟨(R Z298 u78 78),Z4850,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u92 Z1391 92),(R (R Z5637 u26 26) u90 90),(R u92 Z1391 92),(R u92 Z1391 92)⟩,(R u45 Z2312 45),(R u45 Z3121 45)⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z5263,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R Z1622 u87 87),(R Z6068 u30 30),(R Z1622 u87 87),(R Z1622 u87 87)⟩,(R u49 Z2530 49),Z3397⟩,⟨⟨Z992,(R (R Z5437 u26 26) u90 90),Z992,Z992⟩,⟨(R u109 Z1924 109),(R Z6937 u30 30),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u113 Z2714 113),Z3651⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3883,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1216,(R (R Z5579 u23 23) u87 87),Z1216,Z1216⟩,⟨(R u43 Z2213 43),Z7399,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R Z2971 u26 26)⟩,⟨⟨Z365,(R (R Z5194 u23 23) u87 87),Z365,Z365⟩,⟨(R Z1491 u30 30),Z5656,(R Z1491 u30 30),(R Z1491 u30 30)⟩,(R u45 Z2330 45),(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R Z665 u78 78),(R (R Z5313 u23 23) u87 87),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1742,(R (R Z6446 u64 64) u128 128),Z1742,Z1742⟩,(R u49 Z2588 49),Z3463⟩,⟨⟨(R u92 Z1023 92),Z5480,(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1979,(R (R Z7033 u64 64) u128 128),Z1979,Z1979⟩,Z2760,Z3707⟩⟩,⟨⟨⟨(R Z192 u76 76),Z4802,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1242,(R (R Z5599 u26 26) u90 90),Z1242,Z1242⟩,⟨(R u107 Z2233 107),(R Z7503 u30 30),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u43 Z3011 43)⟩,⟨⟨(R u104 Z394 104),(R (R (R (R Z5222 u23 23) u26 26) u87 87) u90 90),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1554,Z5724,Z1554,Z1554⟩,(R u45 (R u43 Z2383 43) 45),(R Z3236 u64 64)⟩,⟨⟨Z776,(R (R Z5348 u26 26) u90 90),Z776,Z776⟩,⟨(R Z1807 u33 33),(R Z6764 u16 16),(R Z1807 u33 33),(R Z1807 u33 33)⟩,Z2640,Z3521⟩,⟨⟨(R (R Z1064 u17 17) u23 23),(R (R (R (R Z5512 u23 23) u26 26) u87 87) u90 90),(R (R Z1064 u17 17) u23 23),(R (R Z1064 u17 17) u23 23)⟩,⟨(R u104 Z2029 104),(R (R Z7226 u64 64) u128 128),(R u104 Z2029 104),(R u104 Z2029 104)⟩,Z2795,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3825,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1119 u30 30),(R (R Z5535 u23 23) u87 87),(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨(R u104 Z2089 104),(R Z7307 u16 16),(R u104 Z2089 104),(R u104 Z2089 104)⟩,(R (R Z2861 u40 40) u64 64)⟩,⟨⟨(R u14 Z261 14),(R (R Z4831 u26 26) u90 90),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R (R Z1305 u81 81) u90 90),(R (R Z5622 u26 26) u90 90),(R (R Z1305 u81 81) u90 90),(R (R Z1305 u81 81) u90 90)⟩,⟨(R u107 Z2273 107),(R Z7772 u30 30),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u92 Z3087 92)⟩,⟨⟨Z512,(R (R Z5244 u26 26) u90 90),Z512,Z512⟩,⟨Z1601,Z5813,Z1601,Z1601⟩,(R u113 Z2511 113),Z3352⟩,⟨⟨Z936,(R (R (R (R Z5418 u23 23) u26 26) u87 87) u90 90),Z936,Z936⟩,⟨(R u104 Z1876 104),(R Z6917 u16 16),(R u104 Z1876 104),(R u104 Z1876 104)⟩,Z2676,Z3615⟩⟩,⟨⟨⟨Z88,Z3866,Z88,Z88⟩,⟨Z1139,(R (R Z5560 u23 23) u87 87),Z1139,Z1139⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7338 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u113 Z2928 113)⟩,⟨⟨(R Z321 u23 23),Z4857,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u92 Z1444 92),(R (R Z5642 u26 26) u90 90),(R u92 Z1444 92),(R u92 Z1444 92)⟩,(R u109 Z2316 109),(R u109 Z3141 109)⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z5282,(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R Z6236 u16 16),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,(R u113 Z2551 113),Z3434⟩,⟨⟨Z999,(R (R Z5441 u26 26) u90 90),Z999,Z999⟩,⟨Z1949,Z6959,Z1949,Z1949⟩,(R u113 Z2725 113),Z3656⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4769,(R u12 Z149 12),(R u12 Z149 12)⟩,⟨Z1220,(R (R Z5586 u23 23) u87 87),Z1220,Z1220⟩,⟨(R u43 Z2219 43),(R Z7414 u30 30),(R u43 Z2219 43),(R u43 Z2219 43)⟩,Z2983⟩,⟨⟨(R (R Z379 u16 16) u40 40),Z5205,(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨Z1501,Z5678,Z1501,Z1501⟩,(R u45 Z2334 45),Z3202⟩,⟨⟨(R (R (R u14 Z695 14) u16 16) u30 30),(R (R Z5330 u23 23) u87 87),(R (R (R u14 Z695 14) u16 16) u30 30),(R (R (R u14 Z695 14) u16 16) u30 30)⟩,⟨(R Z1756 u33 33),(R (R Z6492 u64 64) u128 128),(R Z1756 u33 33),(R Z1756 u33 33)⟩,(R u113 Z2603 113),Z3488⟩,⟨⟨Z1027,Z5487,Z1027,Z1027⟩,⟨Z1986,(R (R Z7059 u16 16) u30 30),Z1986,Z1986⟩,Z2773,Z3713⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4811,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1246,(R (R Z5603 u26 26) u90 90),Z1246,Z1246⟩,⟨(R u107 Z2240 107),Z7574,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u107 Z3028 107)⟩,⟨⟨(R u104 Z399 104),(R (R Z5227 u23 23) u87 87),(R u104 Z399 104),(R u104 Z399 104)⟩,⟨(R (R Z1570 u78 78) u90 90),Z5730,(R (R Z1570 u78 78) u90 90),(R (R Z1570 u78 78) u90 90)⟩,(R u109 (R u107 Z2409 107) 109),(R Z3260 u128 128)⟩,⟨⟨Z823,Z5354,Z823,Z823⟩,⟨(R u107 Z1827 107),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2648,Z3546⟩,⟨⟨(R (R Z1089 u81 81) u87 87),(R (R (R (R Z5516 u23 23) u26 26) u87 87) u90 90),(R (R Z1089 u81 81) u87 87),(R (R Z1089 u81 81) u87 87)⟩,⟨Z2038,(R (R (R Z7264 u30 30) u64 64) u128 128),Z2038,Z2038⟩,(R Z2810 u23 23),Z3765⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25484 ok25484)
