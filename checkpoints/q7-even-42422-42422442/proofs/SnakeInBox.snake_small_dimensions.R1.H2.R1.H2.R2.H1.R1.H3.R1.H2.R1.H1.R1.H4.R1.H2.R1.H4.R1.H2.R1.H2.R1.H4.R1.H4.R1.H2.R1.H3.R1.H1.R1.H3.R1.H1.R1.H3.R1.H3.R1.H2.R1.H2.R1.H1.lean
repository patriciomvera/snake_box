import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s27781 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227973) (lf 57349) (lf 57349)) (node (lf 86441664369572064459407374) (lf 9372080980121890029592) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 125908377182341) (lf 950356289404665892) (lf 125908377182341) (lf 125908377182341)) (node (lf 7315726437) (lf 104465953980478) (lf 7315726437) (lf 7315726437))) (node (node (lf 92919001325703) (lf 3359103) (lf 92919001325703) (lf 92919001325703)) (node (lf 57727649128485) (lf 7527046288075924013086) (lf 57727649128485) (lf 57727649128485)) (node (lf 121510062301325) (lf 6125057697579801018376) (lf 121510062301325) (lf 121510062301325)) (node (lf 13429788191944845590572) (lf 936849888703545382) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 9731956871) (lf 1135012670153392192) (lf 9731956871) (lf 9731956871)) (node (lf 11879669927) (lf 7822338316140471222316) (lf 11879669927) (lf 11879669927)) (node (lf 134704738771093) (lf 828755799320117260) (lf 134704738771093) (lf 134704738771093)) (node (lf 16980599027) (lf 140753059119208) (lf 16980599027) (lf 16980599027))) (node (node (lf 83572884127876) (lf 9371864802941729341456) (lf 83572884127876) (lf 83572884127876)) (node (lf 34638576115755) (lf 139651399532616) (lf 34638576115755) (lf 34638576115755)) (node (lf 1826971) (lf 8707628896098669903892) (lf 1826971) (lf 1826971)) (lf 3326221))) (node (node (node (lf 1597579) (lf 3359063) (lf 1597579) (lf 1597579)) (node (lf 106113677910161) (lf 1134999473395925020) (lf 106113677910161) (lf 106113677910161)) (node (lf 40136939708425) (lf 1098994318964588586) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443547845) (lf 1099008062188847212) (lf 16443547845) (lf 16443547845))) (node (node (lf 7379454317793767399556) (lf 107212584730648) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 128105521160357) (lf 105563719991326) (lf 128105521160357) (lf 128105521160357)) (node (lf 131405666967751) (lf 828760197098258440) (lf 131405666967751) (lf 131405666967751)) (node (lf 1957999) (lf 1062950678538584106) (lf 1957999) (lf 1957999))) (node (node (lf 44531361898509) (lf 6346364587667236257808) (lf 44531361898509) (lf 44531361898509)) (node (lf 1071953479747289230) (lf 12885426234) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 1827033) (lf 855785093665898508) (lf 1827033) (lf 1827033)) (lf 17249050869)) (node (node (lf 10268893319) (lf 1134990677302804504) (lf 10268893319) (lf 10268893319)) (node (lf 4362592287) (lf 9298167936022699835476) (lf 4362592287) (lf 4362592287)) (node (lf 8389369933) (lf 1153025968144105492) (lf 8389369933) (lf 8389369933)) (lf 3359007))) (node (node (node (lf 10000343173) (lf 3228003) (lf 10000343173) (lf 10000343173)) (node (lf 417827) (lf 1008911876090232860) (lf 417827) (lf 417827)) (node (lf 128107668906181) (lf 134154580066420) (lf 128107668906181) (lf 128107668906181)) (node (lf 1908841) (lf 7010555471708161441828) (lf 1908841) (lf 1908841))) (node (node (lf 15944059559947) (lf 138551552344092) (lf 15944059559947) (lf 15944059559947)) (node (lf 11611234443) (lf 138549069316126) (lf 11611234443) (lf 11611234443)) (node (lf 53331750395921) (lf 1152999579327774732) (lf 53331750395921) (lf 53331750395921)) (node (lf 16846315699) (lf 855785096081817648) (lf 16846315699) (lf 16846315699))) (node (node (lf 114910844559503) (lf 6198817656675055681552) (lf 114910844559503) (lf 114910844559503)) (node (lf 12953460881) (lf 1135030259721961530) (lf 12953460881) (lf 12953460881)) (node (lf 729173) (lf 792721504877281294) (lf 729173) (lf 729173)) (lf 140204578889967)) (node (node (lf 101715631349909) (lf 94568200896536) (lf 101715631349909) (lf 101715631349909)) (node (lf 175926223028272) (lf 122606285062156) (lf 175926223028272) (lf 175926223028272)) (node (lf 2089183) (lf 1062939682751217700) (lf 2089183) (lf 2089183)) (lf 3195179))) (node (node (node (lf 13355786375) (lf 3375481) (lf 13355786375) (lf 13355786375)) (node (lf 1026915284114751620) (lf 1144030862041055260) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8634004080183119200394) (lf 8559919828922833928200) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449960491) (lf 140749837729828) (lf 7449960491) (lf 7449960491))) (node (node (lf 112711552868493) (lf 105564055535674) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318390292645) (lf 113260972589096) (lf 97318390292645) (lf 97318390292645)) (node (lf 1008921229322158224) (lf 1098966279404814348) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 138554908639444) (lf 882806693980307506) (lf 138554908639444) (lf 138554908639444))) (node (node (lf 7674638256168252833928) (lf 864770297587777552) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 169328146415636) (lf 9298086860234290741312) (lf 169328146415636) (lf 169328146415636)) (node (lf 761931) (lf 801728704534691860) (lf 761931) (lf 761931)) (lf 3162371)) (node (node (lf 2080612379) (lf 7822320290746845429784) (lf 2080612379) (lf 2080612379)) (node (lf 565315) (lf 116009618112550) (lf 565315) (lf 565315)) (node (lf 1892581) (lf 1098971778305130538) (lf 1892581) (lf 1892581)) (lf 3506487)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457353) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 105014166282383) (lf 900806791724777500) (lf 105014166282383) (lf 105014166282383)) (node (lf 8412670170696942895236) (lf 140751649669156) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852630117) (lf 129754721419372) (lf 7852630117) (lf 7852630117))) (node (node (lf 92918464454789) (lf 3506559) (lf 92918464454789) (lf 92918464454789)) (node (lf 101716168335525) (lf 9371720695450234617886) (lf 101716168335525) (lf 101716168335525)) (node (lf 8707854109071898132676) (lf 8560027915313891016712) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127639725) (lf 140749837746214) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 13892722831) (lf 13826023502) (lf 13892722831) (lf 13892722831)) (node (lf 16040468647) (lf 113261241024556) (lf 16040468647) (lf 16040468647)) (node (lf 8117540287063797563540) (lf 9002776796880513089548) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1144052860663513322) (lf 1153051259730493502) (lf 1144052860663513322) (lf 1144052860663513322))) (node (node (lf 116558232961156) (lf 123154966773776) (lf 116558232961156) (lf 116558232961156)) (node (lf 11585104751532957843482) (lf 116561923440716) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 2056395) (lf 828759098391920660) (lf 2056395) (lf 2056395)) (lf 3375385))) (node (node (node (lf 1089541) (lf 3539287) (lf 1089541) (lf 1089541)) (node (lf 123705863905425) (lf 105557411708956) (lf 123705863905425) (lf 123705863905425)) (node (lf 57729259970569) (lf 116010826203184) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274535) (lf 6494001601647080685604) (lf 7047274535) (lf 7047274535))) (node (node (lf 2885804043) (lf 13087473688) (lf 2885804043) (lf 2885804043)) (node (lf 128104984289417) (lf 8265060166213724373022) (lf 128104984289417) (lf 128104984289417)) (node (lf 8191291231262545068174) (lf 1044936277747367944) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 17114718443) (lf 8707746001783609655338) (lf 17114718443) (lf 17114718443))) (node (node (lf 26939175837705) (lf 7822104113566684741648) (lf 26939175837705) (lf 26939175837705)) (node (lf 1450033) (lf 1144024264971190330) (lf 1450033) (lf 1450033)) (node (lf 1728711) (lf 140749837533196) (lf 1728711) (lf 1728711)) (lf 16980549853)) (node (node (lf 1261021641035644936) (lf 7084261376612771282968) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 8523341883) (lf 138553498501216) (lf 8523341883) (lf 8523341883)) (node (lf 15101305037) (lf 1153035863748902932) (lf 15101305037) (lf 15101305037)) (lf 3490079))) (node (node (node (lf 11074117765) (lf 3309929) (lf 11074117765) (lf 11074117765)) (node (lf 1466531) (lf 13422362652) (lf 1466531) (lf 1466531)) (node (lf 7969930299079227113608) (lf 1062965523690389572) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 13282128667113555558440) (lf 1153018272636338212) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 42334217707533) (lf 10940039198) (lf 42334217707533) (lf 42334217707533)) (node (lf 1417261) (lf 864783491727310888) (lf 1417261) (lf 1417261)) (node (lf 114912858316945) (lf 828743704692031500) (lf 114912858316945) (lf 114912858316945)) (node (lf 8389566549) (lf 1098979475960266800) (lf 8389566549) (lf 8389566549))) (node (node (lf 97317584773261) (lf 8264852992934283558928) (lf 97317584773261) (lf 97317584773261)) (node (lf 106114751733905) (lf 7527172407557188288576) (lf 106114751733905) (lf 106114751733905)) (node (lf 6510288921) (lf 1153011674090078222) (lf 6510288921) (lf 6510288921)) (lf 9445881521099733975230)) (node (node (lf 119309428007061) (lf 918817891968040984) (lf 119309428007061) (lf 119309428007061)) (node (lf 12953575585) (lf 1098994316951322636) (lf 12953575585) (lf 12953575585)) (node (lf 12986944728738600517712) (lf 765703206855852070) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3457325))) (node (node (node (lf 7305658333200028598407) (lf 3473785) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15503532199) (lf 16912449564) (lf 15503532199) (lf 15503532199)) (node (lf 59928820162573) (lf 1152999579059339272) (lf 59928820162573) (lf 59928820162573)) (node (lf 16846266603) (lf 8707800041680603316260) (lf 16846266603) (lf 16846266603))) (node (node (lf 7527046280383705464964) (lf 1597498) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130303739125925) (lf 9371954888128416448552) (lf 130303739125925) (lf 130303739125925)) (node (lf 1745107) (lf 6567779557548658819084) (lf 1745107) (lf 1745107)) (node (lf 206715971502168) (lf 140749837844530) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 10403094675) (lf 1134986279256539152) (lf 10403094675) (lf 10403094675)) (node (lf 4228276263) (lf 123158187999296) (lf 4228276263) (lf 4228276263)) (node (lf 1007699) (lf 1098966279941685268) (lf 1007699) (lf 1007699)) (lf 3293443)) (node (node (lf 10671579275) (lf 7822338305145354944536) (lf 10671579275) (lf 10671579275)) (node (lf 1613893) (lf 97867272970290) (lf 1613893) (lf 1613893)) (node (lf 1876131) (lf 882802294725836848) (lf 1876131) (lf 1876131)) (lf 3440955)))) (node (node (node (node (lf 1335429) (lf 3440975) (lf 1335429) (lf 1335429)) (node (lf 8191075032088930599054) (lf 10603446300) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 5302181895) (lf 122607895887910) (lf 5302181895) (lf 5302181895)) (node (lf 6778560549) (lf 1098982773421408318) (lf 6778560549) (lf 6778560549))) (node (node (lf 92919001391241) (lf 1008913528579162128) (lf 92919001391241) (lf 92919001391241)) (node (lf 97318121824393) (lf 1008893184392511518) (lf 97318121824393) (lf 97318121824393)) (node (lf 8707854107422429315212) (lf 7674593206973476683784) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 130307497500845) (lf 7010555475006696325162) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10671480967) (lf 15033983072) (lf 10671480967) (lf 10671480967)) (node (lf 16040419495) (lf 9371900847131911159852) (lf 16040419495) (lf 16040419495)) (node (lf 729171) (lf 7231916387398939181068) (lf 729171) (lf 729171)) (node (lf 1711436586065756252) (lf 1153051260133146692) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 2080579607) (lf 139647641436176) (lf 2080579607) (lf 2080579607)) (node (lf 2064576) (lf 139651667968076) (lf 2064576) (lf 2064576)) (node (lf 1810525) (lf 9002812830075578630164) (lf 1810525) (lf 1810525)) (lf 3490073))) (node (node (node (lf 4630585349) (lf 3318163) (lf 4630585349) (lf 4630585349)) (node (lf 1008894837821472912) (lf 123151745237020) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 99135754527523827993837576) (lf 140751649767472) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16577798375) (lf 6494019616045590200356) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624254603) (lf 105564055535644) (lf 13624254603) (lf 13624254603)) (node (lf 8560081976655523119240) (lf 9298086841542593069086) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 44535523156041) (lf 8560226073697495678984) (lf 44535523156041) (lf 44535523156041)) (node (lf 1144045712696983758) (lf 1153049059365027882) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10035389090457605750796) (lf 756683904920027152) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1369129474381414440) (lf 1144026463994478650) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1826967) (lf 8560226075896518934540) (lf 1826967) (lf 1826967)) (lf 1720444884832075870)) (node (node (lf 1261056275853262856) (lf 86871619387416) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 17114341567) (lf 1004393985495842824) (lf 17114341567) (lf 17114341567)) (node (lf 16980353229) (lf 765702107344224292) (lf 16980353229) (lf 16980353229)) (lf 3227941))) (node (node (node (lf 13221798021) (lf 3244397) (lf 13221798021) (lf 13221798021)) (node (lf 95119098552453) (lf 1008918473160097820) (lf 95119098552453) (lf 95119098552453)) (node (lf 8560262142083443753096) (lf 140752455336016) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 128108541542568) (lf 1153019372147982372) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 81000834017453136398098442) (lf 1144001175226703902) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 24741897609229) (lf 1134999473396072488) (lf 24741897609229) (lf 24741897609229)) (node (lf 123709085556937) (lf 747685508469276684) (lf 123709085556937) (lf 123709085556937)) (node (lf 8389566549) (lf 1153029268558086192) (lf 8389566549) (lf 8389566549))) (node (node (lf 114909770817673) (lf 8264898028930557345808) (lf 114909770817673) (lf 114909770817673)) (node (lf 12013813906) (lf 7600977398250670227520) (lf 12013813906) (lf 12013813906)) (node (lf 15101272277) (lf 1153019370671587342) (lf 15101272277) (lf 15101272277)) (lf 141304359002337)) (node (node (lf 119309428007049) (lf 1134990677303050264) (lf 119309428007049) (lf 119309428007049)) (node (lf 12953526433) (lf 950352989795991572) (lf 12953526433) (lf 12953526433)) (node (lf 9445746397716005191888) (lf 936839992696242214) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3375413))) (node (node (node (lf 40134926016521) (lf 3219847) (lf 40134926016521) (lf 40134926016521)) (node (lf 1384489) (lf 7084306415907579953182) (lf 1384489) (lf 1384489)) (node (lf 114912724082885) (lf 738678308946083848) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040943819) (lf 1153051257985663012) (lf 16040943819) (lf 16040943819))) (node (node (lf 1171471) (lf 918841539252813888) (lf 1171471) (lf 1171471)) (node (lf 11879686309) (lf 1008900880973905964) (lf 11879686309) (lf 11879686309)) (node (lf 1744981) (lf 1153011673955860492) (lf 1744981) (lf 1744981)) (node (lf 25233784920) (lf 1153055656971763762) (lf 25233784920) (lf 25233784920))) (node (node (lf 7748434236364146507923) (lf 105562780467216) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 170427658059798) (lf 139650862661696) (lf 170427658059798) (lf 170427658059798)) (node (lf 1007643) (lf 6567779561946705330196) (lf 1007643) (lf 1007643)) (lf 3547567)) (node (node (lf 1279072873654468628) (lf 116558433779736) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 97926681115941660810297348) (lf 127557510103144) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892515) (lf 1098975076840013872) (lf 1892515) (lf 1892515)) (lf 3375425)))) (node (node (node (node (lf 1335431) (lf 3391829) (lf 1335431) (lf 1335431)) (node (lf 8191210140077751713934) (lf 864783491727163420) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 13893165191) (lf 950367284923760682) (lf 13893165191) (lf 13893165191)) (node (lf 15638241445) (lf 1062963872007028816) (lf 15638241445) (lf 15638241445))) (node (node (lf 6198790635083801870468) (lf 1144021517400522768) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 101716705222821) (lf 7379562407478526738462) (lf 101716705222821) (lf 101716705222821)) (node (lf 100949364644900102929465414) (lf 828759097586614280) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1067481769849749676) (lf 1153018273038991402) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 7600770206283894702214) (lf 16913031292) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12819161231) (lf 139649520484396) (lf 12819161231) (lf 12819161231)) (node (lf 680007) (lf 1153018271025725452) (lf 680007) (lf 680007)) (node (lf 17249050875) (lf 1153051262549065832) (lf 17249050875) (lf 17249050875))) (node (node (lf 253975) (lf 918817891967795224) (lf 253975) (lf 253975)) (node (lf 1564735) (lf 9298167932724164952142) (lf 1564735) (lf 1564735)) (node (lf 6510321693) (lf 1062950677062189076) (lf 6510321693) (lf 6510321693)) (lf 3440925))) (node (node (node (lf 2483200005) (lf 3490145) (lf 2483200005) (lf 2483200005)) (node (lf 1008911880453030032) (lf 900825483422728220) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 128107132035271) (lf 950367285460631602) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040911015) (lf 8707628904894762926116) (lf 16040911015) (lf 16040911015))) (node (node (lf 11476885643) (lf 123151745310748) (lf 11476885643) (lf 11476885643)) (node (lf 10994520700901422022666) (lf 9371900839435329765406) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 44535523123217) (lf 1153035862943596552) (lf 44535523123217) (lf 44535523123217)) (node (lf 16577896691) (lf 828760199782613040) (lf 16577896691) (lf 16577896691))) (node (node (lf 114908697059469) (lf 1008885487810871312) (lf 114908697059469) (lf 114908697059469)) (node (lf 12953460909) (lf 14227767354) (lf 12953460909) (lf 12953460909)) (node (lf 9076798002143725928598) (lf 1153051256375050252) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 141304358985967)) (node (node (lf 101715094462613) (lf 7822176175558769311768) (lf 101715094462613) (lf 101715094462613)) (node (lf 1581121) (lf 140751649439752) (lf 1581121) (lf 1581121)) (node (lf 1040479) (lf 855774099891798052) (lf 1040479) (lf 1040479)) (lf 3211559))) (node (node (node (lf 2617368583) (lf 3342703) (lf 2617368583) (lf 2617368583)) (node (lf 774711505958748292) (lf 13825064988) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 15772262603) (lf 720652915320127496) (lf 15772262603) (lf 15772262603)) (node (lf 128108407095464) (lf 1044936279626416164) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 112709673787531) (lf 1008913530189774888) (lf 112709673787531) (lf 112709673787531)) (node (lf 59926672416805) (lf 105564391079976) (lf 59926672416805) (lf 59926672416805)) (node (lf 1008921229322191048) (lf 882793497290637324) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 138554908754148) (lf 9003074054247129382960) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 7674566190327676371080) (lf 7822194185559232315408) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 3422855189) (lf 9371864829330008408128) (lf 3422855189) (lf 3422855189)) (node (lf 15101272217) (lf 1153051256509267982) (lf 15101272217) (lf 15101272217)) (lf 141304291885280)) (node (node (lf 7969822186296669536392) (lf 7822284261949826400280) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 17248559265) (lf 1098959680724262932) (lf 17248559265) (lf 17248559265)) (node (lf 9445746397715736690848) (lf 101166479573034) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3522869))) (node (node (node (lf 79791760605869320014209028) (lf 3441021) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 26940786663433) (lf 92369580261406) (lf 26940786663433) (lf 26940786663433)) (node (lf 130305886871693) (lf 101165808287752) (lf 130305886871693) (lf 130305886871693)) (node (lf 9224444023324234301610) (lf 8560081975002093977638) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 87420906365067) (lf 12885426211) (lf 87420906365067) (lf 87420906365067)) (node (lf 11611185293) (lf 105564659515436) (lf 11611185293) (lf 11611185293)) (node (lf 102762974726248130400632852) (lf 8560036924712169029644) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8389615675) (lf 140750643200068) (lf 8389615675) (lf 8389615675))) (node (node (lf 5704458261) (lf 9298059812248247402512) (lf 5704458261) (lf 5704458261)) (node (lf 12886417576) (lf 116561655005256) (lf 12886417576) (lf 12886417576)) (node (lf 1810635) (lf 6567788569145960087572) (lf 1810635) (lf 1810635)) (lf 3178765)) (node (node (lf 1302559) (lf 9298167903037351002136) (lf 1302559) (lf 1302559)) (node (lf 125908377215173) (lf 17181179987) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990851) (lf 936846589766008882) (lf 1990851) (lf 1990851)) (lf 3522881))))) (node (node (node (node (node (lf 90117) (lf 3293509) (lf 90117) (lf 90117)) (node (lf 88521357615247) (lf 756691601501437980) (lf 88521357615247) (lf 88521357615247)) (node (lf 8412670172896167502018) (lf 1004399484933111844) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852597349) (lf 107764488863812) (lf 7852597349) (lf 7852597349))) (node (node (lf 110511187370119) (lf 3383707) (lf 110511187370119) (lf 110511187370119)) (node (lf 57727112224777) (lf 7822194193255813709854) (lf 57727112224777) (lf 57727112224777)) (node (lf 130306155323533) (lf 6493992579054663139336) (lf 130306155323533) (lf 130306155323533)) (node (lf 13429720636300764741676) (lf 1044936279760633894) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 113809185431687) (lf 13423108168) (lf 113809185431687) (lf 113809185431687)) (node (lf 11879669903) (lf 112161729380396) (lf 11879669903) (lf 11879669903)) (node (lf 134705007206549) (lf 7010528436916257636364) (lf 134705007206549) (lf 134705007206549)) (node (lf 16980599019) (lf 1099008063799459948) (lf 16980599019) (lf 16980599019))) (node (node (lf 954846693886673028) (lf 113259361976336) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11584834533905444192282) (lf 113263388508236) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1728715) (lf 9002776801278559600660) (lf 1728715) (lf 1728715)) (lf 3293455))) (node (node (node (lf 1335443) (lf 3408215) (lf 1335443) (lf 1335443)) (node (lf 123705863954577) (lf 1144006672784883740) (lf 123705863954577) (lf 123705863954577)) (node (lf 57729259986953) (lf 140751649718314) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443547813) (lf 140753327358060) (lf 16443547813) (lf 16443547813))) (node (node (lf 1138699) (lf 864780748853870616) (lf 1138699) (lf 1138699)) (node (lf 128104447385737) (lf 9298023791147809767454) (lf 128104447385737) (lf 128104447385737)) (node (lf 131405666967695) (lf 7674647250169005228040) (lf 131405666967695) (lf 131405666967695)) (node (lf 1648386740300103782) (lf 1098979475557613610) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 26939175854089) (lf 684626312090026000) (lf 26939175854089) (lf 26939175854089)) (node (lf 1071961176731369614) (lf 1135012667535654970) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 1777863) (lf 936849886958714892) (lf 1777863) (lf 1777863)) (lf 17249050861)) (node (node (lf 10671546515) (lf 1143997876691763224) (lf 10671546515) (lf 10671546515)) (node (lf 8523358271) (lf 9371954912317672259668) (lf 8523358271) (lf 8523358271)) (node (lf 6241755165) (lf 7674728321559367811092) (lf 6241755165) (lf 6241755165)) (lf 3408159))) (node (node (node (lf 11074084997) (lf 3309923) (lf 11074084997) (lf 11074084997)) (node (lf 1351843) (lf 12885426204) (lf 1351843) (lf 1351843)) (node (lf 128106595131529) (lf 134155385372788) (lf 128106595131529) (lf 128106595131529)) (node (lf 7047274569) (lf 8560081973902582349860) (lf 7047274569) (lf 7047274569))) (node (node (lf 15944059559941) (lf 756694358199435294) (lf 15944059559941) (lf 15944059559941)) (node (lf 15772000427) (lf 139648580960286) (lf 15772000427) (lf 15772000427)) (node (lf 53331750363153) (lf 720657313635139596) (lf 53331750363153) (lf 53331750363153)) (node (lf 9224480056519836713138) (lf 936849889374634032) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 88520417976457) (lf 6346391609265000529936) (lf 88520417976457) (lf 88520417976457)) (node (lf 106114751766697) (lf 1144037459110920250) (lf 106114751766697) (lf 106114751766697)) (node (lf 5973385241) (lf 936836692953399310) (lf 5973385241) (lf 5973385241)) (lf 140204578824383)) (node (node (lf 119307817394325) (lf 9371720692151699734552) (lf 119307817394325) (lf 119307817394325)) (node (lf 21475369008) (lf 950352989259120652) (lf 21475369008) (lf 21475369008)) (node (lf 1826975) (lf 1071946882005975076) (lf 1826975) (lf 1826975)) (lf 3244331))) (node (node (node (lf 11208351879) (lf 3408249) (lf 11208351879) (lf 11208351879)) (node (lf 1368103) (lf 15033171996) (lf 1368103) (lf 1368103)) (node (lf 1679437) (lf 1152998479547695112) (lf 1679437) (lf 1679437)) (node (lf 8255266859) (lf 1153025969217847332) (lf 8255266859) (lf 8255266859))) (node (node (lf 112711552835717) (lf 123156241842234) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879686315) (lf 116559507521576) (lf 11879686315) (lf 11879686315)) (node (lf 1008921229187940496) (lf 140748226920460) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 17114783987) (lf 936849889508851762) (lf 17114783987) (lf 17114783987))) (node (node (lf 1204243) (lf 918813493921529872) (lf 1204243) (lf 1204243)) (node (lf 169332575715364) (lf 8265096213702441074752) (lf 169332575715364) (lf 169332575715364)) (node (lf 1007709) (lf 101165808386068) (lf 1007709) (lf 1007709)) (lf 3187075)) (node (node (lf 3959660571) (lf 8265042148516679974936) (lf 3959660571) (lf 3959660571)) (node (lf 1614019) (lf 116009886548010) (lf 1614019) (lf 1614019)) (node (lf 1925349) (lf 140748898172970) (lf 1925349) (lf 1925349)) (lf 3522871)))) (node (node (node (node (lf 1106053) (lf 3391821) (lf 1106053) (lf 1106053)) (node (lf 87421577519247) (lf 918821190502694940) (lf 87421577519247) (lf 87421577519247)) (node (lf 8412670172895966150788) (lf 140752454975524) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315693637) (lf 134152767930484) (lf 7315693637) (lf 7315693637))) (node (node (lf 110510650499205) (lf 3539327) (lf 110510650499205) (lf 110510650499205)) (node (lf 92919941079177) (lf 864777994169171998) (lf 92919941079177) (lf 92919941079177)) (node (lf 8117504253868195217548) (lf 1153011673687425032) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 130307900154029) (lf 1153051258119880742) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10671480971) (lf 14228676692) (lf 10671480971) (lf 10671480971)) (node (lf 16040468623) (lf 9371873825534146887724) (lf 16040468623) (lf 16040468623)) (node (lf 9003002018649834406036) (lf 1153014972490792972) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2072701) (lf 1153055657777070142) (lf 2072701) (lf 2072701))) (node (node (lf 116558434312324) (lf 9298167898639304491024) (lf 116558434312324) (lf 116558434312324)) (node (lf 11585104749883086422042) (lf 123158993305676) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1663131) (lf 8707655917696434176020) (lf 1663131) (lf 1663131)) (lf 3408153))) (node (node (node (lf 872488965) (lf 3359067) (lf 872488965) (lf 872488965)) (node (lf 123708011454617) (lf 112155286781980) (lf 123708011454617) (lf 123708011454617)) (node (lf 57729796874249) (lf 122607895969840) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449927719) (lf 828753601907441700) (lf 7449927719) (lf 7449927719))) (node (node (lf 9597722763) (lf 92369915805724) (lf 9597722763) (lf 9597722763)) (node (lf 128105521160329) (lf 112160789856286) (lf 128105521160329) (lf 128105521160329)) (node (lf 8781650092566125297806) (lf 1098979473275912200) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140203773452495) (lf 1153029268155433002) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 44531361882121) (lf 83572547584016) (lf 44531361882121) (lf 44531361882121)) (node (lf 26941055115281) (lf 1008918473160097850) (lf 26941055115281) (lf 26941055115281)) (node (lf 2023635) (lf 1153025967607234572) (lf 2023635) (lf 2023635)) (lf 16980484317)) (node (node (lf 10330573011789929414664) (lf 7526983234382605828120) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 69823216705567) (lf 139653010145376) (lf 69823216705567) (lf 69823216705567)) (node (lf 16980386013) (lf 1153051256911921172) (lf 16980386013) (lf 16980386013)) (lf 3522847))) (node (node (node (lf 13221601413) (lf 3342697) (lf 13221601413) (lf 13221601413)) (node (lf 1351717) (lf 1135017065582231580) (lf 1351717) (lf 1351717)) (node (lf 8560226109437932765320) (lf 1098994320709419076) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 128108608430249) (lf 828760198977306660) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 42334217805837) (lf 13087522846) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055131685) (lf 954855485616898088) (lf 26941055131685) (lf 26941055131685)) (node (lf 123709085573321) (lf 8707529812508821061644) (lf 123709085573321) (lf 123709085573321)) (node (lf 1024117) (lf 140749837828144) (lf 1024117) (lf 1024117))) (node (node (lf 114909770817677) (lf 86871082516496) (lf 114909770817677) (lf 114909770817677)) (node (lf 864788446778294416) (lf 7822320312737077985344) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 729161) (lf 1153014972625010702) (lf 729161) (lf 729161)) (lf 9445881521099197104318)) (node (node (lf 101715631349897) (lf 954846689523875864) (lf 101715631349897) (lf 101715631349897)) (node (lf 17248559295) (lf 140751649472524) (lf 17248559295) (lf 17248559295)) (node (lf 1585320401457348696) (lf 792724804620124198) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3178801))) (node (node (node (lf 1122313) (lf 3506553) (lf 1122313) (lf 1122313)) (node (lf 127004935774343) (lf 17046683676) (lf 127004935774343) (lf 127004935774343)) (node (lf 59928551661581) (lf 828743704423596040) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726091) (lf 1153035864822644772) (lf 15906726091) (lf 15906726091))) (node (node (lf 918828891648401546) (lf 138549404860474) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11611234445) (lf 138549740404776) (lf 11611234445) (lf 11611234445)) (node (lf 1728707) (lf 828752500785184780) (lf 1728707) (lf 1728707)) (node (lf 25233883240) (lf 1153025970157371442) (lf 25233883240) (lf 25233883240))) (node (node (lf 12013707411) (lf 1143993478645497872) (lf 12013707411) (lf 12013707411)) (node (lf 4228276247) (lf 9298167925027583557696) (lf 4228276247) (lf 4228276247)) (node (lf 679963) (lf 140748226986004) (lf 679963) (lf 679963)) (lf 3318163)) (node (node (lf 86871821664394) (lf 112160387203096) (lf 86871821664394) (lf 86871821664394)) (node (lf 46734412161093) (lf 14161477792) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925351) (lf 936845490254381104) (lf 1925351) (lf 1925351)) (lf 3506491)))) (node (node (node (node (lf 1597573) (lf 3457359) (lf 1597573) (lf 1597573)) (node (lf 8191210140627843104918) (lf 1134993975837704220) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13893181639) (lf 950356289807319082) (lf 13893181639) (lf 13893181639)) (node (lf 15906709733) (lf 140750240350270) (lf 15906709733) (lf 15906709733))) (node (node (lf 110511187435657) (lf 13087408144) (lf 110511187435657) (lf 110511187435657)) (node (lf 101716168335497) (lf 10603675678) (lf 101716168335497) (lf 101716168335497)) (node (lf 8707854109071898083468) (lf 8560036922513145774088) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127393965) (lf 7231916403891613597738) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 113810124955783) (lf 1135030264486920288) (lf 113810124955783) (lf 113810124955783)) (node (lf 12819193999) (lf 123156845821996) (lf 12819193999) (lf 12819193999)) (node (lf 778329) (lf 8560081960708442816524) (lf 778329) (lf 778329)) (node (lf 1711436586065690716) (lf 1153055658179723332) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 1677910023) (lf 711652306021744664) (lf 1677910023) (lf 1677910023)) (node (lf 16913006764) (lf 116562057658446) (lf 16913006764) (lf 16913006764)) (node (lf 6510321749) (lf 1153019371074240532) (lf 6510321749) (lf 6510321749)) (lf 3522841))) (node (node (node (lf 1409392645) (lf 3375457) (lf 1409392645) (lf 1409392645)) (node (lf 1008911880453079192) (lf 475164) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 99135754527527676485877768) (lf 140752455073840) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638257863) (lf 6567806592340562624548) (lf 15638257863) (lf 15638257863))) (node (node (lf 10403045515) (lf 107215269134364) (lf 10403045515) (lf 10403045515)) (node (lf 8560118009301034123400) (lf 8265096195010743402526) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 53331750412365) (lf 8707800026287440527368) (lf 53331750412365) (lf 53331750412365)) (node (lf 1990771) (lf 9003074050948594499626) (lf 1990771) (lf 1990771))) (node (node (lf 79724190736521) (lf 79168729743376) (lf 79724190736521) (lf 79724190736521)) (node (lf 1369121227708629008) (lf 13825065018) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 2023623) (lf 1153035863212032012) (lf 2023623) (lf 2023623)) (lf 1720444884831944766)) (node (node (lf 1261056275853246472) (lf 9297870665461944008728) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 140200686117023) (lf 950352988990685192) (lf 140200686117023) (lf 140200686117023)) (node (lf 1135030266232471756) (lf 792723705108496420) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3309861))) (node (node (node (lf 7231862348606289805445) (lf 3309933) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 125905692598437) (lf 13690830876) (lf 125905692598437) (lf 125905692598437)) (node (lf 1663051) (lf 1099008065611399276) (lf 1663051) (lf 1663051)) (node (lf 1049465172316979368) (lf 855785095276511268) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 81000834017453136196747268) (lf 1144001175226966046) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 59926403964965) (lf 1144006672785031208) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912724066449) (lf 765699906978791436) (lf 114912724066449) (lf 114912724066449)) (node (lf 139104664576213) (lf 1153035865627951152) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 114910844559497) (lf 92368640737296) (lf 114910844559497) (lf 114910844559497)) (node (lf 16241811618) (lf 7822338327135587500096) (lf 16241811618) (lf 16241811618)) (node (lf 14564368585) (lf 936849887092932622) (lf 14564368585) (lf 14564368585)) (lf 141304359002305)) (node (node (lf 6789122479188201341064) (lf 1143997876692008984) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 17248559289) (lf 950356288330924052) (lf 17248559289) (lf 17248559289)) (node (lf 8302034753247350751392) (lf 140748629737510) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3391797))) (node (node (node (lf 40134926082057) (lf 3375485) (lf 40134926082057) (lf 40134926082057)) (node (lf 26940786663461) (lf 7527028273677414498334) (lf 26940786663461) (lf 26940786663461)) (node (lf 130306155323595) (lf 747685508200841224) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040943787) (lf 1153055656032239652) (lf 16040943787) (lf 16040943787))) (node (node (lf 43432789811215) (lf 954868685058244672) (lf 43432789811215) (lf 43432789811215)) (node (lf 97318390243469) (lf 11543199788) (lf 97318390243469) (lf 97318390243469)) (node (lf 64327135043605) (lf 6494001588452941152268) (lf 64327135043605) (lf 64327135043605)) (node (lf 206715971502168) (lf 1062953978012991550) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 1220629) (lf 9371810759746200797200) (lf 1220629) (lf 1220629)) (node (lf 170428463366166) (lf 7822338331533634011208) (lf 170428463366166) (lf 170428463366166)) (node (lf 104576584825608356753915930) (lf 828752501322055700) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3178761)) (node (node (lf 1279072873654468620) (lf 9298113859841822457880) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 97926681115943859833552900) (lf 129756533358700) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990891) (lf 140749300826160) (lf 1990891) (lf 1990891)) (lf 3408193)))) (node (node (node (node (lf 1597575) (lf 3424597) (lf 1597575) (lf 1597575)) (node (lf 88521357598865) (lf 954855485616750620) (lf 88521357598865) (lf 88521357598865)) (node (lf 8486430125394151096454) (lf 950373881993625642) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443613413) (lf 1098992669026058320) (lf 16443613413) (lf 16443613413))) (node (node (lf 7379382255801213173892) (lf 734173610880778264) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 97318121808009) (lf 7527136360068471586846) (lf 97318121808009) (lf 97318121808009)) (node (lf 100948774286038799349235726) (lf 7674638242969750470664) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1135037413930401964) (lf 828760199379959850) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 1187857) (lf 17046986878) (lf 1187857) (lf 1187857)) (node (lf 16040386703) (lf 9372080991117006307372) (lf 16040386703) (lf 16040386703)) (node (lf 581655) (lf 828760197366693900) (lf 581655) (lf 581655)) (node (lf 16980599029) (lf 1153055660595642472) (lf 16980599029) (lf 16980599029))) (node (node (lf 188423) (lf 954846689523630104) (lf 188423) (lf 188423)) (node (lf 4362592315) (lf 138552290541646) (lf 4362592315) (lf 4362592315)) (node (lf 6241820749) (lf 1098979474081218580) (lf 6241820749) (lf 6241820749)) (lf 3473693))) (node (node (node (lf 4630683653) (lf 3514795) (lf 4630683653) (lf 4630683653)) (node (lf 303139) (lf 918839882200645660) (lf 303139) (lf 303139)) (node (lf 128106595147913) (lf 1062965522482430002) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577781927) (lf 9002776810074652622884) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624500363) (lf 1335324) (lf 13624500363) (lf 13624500363)) (node (lf 10994736881380184383522) (lf 123155906297886) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 53331750412305) (lf 1153051256106614792) (lf 53331750412305) (lf 53331750412305)) (node (lf 16846332147) (lf 8707664940288851722288) (lf 16846332147) (lf 16846332147))) (node (node (lf 97316511015049) (lf 9663905808) (lf 97316511015049) (lf 97316511015049)) (node (lf 11879686289) (lf 1135023662652096570) (lf 11879686289) (lf 11879686289)) (node (lf 1777753) (lf 1153055654421626892) (lf 1777753) (lf 1777753)) (lf 141304358953199)) (node (node (lf 88520954929289) (lf 8264898033328603856920) (lf 88520954929289) (lf 88520954929289)) (node (lf 175926223028272) (lf 950340894631034892) (lf 175926223028272) (lf 175926223028272)) (node (lf 778271) (lf 882795697656070180) (lf 778271) (lf 778271)) (lf 3227943))) (node (node (node (lf 9597689991) (lf 3482023) (lf 9597689991) (lf 9597689991)) (node (lf 1026915284316102818) (lf 1135020364117164060) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 13758980235) (lf 6124949611188743929864) (lf 13758980235) (lf 13758980235)) (node (lf 1925227) (lf 1062950678135930916) (lf 1925227) (lf 1925227))) (node (node (lf 112711552835723) (lf 11275624488) (lf 112711552835723) (lf 112711552835723)) (node (lf 59926672416781) (lf 7822320299542938452008) (lf 59926672416781) (lf 59926672416781)) (node (lf 8265082710607389065360) (lf 936836692819181580) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 138554908754132) (lf 1153051258790969392) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 7674638247921714299016) (lf 94567664025616) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 7852154917) (lf 7822347334334842257472) (lf 7852154917) (lf 7852154917)) (node (lf 14564270233) (lf 738678309751390228) (lf 14564270233) (lf 14564270233)) (lf 141304291885248)) (node (node (lf 7969822190145161576584) (lf 8265006119719660945432) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 106115288670369) (lf 140751649538068) (lf 106115288670369) (lf 106115288670369)) (node (lf 843877) (lf 882798996190953514) (lf 843877) (lf 843877)) (lf 3359031))) (node (node (node (lf 84122371432583) (lf 3473789) (lf 84122371432583) (lf 84122371432583)) (node (lf 57727649128487) (lf 9297915704756752678942) (lf 57727649128487) (lf 57727649128487)) (node (lf 130306155323589) (lf 936836692550746120) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941613) (lf 1153018272770555942) (lf 1941613) (lf 1941613))) (node (node (lf 9731956875) (lf 12886237248) (lf 9731956875) (lf 9731956875)) (node (lf 15906218149) (lf 7527172396562072010796) (lf 15906218149) (lf 15906218149)) (node (lf 102762974708232082422267924) (lf 1153012773467504652) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8523833403) (lf 1044949475108126800) (lf 8523833403) (lf 8523833403))) (node (node (lf 5704491029) (lf 8265060158517142978576) (lf 5704491029) (lf 5704491029)) (node (lf 12886417560) (lf 123158724870216) (lf 12886417560) (lf 12886417560)) (node (lf 2056413) (lf 828753600833699860) (lf 2056413) (lf 2056413)) (lf 3195149)) (node (node (lf 10551960965571011592206) (lf 9371954879332323426328) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 117111478853765) (lf 17181696160) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990819) (lf 1044932980823097394) (lf 1990819) (lf 1990819)) (lf 3547567))))) (node (node (node (node (node (lf 90119) (lf 3342661) (lf 90119) (lf 90119)) (node (lf 105014166282395) (lf 86865311154204) (lf 105014166282395) (lf 105014166282395)) (node (lf 7822338331541218279556) (lf 116010826104868) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047258181) (lf 114361558630480) (lf 7047258181) (lf 7047258181))) (node (node (lf 110512261111943) (lf 3408255) (lf 110512261111943) (lf 110512261111943)) (node (lf 57727649128457) (lf 94568603549726) (lf 57727649128457) (lf 57727649128457)) (node (lf 130305886822541) (lf 828752500516749320) (lf 130305886822541) (lf 130305886822541)) (node (lf 110016824868412175078228012) (lf 1062950678270148646) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 10671497359) (lf 13423370312) (lf 10671497359) (lf 10671497359)) (node (lf 16040468651) (lf 9298077842039919706156) (lf 16040468651) (lf 16040468651)) (node (lf 134704470204565) (lf 7231889365801174908940) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114816755) (lf 140753327554668) (lf 17114816755) (lf 17114816755))) (node (node (lf 116558434312338) (lf 9298086833846011674640) (lf 116558434312338) (lf 116558434312338)) (node (lf 11585104751532957909034) (lf 9298086866831360507980) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 2056403) (lf 1153014973027663892) (lf 2056403) (lf 2056403)) (lf 3326223))) (node (node (node (lf 1597587) (lf 3424599) (lf 1597587) (lf 1597587)) (node (lf 123708011454623) (lf 94561892663324) (lf 123708011454623) (lf 123708011454623)) (node (lf 57729796874309) (lf 140752455024682) (lf 57729796874309) (lf 57729796874309)) (node (lf 15369543845) (lf 140753461575790) (lf 15369543845) (lf 15369543845))) (node (node (lf 1006739467) (lf 1008895936929988632) (lf 1006739467) (lf 1006739467)) (node (lf 101716705222793) (lf 8265042151815214858270) (lf 101716705222793) (lf 101716705222793)) (node (lf 131405532717199) (lf 1153019370268934152) (lf 131405532717199) (lf 131405532717199)) (node (lf 1648378493627318350) (lf 140749837778986) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 44531361898505) (lf 7084234350616960499728) (lf 44531361898505) (lf 44531361898505)) (node (lf 1071961176731336846) (lf 1144019866924613690) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 2023641) (lf 1062950676525318156) (lf 2023641) (lf 2023641)) (lf 17249050845)) (node (node (lf 10671546503) (lf 6198817661073102192664) (lf 10671546503) (lf 10671546503)) (node (lf 69823350956063) (lf 138552693194836) (lf 69823350956063) (lf 69823350956063)) (node (lf 8389369885) (lf 1153029266679037972) (lf 8389369885) (lf 8389369885)) (lf 3440927))) (node (node (node (lf 13221568645) (lf 3342691) (lf 13221568645) (lf 13221568645)) (node (lf 1368227) (lf 1144019866924613660) (lf 1368227) (lf 1368227)) (node (lf 128107668971721) (lf 17181597880) (lf 128107668971721) (lf 128107668971721)) (node (lf 7047258185) (lf 8707655926492527198244) (lf 7047258185) (lf 7047258185))) (node (node (lf 24740957921293) (lf 864780749256523806) (lf 24740957921293) (lf 24740957921293)) (node (lf 129204227498123) (lf 9372080983420424912926) (lf 129204227498123) (lf 129204227498123)) (node (lf 114912858317001) (lf 6272559594774731063308) (lf 114912858317001) (lf 114912858317001)) (node (lf 2007157) (lf 1044936280431722544) (lf 2007157) (lf 2007157))) (node (node (lf 97316510998665) (lf 711647909854298128) (lf 97316510998665) (lf 97316510998665)) (node (lf 97318390276241) (lf 16912449594) (lf 97318390276241) (lf 97318390276241)) (node (lf 6510288969) (lf 140748226936846) (lf 6510288969) (lf 6510288969)) (lf 140204310388927)) (node (node (lf 101715094446217) (lf 864774695634288664) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953575609) (lf 950357387305697292) (lf 12953575609) (lf 12953575609)) (node (lf 1843297) (lf 1098968479770247204) (lf 1843297) (lf 1843297)) (lf 3309867))) (node (node (node (lf 11208417415) (lf 3424633) (lf 11208417415) (lf 11208417415)) (node (lf 10847144904496058220550) (lf 1135030259721961500) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 59928820162629) (lf 720654014831771656) (lf 59928820162629) (lf 59928820162629)) (node (lf 7181262891) (lf 7674728330355460833316) (lf 7181262891) (lf 7181262891))) (node (node (lf 774698310208405636) (lf 123158389325882) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11611234469) (lf 123156577386536) (lf 11611234469) (lf 11611234469)) (node (lf 696403) (lf 6272631652368769122316) (lf 696403) (lf 696403)) (node (lf 17114783975) (lf 1062950679075455026) (lf 17114783975) (lf 17114783975))) (node (node (lf 3422724115) (lf 1008885487811117072) (lf 3422724115) (lf 3422724115)) (node (lf 169332575715348) (lf 116561118134336) (lf 169332575715348) (lf 169332575715348)) (node (lf 761883) (lf 936836693356052500) (lf 761883) (lf 761883)) (lf 3219847)) (node (node (lf 3959676955) (lf 109961363914776) (lf 3959676955) (lf 3959676955)) (node (lf 1630403) (lf 122606956314666) (lf 1630403) (lf 1630403)) (node (lf 1990885) (lf 801737501433020464) (lf 1990885) (lf 1990885)) (lf 3359035)))) (node (node (node (node (lf 1138821) (lf 3457357) (lf 1138821) (lf 1138821)) (node (lf 105014032031895) (lf 954849988058529820) (lf 105014032031895) (lf 105014032031895)) (node (lf 1630279) (lf 950352991003951142) (lf 1630279) (lf 1630279)) (node (lf 7315693605) (lf 17181376672) (lf 7315693605) (lf 7315693605))) (node (node (lf 92919001325701) (lf 878285499884830736) (lf 92919001325701) (lf 92919001325701)) (node (lf 128104447402149) (lf 918821190502924318) (lf 128104447402149) (lf 128104447402149)) (node (lf 8707800064226900869260) (lf 6494001586253917896712) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104127590605) (lf 1153055656166457382) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 113810124955787) (lf 1135023667417153620) (lf 113810124955787) (lf 113810124955787)) (node (lf 12819194023) (lf 116559775957036) (lf 12819194023) (lf 12819194023)) (node (lf 9002984002601856041108) (lf 828759097855049740) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 14020088513050675347548) (lf 8707800059272789360708) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1237015) (lf 9371954874934276915216) (lf 1237015) (lf 1237015)) (node (lf 16980123821) (lf 9298167931624653324364) (lf 16980123821) (lf 16980123821)) (node (lf 2056347) (lf 1153018271562596372) (lf 2056347) (lf 2056347)) (lf 3424537))) (node (node (node (lf 1409359877) (lf 3391835) (lf 1409359877) (lf 1409359877)) (node (lf 123708011454609) (lf 113254932627484) (lf 123708011454609) (lf 123708011454609)) (node (lf 99135754527527676485877828) (lf 950367285326413872) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 6912794663) (lf 8560036937906308562980) (lf 6912794663) (lf 6912794663))) (node (node (lf 10403029131) (lf 10939219996) (lf 10403029131) (lf 10403029131)) (node (lf 6789194545579406164104) (lf 9298077834343338311710) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8781650092016033906830) (lf 140749837500424) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17114718439) (lf 1153035865225297962) (lf 17114718439) (lf 17114718439))) (node (node (lf 44533509398541) (lf 9371630615761105649680) (lf 44533509398541) (lf 44533509398541)) (node (lf 35737416605713) (lf 13690830906) (lf 35737416605713) (lf 35737416605713)) (node (lf 1728663) (lf 7674728317161321299980) (lf 1728663) (lf 1728663)) (lf 9445872513900345131228)) (node (node (lf 1261056275853262868) (lf 7822131139562495524888) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 8523341855) (lf 139654889193596) (lf 8523341855) (lf 8523341855)) (node (lf 14832804045) (lf 1153055654958497812) (lf 14832804045) (lf 14832804045)) (lf 3178789))) (node (node (node (lf 11074183301) (lf 3178861) (lf 11074183301) (lf 11074183301)) (node (lf 3020234789) (lf 1144024264971190300) (lf 3020234789) (lf 3020234789)) (node (lf 8560262138234951729288) (lf 140750642372676) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 128108474212521) (lf 8707664933691781955620) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 80999653353768227677749252) (lf 1134996726899245086) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941055131661) (lf 1008898681950650408) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912858284177) (lf 1153002877862707212) (lf 114912858284177) (lf 114912858284177)) (node (lf 958565) (lf 1153025970023153712) (lf 958565) (lf 958565))) (node (node (lf 114910844559501) (lf 9297870661063897497616) (lf 114910844559501) (lf 114910844559501)) (node (lf 483379) (lf 109964048269376) (lf 483379) (lf 483379)) (node (lf 5973286937) (lf 1153018271159943182) (lf 5973286937) (lf 5973286937)) (lf 9445881518900173848766)) (node (node (lf 119307817394313) (lf 1008889885857628184) (lf 119307817394313) (lf 119307817394313)) (node (lf 141300197744825) (lf 140752454778892) (lf 141300197744825) (lf 141300197744825)) (node (lf 1585320401457348688) (lf 801732003874881574) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3211569))) (node (node (node (lf 22541666230281) (lf 3539321) (lf 22541666230281) (lf 22541666230281)) (node (lf 15503515783) (lf 1144052852273938460) (lf 15503515783) (lf 15503515783)) (node (lf 100344237589254090412032012) (lf 7674512142180183867400) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906726059) (lf 1153049058962374692) (lf 15906726059) (lf 15906726059))) (node (node (lf 918828891447050372) (lf 900825489529700416) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 15906218155) (lf 139649252048936) (lf 15906218155) (lf 15906218155)) (node (lf 1990867) (lf 7010501415318493364236) (lf 1990867) (lf 1990867)) (node (lf 25233883224) (lf 1153035865762168882) (lf 25233883224) (lf 25233883224))) (node (node (lf 12013723795) (lf 7527136352371890192400) (lf 12013723795) (lf 12013723795)) (node (lf 170428463464486) (lf 9371954901322555981888) (lf 170428463464486) (lf 170428463464486)) (node (lf 1007691) (lf 6272631656766815633428) (lf 1007691) (lf 1007691)) (lf 3326211)) (node (node (lf 1279038238836817932) (lf 9298077831044803428376) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 97926681115943860034904130) (lf 107762877620292) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1990887) (lf 1044931881311469616) (lf 1990887) (lf 1990887)) (lf 3522875)))) (node (node (node (node (lf 1138823) (lf 3539279) (lf 1138823) (lf 1138823)) (node (lf 8191210140627843104910) (lf 1144001175226662940) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 15503794375) (lf 950357389318963242) (lf 15503794375) (lf 15503794375)) (node (lf 16443580645) (lf 1062957274937262148) (lf 16443580645) (lf 16443580645))) (node (node (lf 110512261177481) (lf 1135014318145765392) (lf 110512261177481) (lf 110512261177481)) (node (lf 128105521160359) (lf 1134993975837933598) (lf 128105521160359) (lf 128105521160359)) (node (lf 1695823) (lf 1153012773199069192) (lf 1695823) (lf 1695823)) (node (lf 1135037413930598604) (lf 8707655929791062081578) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 13892706439) (lf 1144037461594194016) (lf 13892706439) (lf 13892706439)) (node (lf 16040583339) (lf 9371954890327439704108) (lf 16040583339) (lf 16040583339)) (node (lf 729159) (lf 8707655913298387664908) (lf 729159) (lf 729159)) (node (lf 14020088513050675347548) (lf 1153051260938453072) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 204823) (lf 83566776254488) (lf 204823) (lf 204823)) (node (lf 2064556) (lf 9298113889528636407886) (lf 2064556) (lf 2064556)) (node (lf 6510321741) (lf 882806691967041556) (lf 6510321741) (lf 6510321741)) (lf 3375389))) (node (node (node (lf 2483134469) (lf 3408225) (lf 2483134469) (lf 2483134469)) (node (lf 1008911880453079184) (lf 138546787074076) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 128106595147973) (lf 116010826219570) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257831) (lf 828755800930730020) (lf 15638257831) (lf 15638257831))) (node (node (lf 11476787339) (lf 123151745048604) (lf 11476787339) (lf 11476787339)) (node (lf 8560118009301034107016) (lf 116558836432926) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 44535523155985) (lf 8781587002582412951560) (lf 44535523155985) (lf 44535523155985)) (node (lf 7852679219) (lf 1153051258388316202) (lf 7852679219) (lf 7852679219))) (node (node (lf 88520417992845) (lf 864770297587531792) (lf 88520417992845) (lf 88520417992845)) (node (lf 1369129474381414416) (lf 1135020364117164090) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 1630359) (lf 1153049057351761932) (lf 1630359) (lf 1630359)) (lf 14093884496544365527102)) (node (node (lf 88520954929301) (lf 9371657641756916432920) (lf 88520954929301) (lf 88520954929301)) (node (lf 17114325151) (lf 1004399483054063624) (lf 17114325151) (lf 17114325151)) (node (lf 794719) (lf 801730904363253796) (lf 794719) (lf 794719)) (lf 3326245))) (node (node (node (lf 1006706695) (lf 3342701) (lf 1006706695) (lf 1006706695)) (node (lf 125905424130181) (lf 1135019264605519900) (lf 125905424130181) (lf 125905424130181)) (node (lf 5302231115) (lf 140753864646772) (lf 5302231115) (lf 5302231115)) (node (lf 1049465172316979368) (lf 882806693040783396) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 81000834017453136398098436) (lf 1144021518340046878) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 59926403964941) (lf 7822284270745919422504) (lf 59926403964941) (lf 59926403964941)) (node (lf 123709085556881) (lf 792721504743063564) (lf 123709085556881) (lf 123709085556881)) (node (lf 139104664461525) (lf 9003056039848619868208) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 114910844690577) (lf 774698304637599760) (lf 114910844690577) (lf 114910844690577)) (node (lf 133052920774802) (lf 112163071557696) (lf 133052920774802) (lf 133052920774802)) (node (lf 14564368537) (lf 1098979473678565390) (lf 14564368537) (lf 14564368537)) (lf 141304358772929)) (node (node (lf 7969714099905612644488) (lf 7379562404179991855128) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12953460897) (lf 950367283447365652) (lf 12953460897) (lf 12953460897)) (node (lf 9445746397716005191840) (lf 792727003643379754) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3424565))) (node (node (node (lf 79791760605864921497911300) (lf 3391869) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 22542605918217) (lf 7822176178857304195102) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912724082829) (lf 765699906710355976) (lf 114912724082829) (lf 114912724082829)) (node (lf 16846250155) (lf 828755801064947750) (lf 16846250155) (lf 16846250155))) (node (node (lf 9961376916589078724614) (lf 1008911880586788928) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 130304007577765) (lf 1135001672419328044) (lf 130304007577765) (lf 130304007577765)) (node (lf 102762974726248130400632900) (lf 828753600296828940) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2056315) (lf 140750240546878) (lf 2056315) (lf 2056315))) (node (node (lf 1946361877) (lf 7822320286348798918672) (lf 1946361877) (lf 1946361877)) (node (lf 106115288604825) (lf 112163608428616) (lf 106115288604825) (lf 106115288604825)) (node (lf 1827037) (lf 8707601874500905631764) (lf 1827037) (lf 1827037)) (lf 3293449)) (node (node (lf 10478164980977407000588) (lf 9371900836136794882072) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 117111747322053) (lf 129757338665068) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925315) (lf 101167016443954) (lf 1925315) (lf 1925315)) (lf 3440961)))) (node (node (node (node (lf 1204363) (lf 3490133) (lf 1204363) (lf 1204363)) (node (lf 106113677910169) (lf 1008898681950502940) (lf 106113677910169) (lf 106113677910169)) (node (lf 1646665) (lf 1044951123436044330) (lf 1646665) (lf 1646665)) (node (lf 15906676933) (lf 140751448309840) (lf 15906676933) (lf 15906676933))) (node (node (lf 7379454313395251101828) (lf 878288798956634136) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128104984289445) (lf 7822284265248361283614) (lf 128104984289445) (lf 128104984289445)) (node (lf 100949364644900102929465358) (lf 8560081958509419560968) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9298226494919463764140) (lf 8707664936990316838954) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 9346855575561) (lf 17047249022) (lf 9346855575561) (lf 9346855575561)) (node (lf 855780697633505422) (lf 918839882200645690) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 12617996333166321254422) (lf 8707664920497642422284) (lf 12617996333166321254422) (lf 12617996333166321254422)) (node (lf 16980599021) (lf 1153052362329145452) (lf 16980599021) (lf 16980599021))) (node (node (lf 10268893331) (lf 1008889885857382424) (lf 10268893331) (lf 10268893331)) (node (lf 35738356244511) (lf 139651802185806) (lf 35738356244511) (lf 35738356244511)) (node (lf 8389369941) (lf 140749837598740) (lf 8389369941) (lf 8389369941)) (lf 3490077))) (node (node (node (lf 4630814725) (lf 3539297) (lf 4630814725) (lf 4630814725)) (node (lf 319523) (lf 927847081589604380) (lf 319523) (lf 319523)) (node (lf 128107132035269) (lf 127558315606120) (lf 128107132035269) (lf 128107132035269)) (node (lf 15503777959) (lf 1153014974101405732) (lf 15503777959) (lf 15503777959))) (node (node (lf 7453250302387237781643) (lf 1597468) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 10994736873683535806474) (lf 9298167906335885885470) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 53331750395977) (lf 1153055654153191432) (lf 53331750395977) (lf 53331750395977)) (node (lf 16443662515) (lf 9002812845468741419056) (lf 16443662515) (lf 16443662515))) (node (node (lf 114908697059465) (lf 1134986279256293392) (lf 114908697059465) (lf 114908697059465)) (node (lf 12953460905) (lf 1144030862041055290) (lf 12953460905) (lf 12953460905)) (node (lf 6510288981) (lf 1153002877996924942) (lf 6510288981) (lf 6510288981)) (lf 141304358953151)) (node (node (lf 101715094462601) (lf 92369177608216) (lf 101715094462601) (lf 101715094462601)) (node (lf 175926223028272) (lf 87970326142988) (lf 175926223028272) (lf 175926223028272)) (node (lf 1843423) (lf 936838893184614436) (lf 1843423) (lf 1843423)) (lf 3326247))) (node (node (node (lf 10134560903) (lf 3359091) (lf 10134560903) (lf 10134560903)) (node (lf 8412490009117514285188) (lf 1008922871206674460) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15772278987) (lf 6493884492663606050824) (lf 15772278987) (lf 15772278987)) (node (lf 7449976939) (lf 1071957877390688292) (lf 7449976939) (lf 7449976939))) (node (node (lf 95117487743109) (lf 94568939208748) (lf 95117487743109) (lf 95117487743109)) (node (lf 59926403915789) (lf 7822338313941447966760) (lf 59926403915789) (lf 59926403915789)) (node (lf 941365585509941392) (lf 1044923083876270092) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 134706416615636) (lf 1153055656837546032) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 7674638256168252850316) (lf 9297933711458680799248) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 7852154901) (lf 8265069192104676802624) (lf 7852154901) (lf 7852154901)) (node (lf 778333) (lf 765699907515662356) (lf 778333) (lf 778333)) (lf 141304291655872)) (node (node (lf 7969822190145161560200) (lf 105563317338136) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 141300197695665) (lf 116009483894820) (lf 141300197695665) (lf 141300197695665)) (node (lf 876647) (lf 1044928582776586282) (lf 876647) (lf 876647)) (lf 3408183))) (node (node (node (lf 92918464454791) (lf 3506557) (lf 92918464454791) (lf 92918464454791)) (node (lf 57727112241161) (lf 9371702681051725103134) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912724033677) (lf 1044923083607834632) (lf 114912724033677) (lf 114912724033677)) (node (lf 68726792233005) (lf 828760199111524390) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 113809185431691) (lf 12885450816) (lf 113809185431691) (lf 113809185431691)) (node (lf 130303739076749) (lf 7822320301741961707564) (lf 130303739076749) (lf 130303739076749)) (node (lf 134704738771141) (lf 6494019602851450667020) (lf 134704738771141) (lf 134704738771141)) (node (lf 8255266875) (lf 1098992670636671056) (lf 8255266875) (lf 8255266875))) (node (node (lf 117108257235091) (lf 112159850332176) (lf 117108257235091) (lf 117108257235091)) (node (lf 12416516248) (lf 9298167929425630068808) (lf 12416516248) (lf 12416516248)) (node (lf 1810587) (lf 6494019607249497178132) (lf 1810587) (lf 1810587)) (lf 3244301)) (node (node (lf 10551960982613777399830) (lf 138548666662936) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 125908377247941) (lf 1004393987374891044) (lf 125908377247941) (lf 125908377247941)) (node (lf 8929278100447367282850) (lf 1098976176351641650) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3178821))))) (node (node (node (node (node (lf 548871) (lf 3424585) (lf 548871) (lf 548871)) (node (lf 88521357582479) (lf 864777994168942620) (lf 88521357582479) (lf 88521357582479)) (node (lf 8412634141899923931268) (lf 122607895871524) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047258149) (lf 127555698163816) (lf 7047258149) (lf 7047258149))) (node (node (lf 84122371432581) (lf 3441023) (lf 84122371432581) (lf 84122371432581)) (node (lf 97318121824421) (lf 9297933719155262193694) (lf 97318121824421) (lf 97318121824421)) (node (lf 130306960629901) (lf 7674584199774221926408) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104127639757) (lf 1098979475289178150) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 113810124972175) (lf 13691805772) (lf 113810124972175) (lf 113810124972175)) (node (lf 11879637135) (lf 9371864818334892130348) (lf 11879637135) (lf 11879637135)) (node (lf 9003002018649834406084) (lf 8707628891700623392780) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17114816747) (lf 140753864425588) (lf 17114816747) (lf 17114816747))) (node (node (lf 954846693886673028) (lf 116557896908816) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11585104751532957909018) (lf 8265096220299510841420) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1728667) (lf 6567833605142233874452) (lf 1728667) (lf 1728667)) (lf 3522833))) (node (node (node (lf 7158066364012550996100) (lf 3490135) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 106113677861009) (lf 11543085084) (lf 106113677861009) (lf 106113677861009)) (node (lf 44535120437257) (lf 950357389721616432) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449944167) (lf 140753864228980) (lf 7449944167) (lf 7449944167))) (node (node (lf 2885787659) (lf 10939990040) (lf 2885787659) (lf 2885787659)) (node (lf 128105521225897) (lf 109961766567966) (lf 128105521225897) (lf 128105521225897)) (node (lf 8781650092566125297862) (lf 936849886690279432) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203773485263) (lf 1153025969620500522) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 44533509398543) (lf 7526956208386795044880) (lf 44533509398543) (lf 44533509398543)) (node (lf 1071961176328683662) (lf 13422362682) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 1777815) (lf 1098979473544347660) (lf 1777815) (lf 1777815)) (lf 16980549869)) (node (node (lf 1253401) (lf 711652307900809240) (lf 1253401) (lf 1253401)) (node (lf 4228341791) (lf 139652204838996) (lf 4228341791) (lf 4228341791)) (node (lf 15101305045) (lf 8560226080294565445652) (lf 15101305045) (lf 15101305045)) (lf 3473695))) (node (node (node (lf 10000375941) (lf 3211625) (lf 10000375941) (lf 10000375941)) (node (lf 1400995) (lf 954873077803057180) (lf 1400995) (lf 1400995)) (node (lf 8560262142083443769540) (lf 17181696184) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7047028777) (lf 9002803831672416895012) (lf 7047028777) (lf 7047028777))) (node (node (lf 42333143965709) (lf 1008913529518686238) (lf 42333143965709) (lf 42333143965709)) (node (lf 1053936882281627786) (lf 94569274638376) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 123709085573325) (lf 6493920523659648335884) (lf 123709085573325) (lf 123709085573325)) (node (lf 958579) (lf 1062950678941237296) (lf 958579) (lf 958579))) (node (node (lf 114908697043081) (lf 7084261372214724771856) (lf 114908697043081) (lf 114908697043081)) (node (lf 106114751766673) (lf 17046683706) (lf 106114751766673) (lf 106114751766673)) (node (lf 794713) (lf 828752500919402510) (lf 794713) (lf 794713)) (lf 9445881521099734106334)) (node (node (lf 119307280490633) (lf 900803493190123544) (lf 119307280490633) (lf 119307280490633)) (node (lf 12953575601) (lf 116010825908236) (lf 12953575601) (lf 12953575601)) (node (lf 12986944728738600517712) (lf 140748495519780) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3326251))) (node (node (node (lf 13356032135) (lf 3449251) (lf 13356032135) (lf 13356032135)) (node (lf 11342766215) (lf 1144037459110920220) (lf 11342766215) (lf 11342766215)) (node (lf 44535388872717) (lf 7674485120582419595272) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040960235) (lf 1153029267752779812) (lf 16040960235) (lf 16040960235))) (node (node (lf 918813498284261508) (lf 1335354) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 95119232770189) (lf 9298167911833444024360) (lf 95119232770189) (lf 95119232770189)) (node (lf 942163) (lf 6493992581253686394892) (lf 942163) (lf 942163)) (node (lf 139654554599654) (lf 1098979476094484530) (lf 139654554599654) (lf 139654554599654))) (node (node (lf 10134659219) (lf 9664151568) (lf 10134659219) (lf 10134659219)) (node (lf 169332575600660) (lf 9371900858127027437632) (lf 169332575600660) (lf 169332575600660)) (node (lf 680011) (lf 1062937482922655764) (lf 680011) (lf 680011)) (lf 3252619)) (node (node (lf 10671579283) (lf 9371846792941266337816) (lf 10671579283) (lf 10671579283)) (node (lf 1663171) (lf 122607358967856) (lf 1663171) (lf 1663171)) (node (lf 1876163) (lf 101166882226224) (lf 1876163) (lf 1876163)) (lf 3391803)))) (node (node (node (node (lf 1204357) (lf 3359055) (lf 1204357) (lf 1204357)) (node (lf 105014032031887) (lf 1008893184392282140) (lf 105014032031887) (lf 105014032031887)) (node (lf 5302198343) (lf 1004399485067329574) (lf 5302198343) (lf 5302198343)) (node (lf 7852564549) (lf 936853186835775550) (lf 7852564549) (lf 7852564549))) (node (node (lf 110511187370117) (lf 918841536031588368) (lf 110511187370117) (lf 110511187370117)) (node (lf 101716705222823) (lf 954849988058759198) (lf 101716705222823) (lf 101716705222823)) (node (lf 8707854109071898132620) (lf 828753600028393480) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127590573) (lf 828759099868315690) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 13892706443) (lf 15033720928) (lf 13892706443) (lf 13892706443)) (node (lf 11476983951) (lf 9298113870836938735660) (lf 11476983951) (lf 11476983951)) (node (lf 9003002017000365523092) (lf 7010555458514021908492) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1711436586065756268) (lf 1153035866970128452) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1677910035) (lf 138548129792016) (lf 1677910035) (lf 1677910035)) (node (lf 1573036) (lf 138552156323916) (lf 1573036) (lf 1573036)) (node (lf 9224371956932425629850) (lf 828760197903564820) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3473689))) (node (node (node (lf 2483101701) (lf 3490139) (lf 2483101701) (lf 2483101701)) (node (lf 864779649745617040) (lf 116553870163996) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 99135164195684672269221896) (lf 1098994319367241776) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040927463) (lf 1153012775078117412) (lf 16040927463) (lf 16040927463))) (node (node (lf 11476770955) (lf 13086703644) (lf 11476770955) (lf 11476770955)) (node (lf 8560118009301034123428) (lf 113260301500446) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1712209) (lf 7674728314962298044424) (lf 1712209) (lf 1712209)) (node (lf 17114718415) (lf 9003056036550084984874) (lf 17114718415) (lf 17114718415))) (node (node (lf 44533509398537) (lf 711647907975233552) (lf 44533509398537) (lf 44533509398537)) (node (lf 11215908654132547092496) (lf 1135019264605519930) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1827015) (lf 1153029266142167052) (lf 1827015) (lf 1827015)) (lf 2089087)) (node (node (lf 10330573011789929414664) (lf 8264852997332330070040) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12953575583) (lf 1004392885984198664) (lf 12953575583) (lf 12953575583)) (node (lf 16980353237) (lf 747687708834709540) (lf 16980353237) (lf 16980353237)) (lf 3195173))) (node (node (node (lf 13221666949) (lf 3195245) (lf 13221666949) (lf 13221666949)) (node (lf 88255274378863047984037892) (lf 954875276826345500) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8560262142083443769480) (lf 140751649931332) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 128108541542600) (lf 9002812838871671652388) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 81000834017446539126980612) (lf 1135014319085289502) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 59926672416811) (lf 11274764328) (lf 59926672416811) (lf 59926672416811)) (node (lf 123709085573265) (lf 738678309214519308) (lf 123709085573265) (lf 123709085573265)) (node (lf 958549) (lf 8707746005082144538672) (lf 958549) (lf 958549))) (node (node (lf 97317584773257) (lf 7822176171160722800656) (lf 97317584773257) (lf 97317584773257)) (node (lf 942131) (lf 9371846814931498893376) (lf 942131) (lf 942131)) (node (lf 729113) (lf 828760197500911630) (lf 729113) (lf 729113)) (lf 9408965512754617893054)) (node (node (lf 119309428072601) (lf 10201022488) (lf 119309428072601) (lf 119309428072601)) (node (lf 12953526449) (lf 116009215361044) (lf 12953526449) (lf 12953526449)) (node (lf 1585320401457315920) (lf 101166211137574) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3309873))) (node (node (node (lf 40133852274697) (lf 3187075) (lf 40133852274697) (lf 40133852274697)) (node (lf 1035920284480454790) (lf 756691602709479454) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 100344827939107644646129676) (lf 1153002877594271752) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16846282987) (lf 9003074047650059616292) (lf 16846282987) (lf 16846282987))) (node (node (lf 918828891648401540) (lf 918839888039215168) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 130303739125901) (lf 918828887084318764) (lf 130303739125901) (lf 130303739125901)) (node (lf 1728659) (lf 8707601870102859120652) (lf 1728659) (lf 1728659)) (node (lf 206715971502168) (lf 1153051258925187122) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 12013756563) (lf 8265006115321614434320) (lf 12013756563) (lf 12013756563)) (node (lf 170428463464470) (lf 138551351017536) (lf 170428463464470) (lf 170428463464470)) (node (lf 614427) (lf 6493992585651732906004) (lf 614427) (lf 614427)) (lf 3350935)) (node (node (lf 10478164980977407000588) (lf 9371864807339775852568) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 97926681079912863791333380) (lf 116011631378500) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892547) (lf 1062946279820984368) (lf 1892547) (lf 1892547)) (lf 3350935)))) (node (node (node (node (lf 1204359) (lf 3375445) (lf 1204359) (lf 1204359)) (node (lf 8191210140627843072142) (lf 92362869375004) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 13490512007) (lf 116010826154026) (lf 13490512007) (lf 13490512007)) (node (lf 15638241477) (lf 140750643003460) (lf 15638241477) (lf 15638241477))) (node (node (lf 110512261243017) (lf 1144003925214478352) (lf 110512261243017) (lf 110512261243017)) (node (lf 128104447402121) (lf 1144001175226892318) (lf 128104447402121) (lf 128104447402121)) (node (lf 61028331806735) (lf 7674611221371986198536) (lf 61028331806735) (lf 61028331806735)) (node (lf 1135037413930598572) (lf 9002803834970951778346) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 13892837519) (lf 1144037463741677664) (lf 13892837519) (lf 13892837519)) (node (lf 16040419471) (lf 138550008840236) (lf 16040419471) (lf 16040419471)) (node (lf 729111) (lf 9002803818478277361676) (lf 729111) (lf 729111)) (node (lf 1711436585663037532) (lf 9003074085033454960744) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 188435) (lf 864774695634042904) (lf 188435) (lf 188435)) (node (lf 16913006764) (lf 123159127523406) (lf 16913006764) (lf 16913006764)) (node (lf 8389402717) (lf 936849887495585812) (lf 8389402717) (lf 8389402717)) (lf 3391773))) (node (node (node (lf 4630618117) (lf 3440993) (lf 4630618117) (lf 4630618117)) (node (lf 8265006124671624741008) (lf 139646432919580) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 110514274869385) (lf 122607895986226) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911047) (lf 7010528450110397169700) (lf 16040911047) (lf 16040911047))) (node (node (lf 13624270987) (lf 123156241842204) (lf 13624270987) (lf 13624270987)) (node (lf 1400875) (lf 9298113863140357341214) (lf 1400875) (lf 1400875)) (node (lf 53331750412361) (lf 9002947931467330224136) (lf 53331750412361) (lf 53331750412361)) (node (lf 13651140117478999998514) (lf 1153055656434892842) (lf 13651140117478999998514) (lf 13651140117478999998514))) (node (node (lf 97316511015053) (lf 918813493921284112) (lf 97316511015053) (lf 97316511015053)) (node (lf 11879686313) (lf 1008922871206674490) (lf 11879686313) (lf 11879686313)) (node (lf 2023575) (lf 9003074034455920082956) (lf 2023575) (lf 2023575)) (lf 141304358985975)) (node (node (lf 84122774184073) (lf 756688304174596120) (lf 84122774184073) (lf 84122774184073)) (node (lf 139650863194270) (lf 1098994316682887176) (lf 139650863194270) (lf 139650863194270)) (node (lf 778319) (lf 101166076919844) (lf 778319) (lf 778319)) (lf 3162407))) (node (node (node (lf 2617319431) (lf 3162479) (lf 2617319431) (lf 2617319431)) (node (lf 125905692565637) (lf 1144026463994478620) (lf 125905692565637) (lf 125905692565637)) (node (lf 13893214411) (lf 140753864745076) (lf 13893214411) (lf 13893214411)) (node (lf 128108541313192) (lf 936849888569327652) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 95117487743115) (lf 1008898686447255592) (lf 95117487743115) (lf 95117487743115)) (node (lf 26941055082509) (lf 8265006128515753967656) (lf 26941055082509) (lf 26941055082509)) (node (lf 123709085524113) (lf 101165808320524) (lf 123709085524113) (lf 123709085524113)) (node (lf 1135041812513980628) (lf 1153049059767681072) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 6493974569610265067656) (lf 7527046280379342618640) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 133052920774802) (lf 9298077853035035983936) (lf 133052920774802) (lf 133052920774802)) (node (lf 15101272265) (lf 140749837549582) (lf 15101272265) (lf 15101272265)) (lf 141304224555201)) (node (node (lf 7969822190145161576596) (lf 7527136356769936703512) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 17248559281) (lf 1062965520469164052) (lf 17248559281) (lf 17248559281)) (node (lf 9445746397716005126304) (lf 801734202898137130) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3506485))) (node (node (node (lf 79791760605869320014209030) (lf 3416479) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 57727112241189) (lf 8264898036627138740254) (lf 57727112241189) (lf 57727112241189)) (node (lf 112713566560397) (lf 792721504474628104) (lf 112713566560397) (lf 112713566560397)) (node (lf 15772246187) (lf 828759099599880230) (lf 15772246187) (lf 15772246187))) (node (node (lf 9961593089371192508422) (lf 1008913531800387648) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 11879686285) (lf 1144008871808286764) (lf 11879686285) (lf 11879686285)) (node (lf 102762089264516544363790356) (lf 7674593209172499939340) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8523849851) (lf 1098986073566904388) (lf 8523849851) (lf 8523849851))) (node (node (lf 46731190542357) (lf 109960827043856) (lf 46731190542357) (lf 46731190542357)) (node (lf 105565532782744) (lf 113263120072776) (lf 105565532782744) (lf 105565532782744)) (node (lf 1810643) (lf 1153011674492731412) (lf 1810643) (lf 1810643)) (lf 3326217)) (node (node (lf 1279072873654419468) (lf 123155503644696) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 112713432342661) (lf 134154579869812) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925283) (lf 855781796473192498) (lf 1925283) (lf 1925283)) (lf 3506497)))) (node (node (node (node (lf 1335435) (lf 3539285) (lf 1335435) (lf 1335435)) (node (lf 123705863954585) (lf 11274616860) (lf 123705863954585) (lf 123705863954585)) (node (lf 57729259987013) (lf 1062965521945559082) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676901) (lf 140753058922600) (lf 15906676901) (lf 15906676901))) (node (node (lf 7379454317793767399558) (lf 89620398686232) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 101716168319113) (lf 8265006123018195828766) (lf 101716168319113) (lf 101716168319113)) (node (lf 100949364644900102929432590) (lf 1153018270757289992) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1135037413527748780) (lf 1153019372550635562) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 26939175854093) (lf 684626310076760080) (lf 26939175854093) (lf 26939175854093)) (node (lf 1071961176731369638) (lf 1008911876090232890) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 1777875) (lf 1153019370537369612) (lf 1777875) (lf 1777875)) (node (lf 141304224719085) (lf 1153055660864077932) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10671562903) (lf 10200776728) (lf 10671562903) (lf 10671562903)) (node (lf 69823350956091) (lf 123159530176596) (lf 69823350956091) (lf 69823350956091)) (node (lf 6241820701) (lf 9002866873271107174420) (lf 6241820701) (lf 6241820701)) (lf 3522845))) (node (node (node (lf 9463472261) (lf 3162467) (lf 9463472261) (lf 9463472261)) (node (lf 352291) (lf 954868679756480540) (lf 352291) (lf 352291)) (node (lf 114912455598217) (lf 129756533555308) (lf 114912455598217) (lf 114912455598217)) (node (lf 9076870068535266164902) (lf 828759099465662500) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1155085) (lf 138549404860444) (lf 1155085) (lf 1155085)) (node (lf 90068884532266470469812234) (lf 9371954882630858309662) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 44535388905489) (lf 720654015100207116) (lf 44535388905489) (lf 44535388905489)) (node (lf 16577880243) (lf 1153019372953288752) (lf 16577880243) (lf 16577880243))) (node (node (lf 114909770817679) (lf 1143993478645252112) (lf 114909770817679) (lf 114909770817679)) (node (lf 11879653521) (lf 15033172026) (lf 11879653521) (lf 11879653521)) (node (lf 5973385289) (lf 738678309348737038) (lf 5973385289) (lf 5973385289)) (lf 141304358887615)) (node (node (lf 88520954912905) (lf 774702702684110872) (lf 88520954912905) (lf 88520954912905)) (node (lf 21475369022) (lf 116009215295500) (lf 21475369022) (lf 21475369022)) (node (lf 1827023) (lf 1044925284241702948) (lf 1827023) (lf 1827023)) (lf 3162411))) (node (node (node (lf 11208302727) (lf 3252619) (lf 11208302727) (lf 11208302727)) (node (lf 1026913085091496068) (lf 14227767324) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 13893197963) (lf 7674476113383164837896) (lf 13893197963) (lf 13893197963)) (node (lf 7315742763) (lf 1098979475154960420) (lf 7315742763) (lf 7315742763))) (node (node (lf 112709673787525) (lf 107213926907948) (lf 112709673787525) (lf 112709673787525)) (node (lf 11068532859376786243596) (lf 112161460944936) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1008921229322190992) (lf 1062937482385784844) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1135041812513980628) (lf 855785096216035378) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 7674638256168252850312) (lf 9371720687753653223440) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 7852040213) (lf 113262583201856) (lf 7852040213) (lf 7852040213)) (node (lf 761939) (lf 792721505279934484) (lf 761939) (lf 761939)) (lf 141304157438144)) (node (node (lf 1269787) (lf 9371810764144247308312) (lf 1269787) (lf 1269787)) (node (lf 9445602264933327044768) (lf 122606553661476) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 106994141370981130044981282) (lf 1062942981286101034) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3424567))) (node (node (node (lf 110510650499207) (lf 3539325) (lf 110510650499207) (lf 110510650499207)) (node (lf 26940786647049) (lf 774706001218994206) (lf 26940786647049) (lf 26940786647049)) (node (lf 130306960662733) (lf 140748226887688) (lf 130306960662733) (lf 130306960662733)) (node (lf 13429788191944845590604) (lf 9002812839971183280166) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 87420906365063) (lf 13087801408) (lf 87420906365063) (lf 87420906365063)) (node (lf 8707655931444491223180) (lf 109962706092076) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 119311307415701) (lf 6567806579146423091212) (lf 119311307415701) (lf 119311307415701)) (node (lf 17114833147) (lf 140751448506448) (lf 17114833147) (lf 17114833147))) (node (node (lf 117108257235077) (lf 9298077826646756917264) (lf 117108257235077) (lf 117108257235077)) (node (lf 105565532782744) (lf 138551887888456) (lf 105565532782744) (lf 105565532782744)) (node (lf 2056415) (lf 828755799856988180) (lf 2056415) (lf 2056415)) (lf 3293453)) (node (node (lf 10551960982613777367054) (lf 139648178307096) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 117111747289221) (lf 950352990869733412) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876069) (lf 140749435043890) (lf 1876069) (lf 1876069)) (lf 3195205))))))
set_option maxRecDepth 524288 in
private def p27781 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x97c0268c6d0092317c01482bb05921d9465783e10482183c17282fb192e32cc12a80a708d60af42498f968ed70aec3b582bb0592001c30f877f192e32cc12a85ff0eca32bc1208763814e11ac42042bb800e20fc64d824304b6096430f804919661f0415d4007800e328c3b1885584863e3a3b1c24104860b241728c97000e328c65382a119620be417d8c5f1966029c32f8601057a1efc1a987630d7a213465b86cb1e95001e120834d000d2106341884d0ec61efc15e476f8ede21521abc86f0f6d090611f8c9705ca0904651823f06ae325a3bfc2e50575001e41f8c9b0486001c3bf82c904b6096430f804919661f0616d8c5e8eff001c121877f0c3e0bec12d477f800e03a465b82bb05ca325c12a8cb30c121d9465787670ed70be462f4767814e11ac7c982be8ecb090c028862504bd1ad630483e1006e11ac1f986d10d090aee65982431f3e096465780491f750956659883f1936090c32e865f196a325c1728f9f04b232bc0248c5f091a0c5c2358c6681d332cc121862304b6097c014804900a2013462f8caf18da095432f80e8857318bc32842559966182c23583e10d06214442987670ed620043bf83f302f6034c05380e985ca325a003cca704aa0b9412a8f95054232c41448c910c5203a46518271192e3edc1a787c10eca1ee41328007057232cc30082ba85730bec12acf95054232c41448c910c5203a4651883f1936090c35a800d001e00a4024805104aa013462f8caf18da0f84302835d196e3ef464b82b91f320d3c3e1846308d61d9c65988410e4e177c32d869c9f7b3ef47df8cae8d6b3e541508cb10512324431480e91946090c13085e30bfe187c3128623196632bc65b83e10d6a0aec64b8fc1015e0b1a3ddc7670f753f0612182610c4a32bc30f8fbf99663eee62f848d08d62c0a15dc2bb0cbe1f1c422c5df0ede21127cac83f1936090c1648fbb1f2a325a7ddc2c904863eec7df82610bc60b1a7dfcfbb059220fc64d82430092317c16d8cb31f7b19b41634fbb859220fc64d8243001a02bc1308c5f0c3e0b6c65942bb8cbe0aea074c0e918da090c0268fbb04c217947924fbb81d231b4138824305ca325c6538289054232446588fb70c523c943e087c30d661af43b28767196e1ee4420860304ca001c2ef865f05f632ca335cc7b03820dea334c6690cd6163a7dbc2c9107e3eec64d47cb8f6e21bc3e540e981d2325c172835784863edc2f185e506ae00741634fb784860984006800f06ae17cc16340e9907e326c1218fbd01d23e5616682cf18be32cc024861f04c103a67de8ca7054232c441f82711936090c7db85e50c3e189412a8f9506aa32cc6578463003a197c23582bb18be1efc074876302361f2c1994fb79f6e32dc301824304c2003c014804900a20d5462f8caf0be60f847cc846308d632cc34e872319713ef61648253194e0a8465882fb1966197c30082bb0f7e1d8c4268f4b0e161b2c65b86bd0db13eee15c82bb18be197c17e8cb29f731c8436c42b9814e0b3415c4fb784861af43118261001e0d527dac7b91f6721c43e0483f85e220fc653477989261de27d8c3e300a218942034faf8e7e1d727d6c3e300a21894204449390de1efa246c4930af212327d5c68501a63ea64298fa790621dfa7d2c77d1f47217c400483f8532090c7cf8caf1f46096c0268c6d0092317c014800f07c2090c2f285ff0c32187c3118cb1196632dc23584f307e61ff440087630ece20fc4288fa5192e197c16a86850e160e527d2c305060232d4648865d0c4e08f42ef86b506aa328a7d1c2991f43090c12c4f9f84860144312825c9f3b21443d8c85f0f6102ee33b80bb058d3e6e35e83569f33029c7cb87630f7e0ae41a6835119453e5e3bc87fd01a605ec1f94f958bfe187c659865f05763e4e3418f918f7e21bc4264f8f86a20d4c00785e504c1319e62f832918ce056c08f89568d3f169c2a885d28d371a6c2f1869e9f1b08fc02c82649f17220c3d04f898c5e193a7c3c61d0e593e167c38f8512fa12c44c14f8792ee2dd425a8b769f0b12fc25c8b829e2732b42148f129f07015c314826495d72bac3648ae29f030acc15686190c9d3dfe05d858e9efb219443387f490d321a4404c85b101119662de855709ae174a32bc6590bc2195a7bdc5bd09d2154429c4c8984f609cc64444418b7a131c22b84a8886b110421a85389ef33d2410c845183d2009a225c4510a46112a7bbc3e30a0a18842054f758e7a1d72337c6710cde163a7b9c45d0b1e19bc2564f718ab607627b7c55b03b53db641a8f6b90ee20627b4c1e901793d9e0f78f659036219c3cc4f638b3207bc2e48f618f2e3d7e43b88349ebb11542364f5b9b760a646f44f59999e0a6466a4f578b7e104c22b84c509513d562de84d10b5217427a9c7a111061e227a8c7331e9f1ea441d888883bb078c1c341d383ba149c0e94f4d81720b1a7a5c65f0d011a9631386610d493d260d181e704313d1e30a864e9e8b1a1c34685fc9e6f16ec0f08f369e871a2434785fc9e830e6c79fc34d06dd3cf62998525012e113279dc34d06c93ce62a786ec9e6f0e847964f3583aa075c799c09106f13cc627285130aba13e2797c5b50a7a164c2e54f2d833207f2795c595098211b22e3c5490b8d3ca605680b10b1d3c9e02682609e4b05ac1aa4f238476093a790c04701cd) (ReplayFast.packedGroup 6 0x414e0f08f2ca09716f482948818b6a3fec419888311023f8637d904a8fcf3f843f3500d8b321bec0f183ab201a145c7a850d991061f9486bc6fb0752401286ac0c719b540ae2e18413099a40aa869c0df004d40262a385992011434627284f6a15b170c2d58559043e1752283c507204a0fe434c478da15a1e327efc6cf1fbd433e0bb8fdea1573f443f94791a1561e42854c59f215143361148658a19705ec0f847a982f61ea23b4c00910621da2821c5bb208543260c881ac8a1713a42d7850aa18f01b40d84f2d8b760eb479650c5906a21dc3cb81f2a187191c37850c186f2074a85fc55b012605840af80ab01da012c0238449217b14d40ea50bb9b1a070476550ad90ce42b240ec83b10391e1e3fd8786901f1e240d9c883101d06a60d9851703511e4e3c985b7093a1fec40a50b98ae2158c0f850b786ba07c285ad03b0fe942ce272854102f61b3c2cf84f8a04b13a481247b789d21eda858c5b10e5942be1fc8506a15b1fd41e150ab907621ac37850618a86418241cc83910761fdc1e150a982ee07c27e4c5bb1f91429e7e2908d8dda3fb684688749f8f0e740c883bf1f8e3fb2826c5a502ea4134852d0130359428e37d90a187563d462dc8f50a13f05d43658c6d8a9e31b284ec54f0b4a13940bb86c909f2426e83e86eca10b13940bb9084a1331b2c83b509783c6413284ac4570b1d424e2a38f2f0d9e3f3a636c1ad18da1bb2848c79503e5423e0bd859f0d9e1ea2846c87710c51e763ce883b10f9422e37c90898d961c427a8cf5103f941962e0875320c9421e27290858d9213e2841c5a50a9e1b243f5508182e607c283fc0931edd41f67b58862a0f7021c03d8026a0f31b3c37650778b6a151c2cb8f5ea0eb0dbc1c390738fba41c643b87e68fb7220c3ed506f869a3b7a836c6a920d141ae80088609043220c410851ca0d31b8c37285fc9ffb15c47fe450b8aaa142a833c6c50dd91fe63fd87f89027216c4094f2b9e5615bc0f950658dfe1d22831c06f036141860bb81ac9e9f16ec1d68f4ea0bf031c66f505d8d961bb282dc5470b32172a825c5b9209540262da86fb0752402282cc39b077d406e1d185b90a8e166480d50578eae414a82ac75120a716ac2ea50519e52009a827c6f71ff941360ba81f0a0970ea439950498c32096a7a7c6f71e9e3cb2823c545098617227fdc5991ff5411608282389f1f13a47c750439ff6064441e81fd0f571fec3d550418b5213542e947df90ce1f7a81fc5990a923fec0d6903d906e40ee433878c9e9f3d3c7fe50398df63ffa81bc7f10fee220c41d87a1107207f42b285ca9f933f240fe4fff87463fe67fc8ffea06b0d6c6e350338b820ecc109858d0e91402e80587a0a0631c1c38285fca05f011c0c0801d01d940b627687050d8540ae08384a8a05313a42d6850aa04f13a4285502587ea141a811c0bf02ad40862748506a03f20ec41c4fbf8cce3efa80ec16b06a1406e80185caa03306540d6501783c607c280ac1f120273f443c54fc383c206447e181fc81433d4c0d6409f813e002c05050118b820ed43a446538c5e184c3294fdb8d521ab42fe47eb82ee1ea62728fda83bb0d343d481dd10761faa807c6f90e2140362dc9008a017220c41950098b9620cc44188810e65401e0f480f9042140161a681dc9fbf150c2728fde8fc71fec3f15003877e20e441d87f6a003220c4404e15907e38527ffc5b907461cca7fec5b9075a1cca7fdc5490b953fe644088831fef1fc41df4ff583ca1be47f9c5bb03320d341d383870fce21dc3d181fc9fe3104c2274fef90ee21d27f6c5bb073a07940fe4feb90f2206c27c4fe9906a3cba7f3c0c700de316240dc86710353f96272853d09f23db47974fe390ea3f8643b88849fbf13e40d68819903221dc3c54fdd8b721bdc7e2887510ee22143994fdb89f2206c433879903e13f6631787469ebf1c442e58f5f10e93f5e41d87a89fab0d346fa4fd39ec207c27e8c8770f2d3f3e3768fcd907220ec4354fcb87423cdc7e4c3bf1f8f1e8444187f09f8b1bdc3884fc383e232e63d088830f291a7e2de869e994f07a4109424f807a093a3dbc5ad07ea14223b9c54f036118f603a87b710de1dca31dc63d0c7614e2033c2450c7a019a651c04701d931b6435866b90761e42198ccb9000e321c1988ca3194e0d6463683d30cd53f0631085050dc13efe30986989f7b091c05782eb058d3eee1eb875a85df04dc07240ef8cda02bc17782c681d703ac00680ee9f6f188436c4f9b8cc23e527ccc6bd18cd3e5605482bc9f1f169c2854f7787c211ac1f94f2784923e6a401c83110053c962f285f30d3132de23c84870b1d32d63938396996705ac658c047030132be32f86849937105c0134c97814e034a3d7c3e109e60fc2198c249000e321c1a983510d7a05ac65b835f18d903a63d780e906613246124801d06a1319e1248f2498bf154c29c485f8c261942427c04f0a0a0622420c6150ca1019e033826e907f013c7bb47bb8f861eec7c647618ec200223e0c61f0d2d1efe42f88508c1f0f8430784f307e51dfe1218f268ee31dc43c9477b8b12123a205c3e308151dae03385388d031a04198876381d2213a12cc24300920be412c42bb8cbe08fc3b142558f7e21bc3fe4241866a1dec074c8710f99001e00382bb0592090465b82fb01d1090600382430ed6)) (q (ReplayFast.packedGroup 6 0x46a62f686d8a34f188420151a5833207ea3f6c3870fda21fa8d1c45b09214686362919aa33f43fc8cecf610b95466e376886b2333407c2e546bb8d761b628cbc0ab01c9129e20984a68e073d14381872ca32b02040d081d4a32720bc376519188aa20a2202c04b0809463e29b81d6a31b1884204518b881e3e528c4cfd30b91461e10c91858216044401351838636057a8c0c26700d1402e80585c8a2ff02440e9517d8122076a8bdc625081545e629b81daa2ef067c0ed51758a36126a8b9c3e9089945c61d381e5223515be2b781faa2df104c26f516d87d21b14810516b80de06c28b4c5330959459e41b903b22cb06548304793832203cc3c981aca2c7012c2035161a07620428afc537042545762c48490a2b702fc2485159901a1e6a808c6ff2021455e04d9155802e06028a9c7030b1d4546320844ca29f011c0724819a16620640d4514d88b217f28a5cf4508b212227fecf8b20023cb67fe8f2ca2931b3c0bc8c6c9913154464451478d8a409a8a2cfef2209450e2a790ee8e631bdc398476d89ca113c225840d07d21db47b584f490ef00740c048118f4a204443b50e58d8a43928a0c66f094a118289fc40d093d44f622d848a836306540d8513b86361d3a89cc61b0d2d44de05580eca26344c440b510ba04a0fd488551358b4a05dc7b39084a26716642e581e1106644c67c581faa25f1f6c79f511f8b261b3c88f512d906a1722895c1a3004d44a62c584aca24f209421090d0a24b188420346e188ae129a36dc6e10bca1b6a891c6c90b3a448684d84f8a23f17247b684f8a23b068c0b851198f623c8a888c6ff0e953dce2d1817720c20fac7b947698ed2177a875c82f21d544162d2900ea0b7153c0bb9085103206aa3e7c7cf065d411e33982c6a07f014481bc62504c13f9637f87489f873ec41584f978dfe1d1a7cac45509313e0e2cc91189ef3013c2034f7788ae12a27b9c81921a111ce239858e9ec7010402285089913169c2e8488387c23e5a43bc5b7222121c62aa91048a0f13a428347678c161d9a3d4c59f0f5116d62da903e90df16d481b48678b763f0a3f5c59f0fd521962e18f7890bb16d47b1485b8b263f9215dc2d5057521662df8f7290af16d4823424f8c22093a425c5b520b5210e11e8f949077182c7bb483184f232223fdc27d1f05173e2da85ce84cb08f413242bd847e0af215fc23f057d0fbe1f083ee87e30f841f843ed87c20fb21f9c3e107e513ee27284fa893716dc24d44f989ca13e227ac4e509e917362da85cc8e6716e439942018b7608020fdc5bb03f507fe2dd81fe8e6316e439847358b721cd224fc5b7093d12662db8498893b16dc24e47ed8ff61fb23ecc7fb0fb115ce41d8572904720ec41147ff90e21ffa406c85b10191f2642d87c8904b219c412482f90ce21923eac8670fa9209e43b8826901721dc40547d390ee1f4a35bc8830d6d20a644188288fcb220c3f247ef8fde2162416c7ef109520163f788048f0720c43c1477590621dd23b0c86f0ec120ae43788568d6f217435b45df9086177a2b9c82f0ae520a64158572904f20b42b9451d90521472412c8250a39208e413851c8edb208c28e40098eda0022850c6fb03ca42827dcc6151f71446e0cc81fd8b7607f288cc5490b9316d42e45117803a0d52812c5530b5a409288ac19f042542be2d790ae9fb317047ec50418b7a410286dc55b21b5329e2e18ca6a03b092480e50558b82415282bc5bd20ad183e01d860e9f3708fc7cd42618486098212fc24304bd100e1f1840288130f8c20446c389da1b0a7a6c2471e9905c6277817084b7090c12d425d84860972137c24504dd175e2de85d68bab16f42ea45d38b7a174a2e8c5bd0ba1143e274850e8a1313a4284450d89d21432230c3e708c110161f18404880f0f8c20344a98b7e12a22ecc5bd0bb1106e1f2841a858f091c16344ab8b7e12aa253c5bf094d12b62df84ac8e9f17043a747478b821d1a3a5c5c10e95321e0038c8686ab09241aa435184920d421a9c24906a5085e2e182168423170c10842138b86084a10ac5c304291d262e087488e9b17043a648018aae2002816c6e3205903be12380ee8177091c05d4f558aae3d527a4c5c31e91444e0ce81d48433170c10c511183f615bc24d510f8826133422745c78a9216d40d8903d0b8d41ae83586eca21b00fc04c510b8e3e1232884c5ed0ca142be27486d5215d3f663728fd89fbf05e47ef51078b7e104c29c510583ae076c0be907aa00f170c803509189e630ba7f5c6d11fd51e863d08883212120062de85a909a2174a3dfc7bf1001405e2d29016a1f31b4487c510383c23d3a7f5c4e50b4a3faa880c81d10f943fe0f081f0a1fb1bdc2d287109ebf16d47af4feb8e2205ec7f54ffb8b6a3fea07cc0f901fe009a842c54f0b4a421287dc44b089218543198650a1f316943d445cb8b6a172a87bc6f920ed43d680a81a88f2f21dc3cb81f68f23153c03986470f2206c2879c5a9098e1222877c6f70b4a1b2c87750f18a821b24877c6ed10c621d643b88750e2143b643186e8a1d7153c37850e98b7606440fe50e78b3e05dc80b504984864122872c173204d1c0e38187010bf9438e2648488900f219c40344f789ca05dc80b8f6509ed438681e81a8a1bf20f480b879f8ff61e7a86ec59f02ee06a48099016a1b7067c10d809303a9) (ReplayFast.packedGroup 6 0x4af61a692aea5770a6c7d04e4d86d20c246e74e339d7e394416c8eee99ff0e9c77547dd83ca48cc1d387dc99d333fc67482d305a23472674ce4d05aa33a267fce9d1c660b7467f52b9803a062295bc5370a4a3e84021804d03a94a7629292a7255a41a400d929ca14b151c85252b59e5249dc07252b39dce363c1af8e4aa563149493e90210c3a4ab2957c753250237fa956c023004a41a2955c61f04b54aa60238188a54f004400990688fbb1f748388382a54b168c06581f4a547169c2a885d483ef2bc4062896483db07b42b281f6a54318c4373529f925613044f5529d8302009c1f18508a537165c94cc5470b954a5e24e85610b914a562ca85c8a5270ecc07c410d822604340134f2b906a202c7e885991e554a46026850ea51f01340288508a51b17a400885fb03021b64813520d8332151c1d6920d23af475c2e55287905e40ec943528b8f4e204c3d285bb01e6103c41285678ace126a944c54f03594a1e2a78f3921ca06b2942c6bd2507186c36c527da04249f4813520b87a2482a940c3530d821afc3a4527fa04e40840b5927d809e060293dc4e109be1ede2a987b6a4f317ac3275277808e012c284407d80fa04040ab40f9a29203e4228d149042e08540d28450a4eb41a43a6527381f604040135271811201f4013521d80924872937d03120db1d24836874a8843130c210526d9da604a4699525184424942935c5270a6a1132934c4d30895499e79c8fcd1ff5040e20c8103095148de8a4835097b32f648499236a4cb17cc36e52039fc248249015237a46e297a931c3d31bfd45260f381a30425447641b85ca9faf079c88e4201874e066491981e50fc23f5c1004bd9a46e2f641ba899d246e2f648a48a5c8fc742cc3f19232a4c306448f047d78fae13e291bc3d3246d42960ca90a4a4bf42cc0bd87d6a4930d344e8523786ea48dc1e89257249149760ca91e0a14b05d42cc90a4a49349244f850a5a14a425a251c4a309bd496e01f80e697b30f445ec4b958d5e2e5292cc541211d48e6919923922e1492e2c4874aa25706948955243820a0852920c5a9248147fe0bb8543228b07840504bd9a4960dd45ec92571396451484690570a4a490c4fa91c9a1ae41c44428fe0a28b45144f990570a4a14ec8ff91c913e945160f186f91fe626b48a2888522be3f844fa525582f6495292bc17b242b167c2a09214a4ab150489052538a82152c4f0515f8eaa457a925c375133e2f669258a5f249648dc5ec81791ad52f663ab86db14be1b3c0bc8bd90a9e4484891859b14aa065440081af1495492e1e9924aa4a30ebc927c105042d457e8af85d5206714942939032a2bf15f42bd83b322be49361d98748a49748dc924c1751ad5491e1d78216a48b155c26b85d8a19f167c0ca90cea4870f14832524189aa175a91fc0c70b4607ca8b5c54f22d5426e84d84f4a4670664919523d8eaa389a91dc4610b1d48e67eb87e0a46f0dd40c252358d9643da919c3a71e7d48c62cb9224a45f15cc43e522d8e0e1d3a915c7b10ef948a633e87128faf1f5c79d52278a4e1752912c6cb20e53cc602686ef8c46098220fc3a71bed06be272841f102e207c7b588210ee2218c0d784230ddd02860c880a121d1171e027840a884301bc2e3441f89ca3cc427d8421035e1e243b8882110da107a210c4210852208443086eea447158c2e54445888a10e429c52218c6618c429c49e38a8e153c2a589e2a43f188c36e521d8c3e48723f1c7e3103d487617e8260a437065479f52198a82485e2cd92158d9e4482868c3eb21a1484e8808fc4a0d71b2c37b906b0e654846376920f9f9a1722906c5650ac63d42905c3d30ba948263f1888aa24715048915207832a31b2902c7d910d91f5e40e87d6a4070ea479f52018aae1752846c6cf0d9627ca839d08d21153ece1a683a921ae41cc1b747cd9f661f328ffd06b1fc147f60f185a503e547ee65f8c65025235028ecc5990a8e467287fc59921fd21be1d0819910de0efa8b3c59923b2212a586d16716191e863d09052a3f31dbc3414f919f220af28fbc1e303e547d60ba81aca2cf459c4e051e58dee0eac8828fe30e65459e57c916723ca289a851c19103c2428a7f4c1e3211d3db67b690b283173f447f441858316003c0c251f389f247c640f87d906c947be0ca85b4a3db167c8ec8f2ea2cf289c4e09167162547ae3648710a3d32c047aa8afc9ea73d4c8b851e790521e528f2c22523c644c40f18a7ea3c70784898c1770b3e40548b25085a2ca3d4c829505b8322078489a908520b6047489851e182ea16d28efc04901c9459e8b38f2ea3bb1bdc7f547c18cda1f028edd0171ec23fea8ecc8351fa243fa8ebcffd1065443602f910ca3ab0f9c2c7441f883e1bba8e5d1cb0b95474e27a83e9091547462c985c8a39f0ec4357874ca39b14dc10c51cb874e07944198f8b223547261d89064a38f1f843ef8fd71e5b221c79651c5809209828e1c64b0c9a17f28e0c2670559177e2ef880307dd3e967d283ee8adf03cc2b7849ca37f03cc0fd51bd84fe3b2a8ddc6cb1e7145260ca9148a37320143da46ab9da213cc6c646a78d561a9c2fe51b7a04e4084396817f080f187420351b583d2043410851b3883614e28d8c19921411c36439870ca1db43b427a51af8df220a28d6c4f921db3dac87651ab904a221a8bad17503f5))) (q (q (ReplayFast.packedGroup 6 0x155c26b84470892025432852f387620f7a716c4d31b0d32761f185f90bce155436c9020992706dc29c4c819b0e241212ec29b04b920c66408c9d106238b413f8c92a5e30f8c1f2855b089939e67218ea105b23a3a721c2cb05a63b1a6c3c3e307ca024c2ad84489af3343469282cf1a0132766408c9d1c8609d473c4d619ac20d6c6ad4d719b0e35c41398d7888bf03f422f84a8a5df169c28447eb818a031c54043858a0a10221c1c3850ae20e0a38bc5430fd51c3e38785630e2d4bb62ac905495eb2bdc7a78af4a087158c2b890428ff719e42fe423d847a1fea886c14522194bae0a380e4a5b7091c16385f5004d30ce00880ec846f08dc5fd4be597be2f9c1658be4984b16f429885c30a424b6c0eb483990723cba5facbdf17ea0b645f34bcd98662f341668c24a5d3079487452e78c320a8c021825c97fb0a5c5fe52e5812208ca971c5eb0d310cce166833295f711ac57d52e1942629949068a6ca5bf28bc1d48a60a5bb18e413752db846a050c0ec426d8bde09b401350838c6a09ba615c6350ca130460f19082981f30ac6088273180d0aee30582ba97fb18d45dac05f04dd2ec632f82bc975f2ebc6078bb504ea300a5d7cbb104e609e45d74bb1976209fc5fe522f892e1a9238ac05500e919969068a028cc7198c332922f0e2918ae02b862a964b0eb41d083a716494b6605482bca5af17042de875ca5ab12d45cb462b8c560992345c68b0bf907be0f0859903dd2b8625d8ae0a3a314f48e852d3a18a1732968c5bd0b8608d2967c649259b20b43de47cd81520cbe3e6832e987b30f46158281180d4b2e2ac85d4805f00bc7914f9d9f3a1a0a199c0a706654b2601a8f22a58f10fc7d843338cc20ccc3e6c7cd05791f2e02c862906661f2c13245db8bb617743414777900a1dda962c0a70579490e1d79242a08315641149040a487088492152c19b2e395c1ac8ee2a54f4a9c5ba84b717054abe72d83591dc94a9e25984bd16ed454e3338694a25b0ff424450658b62454a805c545096e1722753c1690166009a742c5450b9d39d62aa808702fe0752714c66d0c3e0ba434c42e785ce01240764c8d8022007c2d880ec9907031c68f4c8199060a0413d82851901320e641828304ee3232641ce29190537ee00780e69b9b36d46e682771bf539361a080ea95df008400980ec944b255451280c715dd1e1e3c3883c9a4308741094b0d898e17424b1c22b20ad237e311825a91bb237406580c512c51f6636787d891bb24cc0648a2a915f01247d048a197b20df23cbc6731f791aa63cb83d507a21d4c940838d20ca14ac29b85250dfe1d2c2e086a9043a089c11588a11d9622bc46e88df1a420b5c16d8e7491bf0da446f8b0d1a020b2c1678ceb1c9a349246fc2cd05ae0b6c46f8e4d1cc139d67298e4d1de522be4578cf5869a3ba2457ca2514fe2554578819903c2151c2cc8d29023e04b480581fa914303ac2d88f2901ca00fc02381d88d5322843cb83d10ea64a041c690650dfe1d2c1dc86a9115e3bd2586c6731f7a0c4467a48df9d420c4474248dda06a3a6c3398fbd256e346c39592ae915f22bc586903511ba237a586c369161a237c16582cf059a39d472d86670e4e44b472f818506ba35ca73acea7030a39346928d9900920d7413086231e053936333861f254e0982586c245048623741658e2a915f22bc12282471cea0da474d48af8dc622bc74d88df161a3a9c8968e350cce0b647504b0d830a35fc1ae83591d46487c71a48af8a561bfc2e086731f7a4adc89683110e561ca458681851c9a0da445752af85b63b92726ce7d1d0e35ee1ae8d7a8d531e5c1e887531dea22843cb83d507a21d4c940838d20ca14ac37f874b0772393435492ad87023a92896c5250dfe16bc7c3912c8d53149437f875307723a6c81a8b0d0b5e3e1c75386e50a4a1aa495692a7030249f428483e320d209147258e7d04e62b1c15782ad08863d1a81ac2cb059e0b347258ee5243a346a726c6ff0e9617043398fbd256e0c442d7872b161a4abc457cee505b6346a450c79707aa0f443a99281071a1bfc3a590650772228475c8ec125820da41888e7691434a0437f874b1d723b041b4836b1cee091445083111d1d228646f88a1132a22bc3548e4d030a28bc0bc8d8891434b1445086a91c9a06144e5817b1b11237e58688df20694b162a78175035a36243c581851fa23a9c0f682d11c7d4b0e794914e9f0f16bc36a8f8720414b0675c8ec107023a3a94ec78b1fa207b2896ce4d00424a727e9c1e30f5139be7e8912c9c8f3f4c2e547d9a16605ec40f87d906cd38ee71d8e6f059e391a95fc35b1b594af67248cf105b639c295bc0bb0ce64ac67a6858e9e1338f41ad82d91d6e1c9c75a4ea78b5e1494121928f04c2178c2f38e4c9a573a9c76682cb059e0b347318f09243a34aa907d20f0de14abe77a8e1386d23a223cbd2af069a41942929057167e4abc1a692bd071a41943a986ff0e961e5c45788ad1c264afc1ef837517b240d63548e4d8b5e1bfc83486d525621cb2709c34d1c26285c1be824d256e371a709c3df1c9a38023cbce13255e4af483287531c1a151c1c68753079e0df495b85991be6172c6e3883506b20b5c3cb4e138b32151c9578753257e0f7c70985cb06d220dc6e9882f051240d437652bf879e383295ec38d257a2bca714c27d1c51) (ReplayFast.packedGroup 6 0x43da9d7c4d307ea122a827c08902ad21d68278875110946be8d78453091d430e2a090738b3a1b2483950ab8a96430a1e0c3c1215607ca911d2230e654eb607d8156880b11f420253ab89aa1a7a9d4c5a3019607ca9d3c07b01ae05729d2c5e7004d4e8e1fe850e9f8f3f1c51753a187d23c5a9cfc0c503e5462e93b80e680a70fec7b19277251e014a8acc4b1231511b622a915908d9421e2ce9086a4d3191c37551d387ea024c934481d903a114c8e9539d96ea191c56f539b81c205829ccc4c70ba54e5e26b869ea7030a7c12c528d80464a32993c3fd25f1093e4379327049e3f2c53246bb8b1215ec81283f50d76186c24450778dea41da908c5970b95386e2cb8b8f8a8e484227dc6cf0dd513361538656849f4c9c266824f0ab22e3c40090410b52174c25784c716fe263c5cd80f30a960e840cc928b03fd093e99384cd272e20049c0869f0db6093c5d289fd16fe05e4864878b0ee23dac43693731c3613ec21286eaa70312bc26a84c7131e27f45bf8b9b03224e029cbd37b13d94c9e1d086cb077e1fd44179395264e15947e453958a2e1bb29c9c3b907214e4691c8a349f6f14247db9026a6ff37cc63f827f1b8d1336266937ea2e710348b9504d83c206442a7904ca71f145c8c9537f9f9629a23d4c5410d9e07843d4486f8a8e21ba27ac3eb09e9426e84d8b4c8b3711549bf44f58a82166c27a44178342105a6a6cd19193e04746a644038c3a100a9bccc9b0a7113361d0819926f1104e20984cd26354e362d09228a7173bac6d083591cc54e2636586cf17414e1e0f2839d270e145c7e45387873a0efc8c987f48997155c26585d0a70b12d47ae537f896a126a237d37f08dd3e3e2a88f8e99370f9464d5383884620928b6c55124ee10da403c37b1c191bce153837e885b20bc40386f322da10b29c0c06f01e6103c8b08772a6ff0fa436292f8a6fb1d6c951463d8c26193a02bc23d00ae18f29bdc3a1032206b60d683bea6f3168499341ad8a9e1fc43fa87db105e40ec1b78f3906ba06b27cac095089d146622a81b3105214647ca53778bd217ee2fd86d8a35317848d447ed8fda403a9bac5e70bf21b629b9c6cb0d9e2e9298fc63b04dd1a562f086948bdf17bc2fc86e7263d4dc62f385ef0c9d4dbe910864e937317a42f88650925317a42f882450486193c1574071937201c4494536d887e10f415a917b80a245ea03bc45500ee22129b5c5e30bd619429b4c04d04bd4c8e7c5900126454d9e026933aa24b195c70344378aa23e3c89292ee882f105c21b53658176163a9b1c66d058d4d861d383ad16854d7e15a82ad0c6a3d1a843c541210d4d76309869510bd4d6e30f825ea6b3029c19753578c2a46a432846958bd61a529aac67d16314d4e20b808508994d4613382b0a69f178c2f986d8a69b016c04c534b8df21bdc56953498c42012c2055347832246fa957d2af1b311c3637c91af0e194d16290858ea687186c30e850ea68317942f98694a35f16ec8d7533f9fea2b328cdc6cb23354cf62599294a677187c13052bb8c46097a796c7a51e593d4e7a992baa6733c1c1e88e26a66f045401353358c4a4712999c2cb1b8d4cc62598b5ea337151c8cd516f889a45bc225532f8c461b62916c4ab095a104c2715153a2a648b434a466f8b1e19bc3578460a4cb178c9324977897a25da996c6cf09f1141e2a98506a6573d8c0ea4fed9fda1baa850c19121414ca61d1839b152d4c9e1df8fc90fe615c47f790889fe3155c2658ff09fef0e947fb93259f1640049924fdf8b363f7a992c3a526471ccc2b890e89fcb1d447f25321858e178c130531f87ca13ac29c51138b8213a42d786ff1e51035e06b80dd004d43b62aa817d22253c5e2a090ec9dab0a8421e80529d5f3be4782846b1a5138ee71d8eaf05b20b2c7594eaf9db20b4c74b4ea99daa3c5c1678eae9a2f345c2798cc69d273a4c16d82cd1d513a4e76782d51d2519562f185eb0ca9463e292918ea63b068403451818202105c8c052fba556096c311872ca17b148c85e52f181264bec978531b889e112430b840aa633016c01f809ca62f156c0ea81d7012e0de298ac54120f1209e1cf86fb069a01e64429071070d01de272859b104d000603b800100f13f763658fdca35f07948d753138342020c0ea509b8a96166c1f586cf21354c4682585252021489e10a82170afa489a987c6ff0e9241b42928f86a61b155c26585d2a61719f454252178a9e05e490b53098b72400441093078ad21cca982c4cf0ba6148c29384a90b160842868c59b21a14c0e2f88245048e17dc358831e80fb0cfc03e47cb84f61f2a962c59923ad289646e8a248fbb0d343ee4ff383ca3fca8fac19523e94aee2a790c6a23f151c88f426d848a09b235bc2cd258906c62a781b089cf139c35b43858c420e12886c29122192c362d48b0c9a43067c69042e7815e0b9a929c0432575093e2a79252847708ec127483b806e20ea977c55125dd258e2ac8962a2bf08948af50af8aa642ba1cfc6fb073e1cca8f6c541260545060bd91ec98bf08ac951443789d2317a05bc58f016e4502030c061086e106a981d0f90ae23faa980c21b033e076c803907aa5ff1d5c95152fd87621aa297dc5ef0bce1942486c6cf0d962432879c3e307ce43ca97cc5510b4e408297bc3e707ca133c08484a8a5eb0f8c1f285ef0bce)) (q (ReplayFast.packedGroup 6 0x2fc01380fd02b1117e87685550b6242f481486c508be2e3c2cc8a4288bf155428483e3095e12dc47d845f0fbd2d9e4778b6496b714bc5a5837306f2074c5a7c173169e290a5acc6cf23a23f349344b51867e4ed25a7c54b20451db62cc919d03dd14be5a584bd20820dcc5a78b510126134c2978b630d9e150437688631ed642cc3b6452f897a2d442698b4b01262d3c82083730a8e1db45ac81e10b32172c41988351f163f44991855b01264c5c8bf90bd031a113c29781fa96b3156c0498379218241fc29a819d08920fdc0c4476d8ab616ec51f8a410d9e06642a0859322421db40b9864127412d3e5a584bd06e6093c2aa8b51012638b4269902507ea43ec47d864a91e314b40d09050897b093c1b98b4b097a4bb45b8819924062c8225ec4bd11e123be7b68f2e897b0dcc5aa85470b2a171447784bd0b920dcc4198f8b18d923be1b988ef16d12d26910865091df23bc1b98547169e2d645a4854706e616547ec85cb106e20bc962931516cd2d4e29a931b009e11225a4c54706e62d641b98b4b0ab6151c12785951486172c41a88371fa220bc83385af16912d3e2a38373169e4b1451c4b49a646409a477c8ef11e30dcc5b448ef96960dcc4778093169923be5a58373049e2d6c5a4908511de424c5a948ef91de23c48c0833f275942161b98b4b0a8e43040b98a3b204716648cf4b5b8a8e0dcc2ca9085216e2d347ec81e10b9620cc41a8f8b1fa22d6c0b990e896b716542a385cb106e20bc41a880b10663e2c5a5855b06e64c5c0c681fb01e21bc4320926b221e0fa4998931516b60cfc8118f5ca16f0dcc84285950a8e42dc0b98fd903c2172c41988351f163f44874c1ef017e032c57c8345234a055a85bcb4b049e16bc2aa85950a8e4684813508596960de40e981730b2a151c1b9919f14852d665ac92c514753dce29291789e5b151c9624c6da2e22c825a8c37316992d2e5a5837313b92d2e9088b5109aa1a7c12792410ea216c432c8fd903c20dcc5a58b650b3e05dc5b883ad09ca153c0c885bb224d2fe60bb84f897d30044011818096a30dcc4ee93071fb20dcc5a88be917f22d648428b5297f30dcc7ec824f260e16ac32c8b5117d22d2c2a781911ee62d925a5cb4f210a2d2a5f4c37316aa2fe498383730d3e133c5af824f0aa23f642d585a3081e153c0c881e10b7605d48648c6d0f121e2c36288211fa249fc85b8be897f34c1c2a88fd916a2064412785ab0cb20dcc5a792871e592d462a78191049e16ac32c81e106e616ec37f875120aa474c95185d717f214941cc84cf0e8e43a435087a30f4a1e9c3d58f6b2076204c8ac8b4916a2103c28e51598a9e46ac8ac8b5b02ee4342983c37313ba48467ec837324c22da28d5d1651695452e20e875d2779192e2d884d3012a40941fa86d30896192c8a591c2a32b409c28785531f6114be153852e896f12dc5af50b9801e17941aa4fd986e6290a7e1cdc704e6374a3efc555232a14241ff80268c7b3fe42e9d0b9077d108e0268188877b3f6431e8f470e590dce7e593db279a093c211886f235602442a5841d0b76298c53585ab208215641d285d3099e066452c840f26121f7c3f8886106e61bb437882630d8a190498a8a5f077a4be41948fc2a3574bb4531488781ae055a1c2c04f0709108e4cf8887279a29ac0c8854b0b760e94992938310c21e242b5857108461bc2443c24f24224dec437899c8fc30b746f747df8fc21f7c4118887260d1dce91c8b4288471dcc399842323554f6e7e593db143d46668cc87f6a7bf0e741d28a36a7bb01347d053dba79a191c20e865706f2381a9c1c1910a9616ec99283a51ea221843c490e90ad21bc43b993830f494f6691183bea79b3f2c9e6824f0b56196452453d781f63ca40ab53d598fe371c13a8dd2a79b3f2c9e653ad812616bc87693c3275a009a8c0c09323014f364378a62a447151c91141ff83320e840ff53ada2264eb29e1c55b02fe014a840d081204d488e3f887f72002407c911539b8d5e13628c0c1a1230142e63f98fd1217148463a888069f9307847e451d3a0aa14947f24f17a072268a516c17914c11ba6269939a8d7728b42598a2a8a5f03c40af424f849e2dbc78b93c320821d7c29786c909e24f5a297c24f27862d9478b9041049e14bc5a68b690a964842297c4d30a5d17ee417854b0dd114be3db817f204a474c29786150bf514be2aa85ad09d21edc1fa80930d7605f4224852f19363ca422d93aea13720d47e890fe9e2f093c5aa93cd049e4f0c9ea909b0d92168478b53a1a17a4e842244f178126135c2a084e50ab216ec0cc876d0dda190478b53d5a7b2093c5b253c3a7864f529ecc24f16aa4f3434f84d7049e4f642a58b4ca7b3093c9e6869f09ae133c36585a1169a16ec5af840f0dda0664430886310423fbc2b487109e2f3c5c43083e91042103422453d78db6389a9eac24f13b9469607891a4a7a7018c13753d1a1da009a9e7c61d0c3640829e6c24f16d24f2e2a39211a4224f2641b882f20b94c8e0b990fea24f4c8c8748789102e1e9489381aa902b20543d581faa787093c9e18b6ea78f0cec0ab53c3a09a4f0a9e2d01321914f0e1278a429eef13247bb53c185920e4a9dfc6c50a194ef632b8e1f2777191c56c53b9964e12dc59953b78cda3d329dad27302ad4ece33d8d7905aa0b6c74753b18d92) (ReplayFast.packedGroup 6 0x584257815701e2067c0c685c9106e20bc21c854720f110e655a913314bd07be2c985950b32293a081c3fb044e024c1a381ef01ba0584257838d0126156c11381d502e6494470d8103087116ce033826f0c6a1132225c85f071a1a520f7c1ef044e024c2ad83fb03aa05cc1a386e914a6486452f41efa4a2171c2f082270126156c0ea83fb0312005c137859903de0d1c37481730a8e467c2d988310eca112c25784388b6729d490c8a728873447c55a41ef844e024c2ad81d50b8e17942f185e1068e1ba41fd841302e64bc42e2840b0c32185430b8189002e0074277816904de236c5758439071a058405f815f01e211842e285b30b1e1c2494981ef0d76166462b8b2d09662cca62bc1e303ea1e643ea93731e751aee35d8201142107be94981ee95d7156c3208449095e0e345754baf8b2a483a575d1531c35236e2e08baf071a1d645758c568b8f089c049855b03aa0fec1a386e90b8e097c46d8415089a11243208635095e48c49108baf241e164c2ca8adca46313bc0c451538b32483a46dc22720fe097c049855b03aa0fec0c48017071a0f148a4822701260d1c37483fb0b8a09bc2ad81d50b8e05cc3288831089612bc70d8547020648c22f8d1530eb107be70d81ef248d102e1fd822701260d1c374855b0bd217c400880231b0e102c46d818903a9236e049885d8ca249aa1fdc093068e0fec6c38227272e217446d4d87848609141ba82ac91b7090c12285f10bd2235c461c651106121768c083fb048609142f885e9044e024c1a3885d06ea194441888da90bb090c12285f10bd2156c7b781d3055a14d40b98651089e20c425788c3020622aa1fdc227272e024c1fd8d8725e20dd488e838d10ba231e47289131fea231a42ec22703a605cc25788bd0206232a1fdc38d0126089c87683fb01ae41440b980bf272e49fc945885d24664c1653292b59fea28c2919c227068e024c37490ed07f602fc06b905102e649fc945885d272e48cc94bc5a30b4a2e32919c22701260fec05f90ed01ae41440b9927f03c207d43ca87db24fe48cc113809321da0fec05f80d720a205cc93f928b10ba4e5c59f485d8a8e386c0f0885ca41f151c907528b8126089c1a390ed07f60374257927302bd49fe0498227068e43b41fd80d701ba0684374822701264944939815f095e135c55d924795562b042a393c9252907be2cc81ef0f0f3f4441a85cc87f7089c04990ed068e055c3c3924706ea0fec939523194ee29ec9188a6e9c37386c53443fb8126156c1fd8e7502fe14349ab926aa48f024c113834702ae43b40e9817f24e5386e3658e1aa423080459f41038a8e040a899c547226544961008a308f0f024c113834702ae43b42d793c324e51966111865882631e1c0984777a24a36da000c605085200043bb83eea3ab1d3c18d86ad1f013a9e0ed81d700b6010475351d384864e9412f51d1808646de30c825ea35713bc2748188a34b0ebc1ef51a1833e0874923519d8aaa05fc99551918d7a0d4a8c0c19f24a139be2d080c71cde47f28bcd0b302f6207c8bac79f03d945a605b91cc80a7154c02951598f3e21fc7e246758cea0b1a7a8c4bb1ea1173e2a385cea2971d5495140a5814a033a72cce3f1cb209ec71551279ae60d7472f51259bce0a0470351218c7646ca433c17510cd44760cf821d1edd443e2ca84c10b9943ee2db8595232143a62d786ff0e5943460b48180a10b13a427686de96cf041419d821902b63d240d280d68af3041c84282230af215f425485350421205625d8373106620545b350c1833e087c10b50b7801e003417282c70be60d52441c60b08d6220a84dc02b0c0211ac82fc42907dd204e174933a8f4f38341eb8de6899313245b441ad832a06b228ac0eb20bd0dce0d98f8b06e505663d381591026145424f4b678b9a173c2b08b66914322841bd50958ea24c42842c223260914fe29f90d0a0fb04cc98c50518ab64c4a0d7c54d035d198e32f8662a08713a495a4fd98b5e46da441c03711053db625c928a8ecf08fc3b34f5189862dda742d1690e9938b622c867898db06647a84b678a2e127240ac5650b991276079881509392d762618e84929f253c0378ada96b718643bf4b4f8dde4e8c1304b4b87ce0f8c24848f789de13b41aa48698d5e12aa127cf570616093a25bc4b716991f7e2a48191075a475c82185651ea113162a384c48edb151c864445b88b602f22fdc4eb23a913262648b4c8adf1244246845709c114be71e8e7105aa33c2264c4c312e112ae08484c908ae12aa262c593265912f6133931c894f16fc84a445f83663e2c2b8856d22e90ffe1ff8508821f043c99b440d8ffe211a1b9c0f30ade146c24f424f88ae131425341598f4e3e2c4098833252d03f61278373169612f4820852f083a03f4035809102b22b5c323840d038a0244892440da0822b5c3238a41081a2d8c218c6cf216641f4375440da0822b5c32388f511ee16c42aa90290a121b1436986d507d210c4206840f16ba132437086a7229505660ac852f06e62d3c1b98b4b097a14bc2a580fd0122155481486c52776290c2fd8599223910c62a586eb10d210c207ecb4b097a41041b98b6901fa05661b98b67148503f61b98a4306e612f4297854b169643b41278b5b08be05cc0bf80fd0207166484d85c881fb12bc25b8a4311fe23ec22b876d0206)))) (q (q (q (ReplayFast.packedGroup 6 0x10c7d0426584ca039299bc3cf054a0d2a6eac2d305b23754164933726bb0f3c1c742ef81560bba9abcdb7266f0b4c6ec531d8592237c31191c5266e4c4414c931ca66f4c2414c8cd6a65b13cc70b532b854a07141bf425d80860972992c5f30dbd249e1ab823c8193249c06480cb123d249e49380c5133127a623584f313d14c7670482d51bb14c4e16493132632293c669861f263a1dfc0288043264a0b346ae8ddb18ea04a49958de109e6261c948872b265a032c365897ea65b1b2c49e532b8c3e4c6a992d319149e334c989861f05924c9498d8ce0a64b4c645278cd3263a014466c82c92626187c3bf8cc309e64aac9928987065a2d945ec8cd6a64b1b14948872b0729334e9928cd30596333a992c2d7059a36c298ec2c926764c4a527d31926260b246ea8a4f0e561a6a527ccd505a236cc30f82c9149e4c6e39386d90be61a72527c2c90c3e1dfc6af933b1be24a440288de909e6261c06280c9149d4c6616480eaa6270b2498880eb26114c4698882db05aa3752988cddf059a37ba984ccd519be0b3c6695307845203f2980d03b25e3153c80c52d9877e4a1e3fa903b2031139e8c28864869f1b1c1a784e68f3b422c3ce9016873b065494340a1873a079405052d38b32078c06292d2a56318441f891b9a37208ea948c051252148a61a4809102ad127e20784b9093d47362d292289ec7041407c92771ec6055a237c79b0f3e203443f87130e1e15b4237519ba75215c49c650b58b4a466a5fcc59f17f104be0ba90b503da1e647e8903b0fe606a409783c2a16b04b409583c3216a06a2335c86310d621b47e8866b0ff205d40f691cd03514a560ba924ba53a06a2742d24b1d094a2e00a80e6a4ff20141f9526b844a415a923c5a3018e4e12919c58d042148c62d7858ea4330b6c70452118086074a42fc19f0436401c42f907a826304c42e651db8d5e1d2a8e6c129078502860bc80a08ce319c42304c57833e315a5a4c6191691417e29c843b03b5210e302905e8bbb0d5c2498f8d0bba210a8e5c5ad07ea12228d6c3b5022e1d3c2c4858d095a14d410c519f812e3dba8b7d18506264522870d0e10b95458e05d866d256144be26f902509c1422632b82a70552074a3f4c6f90d960d343f48565211248944398517225d1fa61c39075271e1fa28a9c34d152544f636586cf156d44ce66a811d18ed44961cd8a92a23f447c6d9495788d6255a718c2d51c61447e6ea82d119a94476367898691e30674478466f8b821ce43375101832a47d40ba87890f1620847e8856b0abe07c287dc4e521ce14763cf851ca197154494350878d9244148809086a1070a7482450798b3e432a838c29521052bae14c8aea9e1b0bc49294e698c1a0b749644e659e1a39a43058e649e1b18443068f0ca0c71b2c78350518b524e62822c17523b501e637d83a9069a01e47f04ecd8b32472a442c8851d9a0f1c1e28eca9d9b221477a83cf1d9922161e983cb07ae3b02399d071110a1cca62bc21f0ab2315c8604e1b82ea36961d1863c995f1fe482c4c579d4e084a3f6c6f90fd930ae0d080831edd27868e6874e92eb169c7b18436929f036c07180268ff712cc94a90fb10651eee10990450431177e1f085de89d71eec4214073a686143c81384850aa6458a038c4eb09da160c2c287fa80db01c44a7807300da25d2038c07113c12e8e32f92d88bb315642ec4b87829a03aa59bc35906ba3712575c2f104b51ef630c8c2a80cf197c15f406580ce09bc032853884cb0054006809c8243048466a4099802a003404c4039807200f46d240058f7a1f1c132800505792ace26b85570ba129ce11492ca8a9b15348314a5187661aa246dc19f03b64c0442fc13d0fc7079c108470984564b2a236c5a31f1e4be40b983e908da07b22bcc4cf0af11ba60d0821b01fe084235dc0930ab616b41fa87b709a64f0c224817d1936036489e4695878a0dea2f8c2d3195d171e6ce83591dd1165613a827f1cf510e66b583591bfd102e8b784e287f7105422641038016005c0c4905081af10e41e9822708720dd420592f10b2a035c0dc9251044e491408183fb01260d1c37485c714a22aa459587e3170d171e113859508720fec205837525e2035c0b980930206171a06bc0930ab641440ea819d01ad171e92280dd068e1ba42f885c7078a03e22f8d24501ba4a4c1c692190be22aca2e3c5c724322cdc8d88ba28be32e847fa8b368b8f2aa490c8ab28b2b024c113834702c2135c0ab80f10206171c86d85948b8f10e40dc925102060d1c113809302ae03c40b084d70b2b484455d444b82d207aa21cc10308160fec1138093068e1ba47b781d3223a3dcc0ce81a102e610e497880d702ae058426b9273009a013c93585950626112c17f4595844e1904078834707be0e349ae875905fe0c5c3a786f515764e2489292970b2a3fcc59b45958a8246b221cc22701260d1c37483fb1ede06840ce8f73223a040c205843902ae05841c680fb09ae4db4935864d0b2a094446380268873089c04981d307f63dbc0ce85c682070fec113809302062f647b781d3033a10e42e3c0dd031110e6081822701260d1c37483fb17b2074c7b7819d1ee617140ab816126da49ac326838d087216561568319061e0f7c2f882fe887309440c441038a8e089c04983470dd20fec20592f1020606840ce80d703de) (ReplayFast.packedGroup 6 0x3d840f644d78d9e216a1cbc39715fe0e3c513880109ae03ac4b1869b0ed6256c3ba8b07160a452c8f68b008eeb031c6718cdf0eaa4d5458d476b89ae256c40084d701d6258c3ba876b1606168c0638455177a16e458b8af30dee078c8f391fc8ed720044b1876b033e1e140638ce316124c342be83cb04251e164008b028eeb258c0f08f4f162d135e9cb88010ab2135c92290bf01260f740ed8b5303a514560cf810504210e5e57f85570a2a2be41cb9055163240e4579451595fe289c4e0851522be2c642ab905722862c5a28aca271382155c82b88010eea1454544876b0eaa1e1228ac55720ae20040f087b90a2a1e143aa869b160e4d544af84d7272e38645888177226a1b246b384671c2a388228ac7b90aae415c40087eb0eaa1a6c58393550a291fae400811b01d61ee49518ce3018e416c58047b98aae415c58b4785a48a256a3bac7750aae415c3c28943150e4e5c84e8a828f0b07847a7855720ae25747fe93970f12459458747758e5e155c82b88010ed607848508af48ed7046c0758a870fd62a0434d930b19bd1d8629392508ad73db4412856b237d13d6410881709e9153607984b9081e06448b0854c8e2f16a43844075899e01d238ad28f0ddd1ace36e872c83ff07fc0cc8f6c8d4b1dac890451582361452351c1e10e2d00460088be9086d07f60f090ff197207f233fc53d1fa517ee7b0923e8bbf3a1c715835b1cf917663e9878a892f3264647827319090fc63ed8f4087db01048ab43e181563c821abc6cf24bd0bbe859817b23e10a6e207819521f50a46873901320c10a1e371835284cb089c8be423f9d060a0473b423d83f620cc28b85c88453134c24741b78082061a0b2c1c5107e11320b1c549032a431a0a6c217042a14dc2c6924c826f15542e1819f234246742f7918481ef008401281eb0bf502860f090f880eb08a42ec40598a86028201dc40f220100b601d802d26ad00ee016803b1bae380a016c03b005a0b541678dd50592016403a8cd91eb23e7a03ad1c504b218947ad405980b236cc6678dbb01ee01d46de847d01d501d607b8075266e31c2092c1d1263d01d6300842b00ea34fc09283071b5e04dc1858dc2826f189c1f8412584fa0a1a03ac06b01e202a402a812500e903de300811b028a04dc0a68c711a7e36f4054805500eb01d46e184970d4a058c07b407598e234fc2158075061236ba03ac62904fa19249668f8c80b3016403a41638fde1e1202cc1631bd24cd466a403b805a0b541678dd5059200ec02c807502c633549c28dec82c70a64841825919b901d69ae8db280b34d5c01d8e07005a0b5433d82c900b2420c984405985924e1201dc02d05aa0b3c6ea82c900761074214842500ea01640b182591f42010c62c416385320a7c63b40599b66333c6388059054a00fc132409d8aaa408203ad357007610a401682cf1bce3c3463c4059828a053463d403b805a0b541678dd500ea00ec6d9825919a900ee03a803b04b200b403a803b0c160b5433d82c9263a3e84786825b19c2002c0268c590bc2330c3d787fd06ae08f41378cd0807700b416a8dd50592333c02c8daf007602741848dc302c611945c38dbc82c7182c0b183ee813b00c4638814501d500ee6ea8075005a0b5466780591b5e2f7c5ee860b08c60c246e1816307de00a4018803b18e2356c0a2805f221a02740db855b263d058e313865f0ffa200c41588530d4619fc6e3872f0e163eea02ccdd500b231c404cc27d1085016614886291baa00b416a8ccf00ea1904305865f0592051401f8db718ea34fc07580e508c6026402c81c51ab5016602c80a904c60f8411f85df07de1acc3fe83570ec23e340b1816506aa3732148cdd5005a0b546678075059200a4018803b18e2356c0a280e5013207149ab40758c1600b416a8dd5059209c403a8029006200ec17782910c520a6c6678c711ab6051407580e5232e118c00e8d3f1f1a1ee43ff83ed09e2062214dc2ef05320a6c63c42ef859e36cc63b829f1bcd01d601682cf1baa01d43148db100ea18a46398dd500ea18a43138d5c80eb00b41678dd500ea0bbc6d8807505de31cc6ea807505de34fc143c3071b5d01d61388c650c1600b416a8dd505923e346e4884710921ffc3ba83ef08c61c54148805500ea046c527828701d6333a527c0eb19a11c56138802d059e37546d98dcb149e0a2c08d871518ed3726138860b0c9136c66d98dcb0512379a6aecdaf0612370a639c299050e373a148c29118e60a1c638429185220a6c6d74c658c164b3a177c271108600b416a82cf1baa0b241778c650536333c69f8c75807e05148cb4c65859236cc66a8d4100864e0a177c2c918e231dc62c8c6500920bba421c6290852182c1f8d2cf047900b66ec90371bb6182c6ea8db10cf60b2498e8843053e0a641508c7526223774016930907e23722421cde11f42096c007804d0bca210c6ae43f1908e357402483f08f5f00ec3d750379baa36c46ebc051059240da1f8c7ff07e1210e1ae83551bad18262d6929087e300c421483f1108613c42318189003a328a016c2c91baa36c433d9311261201243778de10c1200b440188491b9237629c2c619238937261388289054237246ee862908521922016c02d059237546d8867b26224c2402486ef1bc218243d784291bba186413053838266465a9bdc2c926db)) (q (ReplayFast.packedGroup 6 0x379c16c82db0d6636fc0248cdc8d670b6c16c86b31b5e333c025803f18e2210c6dd46b380a2010c0248cd919a2210c62c44db958e041408b895315ca2b84486404581d2217405a82c70cda17cc2f183af2292044496d81170cea041405d819f1a4215f48ce86b312160f4c0e9803f008601141aa849109b627867c292c08d671acc1ca49199da634cc16d8f149217156c04781d490bb0ebc8a480e90176170c10a82170afa161c2c681e9276e3d3429a81a5256e178c2f584ad25b60c941a083d7067a489c48580eb009600fc244885d09c1243650f8ae5137a2c44567490b817614d4256890909be254c50f8ae515be2b8486a4909891e13841fb849091d30f4c67848cb86b237d2074c2e305da0b9417582c911960ebc8a4890711d20ee413980e9075e45241ac835f121237d47938e0a92130ebc8a483d306a237fa483cd5f1b660d641af8de51e4e37c2074ccc31ace03a473448e99b720da41a88db49197373c1e98dd291532a8c3648a9c912b179488448938d5e46b239bc3b50d5e045c74291ad0e6e2782448c6af033e0ed408b91ad043214cc894488f8312009c0d08870911b087491c8abc90cf0d341d381e50332219c2b1907489eb150427285b7081e13d23f7c5ab0bae1fbc2ac822e911314947cb47fb832a2082012c3e3002600940c093750a1913de0cf84f680ef01dc474426586ea09923c6c96319c11dd61169244884f1e3480c423d81263dc20acc59903c212ec079815906e608f203bc0771179060e2e0888c80ef060c2cc890900ee151c3ba87fb111e222480f85c9201612bc6408426911f1b5c4658a511fc224723fdc07703061b5c465877514a2247444088a88eeb242403b818303c6246437c87fb120e1dd444789188ff7151c1f1933d0ff620d23bac8a921ee1dd42d6890c911f2ef49d8890a8eeb3fec3ba88348daf151c7664183922201dc2fc85e7117a060c4b1891915e6243436b910510e640047f0888f1239060e45e8077002600944548893123233843ab88911216060c48e81772146232c1d783a91b41224e45e83e31822242c97792f902e61b1467648918b5616f48af8c74911f08ac91e47758b4a0f8c1f38fd11fde07cc3ba87128ff73fbc7e8859903c61be48fe87fb0e2611ac62683d917d922365288c7490530ecc690475b85424da2213c4bb112501de47f8d01084e01dc97a8910873f086c0cf8c728523086c0cf907e80ef109c47f890907c60f946818d0f117a078c14888910aae01dc414888d21ce43743cc90eb00d6454203bc5b711321d6c37d839f00ee223a414cb1b21862252148c911117a40e448e8cb9119620a44548195052120a60f1801300422c6c10f891910021be441489069a1f22f44858d031a1e24441f192ef25f205cc3628ced1231343e21388ff0aa60f8c2d7850920421b140b98f3b0fa61fcc82c4d0391fe34063c288bc99db169480b8caf8f3e21fc8074c658fa63cea213c8bd11fe109c6324c73876a493a632c785122113de10d924e884f32bc9b889050a96109c58d8af3123241cc4854427917a078c2a58013004a22a4670890b0306167c0bb8c7309ee43746328907084e10a444984d51b4d33861f18013004a06049774cb99f9622f2657c8ff20722472642ce711a720b4475a4c758dfe03da639c5a307d613da632c06f21e91e163c2884a977b16b464e4b8784464eaa5a9d2ef1e624be258dc5c10b561bfc3a890ad01ed1d6e1f1801307ce00842d48f5509a21d6c24584890d260392588c1e30b323e0c06290c4961f07949a34a87950e4acc1ad9126949f293c7208e37059a33b2199c12906652c2e1a092f2961316343964b07875e3482582c6c5220920a608d85b708c611542d1923f018e039c3ca8bbd10510a4614888bc96070d341cd8ede9603153c943905895ff078457ad01521912bce2d38c9c950f4acc6cd83591cbd0a8e15191d0950716142bf85389503037c0458160949f293c16b82d11d21293e68782cb1a0527064c88ac301e62e724afcceb1a020b4c692495da78a07b24adc2f111bd25662d79020928716a42e847ef8b5617423d7c7ef0f8d180e30184290f5d248617293208d6f197c35b4847823e3162413cd0d19d60b2c6804817869a37fa31cc3af00cb170c082924324a20d043f5858703d2149c29b80650bd618e416383228fd704149218341063a0c940f490468f730d041238245020a0ebc18e44a78b62129a3c8c3a90f723f821cbc2110b1640aa14dcb17102e1e445138223212a15e411187eb0ab2154429d8527072e0a6c9288af885372bcc81c8b0b1622270c2db829a8fd7415c57c905516320e8c57981e3104d1e4640b8b17144e1fac1cb88470eae258c95189c1032a1e42423c7eb15f216ac4a18955108e40e449092ed12bd250e5798af903c6416481c87f31fa248fc4a187511631250e85689588fd7089410f8af90fd6250c57981e320b21fcc7e8923f12b3270482c87f5207620bc3f98fd1032a439c79c916b25121b140b98f8f23d1250e1128af9043e16ac4908955108f065482c87f30fea3f4487390cb12b11fae1128af9043e1d4458c83a30fd62702415c12903d91d863b0926a902f2a1491c8af28f231e447068bd9158d0ef637f83bc8fff05d490a47eb82ea18f23dcd20924351e16657883c8eeb19ec8ad45fb8bf6443a3b5c0c7221e) (ReplayFast.packedGroup 6 0x2f0c17d8c1909222f4460f846b09e62b7413c9071181900a62158bff182e2ecc1ed8c130b0613a42bb85db0c3219841508aeb18420964824876526d200a45e182c905f630642488bd10252307c23589e90c1e20140ba878101a9176e2158bff17660f6c6098c1d050a10145e18129081a0b2417d8c1f0c02180c60c8429213611ac40188531092176c324460388562ffc2c184e909de15dc8bd8fad00a2123c0c384d317a224ac0bc8986881b3074202842b17fe2ecc294851f207e306422684290c062d3c9b38c21081a2f42301cc1917860f6c60985830aee307c24882db15f510365d9842b17fe305c81f8c1908520f6c609828509d213cc3018adb0ffa0a24493440587b6304c5d9828508562ffc60b804905f2101412c8c4d04c21bbc81f828917a217fc6108c19181a180c314840d0c912dce30c804905f2098257ec4d302b52bae15091b6948f13a4294851f089a113c23e917a884713a4277842287b710ac5ff82f108562ffc1ed88df08562bac5ff43db88562ffc61083db148e2bae14c8c16948f10ac9ee8bfe87b710ac5ff8c1707b6307430c8aea87b72f442158bff182e0a647cf8c1909e6308c5d985290a5a147c3208429089a2f8c0ea83db148e22bc5e14a4789d22bf42c18577017e291c5b9848b02aa0d2a523c0cb148d2f8e294851f184619042268bb3183210a42c184e90aee01b45f1814902aa2f0c60d848b08ce2dca611c42b17fe494c21582f117fd30561aa8c1482a7054c0a382fe9823185c224440589d210120dbc4e909de07140db466189da13a43304927924e3032215c4e90856308c610442b86b63042202c41d085210ac60c84051835308e36d87211845313602391aa969f1c9c5a74c1191ee30525fcc51f26892fb69d98d79059a3a825ded3b31d8d2e8e5d182d705b60b3471c4ba3974633bc1658d0697470b3c16c8ce4969f186c8424b1b89862dd2588ce8d1e3609f465e4ae395c634bc78784691e212b8e5718f1508ce34e2571c46508d634ca308cea51df23c143088d2895bf1fbc11a46618c2a1b72315c56f09c50af6330862b1f6a0af2567cd171a21209e4138acf1c7e0b3471a4acf85ae0b447474a8199a6447a018c221252500060188000944b130473749ef89a62a020a6c3b3029912f604084bc807b00f49584975844e48a23b3c55112e917c630685f08c230b543b343f38c220fca4e4c2cf17451f0617487c0924342dc49045438a862fe24ccc599252d260e97b807685db0bb49db4957a1e601da216c54b085914662db851892a70aac76a49238aaa3f6248cc5ad169d1d9e32f8766921b16b49d749078b4e45b242ec04d03010fce01e83f290870abc0e582b08fd707849cf4703833e39d407c41fd833207f2355c03f015e4baa340c60d1e4519560b78f2689b70b6416d8cce892f09e424b441b86b20d7473943ff8b5a0ffa11fc6ab1db9082e72d82db19d503a60748c8f1cee0a1474140e981d209e413d8ca881d3326413e8ec480a703a40298e5881d308fc715405384e609dc762401b848e452427e92db003604442284045995a09d4730400781d2001c13881ef09b6011404f8053150e091c1ca8a510e42171c8d283c709fa0b1c18185f5042e11448d08527031a0ffc6b9885d041605ec4d189950752394a105c99b13963ecc4fa409f8b620e52029c00704e203a402283c509fa0b1c2fa8247079e19cc192916f00a617cc2f585e307a61b74381839480a716b41ff855506f90116074800704e207bc05d82470b86106c2748045079e0f1427e8675058e1fac2fa8673064a0e548b785af0b1e014c32a820b1062467404f404581d2136c003827103de2a1c02291a50e420e52022c41b01d2091c1e384fd058e1fac18185f5042a11442be839500a6011220dc0e909b6001c13881ef0176106c5438843234a0f1c18284fd0cea1fac181874b2342489c91684df25821a042e38d7310bb394c0ba817925bd210e1e5872109fa0b1c2f19324883703a426d800704e207bc1e983cf0836210c59b86b2908735c4421835f1ca1210e75e8e7f04e6393a359d2bf1aed12ce2598982883703a41e284fd08351a0694f89f689fb091c0068021016a114226dcc91058e0ebc2f9914906a9106e93282c683df096c7d085e3001a0b1a022c00704e203a405d83d7078e0c148a483510606085491384e3245a15f42c68f8525f64b02003c0e901760ebc42e8117020a0c0c05a86752292044496d82c70bc617cc33680450bd6196c1ca84db22921aa41aa800707a61c943908a87238a014402192911212074c1598e0903de106c5298175199228948e48b9083df137c0f784fd02f205d452f44fd999211a42358da283df190426f868103de031c66d929f25a907be4ce81ef0982483a20dc999139247244f740078d521c2c2e183b907be2f6437384e90b5e163c39680530416106c29c84fd000d00be306802e8d03248c48f91c91259001e0298f4724f612240758f850d02010c00386b31c32210c16d8dea908734c467b88431a591ace787926d1a66255c78a468181d6399448c8ed30d023c5226dc3950eae0f7c9518bd8808b03a442e80b5058e19b41d7914902224b6c18180452292136c56385e304b64a8c2f985e30dba2b8c36789071b8a0b6471044db8bd6178c32886b2808b03a442e804509b51ace1e98ac71c12))) (q (q (ReplayFast.packedGroup 6 0x214c407488d8e0a1c1c7ed92748f4700941fe9235004a0ff40d58771111a00941fe81ab0ee22fa424a83b1048e17a412487050dfe05d436c86cb0f452236452915f1fea226a43bcef507b23802436c55124f9219e608865683f72a1c45083d103f521269808798902f3fd491a89ae901f1bfc7fa86db114244f440783571359203e0ba8d9a8f47367c6c183811b211e7600591548ef33fb48824771804a12541fe81ab0dea42642bd816703c61c1437f8771109249645cf47718b4a05cc3ce47439fea2aea384c17b02ea276235bc00d10ed16d637f875e8ac332bc0f8453d82e607c43cf887f21150ff635b83fd16411466037924a87fb009428c83fd167d146624a80250af6457c0b38a93209a273a24ac0250a3212549e58a30892b12547fa8024892b16340d58495105214640129235141d125628c8495004a48d44ce451983561254012857b0eaa457c38489931fea265224fc18d1bfd125624a81ab093e457c53144c5908a001224fc495004a127c95a8a0e893f1bfc24f86db0356009436587552671127e0d5849f140a1d54382857b0dfe214c633914b069a0632250c3d11de9127e2bd86ff0e0a214c0b980250a9e43243b8886d20b912760bc8a3e892b00941fec6cb20ed0dce2c6857b04264524293927c83f70ecc8a4903324f905360bc86cf1b35009637f8a690b1a00940a688290355053637f814d0d6e00940fd837316461bd47f943738dfe1bd41fe875506e50ff637f86f50af61c241b941fb8dfe15ec5518abd02cf1d54384414d8dfe053456041598c2e1854810414d804a476438286ff0dea15ec0f090ff20f205cc4248778804b00940ac814d0dfe16640ba8ffb0b6a20d40c88fd1212e2a52012c159029a1bfc0b38025169e2d02012c495004a05640a6822d0eaa05d437f86f50a9e0ec43a6849d03c2064486487891f1607ec0788e8507fa46fc4338968893b153c0ba87070dfe23344678a95129a41a40f1834d23ea0d5c3c58ab71fa21f4c91f8365155a1b149934495804a1d540ac814d0dfe15ec8a585d5030a1b6c45085250a761d341cc8175228a44f46cd416782b2053435b86ff1646219c55141598dfe0e440a6915f0dfe49745d4414d8dfe27f2012c6ff0dea059c0ac89d1004a3fcc4d940258e0a0d4c0ac81670dfe492437f815902ce27440d587390e861c142bd835713e60634819814d22923edc18b927d004a0604997861b24ee33a458b830b05fd06361e88ee882b31bfc5a2818d03561ce40ac870506a6205a1b9cb411fe62af20acc6ff02b222345a04159844e1d0c2c68d210d421bfc1b98495093a05ec55b81591729127637f849d093e43fc55b449f8dfe12742a3849f1fa62d1224fd0ff227912763cc881b098a2e9224ac969130e14f457d43738e0a1bfc37a857b109205cc1b989691fe625321b9c6a10dfe1bd41b986af07fb2cd47f98ab086e7166425d8159152a078c2a3918883571bfc1c8418d8dfe0e4439c857b0e121bfc4fe81678dfe2d1437f8add0d6e06345b581ab03c605d43a087390d4216242a7908f1742059c4c58373157a43243c4878b239e06cc7e88b99212e07b42b08999017e1264486840f16f90dce37f898b0b1a490a0b3c18d0dfe2b743d1818d0dfe2b740f1854f211e2e840d58175034e1d0c350858d0dea12741b98b8d157a059c293855304322df4078806f093e203c0d441678e821d0c35087050dfe16242c2857b0b823edc01293cf07fa124405f927703da06043ca81671e9206cc29c80f1227d06360d387410e721adc38286ff0af6170458785511912214c01285e1279e12540c68b0d07fa25fa0c6c1750e821bfc28c85a3212e1e6481d818d0a9e2d84864915f156106362508a83031a4a2228cc6af170912562bd8b0f0aa2069c37f870510a600949e785e10e724a8c0d587410d421adc37a85c1092a18dc7e0849d12fe2d5c8af822d0a3125fe2a885890b0a15ec7aa849124ee060400b816723651466556837312fd12760f185a30a321e5484b43738322078c1b9849d0f2a158484b46378bc216142bd927d2042005c0b383f9236500962bd86ff251a00943a087050db240c493e863702ce2a0a587c6ff0722078c37f915f2262219c55b41ab95ba1ce437f857b095e06ac5878bb31912174429d8557072208b457d84b916fd2ece37f8ba8969f219c55e4b0f895e2b7439c86ff0af6175c5d441ab95ba1ce437f81ab0f471abc5cc41ab895e1bfc2bd85d719121744291853b072212bc0f181750dfe16248af822d15f62e6c25480f1158206440fd87a30f4a3f4481d81ed025606aa57dc1e3211e261a56ec6ff214a2d1256dcf6d161d215e2cc885693d3087c9654927a0f60752429c5511f6d21262aa8fb68ffb2acc11747799fe62cea35bc6ff272519763f287f08c070ed43ae413f841204fc11a45db8d922e22215cbd718a613cc624440d8cba11ac34144058b0613a42bb917b1f5a10f424743db8e4e44e20dbc6b70ef2033a000c42b17fe000427684ef0052308460b81b717a20d7460a402989da13a490f400187b6304c2158bff0b0613b42748577176600a40d385db183a1034142840505f62f0c60f8129000230648bd8fad091e134c90f89870d9e3082000c46b0001176e2158bff182e2ecc1ed8c130b0613a42bb86190cc20a845758c2104b241243b293690016) (ReplayFast.packedGroup 6 0x21541e8836b869a363a0fbc97f071a20ac81f824b0a7e2d4c5f6853b0aaa154c0fb836b13a62d0c5948175032a16643b68421044225aa1b5c34d06d627ec0ba91f50bb20d821b5c1e3214a16644e189e7247226d4110892d018a431442b41f7871a20ac5f685530aaa14ec81f8b5312fe0f441e483d923920dac4e6817523ea1e243c58f8b1fa2414c0f68a91044207da1b5c59910aa40fc94c8ee91df2128441b836b06d220bc8f08e890de2271c5e8842919592fb62d7903f0e2a25624fac9f51fd2274a287c5af0a1d2f8e0bd817513e92f46021828b1f412f0e6bf8ea306ba3a6a5decd7d05b633125d9ce971a120b6c7594ba197420b3416a8d8a9743331c1678cca97332fb45de4b959d820b3c7794b8d85960b3c7384b8585960b5c6854b0f961e392230fc61f170a0b747184b8599ce0b4c67e4b7d9cf22df2415c82b203a20ac1e883d9232229d25bece35059e396a4dfc8cf059e35d2415c9bf10560f441e483d916d7063495684a096c30b6495745c78b8e3982544c701222e19d24f0ca89069a33fa4dfc82b07a20f641c6857f19e920ae415897e92ab43fc0f680c512891db64e98a9721fe404c3b6482b93c20f541e883d9071a1c2c14d8af10b322d8410e8221137e25540ba8ffb0a9220d47e88ecb105643825b0c38d14fe14fc57b83d907920eb42504b5785b234925a7ce3f1b120d6475c4b23803a003c0724b0f9d320b4468c4b059db62bee16e8d1895bb003495c4ad3815e328a568ccf11c920b3471e49e187aa0f441ec838d188a39847658c47059627847528acb8e561c748b14ab1837e01040c04aa385b630a232ac8f70ca92a0e1058e3e94fb0b6c72d4a759e0e36741af8e6093e7178c2f29117058d25fe4bf8a3307920f641d484a093c70f241ec84a093c33c1416c8e608c47188c8e249d99d823bcc16c8e5293673b2c75282cb059e0b347308f05243a34a24d6c28d209125fe29f8a6a8aff0d4c1a885f3003a0b1a2bac5750afe1cb24aecee506b63c0a486c2d31b1524267218e8e8cab19542c748cf9b0235f416c8d6c919b36246cc82cf1afd22960629178913705d42a7895c80bb01747bd488986524af416c82d71a71205e35b90d12475203e40783d907ae37ba407ce2307aa3b6a2e7cfcd0b9d1fb66e78e0704ee36da3dfc88920951e8e00e8dfa8f0f0134908477f8a8e1bb23b8c6150899021e113808703a51d06269869309190bbe1778a788cbb0e6c802865d077d0bbe38581f905de1ce63a0873685df1ce41778a6f142e41344db8fcb159208ac2d286cb0ee2452c92a8aca8ee34d2c43a8ad285df3fd45018ff50d960d341778a750b4e078c2d2922523921fb42a78a7d073626940b38a708e834f2c39ccad1247229ea39bcae7267e29da389c5ad23451c1e22b90e28e0b07640e9819f04691bd641a910e8c6f08b49d5461f9746391474a82d11a2916ce2ce86f721e10af630582bd0f7e1a122c4c59921be3cba2b0c3c70d5114fe1e486a88a7b3d349b244ffa6224c2224ac64d1e7911ee4af82d505ba38d2200cf2919450ff62959168816f02dc10c43f99d9238fc1ad8eb887df4be47bc8f8e86e73d9429f42f587a60f446f942bd8c1600dc1f7429d9bd631ec0948cda84bb187c17a825d08f60bd47d68f9f053a113a13ac5e125c5015e13e805684af029c13a82d10579015e015805684a700b466f8ddf05a23702109c5ab2619081e03b926f0d6107ee30f82fb0efd01b62cc878703d90096012849507fa06ac01283fd0ee201b42c687370a7a205a036c53d0ee20ff424a802500da205c0d5c5a50a9e4892085d27d030901b603b810b00da1bfc382928303560ec43b8870706a607ec10383d906e5081e0c288a1150e187c17d869683f71c141a986ff25061e8c0d583b10ee215ec446874d0c3e187429281fb20420612036c10b0b1a06ac92180770a7a1e8c1d88771092a00941fe86ff00da22343a685250a6e084c10382530729081e0f185a50af605cc0c281f10f3e21fc80786c5225e408410383f91f0a0f4477f406d8216095c2c681ab248601dc29e87a307621dc41fe8495004a1c1437f85890dea15ec20082132292085429381a5230a13fc1e98561265e0b9417c805104a24a44021831f121216cc26f8f8513c60cc47f5806c8ac30d4c2b081850db62a1a2b0c58d042645242bd856089ff1bfc1ca440187b206aa12bc6ff03560ce41ca42538e0a0d4c0d583b10f4622343b886ff0b1a15ec7db81710db6461c12b81fa840f16242bd912c8217203c18b830b02161c143d180771fb61d0439c858d0356490c29e83b10ee20ff424a80250dfe16242bd85c1072a094c44d820707a20d4c27f8fb724f64d0c0b88553230e100412b848913c113fe0f185a50b121bd42bd817303e21e7c43f8b050c6e44bc2a984ff0e2619ec2448f851dfd226e3d181ab07621dc438286ff0b1a15ec1098373206644ac997861b1f6e011c17f425383560ec43b8825311420f7a129c6ff0db61dc40c28395021604440d587050b1a15ec103835303f605c412b825323a5203e38287a300ee3f6c2c681ab07621dc41fe8495004a1bfc2c4857b042a3d2410c8355072a0f442b081850db62a1c17282f904ae3da489545618a4e078c2d28fb724fa05cc36285608a7b06ac8af8771092a00941fe81e30b4a14f438286ff0af6)) (q (ReplayFast.packedGroup 6 0x3f2c5b24ab781fe01a24f8c76913e218dc59c47fd8ffa4802512c563273d110608b8440930f065484f476996ca059e0b38a5e8827156c04984128657152c8774167930e059c5288ba70656258c5cf90091671059e59c898702ce457c5bc4167973e2ce45d2832b130e067c0b38b890a8e28943b44987930e0cac55b896316722ad48068b9e956f261c55a8b39174a4dcc8f24987956e2e944c38b38951f0ec48ed49879fea2ad2195c32b14bd1d86005928a86572a3c56d832b0eae08940b38b890ec2261c0638ce3071a03aa56dca8f16722b6c55bd2fd174d2a3e4f8832b151e2e948a1915f174d2a3e4f88c17182a2adc6088f4f151d3056195816717122e9c3aa8c19130e2ce45d280c7182a47f260cc32b045a22847064c1783c2078c5474c11a1422ad255bcb3b21422ada440d22d09bd1a967f78fd123350cae3528b3885bf0cac16f46a594be27c45cf86a5182222045d34c119ff620cc7c58ba514a23042352ca5f173e1c2c352904513e12e4e2d287eb0d9645620b3c1671671219e433844e82cf059c52f8b79a3922e9a56dd1b11569059e28d85a922be1d540b38c171eaa16a42ea85d7248214ec263898713e22ad45bc8b9303222b6a60bc5a902ce457c0c58a5f13e22ad48268ba4982b305c3ca451b8a362e7a3b4d251130d1bf61d790c08a37104452f44eba292461410b4411967230543c28b64833715a437e876903361044410449b869a401479f838306da15b437e851b09d6126a1e0c2c320d10cb6062832d0781305659c8c151832294491a8ba498332ce44258833182f3e2c6084c15967240245d34c138252379a608d17115692ffe4378a0c8cf319e4161838e97db062c1ef4b779396014a5bac2d31db52c06070869105fd260e256807690230364869463b874615241df863b1ffd1b9e06281ec8d4b2cec85a8a2e8c77158c8cc4163a07a058a2b5c56b102118de0ba8b008b37025c15a45738b3645cc7ae44558d4a18ec37343cd845a452c1e6939717022ffc31b8b910b42152c9128b46879b2ffc11693970d3e133c1e68b770a9643bc52c43cd97fe08b49cb85510c6e4a8c34f898325fe2fb42b985a108aa2dd42a583cc96eb08b49cb863717fe15cc2d086cb214d15ce5ba854b21de294a1e6ca490d961bdc2dc90ef22863f1428889e510fa15cc1e681e1154d30360bf888e97ff08b497f8a69045a4bfc8a58be397c62d125f6c5e926ee0fba1e6c703079a236a5f1d1c917590fce8dc83f28e13014c074804326b51276384849d132d2f460af803f02b92e8e6bd8e7c92bf3624764835d1d7111ee23d8ea112be0b4472d4b9581da4aa25becedd1ce609fc65e4b3da03a278e4f18ee896534b7418e4af7878a0c8a55cc22706ea45fa53fcdc71bfe464480e89f59c4e0d7c6b549e39cc20d6c78344299a6e0d7468e40578852015a4f0c28d0c6a4f4a4e5ce6113962ff476582731d11276673089cba37a32b24e3d36115220ea455f44078d6e007400685af24fa143c2a98406938740bc03949bf803e30ca4c0c98104f609e4630498198b60a1467c497f98ba33cc13e8d1281db007400780ec92d726fc6b7495589d248c2496cfc31be5242612c8fa10086055a16cce9905b23ad246ece3d171a392242ac1750a9e4512415cb7d10551cce0e391ab192507ce00b800b0311006e399801b0ea607cc42a47878a7e02bc26d41f38f0e1ccc00d83d707a61c8c3a9872503160e3446e91d90b32078487f81f3275205cc05f80c52622136c05d903f03de12448bf898091bb1ccc00d87530eae1dca44dc0af25b51e1e399801b07ae0f4c39187530eae1c840c5838d10aa226c3c389fa913716640f087870a8e212c4fa88351fa243fc0f98173017e143c81f84da90ab48e451b473380360f4c3a983cb0eae062c5618a6b0e662eaa3b6c17b0b3e3d9c8594733923a246c5a390a513fe067c6908733042e264475392d30986156c5c04733833e493a1c4ceb91c960b64772401b8e461d5c399801b07960f4c1eb83890ed91e1e44d92191bcd1db67968b3e8037006c3998065a3922a4a00dc73307ae0f4c1e587210e4a062c1c6885500ca062c1e5914907ae0f4c38c87230e421c941c683512292006c3ec8909150e40fc3c39291125a2e846648bc30eda2372496c17b02ea272a484c7d9009a136a00dc5c3003624242108a87189a4b0a484d149048609842f384f7a30a1142032d14924a2041427b87b906a2149c93e8185150e2424032815700362f4418e4909809247142f380f890ab472439947878486468408b80770f0e4612415c9091c7d1f863c8899c8e670f5c1e9872307960e343998a3280cb0194082904e8fb3011c0248a868f1715545f64733875241bc42a89d887131bec0f283ab0e662e541c440879f424f74043461f97ea163a29fc02d0c3e14fc6f7461f805a377a29fc2cb1b81136e29f84db1b820b5c66f453f9b661f8466a43018602001a210cba30c3d07de08b80768317278c210821d03ee25fc29f818b168e0e9c1ab8ab883170e341ec83c90a7e20ac42a8421043a25fc3c5822712c607dc1d483ad151e2a440bd818b12a91e2e3c583a9075a29fa3c5c9e115ed1db605d8490884310844bf91c912fe07dc1ec83d1030a273c0ba8d9c884307dc4bf882b049614fc21087d91679108629f897f03ee0e345f181851056) (ReplayFast.packedGroup 6 0x15442d3806b00fa43340f4894520b21fc43fa87db105e06ca0f4c5a7219a4f0c4f4821f0ea2226444b819f07724c5c0be8c1b042207a464d8027097a0de4615407d80d64e4c00885a700fa0cc4539894a80fb0db40358011272615442d389e9033e087c3a8869f233a084c48e891b17222d1c5c0885f11b610dc80385a303c6152c8768173004e0ee41bc833f00fa099c05f8caf03ea1b148c9879886db01ac9c980110b4e4104109c99112961d444f441b38736174c79f8173025f451c9ca406b80224e4c2d3806b0366084c09784ca86631d4456141b3a726004403581b30aa2169c1988aaf15562a4c2d180c7096a47dc23687990f361b143ea880d248e0fa4284836b82e63cea198c5a713d2087c3a8869f17222e74257832d818e1c8423641b39eaa04bc400406ba72600442a885a700d606cc1968aab154e2a4c56185a3018e1d4437f9055077a47dc49187950f323f448a986c50fb61f5441787f307360db41b192690776098c1258a790652210a196d3930022169c4f4819f043e1d448ce8b470ed610da0d9cb0d20a204be3a8821f158501ae9c983b9023601ac008812f09ba2b0c3a887ee825f087c26e869e80d74e4c03b80110b4e0ee409789e900d61d445ce412f8aa22b0c46487510dfe3e1c34886d316ca1d1c37290691e8a19e2035c011272615442d389e9043e1d4434f8b47073a12bc0f1839b20b2197420787f10fea158c2b687db0fca06cc417842d065a12648558627093500ee2a883e300ee255c4ac871f161900469c983b90b4e004401d87fd0ea20cc42138175082900ee2d380110cb20cc401d812f1c3601aa097c03b02ea0ee428c837b04922fa41b588e680d705d45c88991168e168c0f1909721ea1e543cc879b1fa206cc40687f300d6031c2d18551025e43ac1e1864102463fc42b98b9c80774e4c67088a718ea32e2008c01107ea05d4198803b082b386c238403b882a0fd49c985510b4e1d442e884cf007511c62a78ac31722078457a441580220fd419893930aa20ee44838767045e415420a84711fee2aac7f38aa680230fd40088579007500461fa83310022146470d84708a334e4c6708c7488e305d45c8851913210fd621383f508e2159e8e489ce88e34e4c2a8822320aa27fa1fac33100224e4c67085510b4e13a465c87510dfe41542e88f8709ba0fbc36986a70e8e1d2c2999069040a082442c433187ea0cc470d83b90aa24e4c6308c8f158510564a583a513210fd6213833187724e4c1fa837b0ea20cc45c3892b19c205d46ce8be918b50fd61988b8712562e1c1988e1b13210cc69c98ce10aa2169c27485bd0772046c19888011eaa134485787b7204a0fd4117910b0d6e2fa4369871f091249dc22c912b0bfa10549108446873b2e0481c8b268663046c9c9855107720cc41178c6120a20e74213cfcb13610cc61dc93930aa20cc45868471073a1bfc34886c50cd500ee0ca854f23ea1e243ed8f41166600ec593439d9c360e7421387f50786047c5ce8567170111c61dc837b06624e4c6708cb90dfe1a448c88ee9076a4c3c77a8247255a227a198d3930ea232e419880bf084f0e743cc817503d90e762a885a707390cc69c987511972153c1dc837b023615442d384e90b7a05d409787190e424084813886d07da079c2c784711a460cc40948426997327fc81c89ce995f15442d3902107de3ec430b82b0807716dc01d4ca9877e3df479c476787da1d9a483c5510b4e49dc07386b7120d1c0e10d870285eb0f3c17a474181c21d020a0c14109452b4e1758ad28f7f1d443df4a3f82ce28fa611c555184504de10e813688df16842374c998ab6417a0b2c1c902c923c629888f091b7086c46d47fb8a9e1fea30dc61b2635324e123916e8fd716943f54847a3f644cc091884699233ca48c54c8f8b4e15441ce87a51e6d19ae3358f3898d3047c63443a5874a18f41df8fc902e61fd428b8f8f105e419a5a9d03f16a532060b9843698f70ed44464c758ea2316a639c105182a3d8a0acc1590c9d318682a8751128608ba493cfd7124d317693b928f05fd249e0cf821b200e249a62dc3b5261d31660cf821b1e692236446906c989326444b3d1c912cd30ce8e48b44910f0d144434af58b462bd2614ce111b720d6c6fb4c2382fe0ffa28ccb81018e1462610d1c916811dae0b985d38736174c32e4571a21e1dac2fd8c21106a05cc2b883e91fde4efc3884c21818e3cac8874c1fa05a2d9260ed003221d306e0be817f230930668e489cc982f15f40ef90808a2b086c28a44a9895201da60ac245048e0c724bdc07724e50dce06383728cf3116433c4965819625ea1b9c37303d91e0e8e489648343068403d81da8dc3131c37040f58f0603d227cd21309f11a4656d838e8d171a443454c119e920d525d3c3b51126452403b84f691270ed444981170a6e085a3a6c7230ebd16d63a685b50e9d2e967cb868920d12e7e6e58ded04fa31da240c4750902163a5bcc017033a46ca5b2c6af00ee3f6a53dcf3722491f4615b831e87e30d3479d91f30fa2145c1f842ef85de29ea59cd3b9167d2b6e34990b0956b041c7bb494389aa250a089d1b50226009a2b3c5b70a9e45ac25c840f0f1206cc2b387fa93e3059c28dcb651672146c81c8ba68a37059c5b289f10a362b6c55a8b39043e156482a8ba50fd30e6c3f44adb82ce))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5ec0b34137826e01ac191807d07d219aa09bc21f00d60cac03e83a5059203ac267806b06560e7409b832300fa0b242d7846d23920d9c1ba846f1599087e03583230f0601f4191806b06560e7416f80c5093204dc2d8839d065601ac191807d0592067c8e49257084e059c1ba8555184611b4566821f08df09344744427833e0b2492b81670aaa308c10f8367803634a216fc21d157504de035832300fa0d9c237806b0646308419186f700d601f41b383a5059203ac1ce832b026e25241648aa90d9619f48e6887b0f92109c1ba8a77049a0b7a213cd270c3634921b3c06b064613ac4c58427075a0e7403584eb06ce262a275c06b0646308403e839d06462e4c1b3c32b00d60c8c03e82c9026e495c0b385ad08da0d9a09bc32b00d604da1b3c6cb21de43f42a58879154a1f5441787b70dd605cc3208367049a29dc1ba833d0b3511be1d2899903c21e82236c555207e1c5404e439d80d627da195c06b08d9087e2e1839d232e48ca035c32300fa087c035875712c60cac0b3818502f603260c58d6a80d701ac064846f0f52059a237c4eb04560b241e68c5f16a603ac34d846e89d7410488183e9131d03260f08519079a27f45c9892a80d70324035432b83164bfa064c4cf12c6154493589b080d701ac26782c906561a6c5798c3305920f340758c5f01922aac065867d07a63492064c22b0b4e067c8ce80c88657308c115880115e630cc064832b154d0326115819f2392239c275406b819201aa27cc9fd0cfa27aa22fc17b211a36b2035c1670b3e05ec03589fc8193117c064446f87ae136a064c2c90d360f3406480eb0aa2169c4fe89eb0cfa482c692445f936227f411288010656279210fc32300fa087c22f93070c4d117e008897107d307847fe86590f2a28920b5c16b2551087e313803b043e14449be421f843e144a191c07d06462eac28689ff099e0f3411589630ab211bc4c88bad0fd60fa45c887eb0f3e21fc3ca85a50d3e12bc1e6905103f22e744e086cb08be1c42237c3cd018a26421f4c67d08dd0c8e03e832300222db41f484f902cd0fa603e832313f600445b68abf043a067c48b89150cba16bc1f446639d4e085a32ec01116da04dc55f43238a1a0c8c4ff43e9a33a13aa191c2c912c60e52160c2c116520c8a0f4c079167d01f603e83e90cba01f433181e88cd71e0c4c64663871a4d843b984271841197603e846d80222da21b7c35d06dd01f603e870b05360e342364659875a31b231ec4e9192118de00889708c4f00444ee407d80fa30cc88181e88a3349640b3407d80fa07a2238c8f103b507a623881e90a3215ce385838d053507a62b981e88ba74c9c8a645738a1a1e440088b2088e311c40f4456d930e2ea21b9c17706e515a60c286db11420532238c98717c510b60bb8d9a83d307a421684710a330e341f444eb875e13aa238c1e908e210b6385829b0a2210b2289c011154114464b1846d88da14360088b70885b0e3421643e9962a2bc40f183e883d30e540f48471026e142655f8499a3922a4209bc499160e15f40f384c5026e059c27c8509184113e61ab8b42898b238c8e4891488e300445b691c9163d07a61c8833908e213140f48064898b07a454b8ac511a2234c0f186f9069a0cc42d286cb10e621e491287790fb61f941a787d50a26145c288838b06c60dc4331860704ee18a426241e98ab22c1c37e83af0afa045c981920b03d111c6238856709f114262a091dc89f308941d791491402274c2d281e30df20d3492b8331244a059c43985170a96169c43687db0fca0dc44f391a9269e0e2c131930d0d621f42267d25702cd126e2aa8c9d1d4d126660c89fa88e326d48e489a688db004421bd1c9164110b600889c52392277a213c5a51fb902de2e180b6877b068c0f387ba80230ef431b8010877b00440ca91e1077906ce94285c6802300440d9884b107a1fe41df88331f1629ea20ac33f01221554274841503b614c49eb4415812243b4606917e88073afc1ac8e48842748e45a040118426406c109801120722cfa1f4c07915e1084e10981b308060fa444883b5109620d47b58415216627c220ac84b106e20bc2a386ed0d8a01dc0cf85550b5e409c0bf817d109620dc41785470dda1b143c288351fa2166460b88e7230d0fa620183b511220e7c4258837105e20d47b5880b1fa2151c3c286ed0d8a10541f4905d12d11056859905d16750fa62cc819f0aaa305c10c93cb0aaa01dc4758b351836143481483e9248e2cba201c785168d0fd69e58b168367084c00881b320b22cfa0d9c7f10fea1f6c9c983bd03c60fd441785af0aaa06ca1fad25913e10ef60088b3e877739d49e843a5818a25921cec0eb0b5a410a1b6d0db02fa326a198c5a521150cb6222864e8427084c00889f68427212c41e87f920b2273a108c59f0b462e220fbd1a708061cb20f4d0c103ee315a097d3a702bd01ae2a086c909f10046008803ba4ae27c2008c06b074a00ec2d38011219a04bc4b3806a825f01ac0089393207200ec2d38a9313d2087c34f8801261a12bc596832d166500ee01d806b207200442d38a93033e087c6d2919d190100ee03590390e5e16e400893930aa2169c611803b15260e74473819f043e152c8288b33081e13ac1cc8ff9077e18f42b487f502e62094417812e80d73f2c035407da4722d1a035c0112726) (ReplayFast.packedGroup 6 0x6a40d78025251a1d243a586e50dc60564429879d07da06c402686fd21a2174c2c741b1856a4b74418904d128106be02e92a30316153c8af8f55130a25e44a685b7081e06440ba928915fe1e242af8820835306a44c3806e8353002402e818f2546062c5cd800900ba063c95183c90316322425784e90a9e03048af85a90b7a00943a4874b0dc61a8442981730d6e112c2c784530f262b020c7c54f001203048af806f02ce167c0bb818f03521aa41cc91ff0d9e1f5c4a241a9801201bc060818f02ce457c02e8f55213a13942a7898512f225342db840f03c2064428e90a8831f059c0c7870b03270e34452829a831f059c0bb80c3030a1b6c3678d688187059c1e881850db60532060c80d00df267c004805d1eaa01bc0c592a302ce292452c85b702f21b3c0ca81ae80df0024386806f127629648af854c80df00243868a69127601743aa82252546059c2d98a6a801316a402e83910012131c58685d715be148c2204009836200444ee81b100220174004822f25461da47aa80110c6e1dcc5a64009836200444ee8637036201bc0088b5f0b6e0022037c39100de1bfc0d8801100ee01747aa88ed0182316c3b440c1832a004486787d10d8a031456d8af880df01747aa81b10eae00445b88b5f0b72002625c840f0ee6004447e88f900de153c2318b2103c605d494a81a921ea030406187890f1e157c4108809031e064c219842f0012191493f477380de05dc40c475780222d320d8ca43133e01740d88f55127629243aac54d14b106c602e81b1072215443d086ff1f0e01dc45d8c7a8363267c49d870d00de296452f85b7081e13943fd878903611c3602e8f55149111be2e2806b148501763d7805d08de17145b78a430ea201aa237c70b00ba0e42160cc150582009a097c33b24e604ba213ca9d002228321ffc961002224ca04dc947002224ba030ca990022282202ec7570eaa17140358a6914d601741e685b302cd01763aa85c500d61d5c53486cb14d60f4c1ec83cb08de01844cf91bb00ba218c5298fef084d018653486cb0dee22f445d8c571422018452985a110e9018645d88bd18ae284440087831491017640083ed00ba059c36d87f280bb20042d4855107fe3e3c977885320a2026c8d480610d7201722cec6f909ca16743b9870d0cf646bc439470d8df213942ce86c90ee61c3440e887c901b1714035480b94d6284451990a1133d1ffe59b8dfd06be36d23fec5e324f10a0e63b8ded050636ca3fccc791826335a388c3a71c0111be3d7846f148611bc2e2806b0ea20e42237c5c507b20f4c3aa875700d611bc1e681670db61c440c287f38fe616cc36589a3145a366a3f9c14d13411c461e6816703a605cc8918a6888df17143aa806b0eae0f4c1ec83cb14d229ac37b85b310ee1b2c0b385510fe6267c8dd88631fde1c442d08a53100211bc63c47f3a2ee0eb450847ef8f22268227bd14909ed1f460bb929d20c10e862a7801107421f423e4c3b5020a1f2460a80dd08a11ebe3d783b90e160e423f1ca53133e485c52f47d1a5b232a40b986c50d923e3c52f47c9820a4f1a3ddc01114d51ebe3c287510f411e6e008879a8f430044535879fa07228ca3cdcff714211e160088a688f07152c1d6906a8ef73f8c3b9c59d23d51dae2598988895312a445b41cd8d5e01dc12381cc8ecf2a8491c8b2089634a9c5bd8b8b09622e5a3b1c9f114bd1c7e59181ea8e2b05b41a844a9802223d21f3c1a30fc50f961f283e70951103629681d8866b1a3c5d241258c160b6c08f840d0ec60cd202fc05f037a049237ec6b9265d1bae49b801112d91b863d7922e8d4f002c00a80e48d3f0124591818112311a463a38e2d20d118de31b893a8cfb048c3e6457b8af61dea33cc57b22b919ae008899e8cbb00445aa4659846a067c10c464995b2004450f45f996d2004453145a58bf20f9c5b285a4839b0c5444641bb839a06ec29c462787520eb4549454d8a9a284230dc6e10a462c3206ac04900a21242068c0d1000603522f7c52b0b0a1d1a2d2c3e51305166e3068f9d005d14663418fa9014e0b5406945118a2248ac9644511806a325a286c65f23f20012284c1cb047113f621e8fb089331264275c4c1163512ce259897c898b18a4324882d0009119e01b812d08ce3e9406a449992ee25f2237c93b149201bc4cf446d88da0e6c1d18a3686970b241a5446d94520ea452244278b423f121d5d3df14520eac5224415926a03cc51e4409964a4ca4550439d81761224247804b0812178c7de43678bca17cc34b432b89fa4d8a064c96b119e0b2c486407d8022251c0638a9a80d701f4035832b01920d9c0ba81a70a9e105434a839d0a124d848a2439d8316006c0d39149073910560c5801b1c190fa616d8cd6874b09e4717436786ce01f21cecd6b05ea21740c08dc7008e0b5c67140c982ea069c1ce8167030a0e9400d80c8874b069c2b4439d8aa20d9c0c5905686cf0b241ca432b826e01f2191c2d714f907a63ff89f0826f0b241c7406b865604dc1ce806b064613141b383c524ae059c1d2849903c207a21d2c5550b86067c2f7870286cf01ac262807d06560b241ca8137073a0c8c1b383a50f16133a1d2c2c9072a006c1a48ab9203a3b2c113809124ae278c0b387290e361c9c9af88890d762bbc20a436785920e5400d80871cc209348e48acc843f)) (q (ReplayFast.packedGroup 6 0x4af20a6cb0f170a2b4207bcd0b05ba38f2079ca9f0022283a061cd8b1d9e13cc76c40a18b2e3d7a03ec57d0a4e31ca03ac6a50de901be0838ab50a6a085a030c02d1c45017602988d680b334a476582db1e09002602c80c325fa017400480c301e60164030806f079a059c3ba915f014201d403e937315822dfc1d08b9a80fb018402c83cd0db601f2050c0f300b201841e686db02ce0614450814d031d01f602c83cd02ce08b4364819280df0f340b3877522be10cc037939d086101be1168375161501860618059001201742de80610b561bfc1c6818b0ac215cc2ea87bf0a3e4adc989406180de016402e806118be1b6c115816700fa44740c9407d80b21504061915f01e6031c03e80a106ae2a4a03ec07d035e2a5203ec1e10ed901be061805900ba018411580f318be059c8af80090db601bc3d48aac80df176c713406181860164004805d0b7a018464492a30aa2169c1e480250e921d2c29986e310a62a3c35b84e909ba19c42c7816924fa2ac442787710db10186061805922be03cc02e816700c222840c286db227a10b44d84061830a1b6c8f1845e80b30e442d580f301860094004805d0b7a016420a8a7300c205dc03780f7085e0784008923f0f2a3e2c91c911b11c20e64987406f80b203cc20a851280c327c43d4807d02b101661c885ab01e6030c012800900ba01645598061254615447c3822307de1b1403785a3002206a42a7817515fe2a820d4c9c5247226a2030c5ab1566009400889f1030a07a403081a903da0fac1bd81f71b2907b60088373153501862d585bd044615e482a87bf06f6147c29390070ce2163c0f383511b1e0d34590405981e6030c004805d00b208bc95189f10f52018202cc0f3071e0e442d580c3004a002402e85bd06f608442a88f870c7a01640f683ee80b315442de85ab004a18f41bd84cb00b207b6362919100de168c00883fd03da031c1ff89251092425a0f6c01103da346c3cc834d20764bc44e243fd802205d44e28925069a320a037c01113ae2c742a7817523ea0d34037421181e627c4004821100ba030c1c883b503d200942d585bd1fca44441fe81df03e21e6440d90b286e700448f189d682ef002432e80f280c3026c0088a9b09e208bc4d4817706e622a4030855720a910ce2a0843323c602844f64433878226aa217d23907fd105602e90ad07210f060d384f10ad1089669e8d5106b23522100c6cf1e0d03ce061822525fa03cc11280c3001201741e681670eea457c100807514a62924508937314b20e860cc84f484030f3436d8167030a22840a6899e81e70e84061822522be15cc079893d12663fd449740f381860094112915f001201741e08a33082a3fd410080f3151e296a20aca130b42430c91281670a9e317c4c943c194aa28ac7fa8a0a844b0e44061800900ba089451d8a290782103e91c8a06878342b44cb8195116222cc7ef8c5b147d089611283ab942248e4519422580ba0e4485680c306f6002452983b5044a4a0403b8b03115a26549879217145d0e8616480c3026e4bf41ca43938e4e3b6a1b2c5330a4a219a14dce1708d6388a112c3b50d5e44420bbc5430d4605dc40f807d22e907fe6348c6283d313c4008849c835300444ea91e300c1030e40680c300ba06a4951822518be202a0d8cd6b265a389a0d7c1e30ed906a606181a90456059c4b186db0d9e064a0d4c80d00121f8a0c9c05d1c4d05668bc842681871e84237405989d216ac2de886d1f1e1cb40078689102d002602c8159002216a402e80090ab217442578b0d0e2e29cc7aa8637169a2d7c07980c283231a4c37f8b651f2e0f04348415980b2004402e80090b5227a438b8aa080b316a402e80090ab217442578b0d13d21c5c5398f5500b224d45038a39147a1054061c40f0a9616ec0cc856a80b316a402e80090ab22c344f4871714e63d5431b8a11149229642a580f303fd002602c805d00124904111822d09aa3224061801113e21ea44d440c380b201740049241044608b426a8c891326265c4cd86cf270e265202cc05d0012135464481e90186017400489430a4a4904111822d09aa32247aa838f0d260384246857b1f5a2b6c310819100b21da4272815880b31e6c02c419181c21a4c7cb833b039a0bfa02cca3714c2016450a4159a482088c1168a07032216ec7aa8a391452250c29d83ab148a4ba437d87a50f562094445840f0e6a28f4350861a818701740049241044608b426a8c8901861da44f88fc7084d030e004805d248208b41c980e109aa030c4a1853b044616a40ac909d140e1674514415981860e84008800900ba49041118a10818701740049241045a03063c28b6e80df17641b2400980ba00240378b0d0a4a473c03780090b52017426385d71912059c0c5861b0d421714061806b134203044d140c38316030a060c6f70ef61cc2037c06f018224aa037c0c100de01dc00485a900ba3d542de819309d232249518551044a0f441ea818b07922034012928d0e921d2c37286e302b2214c35b879d07da06a4345844b0b1e11d42e9932f26be0bfc96e82b7106226943ee89b683532d4c15a92dd106226f20c9c0c100de002402e8167030a064c38586c90db605ec6d641938326063e45086db211a05ec6cd40c1801203048af806f00ee16a402e8f550b7a063c27492a30aa20f441ea818b0792) (ReplayFast.packedGroup 6 0x1721b9c7431579023e47288e31522023c0f4411786e2044c1b988bf14262994460893d23420ebc08b81e914b615542ad84bb02ce2d64525437386e6044c86181671422067c8d08b070afa48d445b849a86e70dcc518437180120dc40f8838b076201aa1c5c1f1022621dc1d38b3e86e3044c706875914660ec43884363957e0f74548400586e20e2c1b1870f0c5a197c002860d108911064e689f91fea26ba20cc28308320db20c7c9cd134e151c0c7419b833610c2219c1f100d510b63a18b3e86d71aa403541138012044a198ca5114d5044e1c6833106d607c42b68112882b0e945a0436b8662044c0ca8a1f1466153c5ec920308320f4c2168a6514ce1b2c82e9225004a493443185910fa60dac20a442d832a480c1a6923514da0ecc940849e883348e45084113883207c4216837502262b341ee8ae6885b07c44fb411383e20dd4566873711ae2ba410e819f10520d5c2be811302cd106620c84279342267491a899488330dd420bca17144248d450e4413806a01aa1fdd20d12890cc61c6833087ef483453543eb9276267c50881991ea50cc6004833087bb0ea4901851720d50e964c389cc866307d41d2833100d50f361d38aba86630e940fa8ba904e20df459f8743112208740cf80770d960cc43bc88790c8e1f544878b7b1e76018c0b9890a87771f8453343a583ea298a1cbc7ef14d9058e4ca893302c628d21b9c1f106db4f2c51a41f583e207d2141d305141d09fe141827f18e20a146df436986da0da42ca83a4853b0a7450e436d86d2322c1398c9486d3327c2ca8e4882c7058c94d429d8cca288a13fc283050209fc63e428f94b2284440a893a84fb2df430c8b1084d7495c50e425d93ee15b453141f5a79629a208ac077021204520f8d0b5006a2b0436b90b51689066e3238b2681431514050419791de059a0c7d2c513a504562f385a481ff045407f41659eae104a07fc419097900d602d8011006a2c82078c5990ae100d60f1805b079a16640088547006a25c42fd884b07d62d5441a883713e23f44417855503e205cc8339028806b016c00888ff11f60f340cf85c30436401c8e4923524ae2dc45b789f109d2155473a88710e0631641bc839902e607140be83bb01fe1ba42c5818f006a192c1b680f1020e105c651829504d61b8c39e81651e8643a20c7c4190a721d14256403580222d341a688fd11f2151c0f18599096e2d7c2e48b8f241e20cc41a86cd0d8e190c3ed87e51fa21f4c79f9005070607d41b08197014e00d40cd40f1a1b605f40cf821b1cea03c403b80930522401c1dd810701fe0a3c0ab4131a39225ca083c02719362ada078c107072d016e078805b079a495c0b388e7043a067c414857d022746745d340f1879a087402d80f11052079c1a8834d24c503c61e6821d033e016c1d98217105215f4528859907d6059c2aa849b26ee476460b408f8aaa133a031c3af09ed016e1d783cd1a42077c10e819f00b60dd48cf842700c60234047817303ae155410f408f879a087469081df033e085c8a4859903e23f4441a85cd10ae3d4448289030225018e1e6819f0b32076c0e9853b02e6391a02dc3af06e60f3c1e6837300c608748a4819f042e170c690858700be0d44213811b0b8a016c08b930315c2084404784e11bf237441b48e0e80b70f341b98063043a45240cf8ca7042e016c09885c31a42161c02f83d31259018e1d783cd06e608740cf85c31a42085c2c3806307ba0c1c0788dd327aa31fc13e842d1c3d018e1e68373043a45241a88d210b1a162c2c3857d033e329c10b84270236170c2e28117022201dc9818027233a059c0318ae104ba063c024804d053a242c270418f95c201dc08d85c50866138426f855b12160fdc22683fb02e6011c299885b031e12443628ac70d861a2a219c3d31c39097632b88952542111448580470539018e1e6821d033e348410b8117260601dc8a48ca70222009c213837300c6161c2e185c50866046c125842d009201345cf825d121604a409684e1190d10ce1e9937e885b195c2ad8b4880c70f3469085870afa08740cf82172292046c2e185c5048a018c1088117263e46742ad81c902ce3d44270817b1ac90dce1d783cd043a067c2e185c51a42452410b8ca70b0e10b402d837308660c1c07887ed0263010c8e940f1865203c4213859906722b1c08b80c515c204c2219c3df0eb2006c1c68ac726da1dda1b9c3730cad10b61e6821d033e085c0788ca72292109c2cc85c503b6074c7b785550cae0624954804d085a0ca418387ed06722b1c08b80c51ea204c2216c3df031e1ddc3ac838d158d109e2138c4886e722549508c98802f002c00b8372884f46041e6d25d0022277492e83cc882b14943718fb6857f197c7c982be879b0f3452884152796274220ac3cd14a248d44fe43fd8a8e0fbe42586c51f9d0fae0bd858887cb01f40b343cd8ace27fa03ec221075e494403e924280bf0dd402f40ad815a1c7a1d0c0090e99088e1948222871f059c213419b8b6e066a1b9c88f03010af62778b7884c70104399425d930225fa117c2710e1108b612e917a845711ac15e422384c6125a108c11700ee46120fbc3e517a203e20f6c3a91de907a60cf866322290176122805c835f28143ef899483272ddc5da89d8831f0b24540936309b505de95e888915f6203a0acc889160a))) (q (q (ReplayFast.packedGroup 6 0xcdc0c6418388361aca011c4a9003f007c1ec83d7000a063412382430a7e17dc00f85e9000a063400d8696803f060c1e283cf02ee00140c68247048605346958c8d137e06ac00f8e491d320d6c16983931db9007e12382431e1200241218023003e2e3416583810e3a11e46048c0b11c622b42c7803503d506ae12382430492394474f82cb1d7d060e0bb8005031a091c121824913c61c9c0c18329110a06ac7288e9f05a63bba0d5c2451c25060e002818d048e26ca0bbc005072903961ea8e0c80333b2c75282cf1e09005e00c807b03a6004c00a801680ef0acc5ad82ac80bb28cc91a8021066229a2010c07903be2c1a009c8bd03ee004c2d783e30042151c02e83ef013901760108035002607dc1f180e502e6143c362805d24ce227202ec077002607dc0108035035616bc0c1805d11a903960fb8013035616bc0c180e500ee2472072c021006a47bc44e40779e5a008600981ab03fe2442009c1ab000a07dc03b83e3002617d401085e702ee2bbc07285ad0d2e1c1a0bbc00503ee17d42f381770b5a07a20bbc005002617d42f3869d04c201be002818d02ee0f5c1ea806e83ff1e340fbc009035622f40cb891083eb0cec0c64177800a06340bb84da83e30f54129417787b205da0f4c697169506ae45e801111fd06862a38115873641641a687f10fee1f9480f81150b95066e21c8dc6831b00245898a27006a2a14513801115f248341fa92fd163104562b28563070d044e01a88b0822329c40088a0281f70d6c6db40e98d3e03aa044c4db011214fa06bc2d51d31022e30c8f88811302bc8a7406f9b8e388c16e8ce280bb49844ff4005871a001400481f503d207d4002806b03ea0014004811080630ea41d38a14800b00c40048005068e017403781f112262d041ab83e480df00141a388c1230201f44d083c102cd0176018800917520974018c05d004a00240028347076201bc11092510f72224c0828537174e04540fb874f0f921ab40458089176a00c426c406f801201bc0c6828280df00240f8841880630ecc002822100ba00241a3811300de01dc06b80fb006227bc32b80e913762b340d58a1c81f7090c1c540d787660014110806f00ee0d1c08981f101ae00c44f78657022e03a61b180e881af090c4dc80531155017600280d7044e00940048347022607fc1d8805d01223dcc3a786af0d5a13648c18f8080bb00140ff91810012035c0fa88c70762089c01283470226195c39c821d02e6066c0b3855502fa05fc0d082c101f608048e9805c843b074c8c7807b0e9e1abc96e84b109b23bec740827b1d8507fe00280d7044e00941a3811301c20ec40ff809112ea3dcc8ea41ff800a21a403b83b12302035c113802500120d1c08986570e7208740b9819b02ce15542d68c2302fa07fc0d082c100a60914939419b801207d414190870335087607081d3231e01ec3a792dd00a608bc1728765063a04f424642138b5a0272100c10912f507b60f684991311077637d81dd20a507fe2aa8765251e4aec04e4005871a00120f6c4eb16f612fc5c5405b9a9a07fc091812919810016004800500b607b4118805b000a084c1d99281040207c419c4201822633d451a405b80b608c40028113086608740b386db0401016e02d83430462001408982df04260ecc1ef421d8aaa22fc46092e1043a0bba118c005022608c41e583d9042645241a8834f03e23f541b6434f94ca0ce62b689f884631d64118800500b60d0c08983cb07b2084c0cf8829042e467c2be8929093509760f8825c85bf001410e821384ba07c41098abc84bb4e445094231800a059c92b909314c907b60f481f1072e28d20f4c06b14c9069e62a8c4f09e62f6a002c0090009023e0be8170800b0014219800503e2023c12e418d874a06ac220408f804a016c047800503e210b20b1c0812381044653383dd146100160028339075e016c1a1811303f21d641ef83710222299c3c88a30800b016c19c8271059200940478111116a22e4518899d0df20d34365854f032a46ec912886110c621ac2ae85650abe1f6c3f2834f0fa63fbc0028822822348d41b6408f875e0d0c089821d2342067c44891490222467c03b892909ce07a404682510a4a44ec156405b80120b7c0c681a7011e08c40b1805b15c9063650f8163811e044c00483d507920f6416f81a702c607c4219802525021d24372819305ca2dac20a41638012023c16f83d90792044c0c681a702c60e5c91a81ed14cd058e0b18a30831b044c04783d907aa0f24250802525021d240c686e50326096417282fb0eca3a941c0861086e30dc410e842686e3283c509923514090b7e047837300120dc40f882df13ed0dc60478009133e08741b84373801207e41b8c41903e210b45d443638086014a19cca6314224a6c4198f8b22e228ca047c0090672023c08b89bb0ada287208bc1f1022d0ce619c81130eb2383219cc08f06720ecc8a4836303e2023c12e436394c6058c08983511fa90ce6047833903e2044c70683cb082a0f3443b433987d628ca147c28f14c5023e004808e85df0ebc0f4408f86e2023c177841703e2044c19c83b300d50ce646b88d903d215541358166822f288491a8a16811f045c0f88371011e0ebc1d883631579023e19c81f10226023c1b9819f1a4245248d08ca70afa044492b8167233a126c8e9838b9372) (ReplayFast.packedGroup 6 0x40fc0f8822102ce006c06481b0802b08840b3821f17b2087406580c9000a00c400a8009031a01f427c81d3012e2ae40f684e31c0901f60bc88cd05ce01f2110c1f1000a00c481f850f0729077e1108bb303be13cc5de4221859e0b54567421f800a03240188fa1001a096c2f180cb031a0b1c016421d879e0f5c0648e0c8403001410041f1819200c406580050c4607c4105c005031a006c1ca41f1800a063470683cf1be60b6c67141e598c60b6c64f41a795ba1e2c35b41999b323b941ae8f0281db3aec68e82cd1d39032e06480151c460f4c70440c9802a0f441ec8f05000a0f641ea83d10062063406482e71365032669482db1d9502d65d08d8080fb332416d8d8880f314fc0c64031800a063405a807d00f200c400a839501da006c1aa8f270d821cb42d78b95019603241af8e3a816b01f403c8031002a00140c6839501da006c1aa8f270d821cb42d78b95016a032e1e78a74816b001446e818c80fb01e401880051f7a17cc076835480f300540374031802a00140c6803100f207c42104079802a00c400280791c9a0014415818c80f300140c683cf07a214fa018c03100f2032c05a800507a20f3c00a818d17ea00141ca8013015e3ef400283cf017603ac076819903d618e403e8bd88333255493240b580f20f3c05a40cb80f20f441e78015000a06640c64079800a063400a807901960c1418183d5017600240d34079800a0794182830307aa02ec1a0807883cb07940fec005072a07ee002818d00362fb20f2c031000a02ec00a818d078a0f1c1e483950e521c6c06581e503f603b405783af03d62f7430f41fb800a082c0c641e5800a02ec6008c03169e163c05c83af0895032e0658ad3035e3b1c16e8d0c835f0b5c5ab40cb96c22d3a05ac015000a06341e884da80f30024916888103fe36f2018c00501760054004818d072a006c0c580790b5e1cb433a80b500620f3c18281a680f3032c5698015000a06341ca801b0aea062c0048add058e19d42f185eb0e5a15dc0d78079078a078e1fc83890646349c1ad8cea835f00140658add072a0b1c339818b017600241e78303034f0d04916888103fe381203cc18503e60f7c03c81c9037207145ec931f1185032e0028395031a006c00a8a87079e032c1268d77083638ca065c005072a2a1c1e7818b031a006c06585af0e5a06663c3867481970024543807997b2059c849826a806300143c3818c802b004c00f8009000a063434d801b0e3a1cac393818b002a00c43368e2905da02ec9b1869925fa2fe400689f31f0e018c56e8a87078a271c6144031800a1a6c018818d0036032c1e783752556053401880cb000a0dd41e283cf1e4a1a6c03c8015031a006c00480eb033218e44e34199800a34ac0c640cb800a3c941a9869b0062062c0c687270036032c4f1407983160014393872b0e3a1704354856106a60f1403c80cb83f6484499d4079800a06345438827189a1002018c0050d361c9c7928079255600c4354856106a60f140d34031800a01e49558031002a1a6c0c5818d0e4e006c792835313c600244e3800525560f14614407980620054002869b0e4e1cac004818d00f20f3c1e28bd90d5206644e189c7149d01e6002869b031a1c9c00d8f2500f20d54633800f267629d203cc031002a01e4002818d0d361c9c395801b035e032c4f1921d03f6066410f8cc8835f0024002818d141e28c41a683a71dbe3a6c1e390351d7100c600a800500621a6a0d3c005031a2a1c817882680632944004806b077628c200ac0050d3607f40b3801503f640fc0c58727000a063400d81b0802b07f40b380051e4a0d4c34d818d0e4e1cac38e801b04ea00c433693630d324bf400a80b515ba187454383cf078a2f6413783250d62069c2df9162806300c40028f2506a6063434d872703c900c60fe81e3000a3c941a9869b03161c9c07580ef172a2a1c1e28bd90d52087431c81af006230a20d7c1af146d0876002869b078a1aa41e781e3031a006c02e8d2b006228ca0fec013000a1a6c0c587270e561c740c6801b003e07f449193c30a0e19b4333821d01d644dc478907f079e2bda10ec0050d361cac393871d031a006c0fe89230a0e19b40cc8f2506a600140c681e5803607920fec0050d361cac39381991e4a0d4c0c6801b080e270c9b181e5800a06344f183cf0299078e002869b0e561c9c0cb819900f23c941a98035031607941cc83c5150e05cc0f181fd1525078e01a8005031a078c95287951f161f948b890d725fa2b0a0f2c035032e00140c686a9043a0d3485281e5083e05cc28589b0843b00d45a386271851079601a81e3069a4a9420f879521b22b0a0ccc1fb232901e603c80050d363c941a9818b000a0634393801b001207941a68b2b006a2a340cc92fd16620eb48e381fd06de389a0f2c18b000a063400d8dfe80f300140c6869b00363c945158353069a4bf452b83a900f23bac0f283af1415080619e81ee83ff07fc3b584b509762e2a0ffcb97096613045c141df9d263412089c2d51a51008e030818c803f007c0ef80230226228c458803524c22312089c01f03be008c08981df003e23140ff89010046151c45888ef109623cc41a88371fa220bc83393230a1507fe9e5802283ef378c6e382d119c507a66e38dff06b6389a0efc1df0342008a0efc0111159008e00480228357)) (q (ReplayFast.packedGroup 6 0x17e41b58a6280db163c33484608027012c037800900e62aec55080130ea64f2c560401380de00240398ac300de012c0048073154200140c680171296031455d81970aaa232403c8ac10dee01d45558c23011205cc0be806d098612ec5538aaf00263d5a044c5ad204e1edc36280a1154d01e6002818d032e16bc4258835106e3f4441786e721ca1dfa039c03500d600d42fc800507661aa41ca406f8096290c508805d1466298c8af802114d5012e008804b14d600441dc806f01821fa4519406f8ea20044031ca6300220684519404b80221e7a011c34d1461001e0c580230096008c003818b000a063400d800900c6005c037807907be0e6497e8073053a063c42a8a6e80f3018c00b837c80e70d3453f406f831600140c6824d1b6e0f143548db90c4e2b0c1d38b4680c7008c003818b000a0634039806317be2f746da806f09b62b2c540406f83162f745ef8005031a0054056806f013e356c59b87270e364d9429f4073800a06342bf835116462a02031c023031601cc6f2835b06b237c46af872700c501ce002818d0046001c0c5801b05ae10e40c58005031a018c38e872b00de2a045e08bbf22c501be0c580630e3a00140c68015015a31340778be5196d018e00280890319013e1a68932809700140c692ab115e07bc27f4023809e012c01183cf000a063400d806f13c5013e02583cf03160d4c35e901d04d5012e011800504b63e8485c80c280470d0400288af079e062c5918023008e09ac793825c8047001400380ad0d4e2c8c00a809f115e0f3c00f818b031a006c44d802701620d4402580050045012e38e8727090a2fe454389592551001e027818b003e018c02383af000a22bc00383cf246e0972003c0790316013c00380050c7203ac04f801f00c6011c02588af031a006c393807303a6059a03cc18b009e001c00288af00f1001e00f80051f7a02bc03186390bd6453c005826f000d013e0c580b501da0c0c0278300822705e471a40ed816a0f3c0c583c7246e00140c6801b018603b439389e281db02d40c583c7246e00140c6825301870f3c002818d0036256c10092ab27ba2f0c0898198816b00140c681a71f3e4aac12d8fa127ba237c0f7850f0bca003c0b3835503be030c07680b508520d741668bb2834f062c0d38005031a136c00283af0655069e0c581a681bf254401a8930809f062c00f83c72292085406f82170afa162c0278527033e0a0c39384910029043e33980768027004c08742278026249a10fc013129d0436009810c80c7004c03141078026041a0c8c013032104be009812e83fb004c63d41fb8026221a0f8c01318b5076e00984e683a3004c19a41bd80261c0a0cec01324e1057e009912a82b3004c6494117802623c2081c01316cd03e60098b5081ef004c83240e5802603e206fc01308a1036600991c2811f004c83d4087802641a203dc01310c901de00985fc804f004c0134031879e0392016cc850a5e0b4c07b401782ee00c455c801506920dd40fd80170aaa2b742ad8521044e001404f818d0036258c048807700f605cc8c0830d0632112c4ba815f08ea120c23e858f0e3600b44d6882a805b059c002818d043e00b200bc01300620dd4113801701220d2455c800500ee361c132819d063220444ba40318062287c0478087006200d42cc92fd0a8e29e48eb8aec811f00c408b8087801200c4572406f8e4e01ba018c341006101ee28f852d03b5017e009814501be11c2018c005031a023c1268015010e1a1c395871d006209c4955822707a601ec7248c091cda302c13d82850a7a38bc645805f0299023e002803104e2021c95583d3002a0d9c94180d9090a084c002808f031903660188015010e00141b3928307a6063413892ab029a19b434b861d0426023e12682c11ce5021e01883d3000a06340438159044e00c4043808f000a00541e982711f3e237c484936d04b6084c2f093d326e609f2047c3d3002a09c400285b1011e3e7c33c92fa811f001426d818c810f004c01883c5002a007c1388227000a063412c80d9010e024c0e281d1037a051c83e907b09de05dc35485b10a7e0e743cb857f0a161b4c04783250956160422a4087844e00c400a827104b200141e9827f00f7007c13890490cae024c35d810320e20da202fc013003e09c4002807b00be2ed4277881104e900c61138271000a021c0fe817703e21c9c16e80310b621c740c6824d180a0b54346801705be17b4137865100a50b7e009801f000a06344138353102232dc0b48a8685bb09c42988c3d20fe195a16ad163061a303a0f8c271000a021c0fe83cb03e20c345bb41f1800a063412681fd079609c404388dc83a707c40e941a7800a069a160c6cf02cd0a0e0c08185009e2562135cd631c160d7c6db425d9ac6232c6db4231801200441188ad68493319c4f1424582ee0e4211fc2351c1908c60088411228229c2117cc0518820d6c61a42219a4e0d6c68d421f89ae059a10ecc2d21222f4a0f8c005031a0adc0a6807302ce08fc1658e731cce13cc6bb41d39d6e36142798eaa8363000461882cd179503961eb80e4834f2a040c641799d460d6c74d40cb85e63e7a022c0451d1103262df84df03fe314200ac01502ed00b63678ea91e262dea00ac0cb000a06340648031002a069c0269321005901f61f48de6802b00540028031031a) (ReplayFast.packedGroup 6 0x1c2014c14702ce0124021802904fe0dac1b740298486051c02480430a52147c1518447031e01fc000806d0052002400284230b0e160c277852d043a020c01380bd01a604fc0ed823481a7002403680d280ff161c2c184ef00fe04f405e8026843b001411c80d2830f0a841bc40498a3e14a422684490846059c0a38049083a09440c780010cc201b400284ed09de0e441aa870b030e087410f865f0455094630c821505ba254c1b780151c520e840d8421f97762f241ae8bc4843b2f5c629835d1875061e6258bd506ba30e20b3c5290a3e3c3422682c50401034e5df8bf317de11ac06941478a52147c0a38b730899051e02485290a3e0a8c2238147263207ba024c24309d213bc294851f04ca0944024921d05e2087c1618619089a4d4c1308097004e061c0578001043a059c09b421d88560b3c10e425184ca094426882430b0613b429485770a3e124413f825d0086113416280d90d0e05dc3e0875f0361034e2748bbf17de2fdc5e780a701a509962c1857703de01b424842518b0614a42bb851f0912122c224844704ca094202bc12900ad08861108cea86fb08540024375a5fa005a1b9c6a9002d01a6296852909de01a218ec00d1025067680383e7033903c62f180f085eb0b4428842e585ea1e9a163c2c700d9091e09a83e0821f091c08742d58842031200dc01b00090a0e0088bfe84f70b3c286421984f613120c9c271032504b618a821880d301a40134121863a048465f812d1a810486093812083cb281c218838e826304c449a41a785c6069a03ec0351431016603e93c10e420b94178828300860b5402c82890542079476d837505e20a0c02182d505ca016414482a10e4207946eb8ed706e63b421bac2f10506010c16a82e500b20a241508721193e07961ba81e519750dd66eb83751a7204a47458f1900ae3c421bac2db1a6a34bc16d8099813233ea1b9c0991cf50dc668582cf1a7101f602c83d105e20f4c1728ce31c460b6c6f9405986e201641ec82f105ca01f21b8c0590e424f0203ec07d1c11016617882e500b10dbe5e38aa3187d0db628f840c821f18bc08742e58e4e4d3c172436b853e4dea03ac07526310d7e4b7803512690d26004835e857f0d2400340038d060afc42880030f621a021b4cc4306b6301a18cc33b06320044564867f15a90d9e0a7814301890d8e0e5833886bf06fc11c435786f20dec0e282b0869f1eb49644347884a18142334345846a0cf21a1ce3d1b0a0d7c75b43419c9236341af8edc846308c419d433d8ffe35846b4433b9406057450c433391ee08ba07dce0b01f637d2069c037000a183c27988050f02034c008841116c50c960028378864700141bd416f88fe11ca058c16f06a101b603680b10655094e2018d8c83a331fc7128de30666338a036c06d0655060e0e081568187060c72883251de101b6036832304a6007c00287270e46030c20483b71e16398c1ad8eea8187030c60f81d080db0c8c129801f000a23dc8c88351203a0d4c00e816f26821b04395872300da10241db833a80db17040e886af00d90cee7858e6306be368219cc9f51b8d0cde7718e57066b0d6c77e43319cd636a41ac8eec86470c8c195c00507210c961af8d928647030c00f872303fa005a18ecdeb19b6047c6a14319801229dc0ae8ad685af0024039933116a90b260ae8a4283c32f7c5f382d71781065e0978076832b05f4013415d90de01e20adc0870e9103de58f80111461023e1f3808e81e317ac22c80f68113347c666835d1a7501960ae92e502b50176004805d13fa4f2c039405d80ba27fc33592fd13b901763978017802e29ac044807900ca284402e899f032a480c519406580f20fdc00bc079006a0194164808900f2065c0029261063207845d689ff002e15544c887eb01e23f445c888350f6e2d745c041e1a4c207842cc80051ffa440c3ca89fd273e005c4c7431980f20b24906808900f2065c93089ff07fa142a164c07902e6459c03c803500cb019456140898592290c21b8088859302241d1807927b2022203ac2c900e9087e16488ae831b087c0c64005800a06320c8c191031903a616480e886070b247df43018592453a17fcc5d031907ee0fd818c83a307440c642fd95b6063217dc2c917290be6580818c85ef0b2454442f385922d6a178c2c90c450bbe16491de85db1d040c642eb85922c8a174c2c90afd0b9e164916285cb0b241ed415382a60632171c2c926c50b8616486aa85bf0b249ee42dd8592412216ac2c911bd0b1e1648cb4858b0b2484142c38592471214ec2c90ce9040e081818c850b0b2448c428385921bba13fc2c9267509f6164936684eb0b24990426585924b9a130c2c924a5097616492aa84b70b2485f425985923e7a05dc2c90175094e17d818c84a30bf40c6424d84a2063210ac2c904c10806178818c83df0be40c641df85d606320eec2f30319074e17b818c81c7038c0c641a785d206320c7c2e5031905e6170818c825f0b0c0c640ed85c60632075c2c50319036e06d818c81c30b247d040dd85920b1a062c2ff0319030e347818c81830d140c640b581ba0632058c693031902b628d8a5e814304bc0c6409f81c20632044c7bb16e101e6004807280eb453c6268add0b5a3ca2039c5f9000a0e54037c5f900de4bf45d5406f8bf22cfc037839914c607741d78aba80df)))) (q (q (q (ReplayFast.packedGroup 6 0x8cc07d4099801208cc13540238c2e1854004864100460f4c1bd875f0e4a0274056807980f23cbc41b882f09f5024e164801281130e7c1414073801201cc26b87628047185430c85e501c2319c01183d901f5017e1b48c368047017c30c86150bca038463383f90c2e184c2ff80090c824b5c3ae875f004a1c2c392808904e21934011809312ba396a049c137001204fc2b781df0226038c06d8463045e007c32f8685109a214424987b11392024c6a3809909c212040b4810d0895026609f80090912395c22b8b3909920684039409384760262011c13704e21794633811b0046026411d87b31f4e200c4ae80930226077c110846b01a210c441d409392ba0fe415b809305a9026677b835b1dc1024e11d87ad0f6a124c3b789c90be2119404981390131024e6aa835b1a9d008e08d82710bca319c1fc80091caa396c049811305aa0be432f80230f9a351c09c8e57021212c2011ce4b0012004401180cb069a28aa065c465175d024e72d8e5f02360fe40ef822108d6024c008808581a21b3c042877c8127396c08d8271012602440c284f11076200c3e740939cb60ab418783111a8e049472e408980121d7c02f86190c2a17940708c6707f2178432b90af030a07cc3b1826f0bbe032c00480930522088c034811122820cea02fc6170c2a184c30c85e500120f5c04481490eba1d7c098805f0c9a0aa40aa9089150e0d540b681d90a4a16d419f8235061630420aac725013a319c19f8add001204fc2b7830103a504fe00484e303da0cda04cc3351dc5017e09886150112185c1eb80090ebe1c9404e875d004a052430986190bca195c2ad809918ce017c09f815502b306d407d413f87ae032e00480cb027d0556049907f02aa0d942da830508f607d20a4c6150c321794098809918ce051c1eb80090c05051e1eb8137001207d409fc23501f504c61eb82a706f1017e56e801f03a60bec180814900bd02261eb8137026202240c280e082630f5c37940e18c2a18642f2809986a62a1a044c3d70c2e185430c85e500120914857850f099a319c32b8057818208e407d40498652222402483711a7201646eb8131011234bc10a86191a6a34a41b582890132318a024c32905b60b3475a80591e3e015c02690b70091015e16d8dd71e22085407086191e323c141b582891976015c7454089809a0222098c0e105be022685b8088823301cc31b828f00222d7c40a8aa0820306bc54140ff9a4e0d7468d40f985420b7207ac1f900260dea065c1f9002503262de8236817307343a3408381723dfa03ec313062e16d2035c08306f2020c09b82450e521c843938009003e1b140d5806b031e077c097807d0a0a1b5428086d300ee09a4274801f06f60d5c0e281b9038205f40bf80d9244203e42b780c8817b05641f3407d801205cc01d807100fa028e52e81a1145d01f6004931509ae218c63280f680e3002452084d7147d01ae041813703563e6412287290e421c9c38d806b030a07140e08071008e01340624071830a05cc0c4816900e2145407e800901e6135c1c74071831205a48d581f315ba04dc0d58271003e01c45d3801680e337cc6ff8bfb1c46378c63f858f0cbe01c46a281230cfa004402740718232129c2528f2103a101ae0418137048a1ca439087270e3613c4274850500e2070403e80a31c2e2fec7118de31e522ec40358ce2810b3e8c41d407d810604dc28082450e4e06ac39482ff00e205f40e086d30daa1c84004801f004e03fc133801703222d94190810109be01f2041c375048901fe00480691432285c50d859307e101f60ff8e1c80e305cc362920700b901ae12a883a80d32b5c0088a1c80a301f456b40499dde0d746d54021804225cc008893e80531704012863c80430124014872f00d2014401a8791123e008481c813080d346c40244051a39224ba024c029126600d41fd402980121cbc0358938800301a4000829900910006038802900a21894034837d00021c2c274917b09da1d9436f8aeb053e01fc5238083015a1b445e48bb7025218da041c4ed09de2f4c617835d06aa309a038c02900a246aa034c02901061d92024c02904b20144274917b0c4a090c2c384ef0a52147c11680cb017a05e4202843f00920c24183807108b609b2024c58700920c2c22d8068809314a42958048810700a40418dd70401020e04184e9005245ec1218dd703de01b40428405056502162c184ef0aee10fc042818d091d020e01480831bae0012041c0290516014404191ab06d9020e274802922f614a428f828d0516113c268807f01050006014805109d245ec2c184ef0a5a15dc0048dd70eca00140f7806d0452123c21f818900020a247b8808384722faa000c4ef09d200a40288dd701060624276917b03de160c2bb806d091e10fc1148005001218942c2852d0a3e00040ea82350dba07e400982fc800303d40148dd7031e00040f7806d080a160c274917b0aee08a43b28271000a0024231823917e22f845f986010c5209ea07ac4ef09d200a40288dd701060624276835504022f4c613835d185e1c846184083805213a48bd8dd703de160c2bb806d091e10fc1148201000a002404140d3983e0ed418f40bd89d245ec2c185290aee147c11681dd091d020e3af8c3117722f2c094898e80ff14a428f84d31f2901564e4812300aa03d43e240498c7e) (ReplayFast.packedGroup 6 0x32c77c883f070a110c231804505e9022601a8cf501ed020e0318001167901f60d5884080f317b42f280c10ca101c60bf8194807b398401e8ef880cf08cc7064063800229d401dd1910002171a011c09124b5004e3f38382800300ec009820b004600243ae92d70ebe009439280e311ee00040318f7506a61a541a88715203a02c42f685f3003a163c32793170ab610d4883846105da0ed411a4001807602c4004820b0eba1abc00083a10ebe1c94012803b01c623dc96b801300460ae41538057055618bc32786a10cde019c16a831715fa082c004875f01c60e84000801300460ae4153803b0d421d747d786af0e4a009447b92d700ae19bc317864f00ce0b5418b800906f6407438a8659262d019e04f80f50012046201dc20b026e008c105801300121d74098803b06f20a5403383b500f1019e011800904161d74033801f183d00ee0098071041600ec00482350002019c19e81b903921d7c392875d004a4b5c1d08023003e190460f8379052a01e47ba809b00fa10c44f884e9233a05f402b937926dd01f62078a2880f3007c00485b501c20c7a038c01304160dea01dc20b00260dec105800925ae1d741d080130002008c03c81c5038207240dc8379054e00ec327936f0c62313416a807d02ad00ee009820b00121d7c03c8379052a0a9c0dc81c1038a1c94033801f0c82026c01d8083233a05f404e9025087a096c050403b82e6007c044803b00e1026e00880928113401c8ce817d020d01e610580090ebe019c285875d0c8201e400489f114ba022451f40998012033451f408381fa0792033c20b0e420e42009c01300ce1af47dc4067802640740338013016223dc000820b0046007c004813706a61c542f686bf0eba4b5c328832d0c9e025411e8099076a040a033c01311ee00041058023203a0d4c38a85ed0d7e193c04d80670105022e07b8a672072290202bcf2900ad020e7b881d708764b440dd4067816e156c04d405781060312009c0d30e320004390822f00be1c9406d872300ae0b5479483f901c6044c543820b0046007c004875d205a004c1388067011602b406c919f0cb603ac790824702360a440a5844b0b1e1174078801102ba03cc0d08a0481e30b5c3e68d5281d7007c81280f102d24aa2056d36f0c9e071c31a82ac80cf008c105800101a61c84392871901c6036c391805705aa004c117805f1e521f64543801f015a057c033864f0c6a0ab41f6813306ce0672033c0d30e320004390822f00be1c9406d872300ae0b54794801f0fb2082c056815f00121d745438cb1030a02dc4ac84350e7a0ef2009c05f150e019c009808b0159015e011820b0002034c390872501c603ac02f8a87001202b402b80138cae019c05b801281d7034c07180010e422a1c02f802301d6067c0d580678ca2195c05b806681d7034c3908001028d038e105813681b7082c09b820b00121d74069872100021c64392820b0046007c06d80e1825e021a06dd02d021e03b402f822f150e1d3c06d936b0ffa19dc07580b70b1e05a4225820d040a467c08540dba05a017c1178a87003e01dc319863501b6098c15686570ab6056491040db876a02b2069c20b00121d7a056c009015902de2ad85530309026e004823904d5022e00f87d9022d019e2f6922118ce08ba009c1a3033e042a000c001002646dc007889506a900060008066806710bc04d400181a61cfc39d80250b82036c1508271002608040f7806d031e0a8c10580090ebe022c392800101c21c5421a80b1203a123405b8f710065038601180d30c5e004c2e0808b00021cec38a832c81a700942e080130416008c00488f700c63dd40698715065a17b41a9801281a7082c06d8013054209c410081ef031e0a8c011802500c640741a987150bda193c7b883b50065018e143874e8027082c00480130ebd00ce03680090466058407087f902ba026a009c0db006601348db828d04e2008c3ad8173040207bc0c782a30496082c32080130e4201b400f80090eba018c00880d301c308cc6f38e0919ae37643fc80e080c7002403180e28027036c019804d236e09c4011875b02e608040f7818f0546082c009809281c700245208a290a8e0d34378920506c1004e008806d0012004c07b834d1dca3ae46508d1b1d3604a4070c65f26b1004e2a39023002500ce1058187006503368498a40819700dc305846b1f5500ce0198067841600243ae403380ce057400880db048a1c8401980230012032c06681a1141d0336122818f0e42080400f80d281970a343de406781b601b412287210332063c5e1865f03de032c053803304020a8c03381f9069a3ae47738ca100aa04a46a789e1174609e419740678012082c06d82450e4200cc033834d2472424c6fa8a9d0a1608ca033c0090416036c1228721006648e40794033840207bc036818f0546032c0cc8bc3014e197c03387c30f8a1f1c2498fa31f4e1dbc0198c6b1b36362401581290d6a033c6ca846308d213f46cb4033831e2f0c0f780cb014e01b40cc888303de032c019806d0332063c5e1865f014e080415180cd19563b2477b8129019e118c23484fd1df9033601980a704020a8c1ae8eb91dc232843b2812904e20334008832e81b7082c01180f9058a4f04179821505860164391800d173224840cc80cb05b6257a068c101169d032e07f8cc8815b)) (q (ReplayFast.packedGroup 6 0x35c68c4007802e001c0c7805f01da01140058013003a067c02c8843000a0de4029864880b30c5c18a8216803b017c02e85e1003a0114003818f01da0014032805906f2014a032c05f00ba178400e85e5008a001c1228013062e002c0c7806d03be03b4002800910860ac41578353011a07140488097010600cc8c687290c56048202fc31100250176009800d03990166003800504610116009800d00b201140e64059800e063c1928000808b0164003818f0002004c18b81df01da0014155864d00ba001c02c800d048a1bfc02282fd00260c5c0ef80ed000a002411a939b00c901660068007048a011403680790016004c18b819f025901160098673048a1bfc00f800d0c2a017a00ec0130ce60914003806d003e003403b90e88027003412286ff000e1d1c37183530e96002c0c781df01da001400f801306f20074155812f076a0c4c043805b0c2a00cc0c180c2803b003412286ff0016001c002801306f21d1c37183530e96063c076830d06ae210c0cd4013801a091437f80070e8e1b8c1a986e50bde1704005818f00da03b4002801f0002278c2e381930e5205cc324805700e60abc13380708017001c122801d001a002c02c818f000a007c0f8837b030a171a005c007000a00740048413011600742098007000a0adc009801d0826002c0338045146d019e00e84130c76002e0038005003a00244ca8f17001500760038245031e01b4002800d003a06142d7806700d61cb43808c670159019e0038009000a0034033405f810e02e200ec01d00b3001c0c7800523220dec051401d800e00140048233031e026a003c137006204dc00e80ef003a02c4003817700b20c740d34059803a1cac393833305ce0ba402f4007803a001c02c8add05c5016600e800704fa0f440f0801d002a16b427480b105cd001e0038bd9011e007400a80590c12204a058c71d048902be00f800d004a056a047c2e907a2026a00ec245003a0f141b9401d848a062c003800d07be00542d880b1015e02dc00e808f1e4e0bdc396408f83c6023c06840b7848a00542d880bb000e00340c583df015e1244058829d01ba42c417485e30be61b7428280d0815f09142d880b1017600340578fbd053a178c2f585f3061a42c415782ad0dba0b848e58f46816302ec6eb80d5092202bc13a40ad801a002411981e881470034050c9e3203a29d204fcca506b231ba04ec3c7026e07d204dc00d0335025600f83b700d6089a049c00d1c19023e00e8add109e1c4a041c00906890206006833880fb11b4008803516da0ea407b40798afa2c2203bc6d30daa01da037ca21006a2b9a031c6b704262b7202ec157108e00ca001c60d0cbe000a026d11910a1012e02682d4801b0034122401388da28a4522834d00263f82020c19f020a086c803808f02ad006e0088c1d077e1fdc911901f14ae2d748128a4c801b012c006801b0012010402e806f006a151c8118aa080bb006c049404180ba006c004804101ee271401a92611515010600680410012429403740418036002400589a922ce276a006c01b00120104006805d02ea002c0d4405d8036290a006c01100ba003451940458a920452020c01b02e60104390850b0ec501060bd8092807b004400480a2804f072c14f8376804705ac04e8cb2800f001c122400d873606b2005c997006a276a000c001001200140318083188e002c033800d004606d40e1803d09d2009a01ec0090002001403180830016019c01181bf047e003430a86c50dba0c6403c89d880470004706400d8016000403182450106311c38d872900da00140048e0d046a0304011800d2356015a011c00900020014031800b00ce38340df82350182007c01191c100e1008e031800b048a112c0048001000a020c0338e0d037e08d406082ad188e1c6c394861500da1b7493284ed0d72163c01180c501720c342048ef4804703040df8047013e04d4230816526bd002e0008063048a020c623871b0e52007c0058047189a3ca40af804104e2008c0c284f10a0a140401e9221083a3d1a011c0410002018c12280830016074c6268c470e521c6c794801f0046058c03840238082018c0058c4d000209140418c470e521c6c79481d30c2a1b7495485ed0d7205a402282ad0046071c04b84a705790116031800b189a091404187290002311c38d92a902d201041388f2903be01b414b85151e4239847828ea5195a118c32f859a8083007c031800b189a000412280831f32311c394871b1e52074c004800501120104023815f0a02009e91088408017018c041806d000201140768ecb00fa002c0c284f10a0a39847448eaf1df209cc1f9400b80c6091404180011f32311c004800501120114076802700161c6c394806d003e0104274805700e1010603180830d8a05cc0028001139601fa005c615003e002c0d281f323561b4c2809221032d009e022807d01da000403182450106311c38d872900da001400f82ad008246ac02b815f012a009c0408180812b01048d580090c2a02f40df8239030a0254280936e80fb0004031824501063e6400480050112185400f863500fa09c404d84f10da6141403b87fd083a00f204dc6dd0d724044186846d1de901f631a8840808b020c03680c5008a18d403e404580120004002824500c6020c7cc80890e1601b47308f051d4a34a430680a70cbe) (ReplayFast.packedGroup 6 0x632009c00100460024009801900721c12000c023001208d4006800300361b1401681d30026006400f817303823e6400089d901120ad412281f100fd000e0148463005a01b40e98023001208d40098019000e00342098031038200044ec82b500a2288c7528e611e0a40e400140318046008400d802d03a6002411a8019001a00dc104919104a600c4091809f191500e601681d30046004c00c800d039e00044ec82b50c9100de00d8023001208d401b91911fad00de011801b001208d400680091e4e00ea014c01b005a074c0118009046a00343d180371e4e00a40108039007701f49c54039841200e2014c01b002600a436d80230e3600dc3d18f27001a171c0e7934924ca002411a8379076a006400680090e9202bc24a8615081607b419840298036008c0098555007e00ec014403f8026008c0048235006e15543d1801b005a074c01080390156462c01dc729072100e620980090116151c362800d1e4e094c01886ed024e173a01bc7a30ec2006c01681d30026008c0048235033e006400f800d008e070c0e08247255200044ec807b0a060ad406f806900a20e640148c1d27b22e4200dc02d03a6004c0118009046a067c00c801f001a00dc3b087a300764aa402381c1048e3c8400089d9007201ec88982b501be01a40288399003500ee00680c3006e1e8c1a84037804600dc1c8403980320034004800113b20ad4831806e806f00b4009800d05fa1c0401b81c1049100de0068353018500b609b8023804600760c5824480270074011801d000a0bac65883d507a2062c00982f1243a03a416080368027003400981b314e9008e0028007001a018490e8e0d079e011200ec0090472003440340198046007400c8043005a024a00cc01d005a003400c81431c19006600c801d004600b400680528033003400c802d14ea0124036801d03a6001c7528c451cc23b2c782865f048a1c6c01c828100763c0201cc60d001a006401685c714ea0124036801d03a600fc38587290caa015c073846308ee1a1401c804c80a7170c61280c88093006400e8023005a001c0068c471d4a398416982cb1e0a3b2c0a28049058e29d2024d3c10e3a01d200cc01d005a001c00681ef1e1a487400c401d805a00740068d28804700b400e800d1a52001401f802305e23c3490e8dd7006e0124177931900c60a1416040498046001490e800d000e050c0304037800e003475b8f1f059e3b72011c023000e0034002801307aa0182011c02d002a121c2428037001a29d401189e2806f1c9c0bb402d805a4e0401b8005079e0f440224013800e003446e801305b100de01b8f3300910116003800d1bc601146e34049805a00dc0a181450266046c9c08007001a378c6e38d451be60dfc16582930556374c3e58e1e808b0b2c6f94037805a014c0229381006e00348c8819a808b0114024805380121422024c00d006e00b49c08338808b00b49c0803702860202016c01d001a0114016837f0396338a013c007001a009a022c007001a00141e7836b029900de0e2803706f5010e0a18348806f001c006800507a20dac6f1933305c900b6003800d054a0a7c013c14d0089007600380bf005a01b400e80c5004e0a941924031801a0892013c02d000a009c00e800d006e00c42e34037a322001c05f802d00da00740628005001a00dc152932b06c60dfa01bc02d000a009c00e800d14ea00c61a48e0c805b003400e8007017e00b40a6802700620a9402182c7006e29d416883491b8d010e00680bf003a001c0a68027005a00c415281770e4e0282018c0310695009e021806d001a009c00e800706ce388a021c043003a02fc003801f001a0534016813b0552184c04e8bfd064e199c181862f0ca6093c10340438086007405f8007001a01240a682d1029e371a024c043004e007405f8007001a01b406281531ce23c6409d8f150c0e35640248f1d06123a2c13b85dd069d01263708f9a808b01b40624043804e007405f8007001a3ad4036814d029e07da01bc007001a0d0c9958ea4804f007400380bf0cf60b54006802d03e9007605f8f0d008601240028037004e007201bc053001a3c3405f8043009201b4022876504be17fc02c8e231c2e197c01b846b0a31016602180bf1e1a01241958053001a3c3405f8043009201b4022876504be17fc02c805f1c46197c002805d014e1c2c7c8868480bf016405f8f0d0086012400280090a12007202ec011001a0024063835f046a0a6a02cc00d017e3c340218049000a01b40228765002201740a88df300b2385a02ec48d15c62d5202cc11b0022014c02180450eca02fc786804900da003401b805908d62b8c0a88e2280b3029c12080ce80a7010c0228765257602fc786804900da00141518007001a3ad474c80531d6e3aac01b805900ba0214008805f027a352c12080a480bf001c006800906be08d46f1405d800e003402180451e1a3a6405f811b023e378c6a5934d0396007202cc00d000e3a64758806d1d56001405f8ead091a19741a34053800e003405f8f0d008601240368eb508c611a42358ead258e3aaa024c27f0015011678680bf053e0076003800d1d963a94166806d018a3c141518f01003a1d9415d8ef8803b3c14300865f04e20a2c7448629043209ec20e84631f623aba009c007001a23745c68b748017001c00680491db6))) (q (q (ReplayFast.packedGroup 4 0x8d40098137001a0824940801b004a00343a485250006002411a92810026000411c813704020064382808902e642ec6948cad1dd204a4027401b8406067c00f81c106f205c41268210802704dc1c88003001208d4006801f0026004401a925703e22d8a009c06d0002009c1948009001a006c5208a3107860e6c3f887f50fb620bc79f9315272a004c52e401b8006002411a800d0002009c194801f03e2026441c803c80271b148744003800e00346f1800119c6000c00282cd05c9000e1228001001a338c0038de3014e006463f813700da388c0018d45023a004c6f9820112e200440278a7e802710bc02a40038e1600640068c7f0002338c00182011be604a4010802500261d2c1da8032802700640068c7f040237cc094806d1c4600ac0038de30012006c23184690025006e05381b6800700340368e23003231fc0038de30002338c0138dc70006389400d84630be221443d88e6906364f5200dc019001a31fc0008ce30012050470e812b08d21baa001c257060e374a000c019000e00340118003000204dc12281d300da1c2c6f18c7f1b8e4dfc711802f0c1a1ed43b78f4a8027128c70e4003826e07ba000c023001208d400f800d0036000c000861503f9000601681d30046002411a801306f2006400080290036007c8c88fd726a2) (ReplayFast.packedGroup 3 0x1b40008019000e00340088f05195a3a940fa81051d96355c00ac0a900a9004680e824500da001400f800d06f60de40e48515018201e40b48095037a0042009c003000a0024000800d1b3a0dec10d8d6a801f14540f3820f097a07ea005c003000a0024000800b001d004600392a900960622007c245001200040068d9d003e00340f8839f0309002e1cf837a80130eac0088003000a1d9a001c13700020064003800d048a062c15f80150046002c0d88bcd02ae05840a6871d02de09fc059800f03d6294400b40018006007400b80130002002409b8201001a006400d805b12e20ffc00881a11271006e00180090472)) (q (ReplayFast.packedGroup 2 0x64003800d00163b2c7828cad00223a92005c003064500160028003000207d40058173001a094c8c88340800b002400080030652009c00f80b5001605cc002801900260dec1bc821b217a003c07240138012000400681f9000e3a94001806d1e0a00646568011802a04146ab400b8016004c00481f90006) (ReplayFast.packedGroup 1 0x600140008009000e007c10081ef0081001e0018005040200240fc806d0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27781 : (runProg 6 (evenMask 217) (s27781,get4 s27781 0) p27781).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1752 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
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
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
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
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6249 := (m.poolC false [15, 24] [40] 0 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6265 := (m.poolC false [15, 33] [40] 0 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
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
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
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
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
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
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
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
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h27 h30 h56 h60 h64 h78 h87 h90 h91 h93 h94 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u28 := (R u60 (R u27 (R u26 Z1417 26) 27) 60)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u59 := (R u60 (R u43 (R u27 Z3009 27) 43) 60)
  have good : Claims4 f s27781 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3635,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z750,Z5056,Z750,Z750⟩,⟨Z1777,Z6302,Z1777,Z1777⟩,⟨(R u49 Z2523 49),(R (R Z7354 u16 16) u28 28),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z175,Z3880,Z175,Z175⟩,⟨Z1002,Z5214,Z1002,Z1002⟩,⟨Z1984,Z6779,Z1984,Z1984⟩,⟨(R Z2756 u56 56),(R Z7525 u28 28),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R u87 Z332 87),Z4582,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u87 Z1175 87),Z5482,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2197,(R Z6961 u28 28),Z2197,Z2197⟩,⟨(R u109 Z3137 109),(R (R Z7762 u28 28) u64 64),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),Z4882,(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨Z1477,(R (R Z5813 u56 56) u120 120),Z1477,Z1477⟩,⟨(R u109 Z2321 109),Z7223,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3716,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z811,(R Z5086 u78 78),Z811,Z811⟩,⟨Z1841,Z6442,Z1841,Z1841⟩,⟨(R u113 Z2556 113),(R Z7393 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z193,(R Z4080 u93 93),Z193,Z193⟩,⟨Z1030,(R (R Z5273 u56 56) u120 120),Z1030,Z1030⟩,⟨Z2028,(R Z6829 u28 28),Z2028,Z2028⟩,⟨Z2787,(R Z7593 u28 28),Z2787,Z2787⟩⟩,⟨⟨Z357,Z4736,Z357,Z357⟩,⟨(R u87 Z1197 87),(R (R (R Z5713 u56 56) u93 93) u120 120),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u107 Z2227 107),(R Z6993 u28 28),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u94 Z3197 94)⟩,⟨⟨(R u107 Z547 107),(R Z4919 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u27 Z1578 27),Z5855,(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u45 Z2337 45),(R Z7271 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3769,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z5152 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1877,(R Z6562 u28 28),Z1877,Z1877⟩,⟨Z2628,Z7426,Z2628,Z2628⟩⟩,⟨⟨Z249,(R Z4184 u78 78),Z249,Z249⟩,⟨(R u87 Z1071 87),(R (R Z5308 u56 56) u120 120),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2064,(R Z6900 u64 64),Z2064,Z2064⟩,⟨(R u113 Z2937 113),(R Z7644 u28 28),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z389,Z4768,Z389,Z389⟩,⟨(R u87 Z1235 87),(R Z5745 u93 93),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨(R u60 (R u43 Z2245 43) 60),(R Z7056 u16 16),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,Z3248⟩,⟨⟨Z603,(R (R Z4962 u56 56) u120 120),Z603,Z603⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z6040 u16 16),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7303 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3858,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z934 u90 90),(R Z5182 u78 78),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1939,Z6726,Z1939,Z1939⟩,⟨(R u49 Z2694 49),(R (R Z7452 u28 28) u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z289,(R Z4514 u93 93),Z289,Z289⟩,⟨Z1122,(R (R Z5399 u56 56) u120 120),Z1122,Z1122⟩,⟨(R Z2100 u120 120),(R Z6930 u16 16),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R (R Z2998 u90 90) u124 124),(R Z7690 u28 28),(R (R Z2998 u90 90) u124 124),(R (R Z2998 u90 90) u124 124)⟩⟩,⟨⟨Z405,(R Z4849 u93 93),Z405,Z405⟩,⟨(R (R (R u26 Z1328 26) u28 28) u30 30),Z5772,(R (R (R u26 Z1328 26) u28 28) u30 30),(R (R (R u26 Z1328 26) u28 28) u30 30)⟩,⟨(R u45 Z2299 45),(R Z7177 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3317⟩,⟨⟨(R u45 Z622 45),Z5023,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6238 u16 16),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2506 113),(R Z7330 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3656,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z758,(R Z5064 u78 78),Z758,Z758⟩,⟨Z1781,(R Z6346 u64 64),Z1781,Z1781⟩,⟨(R u49 Z2527 49),(R (R Z7358 u16 16) u28 28),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z179,Z3885,Z179,Z179⟩,⟨Z1017,Z5221,Z1017,Z1017⟩,⟨Z1990,Z6788,Z1990,Z1990⟩,⟨Z2769,(R (R Z7530 u28 28) u64 64),Z2769,Z2769⟩⟩,⟨⟨(R u87 Z336 87),(R (R Z4660 u56 56) u120 120),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u87 Z1181 87),(R (R Z5490 u56 56) u120 120),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2203,Z6969,Z2203,Z2203⟩,⟨(R Z3153 u93 93),(R Z7814 u64 64),(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (R Z4894 u56 56) u120 120),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R Z1490 u30 30),(R (R Z5824 u56 56) u120 120),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u109 Z2325 109),(R Z7228 u28 28),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3432⟩⟩,⟨⟨⟨Z35,Z3724,Z35,Z35⟩,⟨Z821,(R (R Z5138 u78 78) u93 93),Z821,Z821⟩,⟨Z1853,(R Z6454 u28 28),Z1853,Z1853⟩,⟨(R u49 Z2579 49),Z7399,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4108 u56 56) u120 120),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1034,Z5287,Z1034,Z1034⟩,⟨Z2044,(R Z6843 u28 28),Z2044,Z2044⟩,⟨(R u87 Z2828 87),Z7614,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z365,Z4745,Z365,Z365⟩,⟨Z1201,(R Z5724 u93 93),Z1201,Z1201⟩,⟨(R u107 Z2232 107),(R (R Z7000 u28 28) u64 64),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u94 Z3203 94)⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4927,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R u27 Z1585 27),(R (R Z5864 u56 56) u120 120),(R u27 Z1585 27),(R u27 Z1585 27)⟩,⟨(R u109 Z2357 109),(R Z7282 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3799,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z5161 u56 56) u78 78) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1885,Z6638,Z1885,Z1885⟩,⟨(R Z2651 u56 56),(R Z7433 u64 64),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z263,(R (R Z4238 u56 56) u120 120),Z263,Z263⟩,⟨Z1095,(R Z5363 u93 93),Z1095,Z1095⟩,⟨Z2079,(R Z6907 u28 28),Z2079,Z2079⟩,⟨(R u60 Z2958 60),(R Z7650 u28 28),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z393,Z4779,Z393,Z393⟩,⟨Z1244,Z5753,Z1244,Z1244⟩,⟨(R u43 Z2249 43),(R Z7081 u64 64),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3260⟩,⟨⟨Z607,(R Z5004 u93 93),Z607,Z607⟩,⟨(R u94 Z1654 94),Z6094,(R u94 Z1654 94),(R u94 Z1654 94)⟩,⟨(R Z2457 u16 16),(R Z7307 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3531⟩⟩,⟨⟨⟨Z139,Z3862,Z139,Z139⟩,⟨(R u87 Z969 87),(R (R (R Z5188 u56 56) u78 78) u120 120),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1959,(R Z6747 u64 64),Z1959,Z1959⟩,⟨(R u113 Z2712 113),Z7475,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z296,(R (R (R Z4540 u56 56) u93 93) u120 120),Z296,Z296⟩,⟨Z1128,Z5411,Z1128,Z1128⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6935,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R (R u60 (R Z3073 u59 59) 60) u64 64),(R (R Z7696 u28 28) u64 64),(R (R u60 (R Z3073 u59 59) 60) u64 64),(R (R u60 (R Z3073 u59 59) 60) u64 64)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4857 u93 93),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u27 Z1371 27),(R (R Z5779 u56 56) u120 120),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u45 Z2307 45),(R Z7186 u16 16),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3325⟩,⟨⟨(R u109 Z659 109),Z5030,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1731,(R Z6249 u16 16),Z1731,Z1731⟩,⟨(R u113 Z2510 113),(R Z7336 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3683,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z772,(R (R (R Z5069 u56 56) u78 78) u120 120),Z772,Z772⟩,⟨(R u43 Z1802 43),(R Z6364 u28 28),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2532 49),(R Z7375 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z184,Z4032,Z184,Z184⟩,⟨Z1021,(R Z5263 u93 93),Z1021,Z1021⟩,⟨Z1994,Z6800,Z1994,Z1994⟩,⟨Z2779,Z7570,Z2779,Z2779⟩⟩,⟨⟨(R u87 Z343 87),(R (R Z4696 u56 56) u120 120),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u87 Z1187 87),Z5498,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u43 Z2210 43),Z6975,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7829 u64 64),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4900 u56 56) u120 120),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u94 (R (R (R Z1568 u78 78) u90 90) u93 93) 94),(R (R Z5834 u56 56) u120 120),(R u94 (R (R (R Z1568 u78 78) u90 90) u93 93) 94),(R u94 (R (R (R Z1568 u78 78) u90 90) u93 93) 94)⟩,⟨Z2329,Z7246,Z2329,Z2329⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3756,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z825 u78 78),(R (R Z5143 u78 78) u93 93),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1861,(R Z6490 u64 64),Z1861,Z1861⟩,⟨(R u113 Z2603 113),Z7411,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4150 u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1038,Z5296,Z1038,Z1038⟩,⟨Z2050,Z6869,Z2050,Z2050⟩,⟨(R Z2834 u120 120),(R Z7626 u64 64),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4752 u78 78),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R (R Z1223 u23 23) u56 56),(R Z5731 u93 93),(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨(R u107 Z2237 107),Z7022,(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R Z4933 u56 56) u120 120),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u87 Z1607 87),Z5976,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 Z2363 109),(R Z7294 u16 16),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3813,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z921,(R Z5167 u78 78),Z921,Z921⟩,⟨Z1889,(R Z6672 u64 64),Z1889,Z1889⟩,⟨(R (R Z2676 u120 120) u124 124),(R Z7443 u64 64),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z271,Z4249,Z271,Z271⟩,⟨Z1101,(R Z5371 u93 93),Z1101,Z1101⟩,⟨Z2086,(R Z6918 u16 16),Z2086,Z2086⟩,⟨(R u26 Z2965 26),(R Z7672 u64 64),(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨Z397,Z4794,Z397,Z397⟩,⟨(R (R (R Z1301 u90 90) u91 91) u93 93),Z5761,(R (R (R Z1301 u90 90) u91 91) u93 93),(R (R (R Z1301 u90 90) u91 91) u93 93)⟩,⟨(R u107 Z2269 107),(R Z7127 u64 64),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3293⟩,⟨⟨Z611,(R Z5010 u93 93),Z611,Z611⟩,⟨(R u94 Z1663 94),Z6182,(R u94 Z1663 94),(R u94 Z1663 94)⟩,⟨Z2482,(R Z7314 u16 16),Z2482,Z2482⟩,Z3563⟩⟩,⟨⟨⟨Z160,Z3868,Z160,Z160⟩,⟨Z989,Z5198,Z989,Z989⟩,⟨Z1970,(R Z6764 u16 16),Z1970,Z1970⟩,⟨(R u113 Z2719 113),(R Z7485 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z300,Z4560,Z300,Z300⟩,⟨(R u94 Z1132 94),(R Z5459 u93 93),(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨Z2155,(R Z6945 u64 64),Z2155,Z2155⟩,⟨(R (R u60 (R (R Z3077 u28 28) u59 59) 60) u64 64),(R Z7732 u64 64),(R (R u60 (R (R Z3077 u28 28) u59 59) 60) u64 64),(R (R u60 (R (R Z3077 u28 28) u59 59) 60) u64 64)⟩⟩,⟨⟨Z455,(R (R Z4864 u56 56) u120 120),Z455,Z455⟩,⟨(R (R (R u27 Z1384 27) u28 28) u59 59),(R (R Z5785 u56 56) u120 120),(R (R (R u27 Z1384 27) u28 28) u59 59),(R (R (R u27 Z1384 27) u28 28) u59 59)⟩,⟨(R u45 Z2311 45),Z7191,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3339⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R Z5043 u56 56) u120 120),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1755,(R Z6274 u16 16),Z1755,Z1755⟩,⟨(R u113 Z2514 113),(R Z7341 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3708,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z776,(R Z5078 u78 78),Z776,Z776⟩,⟨(R u107 Z1828 107),Z6422,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2552 113),(R Z7384 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z188,Z4048,Z188,Z188⟩,⟨Z1026,Z5268,Z1026,Z1026⟩,⟨Z2017,(R Z6819 u28 28),Z2017,Z2017⟩,⟨(R Z2783 u120 120),(R Z7577 u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z348,(R (R Z4716 u56 56) u120 120),Z348,Z348⟩,⟨(R u87 Z1191 87),(R (R Z5505 u56 56) u120 120),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u43 Z2216 43),(R Z6981 u64 64),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u94 Z3188 94),(R Z7845 u64 64),(R u94 Z3188 94),(R u94 Z3188 94)⟩⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R Z4913 u78 78),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨Z1572,Z5845,Z1572,Z1572⟩,⟨(R u45 Z2333 45),(R Z7253 u28 28),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3762,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z829 u78 78),(R Z5148 u78 78),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1869,Z6506,Z1869,Z1869⟩,⟨(R u113 Z2614 113),Z7419,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4171 u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1063 u23 23),Z5302,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z2056,(R Z6873 u64 64),Z2056,Z2056⟩,⟨(R u113 Z2921 113),(R Z7633 u28 28),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z383,(R Z4763 u78 78),Z383,Z383⟩,⟨(R u87 Z1229 87),(R (R (R Z5739 u56 56) u93 93) u120 120),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R u107 Z2241 107),(R Z7033 u64 64),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3239⟩,⟨⟨Z594,Z4946,Z594,Z594⟩,⟨Z1625,(R Z6026 u64 64),Z1625,Z1625⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7299 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3825,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z930 u90 90),(R (R (R Z5174 u56 56) u78 78) u120 120),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u109 Z1924 109),(R Z6715 u16 16),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R (R Z2680 u120 120) u124 124),(R Z7448 u28 28),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z277,Z4296,Z277,Z277⟩,⟨Z1108,(R (R Z5378 u56 56) u120 120),Z1108,Z1108⟩,⟨(R Z2096 u120 120),(R Z6925 u16 16),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R (R Z2994 u90 90) u124 124),Z7683,(R (R Z2994 u90 90) u124 124),(R (R Z2994 u90 90) u124 124)⟩⟩,⟨⟨Z401,Z4807,Z401,Z401⟩,⟨(R u26 Z1315 26),Z5767,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u107 Z2275 107),(R Z7169 u64 64),(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R (R Z3311 u120 120) u124 124)⟩,⟨⟨Z615,Z5015,Z615,Z615⟩,⟨(R u94 Z1667 94),Z6227,(R u94 Z1667 94),(R u94 Z1667 94)⟩,⟨Z2486,(R (R Z7322 u16 16) u28 28),Z2486,Z2486⟩,Z3570⟩⟩,⟨⟨⟨Z167,Z3876,Z167,Z167⟩,⟨Z995,(R (R Z5204 u56 56) u120 120),Z995,Z995⟩,⟨Z1979,(R (R Z6769 u16 16) u28 28),Z1979,Z1979⟩,⟨Z2731,Z7507,Z2731,Z2731⟩⟩,⟨⟨Z328,(R (R Z4573 u56 56) u120 120),Z328,Z328⟩,⟨(R u94 Z1138 94),(R (R Z5469 u56 56) u120 120),(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨Z2178,Z6954,Z2178,Z2178⟩,⟨(R u45 Z3115 45),(R (R Z7753 u28 28) u64 64),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u26 Z475 26),Z4874,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R (R (R Z1461 u90 90) u91 91) u124 124),(R (R Z5803 u56 56) u120 120),(R (R (R Z1461 u90 90) u91 91) u124 124),(R (R (R Z1461 u90 90) u91 91) u124 124)⟩,⟨(R u109 Z2315 109),Z7204,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3372⟩,⟨⟨Z724,Z5049,Z724,Z724⟩,⟨Z1771,(R (R Z6289 u16 16) u64 64),Z1771,Z1771⟩,⟨(R u113 Z2518 113),(R Z7347 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3639,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z752,(R Z5057 u78 78),Z752,Z752⟩,⟨Z1778,Z6304,Z1778,Z1778⟩,⟨(R u49 Z2524 49),(R (R Z7355 u16 16) u28 28),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z176,Z3881,Z176,Z176⟩,⟨Z1005,Z5216,Z1005,Z1005⟩,⟨Z1985,Z6781,Z1985,Z1985⟩,⟨(R Z2757 u56 56),(R Z7526 u28 28),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z333,(R (R Z4606 u56 56) u120 120),Z333,Z333⟩,⟨(R u87 Z1177 87),(R (R Z5484 u56 56) u120 120),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2200,Z6963,Z2200,Z2200⟩,⟨(R u109 Z3139 109),(R Z7764 u28 28),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4885 u56 56) u120 120),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1487 u30 30),(R (R Z5819 u56 56) u120 120),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u109 Z2322 109),Z7225,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3718,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z812,(R Z5087 u78 78),Z812,Z812⟩,⟨Z1847,(R Z6446 u64 64),Z1847,Z1847⟩,⟨(R u113 Z2557 113),(R (R Z7394 u16 16) u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z194,Z4082,Z194,Z194⟩,⟨Z1031,Z5275,Z1031,Z1031⟩,⟨Z2032,Z6833,Z2032,Z2032⟩,⟨(R (R Z2809 u23 23) u56 56),(R Z7595 u28 28),(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨Z359,(R Z4740 u93 93),Z359,Z359⟩,⟨(R u87 Z1198 87),(R Z5715 u93 93),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R u107 Z2228 107),(R Z6995 u28 28),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u94 Z3199 94)⟩,⟨⟨(R u107 Z551 107),(R Z4920 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u27 Z1579 27),Z5856,(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u45 Z2338 45),Z7272,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3773,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5153 u56 56) u78 78) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1879,(R Z6564 u28 28),Z1879,Z1879⟩,⟨(R u60 Z2636 60),Z7429,(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩,⟨⟨Z258,Z4190,Z258,Z258⟩,⟨(R u87 Z1072 87),(R (R Z5309 u56 56) u120 120),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2067,(R Z6901 u16 16),Z2067,Z2067⟩,⟨Z2942,(R Z7646 u28 28),Z2942,Z2942⟩⟩,⟨⟨Z390,Z4769,Z390,Z390⟩,⟨Z1238,(R Z5746 u93 93),Z1238,Z1238⟩,⟨(R u43 Z2246 43),(R Z7062 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3252⟩,⟨⟨Z604,Z4965,Z604,Z604⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),Z6050,(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7304 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3859,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z936,(R (R (R Z5183 u56 56) u78 78) u120 120),Z936,Z936⟩,⟨Z1943,(R Z6730 u64 64),Z1943,Z1943⟩,⟨(R u49 Z2699 49),(R Z7467 u64 64),(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨Z292,(R Z4534 u93 93),Z292,Z292⟩,⟨(R u94 Z1123 94),(R (R Z5404 u56 56) u120 120),(R u94 Z1123 94),(R u94 Z1123 94)⟩,⟨(R Z2101 u120 120),(R (R Z6931 u16 16) u64 64),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R u107 Z3037 107),(R Z7691 u28 28),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z406,(R Z4851 u93 93),Z406,Z406⟩,⟨(R (R (R u26 Z1329 26) u28 28) u30 30),Z5774,(R (R (R u26 Z1329 26) u28 28) u30 30),(R (R (R u26 Z1329 26) u28 28) u30 30)⟩,⟨(R u45 Z2300 45),(R (R Z7178 u16 16) u28 28),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3318⟩,⟨⟨(R u45 Z628 45),Z5024,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6242 u16 16),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2507 113),(R (R Z7331 u16 16) u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3672,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z761,(R Z5065 u78 78),Z761,Z761⟩,⟨Z1782,(R Z6348 u64 64),Z1782,Z1782⟩,⟨(R u49 Z2528 49),(R (R Z7360 u16 16) u28 28),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z180,Z3886,Z180,Z180⟩,⟨Z1018,(R Z5258 u93 93),Z1018,Z1018⟩,⟨Z1991,(R Z6792 u64 64),Z1991,Z1991⟩,⟨Z2770,(R Z7563 u64 64),Z2770,Z2770⟩⟩,⟨⟨(R u87 Z340 87),(R (R Z4680 u56 56) u120 120),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u87 Z1184 87),Z5493,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2204,(R Z6970 u64 64),Z2204,Z2204⟩,⟨Z3158,(R Z7817 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),Z4896,(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R Z1491 u30 30),(R (R Z5828 u56 56) u120 120),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u109 Z2326 109),Z7234,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3433⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3733,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z822,(R (R Z5140 u78 78) u93 93),Z822,Z822⟩,⟨Z1856,(R Z6456 u28 28),Z1856,Z1856⟩,⟨(R u49 Z2588 49),(R Z7401 u28 28),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4126 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1035,(R (R Z5288 u56 56) u120 120),Z1035,Z1035⟩,⟨Z2046,(R Z6846 u28 28),Z2046,Z2046⟩,⟨Z2830,(R Z7617 u64 64),Z2830,Z2830⟩⟩,⟨⟨Z366,(R (R Z4747 u56 56) u120 120),Z366,Z366⟩,⟨Z1213,(R Z5727 u93 93),Z1213,Z1213⟩,⟨(R u107 Z2233 107),(R Z7015 u64 64),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u94 Z3204 94)⟩,⟨⟨(R Z587 u16 16),Z4929,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1588,(R (R Z5865 u56 56) u120 120),Z1588,Z1588⟩,⟨(R u109 Z2358 109),(R Z7289 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3800,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z883,(R Z5163 u78 78),Z883,Z883⟩,⟨Z1886,Z6646,Z1886,Z1886⟩,⟨Z2664,(R Z7434 u28 28),Z2664,Z2664⟩⟩,⟨⟨Z267,(R (R Z4240 u56 56) u120 120),Z267,Z267⟩,⟨Z1096,(R Z5367 u93 93),Z1096,Z1096⟩,⟨Z2080,Z6913,Z2080,Z2080⟩,⟨(R u60 (R u26 Z2959 26) 60),(R (R Z7651 u28 28) u64 64),(R u60 (R u26 Z2959 26) 60),(R u60 (R u26 Z2959 26) 60)⟩⟩,⟨⟨Z394,(R (R Z4780 u56 56) u120 120),Z394,Z394⟩,⟨(R Z1253 u120 120),Z5755,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u60 (R u43 Z2250 43) 60),(R Z7106 u64 64),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,Z3261⟩,⟨⟨Z608,(R Z5006 u93 93),Z608,Z608⟩,⟨(R u94 Z1655 94),(R Z6098 u64 64),(R u94 Z1655 94),(R u94 Z1655 94)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7308 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3545⟩⟩,⟨⟨⟨Z141,Z3863,Z141,Z141⟩,⟨Z972,(R (R (R Z5189 u56 56) u78 78) u120 120),Z972,Z972⟩,⟨Z1962,(R Z6754 u28 28),Z1962,Z1962⟩,⟨(R u113 Z2713 113),(R Z7478 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4546 u93 93),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u94 Z1129 94),(R (R Z5413 u56 56) u120 120),(R u94 Z1129 94),(R u94 Z1129 94)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6936 u28 28),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64),(R Z7711 u64 64),(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64),(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4858 u93 93),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u27 Z1372 27),Z5781,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u45 Z2308 45),(R (R Z7187 u16 16) u64 64),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3326⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R Z5032 u56 56) u120 120),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1742,(R (R Z6254 u16 16) u28 28),Z1742,Z1742⟩,⟨(R u113 Z2511 113),(R Z7337 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3684,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z773,(R Z5071 u78 78),Z773,Z773⟩,⟨(R u107 Z1815 107),Z6402,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2549 113),(R (R Z7376 u16 16) u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z185,(R (R Z4036 u56 56) u120 120),Z185,Z185⟩,⟨Z1023,(R (R (R Z5264 u56 56) u93 93) u120 120),Z1023,Z1023⟩,⟨Z1995,Z6801,Z1995,Z1995⟩,⟨Z2780,Z7571,Z2780,Z2780⟩⟩,⟨⟨Z344,Z4704,Z344,Z344⟩,⟨(R u87 Z1188 87),(R (R Z5499 u56 56) u120 120),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u43 Z2211 43),Z6977,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7832 u64 64),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u43 Z521 43),(R Z4904 u78 78),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u94 (R (R Z1569 u78 78) u93 93) 94),(R (R Z5839 u56 56) u120 120),(R u94 (R (R Z1569 u78 78) u93 93) 94),(R u94 (R (R Z1569 u78 78) u93 93) 94)⟩,⟨(R u45 Z2330 45),(R Z7247 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3439⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3758,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z826 u78 78),(R (R (R (R Z5144 u56 56) u78 78) u93 93) u120 120),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1862,(R Z6492 u64 64),Z1862,Z1862⟩,⟨(R u113 Z2604 113),Z7412,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z231 65),(R Z4152 u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1040,Z5298,Z1040,Z1040⟩,⟨Z2051,Z6870,Z2051,Z2051⟩,⟨Z2893,Z7628,Z2893,Z2893⟩⟩,⟨⟨Z380,(R (R Z4757 u78 78) u93 93),Z380,Z380⟩,⟨(R (R Z1224 u23 23) u56 56),(R (R (R Z5734 u56 56) u93 93) u120 120),(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨(R u107 Z2238 107),(R Z7026 u64 64),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z4935,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1608,Z5978,Z1608,Z1608⟩,⟨(R Z2381 u78 78),(R Z7295 u16 16),(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3495⟩⟩,⟨⟨⟨Z87,Z3816,Z87,Z87⟩,⟨Z922,(R (R (R Z5168 u56 56) u78 78) u120 120),Z922,Z922⟩,⟨Z1890,Z6694,Z1890,Z1890⟩,⟨(R Z2677 u120 120),(R Z7445 u28 28),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z272,Z4251,Z272,Z272⟩,⟨Z1102,(R Z5372 u93 93),Z1102,Z1102⟩,⟨Z2088,(R Z6919 u16 16),Z2088,Z2088⟩,⟨Z2978,(R Z7677 u64 64),Z2978,Z2978⟩⟩,⟨⟨Z398,(R (R Z4795 u56 56) u120 120),Z398,Z398⟩,⟨(R (R (R Z1302 u90 90) u91 91) u93 93),Z5762,(R (R (R Z1302 u90 90) u91 91) u93 93),(R (R (R Z1302 u90 90) u91 91) u93 93)⟩,⟨(R u107 Z2270 107),(R Z7131 u28 28),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3294⟩,⟨⟨Z612,(R Z5011 u93 93),Z612,Z612⟩,⟨(R u94 Z1664 94),Z6186,(R u94 Z1664 94),(R u94 Z1664 94)⟩,⟨Z2483,(R (R Z7319 u16 16) u64 64),Z2483,Z2483⟩,Z3564⟩⟩,⟨⟨⟨Z161,Z3873,Z161,Z161⟩,⟨Z990,Z5200,Z990,Z990⟩,⟨Z1972,(R Z6765 u16 16),Z1972,Z1972⟩,⟨(R u113 Z2720 113),(R Z7488 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z309,Z4566,Z309,Z309⟩,⟨Z1133,(R (R (R Z5460 u56 56) u93 93) u120 120),Z1133,Z1133⟩,⟨Z2175,Z6947,Z2175,Z2175⟩,⟨(R (R u60 (R Z3078 u28 28) 60) u64 64),(R Z7744 u28 28),(R (R u60 (R Z3078 u28 28) 60) u64 64),(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩⟩,⟨⟨Z459,Z4867,Z459,Z459⟩,⟨(R (R (R u27 Z1385 27) u28 28) u59 59),Z5790,(R (R (R u27 Z1385 27) u28 28) u59 59),(R (R (R u27 Z1385 27) u28 28) u59 59)⟩,⟨(R u45 Z2312 45),(R Z7192 u28 28),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3351⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z5045,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1756,(R Z6278 u16 16),Z1756,Z1756⟩,⟨(R u113 Z2515 113),(R (R Z7342 u16 16) u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3710,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z808,(R Z5082 u78 78),Z808,Z808⟩,⟨Z1833,Z6426,Z1833,Z1833⟩,⟨(R u113 Z2553 113),(R Z7386 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z189,Z4054,Z189,Z189⟩,⟨Z1027,Z5269,Z1027,Z1027⟩,⟨Z2018,Z6823,Z2018,Z2018⟩,⟨(R Z2784 u120 120),(R Z7578 u28 28),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z353,(R (R Z4718 u56 56) u120 120),Z353,Z353⟩,⟨(R u87 Z1193 87),Z5508,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u43 Z2223 43),(R Z6982 u28 28),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u94 Z3191 94),(R Z7848 u64 64),(R u94 Z3191 94),(R u94 Z3191 94)⟩⟩,⟨⟨(R u43 (R u27 Z532 27) 43),(R Z4915 u78 78),(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨(R u27 Z1573 27),(R (R Z5848 u56 56) u120 120),(R u27 Z1573 27),(R u27 Z1573 27)⟩,⟨(R u45 Z2334 45),(R Z7255 u28 28),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3763,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z5149 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1873,Z6518,Z1873,Z1873⟩,⟨(R u113 Z2616 113),Z7421,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z4174 u56 56) u78 78) u120 120),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1064 u23 23),(R (R Z5303 u56 56) u120 120),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z2058,(R Z6880 u64 64),Z2058,Z2058⟩,⟨(R u113 Z2924 113),Z7639,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z385,(R (R (R Z4764 u56 56) u78 78) u120 120),Z385,Z385⟩,⟨(R u87 Z1230 87),(R Z5741 u93 93),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2242,(R Z7036 u64 64),Z2242,Z2242⟩,Z3242⟩,⟨⟨Z596,Z4947,Z596,Z596⟩,⟨(R (R (R Z1646 u16 16) u28 28) u30 30),Z6034,(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R Z1646 u16 16) u28 28) u30 30)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7300 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3830,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z931 u90 90),(R Z5176 u78 78),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u109 Z1925 109),Z6717,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2681,(R Z7449 u28 28),Z2681,Z2681⟩⟩,⟨⟨Z283,(R (R Z4298 u56 56) u120 120),Z283,Z283⟩,⟨Z1111,Z5384,Z1111,Z1111⟩,⟨Z2097,(R Z6926 u16 16),Z2097,Z2097⟩,⟨(R (R Z2995 u90 90) u124 124),(R Z7684 u64 64),(R (R Z2995 u90 90) u124 124),(R (R Z2995 u90 90) u124 124)⟩⟩,⟨⟨Z402,(R (R Z4809 u56 56) u120 120),Z402,Z402⟩,⟨(R u26 Z1316 26),Z5768,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u107 Z2277 107),(R Z7173 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R (R Z3312 u120 120) u124 124)⟩,⟨⟨Z616,Z5016,Z616,Z616⟩,⟨Z1668,(R Z6230 u64 64),Z1668,Z1668⟩,⟨(R u49 Z2490 49),(R Z7325 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3572⟩⟩,⟨⟨⟨Z172,Z3877,Z172,Z172⟩,⟨Z996,Z5206,Z996,Z996⟩,⟨Z1981,(R Z6773 u16 16),Z1981,Z1981⟩,⟨Z2734,(R Z7511 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R u87 Z329 87),(R (R Z4574 u56 56) u120 120),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u94 Z1139 94),Z5473,(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨Z2179,(R Z6958 u64 64),Z2179,Z2179⟩,⟨(R u45 Z3121 45),(R Z7754 u28 28),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u26 Z478 26),Z4878,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R (R (R Z1462 u90 90) u91 91) u124 124),(R (R Z5807 u56 56) u120 120),(R (R (R Z1462 u90 90) u91 91) u124 124),(R (R (R Z1462 u90 90) u91 91) u124 124)⟩,⟨(R u109 Z2316 109),(R Z7205 u28 28),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3373⟩,⟨⟨(R Z746 u16 16),Z5050,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1772,(R (R Z6292 u16 16) u64 64),Z1772,Z1772⟩,⟨(R u113 Z2519 113),(R Z7348 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3641,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z753,(R (R Z5062 u78 78) u93 93),Z753,Z753⟩,⟨Z1779,(R Z6310 u28 28),Z1779,Z1779⟩,⟨(R u49 Z2525 49),(R (R Z7356 u16 16) u28 28),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z177,Z3882,Z177,Z177⟩,⟨Z1008,(R (R Z5218 u56 56) u120 120),Z1008,Z1008⟩,⟨Z1988,(R Z6783 u28 28),Z1988,Z1988⟩,⟨Z2759,(R Z7527 u28 28),Z2759,Z2759⟩⟩,⟨⟨(R u87 Z334 87),(R (R Z4608 u56 56) u120 120),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u87 Z1178 87),Z5486,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2201,Z6964,Z2201,Z2201⟩,⟨(R u109 Z3143 109),(R (R Z7765 u28 28) u64 64),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),Z4887,(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨(R Z1488 u30 30),Z5821,(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u109 Z2323 109),(R Z7226 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3719,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z813,(R (R Z5091 u78 78) u93 93),Z813,Z813⟩,⟨Z1849,(R Z6448 u64 64),Z1849,Z1849⟩,⟨(R u113 Z2558 113),(R (R Z7396 u16 16) u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4102,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1032,Z5280,Z1032,Z1032⟩,⟨Z2038,(R Z6838 u64 64),Z2038,Z2038⟩,⟨(R (R Z2810 u23 23) u56 56),(R (R Z7596 u28 28) u64 64),(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨Z360,Z4741,Z360,Z360⟩,⟨(R u87 Z1199 87),(R Z5716 u93 93),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u107 Z2229 107),(R Z6997 u28 28),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u94 Z3200 94)⟩,⟨⟨(R u107 Z556 107),Z4921,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1582,(R (R Z5858 u56 56) u120 120),Z1582,Z1582⟩,⟨(R u45 Z2339 45),(R Z7277 u64 64),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3774,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z5156 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1880,(R (R Z6566 u28 28) u64 64),Z1880,Z1880⟩,⟨(R u60 Z2642 60),Z7430,(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨Z261,Z4214,Z261,Z261⟩,⟨Z1078,Z5312,Z1078,Z1078⟩,⟨Z2076,Z6904,Z2076,Z2076⟩,⟨Z2946,(R Z7647 u28 28),Z2946,Z2946⟩⟩,⟨⟨Z391,(R Z4773 u93 93),Z391,Z391⟩,⟨Z1239,(R (R (R Z5748 u56 56) u93 93) u120 120),Z1239,Z1239⟩,⟨(R u43 Z2247 43),(R (R Z7067 u16 16) u64 64),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3255⟩,⟨⟨Z605,(R Z5002 u93 93),Z605,Z605⟩,⟨(R u94 Z1652 94),Z6058,(R u94 Z1652 94),(R u94 Z1652 94)⟩,⟨Z2435,(R Z7305 u16 16),Z2435,Z2435⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3860,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z959 u23 23),(R Z5185 u78 78),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1955,(R Z6732 u16 16),Z1955,Z1955⟩,⟨(R u49 Z2700 49),Z7468,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4536 u93 93),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u94 Z1126 94),(R (R Z5408 u56 56) u120 120),(R u94 Z1126 94),(R u94 Z1126 94)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6933,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u107 Z3042 107),(R Z7693 u28 28),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4854 u93 93),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R (R u26 Z1330 26) u28 28) u30 30),(R (R Z5775 u56 56) u120 120),(R (R (R u26 Z1330 26) u28 28) u30 30),(R (R (R u26 Z1330 26) u28 28) u30 30)⟩,⟨(R u45 Z2301 45),(R Z7182 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3320⟩,⟨⟨(R u45 Z634 45),(R (R Z5025 u56 56) u120 120),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6244 u16 16),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2508 113),(R Z7332 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3675,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z762,(R Z5067 u78 78),Z762,Z762⟩,⟨Z1784,Z6350,Z1784,Z1784⟩,⟨(R u49 Z2529 49),(R (R (R Z7361 u16 16) u28 28) u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z181,Z3976,Z181,Z181⟩,⟨Z1019,(R Z5260 u93 93),Z1019,Z1019⟩,⟨Z1992,Z6794,Z1992,Z1992⟩,⟨Z2777,(R Z7566 u64 64),Z2777,Z2777⟩⟩,⟨⟨Z341,Z4688,Z341,Z341⟩,⟨(R u87 Z1185 87),(R (R Z5495 u56 56) u120 120),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2205,(R Z6972 u28 28),Z2205,Z2205⟩,⟨(R Z3179 u64 64),Z7819,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z512,Z4897,Z512,Z512⟩,⟨(R u94 Z1560 94),Z5830,(R u94 Z1560 94),(R u94 Z1560 94)⟩,⟨(R u109 Z2327 109),(R Z7237 u64 64),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3735,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z823,(R (R Z5141 u78 78) u93 93),Z823,Z823⟩,⟨Z1858,Z6466,Z1858,Z1858⟩,⟨(R u49 Z2591 49),Z7406,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4146 u78 78) u93 93),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1036,Z5290,Z1036,Z1036⟩,⟨Z2048,(R (R Z6847 u28 28) u64 64),Z2048,Z2048⟩,⟨(R u87 Z2831 87),(R Z7622 u64 64),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z369,Z4750,Z369,Z369⟩,⟨Z1215,(R (R (R Z5728 u56 56) u93 93) u120 120),Z1215,Z1215⟩,⟨(R u107 Z2234 107),Z7016,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3205⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4931,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R u27 Z1591 27),(R (R Z5871 u56 56) u120 120),(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u109 Z2360 109),(R Z7292 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3810,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u26 Z894 26),(R Z5164 u78 78),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1887,(R Z6649 u64 64),Z1887,Z1887⟩,⟨Z2670,Z7440,Z2670,Z2670⟩⟩,⟨⟨Z268,Z4246,Z268,Z268⟩,⟨Z1098,(R Z5368 u93 93),Z1098,Z1098⟩,⟨Z2082,(R Z6916 u64 64),Z2082,Z2082⟩,⟨(R u60 (R u26 Z2961 26) 60),(R Z7666 u64 64),(R u60 (R u26 Z2961 26) 60),(R u60 (R u26 Z2961 26) 60)⟩⟩,⟨⟨Z395,Z4782,Z395,Z395⟩,⟨(R u27 (R u26 Z1255 26) 27),(R (R Z5757 u56 56) u120 120),(R u27 (R u26 Z1255 26) 27),(R u27 (R u26 Z1255 26) 27)⟩,⟨(R u43 Z2251 43),(R Z7117 u64 64),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3262⟩,⟨⟨Z609,(R Z5007 u93 93),Z609,Z609⟩,⟨Z1658,(R Z6100 u64 64),Z1658,Z1658⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7309 u16 16),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3546⟩⟩,⟨⟨⟨Z158,Z3864,Z158,Z158⟩,⟨(R u87 Z981 87),(R Z5192 u78 78),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1965,Z6758,Z1965,Z1965⟩,⟨(R u113 Z2714 113),(R Z7482 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z298 u78 78),Z4554,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u94 Z1130 94),(R (R Z5414 u56 56) u120 120),(R u94 Z1130 94),(R u94 Z1130 94)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6938,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R (R u60 (R (R Z3075 u28 28) u59 59) 60) u64 64),(R Z7722 u64 64),(R (R u60 (R (R Z3075 u28 28) u59 59) 60) u64 64),(R (R u60 (R (R Z3075 u28 28) u59 59) 60) u64 64)⟩⟩,⟨⟨(R u65 Z446 65),Z4860,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R (R u27 Z1382 27) u28 28) u59 59),Z5782,(R (R (R u27 Z1382 27) u28 28) u59 59),(R (R (R u27 Z1382 27) u28 28) u59 59)⟩,⟨(R u45 Z2309 45),Z7189,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3327⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z5034,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1752,(R Z6265 u16 16),Z1752,Z1752⟩,⟨(R u113 Z2512 113),(R Z7338 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3688,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z774,(R Z5072 u78 78),Z774,Z774⟩,⟨(R u107 Z1818 107),Z6406,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2550 113),(R Z7379 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z186,Z4044,Z186,Z186⟩,⟨Z1024,(R Z5266 u93 93),Z1024,Z1024⟩,⟨Z1996,(R Z6805 u64 64),Z1996,Z1996⟩,⟨(R Z2781 u120 120),Z7574,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u87 Z345 87),Z4706,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u87 Z1189 87),Z5502,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u43 Z2212 43),Z6978,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z3183 u30 30),(R Z7839 u64 64),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u43 (R u27 Z522 27) 43),(R (R Z4910 u78 78) u93 93),(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨(R u94 (R (R (R Z1570 u78 78) u90 90) u93 93) 94),Z5841,(R u94 (R (R (R Z1570 u78 78) u90 90) u93 93) 94),(R u94 (R (R (R Z1570 u78 78) u90 90) u93 93) 94)⟩,⟨(R u45 Z2331 45),(R Z7250 u28 28),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3759,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z827 u78 78),(R (R Z5146 u78 78) u93 93),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1866,(R Z6494 u28 28),Z1866,Z1866⟩,⟨(R u113 Z2605 113),(R Z7413 u28 28),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4169 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1041,(R (R Z5299 u56 56) u120 120),Z1041,Z1041⟩,⟨Z2053,Z6871,Z2053,Z2053⟩,⟨(R u49 Z2902 49),(R Z7629 u64 64),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z381,(R Z4758 u78 78),Z381,Z381⟩,⟨(R (R Z1225 u23 23) u56 56),(R Z5736 u93 93),(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨(R u107 Z2239 107),(R Z7030 u64 64),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R Z3237 u59 59)⟩,⟨⟨Z592,Z4936,Z592,Z592⟩,⟨(R u87 Z1618 87),Z5984,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7296 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3817,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z925,(R Z5170 u78 78),Z925,Z925⟩,⟨(R u45 Z1892 45),(R Z6710 u64 64),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2678 u124 124),(R Z7446 u28 28),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z273,Z4252,Z273,Z273⟩,⟨Z1105,Z5376,Z1105,Z1105⟩,⟨Z2090,(R Z6920 u16 16),Z2090,Z2090⟩,⟨Z2989,Z7680,Z2989,Z2989⟩⟩,⟨⟨Z399,(R Z4802 u93 93),Z399,Z399⟩,⟨(R (R Z1304 u90 90) u91 91),(R (R Z5764 u56 56) u120 120),(R (R Z1304 u90 90) u91 91),(R (R Z1304 u90 90) u91 91)⟩,⟨(R u107 Z2272 107),(R Z7135 u28 28),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3300⟩,⟨⟨Z613,Z5012,Z613,Z613⟩,⟨(R u94 Z1665 94),Z6206,(R u94 Z1665 94),(R u94 Z1665 94)⟩,⟨Z2484,(R Z7320 u16 16),Z2484,Z2484⟩,Z3566⟩⟩,⟨⟨⟨Z164,Z3874,Z164,Z164⟩,⟨Z992,Z5202,Z992,Z992⟩,⟨Z1973,(R Z6766 u16 16),Z1973,Z1973⟩,⟨(R u113 Z2725 113),(R Z7491 u28 28),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z321 u23 23),Z4570,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1134,(R Z5462 u93 93),Z1134,Z1134⟩,⟨Z2176,(R Z6949 u28 28),Z2176,Z2176⟩,⟨Z3105,(R (R Z7747 u28 28) u64 64),Z3105,Z3105⟩⟩,⟨⟨(R u26 Z471 26),Z4870,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1456,(R (R Z5792 u56 56) u120 120),Z1456,Z1456⟩,⟨(R u109 Z2313 109),Z7198,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3357⟩,⟨⟨(R Z696 u30 30),Z5046,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1768,(R Z6280 u16 16),Z1768,Z1768⟩,⟨(R u113 Z2516 113),(R (R Z7343 u16 16) u28 28),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3713,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z809,(R Z5083 u78 78),Z809,Z809⟩,⟨Z1837,Z6430,Z1837,Z1837⟩,⟨(R u113 Z2554 113),(R (R Z7387 u16 16) u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z190,Z4056,Z190,Z190⟩,⟨Z1028,Z5271,Z1028,Z1028⟩,⟨Z2020,Z6824,Z2020,Z2020⟩,⟨Z2785,Z7584,Z2785,Z2785⟩⟩,⟨⟨Z354,(R (R Z4720 u56 56) u120 120),Z354,Z354⟩,⟨(R u87 Z1195 87),(R Z5709 u93 93),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R (R u43 Z2225 43) u59 59),Z6988,(R (R u43 Z2225 43) u59 59),(R (R u43 Z2225 43) u59 59)⟩,⟨(R u94 Z3193 94),(R Z7850 u64 64),(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4916 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1575,(R (R Z5849 u56 56) u120 120),Z1575,Z1575⟩,⟨(R u45 Z2335 45),(R (R Z7256 u28 28) u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3764,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z5150 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1875,(R Z6552 u28 28),Z1875,Z1875⟩,⟨(R u113 Z2617 113),(R Z7422 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z244,(R (R (R Z4176 u56 56) u78 78) u120 120),Z244,Z244⟩,⟨(R Z1065 u23 23),Z5305,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2060,(R Z6883 u64 64),Z2060,Z2060⟩,⟨(R u113 Z2928 113),Z7641,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z386,(R Z4766 u78 78),Z386,Z386⟩,⟨(R u87 Z1232 87),(R Z5742 u93 93),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u43 Z2243 43),(R Z7052 u64 64),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3244⟩,⟨⟨Z599,(R (R Z4948 u56 56) u120 120),Z599,Z599⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),(R Z6037 u16 16),(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7301 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3833,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z932,(R Z5178 u78 78),Z932,Z932⟩,⟨(R u109 Z1930 109),Z6719,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2682 49),(R Z7450 u28 28),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z285,(R Z4326 u93 93),Z285,Z285⟩,⟨Z1114,Z5391,Z1114,Z1114⟩,⟨(R Z2098 u120 120),(R Z6927 u16 16),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R (R Z2996 u90 90) u124 124),(R Z7687 u64 64),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨Z403,Z4811,Z403,Z403⟩,⟨(R u26 Z1317 26),Z5769,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u45 Z2297 45),(R Z7175 u16 16),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R (R Z3315 u120 120) u124 124)⟩,⟨⟨Z617,(R (R Z5017 u56 56) u120 120),Z617,Z617⟩,⟨Z1669,(R Z6234 u16 16),Z1669,Z1669⟩,⟨(R u49 Z2495 49),(R Z7327 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3574⟩⟩,⟨⟨⟨Z173,Z3878,Z173,Z173⟩,⟨Z999,Z5207,Z999,Z999⟩,⟨Z1982,(R Z6774 u16 16),Z1982,Z1982⟩,⟨Z2754,(R Z7512 u28 28),Z2754,Z2754⟩⟩,⟨⟨Z330,(R (R Z4575 u56 56) u120 120),Z330,Z330⟩,⟨Z1140,Z5475,Z1140,Z1140⟩,⟨Z2195,Z6959,Z2195,Z2195⟩,⟨(R u45 Z3125 45),(R Z7757 u28 28),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨Z489,(R (R Z4879 u56 56) u120 120),Z489,Z489⟩,⟨(R (R (R Z1463 u90 90) u91 91) u124 124),Z5809,(R (R (R Z1463 u90 90) u91 91) u124 124),(R (R (R Z1463 u90 90) u91 91) u124 124)⟩,⟨(R u109 Z2317 109),Z7215,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3375⟩,⟨⟨(R Z747 u16 16),(R (R Z5052 u56 56) u120 120),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1774,Z6296,Z1774,Z1774⟩,⟨(R u113 Z2521 113),(R Z7351 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3654,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z755,(R Z5063 u78 78),Z755,Z755⟩,⟨Z1780,(R Z6312 u28 28),Z1780,Z1780⟩,⟨(R u49 Z2526 49),(R (R Z7357 u16 16) u28 28),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z178,Z3883,Z178,Z178⟩,⟨Z1016,Z5220,Z1016,Z1016⟩,⟨Z1989,Z6787,Z1989,Z1989⟩,⟨Z2768,(R Z7529 u28 28),Z2768,Z2768⟩⟩,⟨⟨Z335,(R (R Z4636 u56 56) u120 120),Z335,Z335⟩,⟨(R u87 Z1180 87),Z5487,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2202,Z6967,Z2202,Z2202⟩,⟨(R u109 Z3145 109),(R (R Z7768 u28 28) u64 64),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z509 u90 90),(R (R Z4890 u56 56) u120 120),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R Z1489 u30 30),Z5823,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u109 Z2324 109),Z7227,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3722,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z820,(R (R (R Z5098 u56 56) u78 78) u120 120),Z820,Z820⟩,⟨Z1850,Z6450,Z1850,Z1850⟩,⟨(R u49 Z2576 49),(R (R Z7397 u16 16) u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4106 u56 56) u120 120),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1033,(R (R Z5281 u56 56) u120 120),Z1033,Z1033⟩,⟨Z2043,(R Z6842 u28 28),Z2043,Z2043⟩,⟨Z2827,(R Z7611 u64 64),Z2827,Z2827⟩⟩,⟨⟨Z363,Z4743,Z363,Z363⟩,⟨(R u87 Z1200 87),(R (R (R Z5721 u56 56) u93 93) u120 120),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u107 Z2230 107),(R Z6999 u28 28),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u94 Z3202 94)⟩,⟨⟨Z565,(R Z4926 u93 93),Z565,Z565⟩,⟨(R u27 Z1584 27),(R (R Z5859 u56 56) u120 120),(R u27 Z1584 27),(R u27 Z1584 27)⟩,⟨(R u109 Z2356 109),Z7278,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3794,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z5159 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1884,(R (R Z6568 u28 28) u64 64),Z1884,Z1884⟩,⟨(R u60 Z2648 60),Z7432,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z262,Z4236,Z262,Z262⟩,⟨(R Z1093 u93 93),(R (R Z5323 u56 56) u120 120),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z2077,Z6905,Z2077,Z2077⟩,⟨(R u60 (R u26 Z2950 26) 60),(R Z7648 u28 28),(R u60 (R u26 Z2950 26) 60),(R u60 (R u26 Z2950 26) 60)⟩⟩,⟨⟨Z392,Z4774,Z392,Z392⟩,⟨Z1241,(R (R (R Z5749 u56 56) u93 93) u120 120),Z1241,Z1241⟩,⟨(R u60 (R u43 Z2248 43) 60),(R Z7072 u28 28),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,Z3258⟩,⟨⟨Z606,(R Z5003 u93 93),Z606,Z606⟩,⟨(R u94 Z1653 94),(R Z6062 u28 28),(R u94 Z1653 94),(R u94 Z1653 94)⟩,⟨(R Z2456 u64 64),(R (R Z7306 u16 16) u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3861,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u87 Z968 87),(R Z5186 u78 78),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1956,Z6742,Z1956,Z1956⟩,⟨(R u113 Z2708 113),(R Z7473 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z295 u78 78),(R (R (R Z4538 u56 56) u93 93) u120 120),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1127,Z5410,Z1127,Z1127⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6934,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R (R Z3047 u91 91) u124 124),(R Z7695 u28 28),(R (R Z3047 u91 91) u124 124),(R (R Z3047 u91 91) u124 124)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4855 u56 56) u93 93) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R (R u26 Z1333 26) u28 28) u30 30),Z5778,(R (R (R u26 Z1333 26) u28 28) u30 30),(R (R (R u26 Z1333 26) u28 28) u30 30)⟩,⟨(R u45 Z2306 45),(R Z7184 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3322⟩,⟨⟨(R u109 Z657 109),Z5028,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6248 u16 16),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2509 113),(R (R Z7333 u16 16) u28 28),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3680,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z764,(R Z5068 u78 78),Z764,Z764⟩,⟨(R u43 Z1789 43),Z6356,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2530 49),(R Z7371 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z182,Z4020,Z182,Z182⟩,⟨Z1020,(R Z5262 u93 93),Z1020,Z1020⟩,⟨Z1993,(R Z6796 u28 28),Z1993,Z1993⟩,⟨Z2778,(R Z7568 u28 28),Z2778,Z2778⟩⟩,⟨⟨(R u87 Z342 87),(R (R Z4694 u56 56) u120 120),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u87 Z1186 87),Z5497,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2206,Z6974,Z2206,Z2206⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7822 u64 64),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u43 Z516 43),(R (R Z4899 u56 56) u120 120),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u94 (R (R (R Z1566 u78 78) u90 90) u93 93) 94),(R (R Z5833 u56 56) u120 120),(R u94 (R (R (R Z1566 u78 78) u90 90) u93 93) 94),(R u94 (R (R (R Z1566 u78 78) u90 90) u93 93) 94)⟩,⟨(R u109 Z2328 109),(R Z7238 u28 28),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3436⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3739,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z824 u78 78),(R (R Z5142 u78 78) u93 93),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1859,Z6486,Z1859,Z1859⟩,⟨(R u113 Z2602 113),(R Z7410 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4148 u78 78) u93 93),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1037,(R (R Z5294 u56 56) u120 120),Z1037,Z1037⟩,⟨Z2049,Z6863,Z2049,Z2049⟩,⟨(R u87 Z2833 87),Z7625,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z372,(R Z4751 u78 78),Z372,Z372⟩,⟨(R Z1222 u23 23),(R Z5730 u93 93),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R u107 Z2235 107),(R Z7021 u64 64),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3211⟩,⟨⟨(R Z589 u28 28),Z4932,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u87 Z1606 87),Z5972,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 Z2361 109),(R Z7293 u16 16),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3811,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z906,(R Z5166 u78 78),Z906,Z906⟩,⟨Z1888,(R Z6650 u64 64),Z1888,Z1888⟩,⟨(R (R Z2675 u120 120) u124 124),Z7442,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z270,Z4248,Z270,Z270⟩,⟨Z1099,(R (R (R Z5369 u56 56) u93 93) u120 120),Z1099,Z1099⟩,⟨Z2084,(R Z6917 u16 16),Z2084,Z2084⟩,⟨(R u60 (R u26 Z2962 26) 60),Z7669,(R u60 (R u26 Z2962 26) 60),(R u60 (R u26 Z2962 26) 60)⟩⟩,⟨⟨Z396,Z4793,Z396,Z396⟩,⟨(R u27 (R u26 Z1258 26) 27),Z5760,(R u27 (R u26 Z1258 26) 27),(R u27 (R u26 Z1258 26) 27)⟩,⟨(R u60 (R u43 Z2252 43) 60),(R Z7118 u28 28),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,Z3263⟩,⟨⟨Z610,(R (R (R Z5008 u56 56) u93 93) u120 120),Z610,Z610⟩,⟨(R u94 Z1662 94),(R Z6170 u16 16),(R u94 Z1662 94),(R u94 Z1662 94)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7310 u16 16) u28 28),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3550⟩⟩,⟨⟨⟨Z159,Z3866,Z159,Z159⟩,⟨(R Z986 u91 91),(R Z5197 u93 93),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1968,(R Z6763 u64 64),Z1968,Z1968⟩,⟨(R u113 Z2718 113),Z7484,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z299 u78 78),Z4558,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1131,(R Z5456 u93 93),Z1131,Z1131⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6942,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u60 (R (R Z3076 u28 28) u59 59) 60),(R Z7729 u64 64),(R u60 (R (R Z3076 u28 28) u59 59) 60),(R u60 (R (R Z3076 u28 28) u59 59) 60)⟩⟩,⟨⟨(R u65 Z449 65),Z4863,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R (R u27 Z1383 27) u28 28) u59 59),(R (R Z5784 u56 56) u120 120),(R (R (R u27 Z1383 27) u28 28) u59 59),(R (R (R u27 Z1383 27) u28 28) u59 59)⟩,⟨(R u45 Z2310 45),Z7190,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3328⟩,⟨⟨(R Z693 u16 16),Z5035,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1754,(R Z6266 u16 16),Z1754,Z1754⟩,⟨(R u113 Z2513 113),(R Z7339 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3707,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z775,(R (R Z5077 u78 78) u93 93),Z775,Z775⟩,⟨(R u107 Z1819 107),(R Z6410 u28 28),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2551 113),(R (R Z7382 u16 16) u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z187,Z4046,Z187,Z187⟩,⟨Z1025,(R Z5267 u93 93),Z1025,Z1025⟩,⟨Z2006,Z6812,Z2006,Z2006⟩,⟨(R Z2782 u120 120),Z7576,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u87 Z346 87),Z4708,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u87 Z1190 87),(R (R Z5504 u56 56) u120 120),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u43 Z2214 43),Z6980,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R (R Z3184 u30 30) u64 64),Z7844,(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R u43 (R u27 Z528 27) 43),(R Z4911 u78 78),(R u43 (R u27 Z528 27) 43),(R u43 (R u27 Z528 27) 43)⟩,⟨(R u94 (R (R Z1571 u78 78) u90 90) 94),(R (R Z5843 u56 56) u120 120),(R u94 (R (R Z1571 u78 78) u90 90) 94),(R u94 (R (R Z1571 u78 78) u90 90) 94)⟩,⟨(R u45 Z2332 45),(R Z7251 u28 28),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3760,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z828,(R (R Z5147 u78 78) u93 93),Z828,Z828⟩,⟨Z1867,(R Z6496 u28 28),Z1867,Z1867⟩,⟨(R u113 Z2613 113),Z7415,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4170 u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1042,Z5301,Z1042,Z1042⟩,⟨Z2054,Z6872,Z2054,Z2054⟩,⟨(R Z2916 u59 59),(R Z7632 u64 64),(R Z2916 u59 59),(R Z2916 u59 59)⟩⟩,⟨⟨Z382,(R Z4760 u78 78),Z382,Z382⟩,⟨(R u87 Z1228 87),(R Z5738 u93 93),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨(R u107 Z2240 107),Z7032,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3238⟩,⟨⟨Z593,(R Z4941 u93 93),Z593,Z593⟩,⟨(R (R Z1621 u91 91) u93 93),Z6022,(R (R Z1621 u91 91) u93 93),(R (R Z1621 u91 91) u93 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7297 u16 16) u28 28),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3818,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z928,(R Z5171 u78 78),Z928,Z928⟩,⟨(R u109 Z1918 109),(R Z6712 u64 64),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R (R Z2679 u120 120) u124 124),(R Z7447 u28 28),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z276,Z4294,Z276,Z276⟩,⟨Z1107,Z5377,Z1107,Z1107⟩,⟨Z2093,(R (R Z6922 u16 16) u28 28),Z2093,Z2093⟩,⟨(R Z2993 u124 124),(R Z7681 u64 64),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z400,Z4805,Z400,Z400⟩,⟨(R (R Z1305 u90 90) u93 93),Z5766,(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨(R u107 Z2273 107),(R (R Z7136 u28 28) u64 64),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3306⟩,⟨⟨Z614,Z5013,Z614,Z614⟩,⟨(R u94 Z1666 94),Z6218,(R u94 Z1666 94),(R u94 Z1666 94)⟩,⟨Z2485,(R Z7321 u16 16),Z2485,Z2485⟩,Z3569⟩⟩,⟨⟨⟨Z166,Z3875,Z166,Z166⟩,⟨Z993,Z5203,Z993,Z993⟩,⟨Z1976,(R Z6767 u16 16),Z1976,Z1976⟩,⟨(R u113 Z2726 113),(R Z7502 u28 28),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z323 u23 23),Z4572,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u94 Z1135 94),(R Z5463 u93 93),(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨Z2177,Z6953,Z2177,Z2177⟩,⟨(R u45 Z3108 45),(R Z7752 u28 28),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z472,(R (R Z4872 u56 56) u120 120),Z472,Z472⟩,⟨(R (R Z1460 u90 90) u91 91),(R (R Z5798 u56 56) u120 120),(R (R Z1460 u90 90) u91 91),(R (R Z1460 u90 90) u91 91)⟩,⟨(R u109 Z2314 109),(R Z7201 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3359⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R Z5047 u56 56) u120 120),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1770,(R Z6286 u16 16),Z1770,Z1770⟩,⟨(R u113 Z2517 113),(R Z7345 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3715,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z810,(R (R (R Z5084 u56 56) u78 78) u120 120),Z810,Z810⟩,⟨Z1840,Z6434,Z1840,Z1840⟩,⟨(R u113 Z2555 113),(R (R Z7391 u16 16) u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z192,(R Z4078 u93 93),Z192,Z192⟩,⟨Z1029,Z5272,Z1029,Z1029⟩,⟨Z2021,(R Z6828 u64 64),Z2021,Z2021⟩,⟨(R Z2786 u120 120),(R Z7587 u64 64),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z356,(R Z4733 u78 78),Z356,Z356⟩,⟨(R u87 Z1196 87),(R Z5712 u93 93),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u107 Z2226 107),(R Z6991 u64 64),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3195,(R Z7851 u64 64),Z3195,Z3195⟩⟩,⟨⟨(R u107 Z545 107),(R (R (R Z4917 u56 56) u78 78) u120 120),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1576,(R (R Z5853 u56 56) u120 120),Z1576,Z1576⟩,⟨(R u45 Z2336 45),Z7270,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3765,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z5151 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1876,(R Z6554 u28 28),Z1876,Z1876⟩,⟨Z2626,(R Z7424 u28 28),Z2626,Z2626⟩⟩,⟨⟨Z247,(R Z4182 u78 78),Z247,Z247⟩,⟨Z1067,Z5306,Z1067,Z1067⟩,⟨Z2062,(R Z6885 u16 16),Z2062,Z2062⟩,⟨(R u113 Z2934 113),(R Z7642 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z388,(R Z4767 u78 78),Z388,Z388⟩,⟨(R u87 Z1233 87),(R (R (R Z5743 u56 56) u93 93) u120 120),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨(R u43 Z2244 43),(R Z7053 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3246⟩,⟨⟨Z602,(R Z4955 u93 93),Z602,Z602⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R Z6038 u16 16),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7302 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3854,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z933 u90 90),(R (R (R Z5179 u56 56) u78 78) u120 120),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u109 Z1931 109),Z6725,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2688 49),(R Z7451 u28 28),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z286,(R Z4328 u93 93),Z286,Z286⟩,⟨(R Z1121 u30 30),(R (R Z5393 u56 56) u120 120),(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨(R Z2099 u120 120),(R Z6928 u16 16),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R Z2997 u90 90),(R Z7689 u28 28),(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩,⟨⟨Z404,Z4812,Z404,Z404⟩,⟨(R u26 Z1327 26),(R (R Z5770 u56 56) u120 120),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u45 Z2298 45),(R Z7176 u16 16),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R (R Z3316 u120 120) u124 124)⟩,⟨⟨Z618,Z5020,Z618,Z618⟩,⟨Z1676,(R Z6236 u16 16),Z1676,Z1676⟩,⟨(R u49 Z2505 49),(R Z7328 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3575⟩⟩,⟨⟨⟨Z174,Z3879,Z174,Z174⟩,⟨Z1001,(R Z5211 u93 93),Z1001,Z1001⟩,⟨Z1983,(R (R Z6778 u16 16) u64 64),Z1983,Z1983⟩,⟨(R Z2755 u56 56),Z7520,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z331,(R (R Z4576 u56 56) u120 120),Z331,Z331⟩,⟨Z1144,(R (R Z5477 u56 56) u120 120),Z1144,Z1144⟩,⟨Z2196,Z6960,Z2196,Z2196⟩,⟨(R u109 Z3134 109),(R (R Z7758 u28 28) u64 64),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z500,Z4881,Z500,Z500⟩,⟨(R (R Z1465 u90 90) u124 124),(R (R Z5812 u56 56) u120 120),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u109 Z2320 109),(R Z7217 u28 28),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3378⟩,⟨⟨(R Z749 u16 16),(R (R Z5053 u56 56) u120 120),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1775,Z6298,Z1775,Z1775⟩,⟨Z2522,(R (R Z7352 u16 16) u64 64),Z2522,Z2522⟩,Z3633⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27781 ok27781)
