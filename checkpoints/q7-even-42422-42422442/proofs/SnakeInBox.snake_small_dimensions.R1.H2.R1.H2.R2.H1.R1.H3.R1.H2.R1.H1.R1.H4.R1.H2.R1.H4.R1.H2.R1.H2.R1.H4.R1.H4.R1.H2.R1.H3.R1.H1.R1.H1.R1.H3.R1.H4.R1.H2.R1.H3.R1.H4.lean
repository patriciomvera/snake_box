import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1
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
private def s26596 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1116999919636250640) (lf 57349) (lf 57349)) (node (lf 352271) (lf 1117015860944044072) (lf 352271) (lf 352271)) (node (lf 114912858284177) (lf 801728703729385480) (lf 114912858284177) (lf 114912858284177)) (node (lf 132507057856721) (lf 8560226092389193351210) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 9597722763) (lf 927848738507571264) (lf 9597722763) (lf 9597722763)) (node (lf 103916265447589) (lf 9371846814931498893376) (lf 103916265447589) (lf 103916265447589)) (node (lf 2040025) (lf 7231889365801174908940) (lf 2040025) (lf 2040025)) (node (lf 136905641238713) (lf 130857722298476) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14295408787) (lf 7379472327789397770256) (lf 14295408787) (lf 14295408787)) (node (lf 16980091061) (lf 1098994316682887176) (lf 16980091061) (lf 16980091061)) (node (lf 1925315) (lf 107762072190996) (lf 1925315) (lf 1925315)) (lf 3522833)) (node (node (lf 8412526040113556504708) (lf 1080969471201902620) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 128107668906121) (lf 1062965521677123622) (lf 128107668906121) (lf 128107668906121)) (node (lf 1925227) (lf 6567806592340562624548) (lf 1925227) (lf 1925227)) (lf 3318163))) (node (node (node (lf 1597587) (lf 131954482479132) (lf 1597587) (lf 1597587)) (node (lf 335889) (lf 9150449846254446313516) (lf 335889) (lf 335889)) (node (lf 1745107) (lf 7674611221371986198536) (lf 1745107) (lf 1745107)) (node (lf 68727329415221) (lf 104465550524466) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 79174300680324) (lf 1144021520621748288) (lf 79174300680324) (lf 79174300680324)) (node (lf 3825623079) (lf 9150666030031676768320) (lf 3825623079) (lf 3825623079)) (node (lf 6510321749) (lf 107761535320076) (lf 6510321749) (lf 6510321749)) (lf 17114816755)) (node (node (lf 118757994430600) (lf 9298023783451228373008) (lf 118757994430600) (lf 118757994430600)) (node (lf 4362592313) (lf 950340894765252622) (lf 4362592313) (lf 4362592313)) (node (lf 6778560549) (lf 846768000148668454) (lf 6778560549) (lf 6778560549)) (lf 3260715)) (node (node (lf 2751766537) (lf 1144027563506122780) (lf 2751766537) (lf 2751766537)) (node (lf 7315529797) (lf 950373882933149752) (lf 7315529797) (lf 7315529797)) (node (lf 8389500973) (lf 7674692301558441803812) (lf 8389500973) (lf 8389500973)) (lf 3342697))) (node (node (node (lf 10000375941) (lf 107215269134376) (lf 10000375941) (lf 10000375941)) (node (lf 1466419) (lf 7379562419573154644020) (lf 1466419) (lf 1466419)) (node (lf 9002984002601856041108) (lf 720654015100207116) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 136905641205973) (lf 127555697705016) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1140973577) (lf 1117015865977405536) (lf 1140973577) (lf 1140973577)) (node (lf 66524816023593) (lf 9371954909019137376334) (lf 66524816023593) (lf 66524816023593)) (node (lf 1040479) (lf 765699907515662356) (lf 1040479) (lf 1040479)) (lf 1139548161054703804)) (node (node (lf 1556640) (lf 98959536488476) (lf 1556640) (lf 1556640)) (node (lf 125908377215173) (lf 950363984912433172) (lf 125908377215173) (lf 125908377215173)) (node (lf 16577798375) (lf 11409817642) (lf 16577798375) (lf 16577798375)) (lf 3277117)) (node (node (lf 3020251173) (lf 900814488306286632) (lf 3020251173) (lf 3020251173)) (node (lf 114912858267791) (lf 1071972722542493758) (lf 114912858267791) (lf 114912858267791)) (node (lf 69826572574799) (lf 93469628776486) (lf 69826572574799) (lf 69826572574799)) (lf 3449251))) (node (node (node (lf 891803995215036551) (lf 1135001675037114412) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 31339638464533) (lf 8855446060660679245876) (lf 31339638464533) (lf 31339638464533)) (node (lf 1777753) (lf 10738565132) (lf 1777753) (lf 1777753)) (node (lf 1040503) (lf 9002947961154144174142) (lf 1040503) (lf 1040503))) (node (node (lf 114909770817673) (lf 927820693310242832) (lf 114909770817673) (lf 114909770817673)) (node (lf 137451705614506) (lf 9372063014101892137072) (lf 137451705614506) (lf 137451705614506)) (node (lf 942181) (lf 93468420816916) (lf 942181) (lf 942181)) (lf 1148555360443678910)) (node (node (lf 417827) (lf 1116987273641295900) (lf 417827) (lf 417827)) (node (lf 1646665) (lf 950360687451242532) (lf 1646665) (lf 1646665)) (node (lf 108807456308923179341512744) (lf 1062963872007028816) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3391821)) (node (node (lf 95119232770189) (lf 954868679756480552) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750412361) (lf 15570985064) (lf 53331750412361) (lf 53331750412361)) (node (lf 1080995317913796814) (lf 129753513033766) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 3473791)))) (node (node (node (node (lf 1138821) (lf 94568939094044) (lf 1138821) (lf 1138821)) (node (lf 909351) (lf 1135039055815114792) (lf 909351) (lf 909351)) (node (lf 132506252353737) (lf 1044923083607834632) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507124990160) (lf 9003056036550084984874) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 13624270987) (lf 1008911880586788928) (lf 13624270987) (lf 13624270987)) (node (lf 134702591025317) (lf 9150512907644345892928) (lf 134702591025317) (lf 134702591025317)) (node (lf 1007691) (lf 6789203536828359393292) (lf 1007691) (lf 1007691)) (lf 1121531563521802424)) (node (node (lf 14295670933) (lf 7084360451406527102992) (lf 14295670933) (lf 14295670933)) (node (lf 1564735) (lf 950349690724188172) (lf 1564735) (lf 1564735)) (node (lf 1597603) (lf 9003074038853966594068) (lf 1597603) (lf 1597603)) (lf 3391773)) (node (node (lf 11208507526) (lf 927851479636181020) (lf 11208507526) (lf 11208507526)) (node (lf 8560262138234951729288) (lf 14161362986) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16846266603) (lf 8707628904894762926116) (lf 16846266603) (lf 16846266603)) (lf 3473761))) (node (node (node (lf 2483101701) (lf 138546787147804) (lf 2483101701) (lf 2483101701)) (node (lf 925713) (lf 8855337969871575646252) (lf 925713) (lf 925713)) (node (lf 1744981) (lf 101164197019656) (lf 1744981) (lf 1744981)) (node (lf 66528305913909) (lf 114361155321906) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 94567664820356) (lf 1135017068199903304) (lf 94567664820356) (lf 94567664820356)) (node (lf 11437512784544570687510) (lf 9372062987713613070400) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 761941) (lf 114358605185036) (lf 761941) (lf 761941)) (lf 2056427)) (node (node (lf 1946378259) (lf 9150512881256066826256) (lf 1946378259) (lf 1946378259)) (node (lf 869299194305118368) (lf 950360685974847502) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15638241445) (lf 1062940782262845478) (lf 15638241445) (lf 15638241445)) (lf 3260721)) (node (node (lf 57727112224777) (lf 1135023662652096540) (lf 57727112224777) (lf 57727112224777)) (node (lf 12249124504285802479684) (lf 1098994319904112696) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 139104127639725) (lf 103365099356196) (lf 139104127639725) (lf 139104127639725)) (lf 3285391))) (node (node (node (lf 13221666949) (lf 123158389325864) (lf 13221666949) (lf 13221666949)) (node (lf 16308920467) (lf 8855301945472603127860) (lf 16308920467) (lf 16308920467)) (node (lf 729111) (lf 6789068428839538032652) (lf 729111) (lf 729111)) (node (lf 139104664461493) (lf 104466221613116) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 5435957261) (lf 1144046257687216240) (lf 5435957261) (lf 5435957261)) (node (lf 136352328261812) (lf 9371954912317672259668) (lf 136352328261812) (lf 136352328261812)) (node (lf 1585320401457348696) (lf 10738630676) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 1139544861982818492)) (node (node (lf 1319057) (lf 116553870016540) (lf 1319057) (lf 1319057)) (node (lf 954873085387358340) (lf 1071972719723921428) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16040911047) (lf 1044936279357980728) (lf 16040911047) (lf 16040911047)) (lf 3408193)) (node (node (lf 24741897609229) (lf 1080958476085461032) (lf 24741897609229) (lf 24741897609229)) (node (lf 131405532717199) (lf 1044951125180874820) (lf 131405532717199) (lf 131405532717199)) (node (lf 7449960527) (lf 8560118003799113007142) (lf 7449960527) (lf 7449960527)) (lf 3219847))) (node (node (node (lf 79791760605864921497911300) (lf 878307492533633076) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 64325524299813) (lf 9150666023434607001652) (lf 64325524299813) (lf 64325524299813)) (node (lf 6510288969) (lf 6936714439023520940044) (lf 6510288969) (lf 6510288969)) (node (lf 17114783987) (lf 127556503011396) (lf 17114783987) (lf 17114783987))) (node (node (lf 936836693155217544) (lf 1134986279256293392) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 35738221912093) (lf 950337595827666952) (lf 35738221912093) (lf 35738221912093)) (node (lf 942147) (lf 8707664924895688933396) (lf 942147) (lf 942147)) (lf 3293443)) (node (node (lf 1466531) (lf 900818886352863260) (lf 1466531) (lf 1466531)) (node (lf 57729796874249) (lf 950373881590972452) (lf 57729796874249) (lf 57729796874249)) (node (lf 136905372803303) (lf 1099005863165591656) (lf 136905372803303) (lf 136905372803303)) (lf 3408207)) (node (node (lf 130303739125901) (lf 1135012667535654952) (lf 130303739125901) (lf 130303739125901)) (node (lf 6510223433) (lf 1099009165123027054) (lf 6510223433) (lf 6510223433)) (node (lf 1974385) (lf 8707664936990316838954) (lf 1974385) (lf 1974385)) (lf 107212047613968)))) (node (node (node (node (lf 1138823) (lf 107215269134364) (lf 1138823) (lf 1138823)) (node (lf 4228210727) (lf 7084360466799689891884) (lf 4228210727) (lf 4228210727)) (node (lf 1080987069898670280) (lf 6125057697579801018376) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 111830139851395719213236274) (lf 130853293113386) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 24740957921293) (lf 1080971125838446656) (lf 24740957921293) (lf 24740957921293)) (node (lf 134702859460757) (lf 8855392024062220468288) (lf 134702859460757) (lf 134702859460757)) (node (lf 1810643) (lf 9002839847275296391180) (lf 1810643) (lf 1810643)) (lf 2056315)) (node (node (lf 12416458901) (lf 9297969740255699828752) (lf 12416458901) (lf 12416458901)) (node (lf 1040447) (lf 950362884863918092) (lf 1040447) (lf 1040447)) (node (lf 7852597349) (lf 747687708834709540) (lf 7852597349) (lf 7852597349)) (lf 3178789)) (node (node (lf 2751782949) (lf 1117002666804314140) (lf 2751782949) (lf 2751782949)) (node (lf 647243) (lf 950367285460631602) (lf 647243) (lf 647243)) (node (lf 16040943819) (lf 6936777502612443775012) (lf 16040943819) (lf 16040943819)) (lf 3162467))) (node (node (node (lf 4630618117) (lf 94560953106467) (lf 4630618117) (lf 4630618117)) (node (lf 4362444817) (lf 9298086849239174463532) (lf 4362444817) (lf 4362444817)) (node (lf 102762974726248130400632852) (lf 103363220307976) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 112434676543674628493180980) (lf 130853829984306) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 9731956871) (lf 1135020366734786638) (lf 9731956871) (lf 9731956871)) (node (lf 3825639465) (lf 9371873840927309676616) (lf 3825639465) (lf 3825639465)) (node (lf 761885) (lf 134149814779916) (lf 761885) (lf 761885)) (lf 14020088513050675216444)) (node (node (lf 33537050976269) (lf 9371954874934276915216) (lf 33537050976269) (lf 33537050976269)) (node (lf 565315) (lf 1098994317085540366) (lf 565315) (lf 565315)) (node (lf 16443547845) (lf 801734202898137130) (lf 16443547845) (lf 16443547845)) (lf 3277107)) (node (node (lf 57728185999369) (lf 1135030259721961500) (lf 57728185999369) (lf 57728185999369)) (node (lf 1695823) (lf 950373883201585212) (lf 1695823) (lf 1695823)) (node (lf 139104127590573) (lf 8707800041680603316260) (lf 139104127590573) (lf 139104127590573)) (lf 3391859))) (node (node (node (lf 1006706695) (lf 136352529055784) (lf 1006706695) (lf 1006706695)) (node (lf 31339638579221) (lf 9150485879449511854132) (lf 31339638579221) (lf 31339638579221)) (node (lf 974871) (lf 747685508469276684) (lf 974871) (lf 974871)) (node (lf 9298276040563618513076) (lf 8560226102284798001212) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 88520417992845) (lf 1144050657881211000) (lf 88520417992845) (lf 88520417992845)) (node (lf 12685041835) (lf 9372062998708729348180) (lf 12685041835) (lf 12685041835)) (node (lf 123709622460577) (lf 6936714443421567451156) (lf 123709622460577) (lf 123709622460577)) (lf 14093884496544365527102)) (node (node (lf 15101075617) (lf 138546786926620) (lf 15101075617) (lf 15101075617)) (node (lf 1630279) (lf 116010826072120) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266164902) (lf 1098981673909780540) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3260741)) (node (node (lf 4094009381) (lf 864790088797028392) (lf 4094009381) (lf 4094009381)) (node (lf 1071971074416656526) (lf 14161576004) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 132507192090831) (lf 104464745218086) (lf 132507192090831) (lf 132507192090831)) (lf 3441021))) (node (node (node (lf 110510650499207) (lf 1116991674574110772) (lf 110510650499207) (lf 110510650499207)) (node (lf 101716973740197) (lf 9372062981116543303732) (lf 101716973740197) (lf 101716973740197)) (node (lf 14564368585) (lf 6789149493632830849036) (lf 14564368585) (lf 14564368585)) (node (lf 66528306077753) (lf 134153572876356) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 115460667506835) (lf 864770297587630096) (lf 115460667506835) (lf 115460667506835)) (node (lf 68723570745373) (lf 950357387037261832) (lf 68723570745373) (lf 68723570745373)) (node (lf 1990885) (lf 7674674278363839266836) (lf 1990885) (lf 1990885)) (lf 3227913)) (node (node (lf 88255274378863047984037892) (lf 1080962874132037660) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 99135754527527676485861384) (lf 1098994318561935396) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 132506789388489) (lf 15839002732) (lf 132506789388489) (lf 132506789388489)) (lf 3539279)) (node (node (lf 130304812884109) (lf 954876376337989672) (lf 130304812884109) (lf 130304812884109)) (node (lf 6510223377) (lf 6936606350433440595976) (lf 6510223377) (lf 6510223377)) (node (lf 7584211025) (lf 7674692304856976687146) (lf 7584211025) (lf 7584211025)) (lf 810727102260609040)))) (node (node (node (node (lf 1204363) (lf 116561319460892) (lf 1204363) (lf 1204363)) (node (lf 368681) (lf 7600923344060025405484) (lf 368681) (lf 368681)) (node (lf 8855446076609906933904) (lf 8560036922513145774088) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16577880243) (lf 9002839868166017318962) (lf 16577880243) (lf 16577880243))) (node (node (lf 80999653353768227677749252) (lf 1135012670153392192) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 9002857885867424759956) (lf 8855446067257749012544) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 2056403) (lf 8707709956493916209164) (lf 2056403) (lf 2056403)) (lf 17114833147)) (node (node (lf 14564139157) (lf 7822284257551779889168) (lf 14564139157) (lf 14564139157)) (node (lf 2089151) (lf 1062965519932293132) (lf 2089151) (lf 2089151)) (node (lf 7315693637) (lf 11007164452) (lf 7315693637) (lf 7315693637)) (lf 3309861)) (node (node (lf 2751782921) (lf 1008919572671741980) (lf 2751782921) (lf 2751782921)) (node (lf 15772278987) (lf 14161428530) (lf 15772278987) (lf 15772278987)) (node (lf 1941613) (lf 8560118002699601379364) (lf 1941613) (lf 1941613)) (lf 3342691))) (node (node (node (lf 9463472261) (lf 98966985670696) (lf 9463472261) (lf 9463472261)) (node (lf 7583834153) (lf 9371954890327439704108) (lf 7583834153) (lf 7583834153)) (node (lf 134704470204565) (lf 8781695088973470040072) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104664576213) (lf 9002893914660080746552) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 927820697673220230) (lf 1144030866671910996) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 8120639529) (lf 9298113889528636407886) (lf 8120639529) (lf 8120639529)) (node (lf 16980353237) (lf 93468018163726) (lf 16980353237) (lf 16980353237)) (lf 139104664527037)) (node (node (lf 10478164998020038606860) (lf 9298275985030361579536) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1613893) (lf 950350790772703252) (lf 1613893) (lf 1613893)) (node (lf 7449944167) (lf 936842191719497770) (lf 7449944167) (lf 7449944167)) (lf 3424567)) (node (node (lf 15772000427) (lf 1144050653250650140) (lf 15772000427) (lf 15772000427)) (node (lf 100949364644900102929465358) (lf 1098994320172548156) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1135039063399415980) (lf 9003074047650059616292) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3252619))) (node (node (node (lf 13355786375) (lf 139651063988264) (lf 13355786375) (lf 13355786375)) (node (lf 64325524299827) (lf 9371873829932193398836) (lf 64325524299827) (lf 64325524299827)) (node (lf 1728711) (lf 936836692819181580) (lf 1728711) (lf 1728711)) (node (lf 9298276040562678857908) (lf 129754989428796) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 114909770817679) (lf 774698303697944592) (lf 114909770817679) (lf 114909770817679)) (node (lf 104466222563498) (lf 9298276029010826690656) (lf 104466222563498) (lf 104466222563498)) (node (lf 123709823778976) (lf 91269397528596) (lf 123709823778976) (lf 123709823778976)) (lf 140204511772910)) (node (node (lf 123708011454609) (lf 927836086473162780) (lf 123708011454609) (lf 123708011454609)) (node (lf 13490512007) (lf 130856044986478) (lf 13490512007) (lf 13490512007)) (node (lf 66528037642281) (lf 1044942876427747396) (lf 66528037642281) (lf 66528037642281)) (lf 3408201)) (node (node (lf 7315365933) (lf 1135006070465789992) (lf 7315365933) (lf 7315365933)) (node (lf 5436465225) (lf 14161674320) (lf 5436465225) (lf 5436465225)) (node (lf 140203773485263) (lf 114360350015526) (lf 140203773485263) (lf 140203773485263)) (lf 3359103))) (node (node (node (lf 13490069641) (lf 1144013269854871604) (lf 13490069641) (lf 13490069641)) (node (lf 134702859460787) (lf 8265042170506912530496) (lf 134702859460787) (lf 134702859460787)) (node (lf 16711950553) (lf 91268860657676) (lf 16711950553) (lf 16711950553)) (node (lf 136905775554793) (lf 130855843250256) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 46732801187861) (lf 1116971880478474256) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953559221) (lf 950373879711924232) (lf 12953559221) (lf 12953559221)) (node (lf 1990887) (lf 9002857866071852417044) (lf 1990887) (lf 1990887)) (lf 3195149)) (node (node (lf 810742502000967812) (lf 900825483422728220) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 114912455598217) (lf 950362886608748582) (lf 114912455598217) (lf 114912455598217)) (node (lf 1080992019110461640) (lf 7674593222366639472676) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3490133)) (node (node (lf 1062952877763674252) (lf 1080980466318344232) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 62127843385361) (lf 78074452492296) (lf 62127843385361) (lf 62127843385361)) (node (lf 13577312605488510992464) (lf 104465013653546) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 878307490117713936))))) (node (node (node (node (node (lf 90119) (lf 1144021517400522768) (lf 90119) (lf 90119)) (node (lf 909355) (lf 1135030259721961512) (lf 909355) (lf 909355)) (node (lf 132506252353743) (lf 828750301493657608) (lf 132506252353743) (lf 132506252353743)) (node (lf 1085498367919587536) (lf 114360618450986) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 11476770955) (lf 954868685058244672) (lf 11476770955) (lf 11476770955)) (node (lf 103916265447573) (lf 7822347334334842257472) (lf 103916265447573) (lf 103916265447573)) (node (lf 761931) (lf 8707628891700623392780) (lf 761931) (lf 761931)) (node (lf 136905641107641) (lf 134156257230956) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 117110136283283) (lf 8855211853688846254096) (lf 117110136283283) (lf 117110136283283)) (node (lf 16980091053) (lf 14161084424) (lf 16980091053) (lf 16980091053)) (node (lf 1925283) (lf 9002947938064399990804) (lf 1925283) (lf 1925283)) (lf 3227925)) (node (node (lf 335911) (lf 1116998268757737500) (lf 335911) (lf 335911)) (node (lf 8560262142083443769540) (lf 1071972720931880998) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449976939) (lf 6789167521225479897124) (lf 7449976939) (lf 7449976939)) (lf 3375457))) (node (node (node (lf 7158066364012550996100) (lf 136350381572124) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 925737) (lf 9298023798844391161900) (lf 925737) (lf 925737)) (node (lf 1728707) (lf 8560054936911655288840) (lf 1728707) (lf 1728707)) (node (lf 68727597867093) (lf 9002893911361545863218) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 774698310208405636) (lf 1008916280780783688) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 4228325415) (lf 9298239982621621616704) (lf 4228325415) (lf 4228325415)) (node (lf 794717) (lf 8707800028486463782924) (lf 794717) (lf 794717)) (lf 17114816747)) (node (node (lf 118759605141652) (lf 9371810759746200797200) (lf 118759605141652) (lf 118759605141652)) (node (lf 4362575929) (lf 950349690858405902) (lf 4362575929) (lf 4362575929)) (node (lf 15906709733) (lf 882796797167697958) (lf 15906709733) (lf 15906709733)) (lf 3522863)) (node (node (lf 7046766629) (lf 1008922871206674460) (lf 7046766629) (lf 7046766629)) (node (lf 5436383245) (lf 1044951124375568440) (lf 5436383245) (lf 5436383245)) (node (lf 110016824881924623630630956) (lf 8560136017098110894116) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3178861))) (node (node (node (lf 11074117765) (lf 113262784528424) (lf 11074117765) (lf 11074117765)) (node (lf 11289920812058490978322) (lf 7600923348458071916596) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 9003002017000365523092) (lf 78074720927756) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905641205941) (lf 9003074058645175894072) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 5435957263) (lf 1144037461594194016) (lf 5435957263) (lf 5435957263)) (node (lf 136902151184565) (lf 9150666037728258162766) (lf 136902151184565) (lf 136902151184565)) (node (lf 1843297) (lf 846764700808478740) (lf 1843297) (lf 1843297)) (lf 1139548161054572732)) (node (node (lf 12751995022) (lf 105557411561500) (lf 12751995022) (lf 12751995022)) (node (lf 117111478853765) (lf 950367283447365652) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638257863) (lf 1044932980823097394) (lf 15638257863) (lf 15638257863)) (lf 3309885)) (node (node (lf 4094009387) (lf 927836086473162792) (lf 4094009387) (lf 4094009387)) (node (lf 131405666967695) (lf 1098994320306765886) (lf 131405666967695) (lf 131405666967695)) (node (lf 8523751535) (lf 8560090982201348735014) (lf 8523751535) (lf 8523751535)) (lf 3506553))) (node (node (node (lf 1122313) (lf 1135014320024813612) (lf 1122313) (lf 1122313)) (node (lf 64325255864357) (lf 9150593965840568942644) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510288981) (lf 6272631652368769122316) (lf 6510288981) (lf 6510288981)) (node (lf 16712130803) (lf 8781713133058793504830) (lf 16712130803) (lf 16712130803))) (node (node (lf 720655664502898824) (lf 1008885487810871312) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1548349) (lf 9372081028500401651824) (lf 1548349) (lf 1548349)) (node (lf 876647) (lf 6789203541226405904404) (lf 876647) (lf 876647)) (lf 3227907)) (node (node (lf 1351843) (lf 1135001672419213340) (lf 1351843) (lf 1351843)) (node (lf 57729796874309) (lf 950362886474530852) (lf 57729796874309) (lf 57729796874309)) (node (lf 108807751456828358694338600) (lf 13959954512) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3457357)) (node (node (lf 130303739125925) (lf 1008911876090232872) (lf 130303739125925) (lf 130303739125925)) (node (lf 62127843434569) (lf 1071986467847127148) (lf 62127843434569) (lf 62127843434569)) (node (lf 1144046262788374734) (lf 130853024677926) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 3506559)))) (node (node (node (node (lf 1204357) (lf 98966985670684) (lf 1204357) (lf 1204357)) (node (lf 516111) (lf 1135043453861691432) (lf 516111) (lf 516111)) (node (lf 123709085524113) (lf 1062937482117349384) (lf 123709085524113) (lf 123709085524113)) (node (lf 132507124957392) (lf 127554758180906) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 13624500363) (lf 1008911876090257472) (lf 13624500363) (lf 13624500363)) (node (lf 134702591025301) (lf 9298086860234290741312) (lf 134702591025301) (lf 134702591025301)) (node (lf 614427) (lf 9002812825677532119052) (lf 614427) (lf 614427)) (lf 9187586568371679461560)) (node (node (lf 954862087049461892) (lf 8264952072126085890064) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 532543) (lf 950350790235832332) (lf 532543) (lf 532543)) (node (lf 8929278100447367282850) (lf 129752305074196) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3473693)) (node (node (lf 15436406946) (lf 954873077803057180) (lf 15436406946) (lf 15436406946)) (node (lf 8560262142083443769480) (lf 950360688390766642) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906726091) (lf 9002776810074652622884) (lf 15906726091) (lf 15906726091)) (lf 3490145))) (node (node (node (lf 4630585349) (lf 138551552344092) (lf 4630585349) (lf 4630585349)) (node (lf 4362444841) (lf 9150485875051465343020) (lf 4362444841) (lf 4362444841)) (node (lf 64327135043605) (lf 7231970428395444469768) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329300533) (lf 127555295051826) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1171471) (lf 1135017070347386952) (lf 1171471) (lf 1171471)) (node (lf 11437512784544570589206) (lf 9372081002112122585152) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 8389369941) (lf 8707908114877520871436) (lf 8389369941) (lf 8389369941)) (lf 2072701)) (node (node (lf 1946378251) (lf 8855446040869469945872) (lf 1946378251) (lf 1946378251)) (node (lf 106115624304824) (lf 950362884998135822) (lf 106115624304824) (lf 106115624304824)) (node (lf 16443613413) (lf 1071947981517602854) (lf 16443613413) (lf 16443613413)) (lf 3326257)) (node (node (lf 3825541129) (lf 1144030862041055260) (lf 3825541129) (lf 3825541129)) (node (lf 12249052440094292082700) (lf 14161477688) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 139104396091621) (lf 104464611000356) (lf 139104396091621) (lf 139104396091621)) (lf 3375473))) (node (node (node (lf 13221798021) (lf 131952334995496) (lf 13221798021) (lf 13221798021)) (node (lf 1089970077883973778) (lf 9150449850652492824628) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 974931) (lf 9002677717688710758412) (lf 974931) (lf 974931)) (node (lf 139104664330421) (lf 7674728343549600366652) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 5435957257) (lf 1144046259834699888) (lf 5435957257) (lf 5435957257)) (node (lf 12819341491) (lf 9150666041026793046100) (lf 12819341491) (lf 12819341491)) (node (lf 1585320401457348688) (lf 6272631656766815633428) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 2089087)) (node (node (lf 1581217) (lf 123151745089564) (lf 1581217) (lf 1581217)) (node (lf 1026930679425286276) (lf 1098994317488193556) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040911015) (lf 12349341752) (lf 16040911015) (lf 16040911015)) (lf 3506497)) (node (node (lf 59926403964965) (lf 1116987273641295912) (lf 59926403964965) (lf 59926403964965)) (node (lf 131405532684431) (lf 1062965523690389572) (lf 131405532684431) (lf 131405532684431)) (node (lf 8523735143) (lf 8707691956389057855526) (lf 8523735143) (lf 8523735143)) (lf 3375485))) (node (node (node (lf 9740205152083120300038) (lf 927840484519739427) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 64325524299797) (lf 9298239976024551850036) (lf 64325524299797) (lf 64325524299797)) (node (lf 8120967257) (lf 8707601870102859120652) (lf 8120967257) (lf 8120967257)) (node (lf 17114783975) (lf 8781713136357328388164) (lf 17114783975) (lf 17114783975))) (node (node (lf 3422724115) (lf 1143993478645252112) (lf 3422724115) (lf 3422724115)) (node (lf 68723839311901) (lf 950340894362599432) (lf 68723839311901) (lf 68723839311901)) (node (lf 106994141370981130044981282) (lf 9002812830075578630164) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3318163)) (node (node (lf 1351717) (lf 927840484519739420) (lf 1351717) (lf 1351717)) (node (lf 99135754527527676485877828) (lf 1044951123033391140) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 132506789404873) (lf 15570567272) (lf 132506789404873) (lf 132506789404873)) (lf 3440975)) (node (node (lf 103915460010125) (lf 1144019866924613672) (lf 103915460010125) (lf 103915460010125)) (node (lf 7583965257) (lf 15973638254) (lf 7583965257) (lf 7583965257)) (node (lf 62129856946281) (lf 97867943788586) (lf 62129856946281) (lf 62129856946281)) (lf 79167521841168)))) (node (node (node (node (lf 1204359) (lf 109962102112284) (lf 1204359) (lf 1204359)) (node (lf 7449436199) (lf 9297969755648862617644) (lf 7449436199) (lf 7449436199)) (node (lf 1008921229322158224) (lf 8560027915313891016712) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16577896691) (lf 134151828045866) (lf 16577896691) (lf 16577896691))) (node (node (lf 1946296333) (lf 1116998271643877440) (lf 1946296333) (lf 1946296333)) (node (lf 134702322458773) (lf 9150539929242110165056) (lf 134702322458773) (lf 134702322458773)) (node (lf 1810635) (lf 101164465455116) (lf 1810635) (lf 1810635)) (lf 8523849851)) (node (node (lf 14563942549) (lf 9371756716550672252944) (lf 14563942549) (lf 14563942549)) (node (lf 1581247) (lf 950367282910494732) (lf 1581247) (lf 1581247)) (node (lf 7047258181) (lf 765702107344224292) (lf 7047258181) (lf 7047258181)) (lf 3195173)) (node (node (lf 22542605918217) (lf 1135017065582231580) (lf 22542605918217) (lf 22542605918217)) (node (lf 876619) (lf 1044951123972915250) (lf 876619) (lf 876619)) (node (lf 16040943787) (lf 8707664933691781955620) (lf 16040943787) (lf 16040943787)) (lf 3195235))) (node (node (node (lf 2483200005) (lf 94568939094056) (lf 2483200005) (lf 2483200005)) (node (lf 7583834157) (lf 9150539918246993887276) (lf 7583834157) (lf 7583834157)) (node (lf 134704738771093) (lf 8707745983091911983112) (lf 134704738771093) (lf 134704738771093)) (node (lf 139104933028083) (lf 134152364916786) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13892722831) (lf 1117009268907638868) (lf 13892722831) (lf 13892722831)) (node (lf 8120639541) (lf 9298113886230101524552) (lf 8120639541) (lf 8120639541)) (node (lf 8389369885) (lf 747685508603494414) (lf 8389369885) (lf 8389369885)) (lf 14020088513050138345532)) (node (node (lf 10478020865789331144716) (lf 9150666003643397701648) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1614019) (lf 14161133582) (lf 1614019) (lf 1614019)) (node (lf 16443547813) (lf 828755800662409258) (lf 16443547813) (lf 16443547813)) (lf 3309875)) (node (node (lf 1400875) (lf 1135039055815114780) (lf 1400875) (lf 1400875)) (node (lf 61028331806735) (lf 1044951124644003900) (lf 61028331806735) (lf 61028331806735)) (node (lf 1135039063399416036) (lf 114360215797796) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3178869))) (node (node (node (lf 2617319431) (lf 138549404860456) (lf 2617319431) (lf 2617319431)) (node (lf 64325255864371) (lf 9298059832039456702516) (lf 64325255864371) (lf 64325255864371)) (node (lf 1777875) (lf 765699906978791436) (lf 1777875) (lf 1777875)) (node (lf 9298276040563618382004) (lf 8707800054874742849596) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 114908697059469) (lf 1144052854756982908) (lf 114908697059469) (lf 114908697059469)) (node (lf 16845873331) (lf 9372081013107238862932) (lf 16845873331) (lf 16845873331)) (node (lf 123709823844560) (lf 8707601874500905631764) (lf 123709823844560) (lf 123709823844560)) (lf 14093884494345342271550)) (node (node (lf 12953329809) (lf 139646432772124) (lf 12953329809) (lf 12953329809)) (node (lf 5302198343) (lf 116011094507580) (lf 5302198343) (lf 5302198343)) (node (lf 1908841) (lf 12617777212) (lf 1908841) (lf 1908841)) (lf 3293509)) (node (node (lf 3020201997) (lf 954862082686615592) (lf 3020201997) (lf 3020201997)) (node (lf 1071971074416623758) (lf 1044951125986181200) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 140203907735783) (lf 8560172046994641551398) (lf 140203907735783) (lf 140203907735783)) (lf 3473789))) (node (node (node (lf 13490004103) (lf 1135006073083625524) (lf 13490004103) (lf 13490004103)) (node (lf 101716973740181) (lf 9372080995515052818484) (lf 101716973740181) (lf 101716973740181)) (node (lf 16711885013) (lf 6936723446222775697420) (lf 16711885013) (lf 16711885013)) (node (lf 13872496543863466164312) (lf 127557308317776) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1220629) (lf 954842291477217296) (lf 1220629) (lf 1220629)) (node (lf 11658630518499183001628) (lf 950360685572194312) (lf 11658630518499183001628) (lf 11658630518499183001628)) (node (lf 1876163) (lf 8707691946493453205524) (lf 1876163) (lf 1876163)) (lf 3293449)) (node (node (lf 88255274414894044026257412) (lf 1116991671687872540) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 128106595147973) (lf 14161313828) (lf 128106595147973) (lf 128106595147973)) (node (lf 136905372803273) (lf 15973220462) (lf 136905372803273) (lf 136905372803273)) (lf 3391829)) (node (node (lf 846771849111306380) (lf 1080977167783411752) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7583965201) (lf 8707493781512778776584) (lf 7583965201) (lf 7583965201)) (node (lf 7584194665) (lf 8560136020396645777450) (lf 7584194665) (lf 7584194665)) (lf 864770297587589136)))) (node (node (node (node (lf 1335435) (lf 123156241842204) (lf 1335435) (lf 1335435)) (node (lf 532525) (lf 7822284272944942678060) (lf 532525) (lf 532525)) (node (lf 1080987069898621072) (lf 8781397851398063046664) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 9224480056519836713138) (lf 101167015591986) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 95117487743115) (lf 1135012667535679552) (lf 95117487743115) (lf 95117487743115)) (node (lf 9002839869819446395028) (lf 9150593972437638709312) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 2056395) (lf 103363488743436) (lf 2056395) (lf 2056395)) (lf 16980599027)) (node (node (lf 12416458889) (lf 8265006115321614434320) (lf 12416458889) (lf 12416458889)) (node (lf 1581121) (lf 1071972719187050508) (lf 1581121) (lf 1581121)) (node (lf 7315693605) (lf 765703206855852070) (lf 7315693605) (lf 7315693605)) (lf 3326245)) (node (node (lf 7046766631) (lf 1080977167783411740) (lf 7046766631) (lf 7046766631)) (node (lf 13893197963) (lf 950362887816708152) (lf 13893197963) (lf 13893197963)) (node (lf 8389501035) (lf 8707691955289546227748) (lf 8389501035) (lf 8389501035)) (lf 3211625))) (node (node (node (lf 10000343173) (lf 105557411561507) (lf 10000343173) (lf 10000343173)) (node (lf 7583637521) (lf 9150666019036560490540) (lf 7583637521) (lf 7583637521)) (node (lf 9003002018649834406084) (lf 127552476479496) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139104933028069) (lf 107764488110136) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1187857) (lf 1080987066810892384) (lf 1187857) (lf 1187857)) (node (lf 35737953542185) (lf 8855446074954330406990) (lf 35737953542185) (lf 35737953542185)) (node (lf 138553499295956) (lf 101164599672846) (lf 138553499295956) (lf 138553499295956)) (lf 139104664395965)) (node (node (lf 10478164998020038557708) (lf 9372062961325334003728) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 5704851525) (lf 950357387842568212) (lf 5704851525) (lf 5704851525)) (node (lf 7047274535) (lf 1044928582776586282) (lf 7047274535) (lf 7047274535)) (lf 3506487)) (node (node (lf 15771984011) (lf 1144052852273938460) (lf 15771984011) (lf 15771984011)) (node (lf 100949364644900102929432590) (lf 14161510460) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1135037413930598572) (lf 129753378816036) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3375481))) (node (node (node (lf 11208351879) (lf 864785697394393132) (lf 11208351879) (lf 11208351879)) (node (lf 29140480991253) (lf 8855392017465150701620) (lf 29140480991253) (lf 29140480991253)) (node (lf 2023635) (lf 1044923083876270092) (lf 2023635) (lf 2023635)) (node (lf 2023543) (lf 130854501072956) (lf 2023543) (lf 2023543))) (node (node (lf 88520417976457) (lf 810727101253779472) (lf 88520417976457) (lf 88520417976457)) (node (lf 137451705696434) (lf 9372063005305799114848) (lf 137451705696434) (lf 137451705696434)) (node (lf 123709555343520) (lf 6789167512429386874900) (lf 123709555343520) (lf 123709555343520)) (lf 140204511772862)) (node (node (lf 303139) (lf 954857684640038940) (lf 303139) (lf 303139)) (node (lf 15503843527) (lf 134154579869812) (lf 15503843527) (lf 15503843527)) (node (lf 62129453998121) (lf 1062957274937262148) (lf 62129453998121) (lf 62129453998121)) (lf 3424585)) (node (node (lf 7315234829) (lf 1144013269854748712) (lf 7315234829) (lf 7315234829)) (node (lf 6510223439) (lf 1062977069569114216) (lf 6510223439) (lf 6510223439)) (node (lf 140203773452495) (lf 8781695105466144456742) (lf 140203773452495) (lf 140203773452495)) (lf 3383707))) (node (node (node (lf 900799099506311300) (lf 900825489529700416) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 99517816152213) (lf 8855337980866691924032) (lf 99517816152213) (lf 99517816152213)) (node (lf 1843417) (lf 6567806579146423091212) (lf 1843417) (lf 1843417)) (node (lf 136905775554745) (lf 134154378182736) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 83418980840616371454885892) (lf 1134986279256391696) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12953559213) (lf 1044951121154342920) (lf 12953559213) (lf 12953559213)) (node (lf 1892547) (lf 103364025614356) (lf 1892547) (lf 1892547)) (lf 3244301)) (node (node (lf 1026919682631049378) (lf 927847081589604380) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 128107668906181) (lf 950363986120392742) (lf 128107668906181) (lf 128107668906181)) (node (lf 1117020816129425608) (lf 8560036937906308562980) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3539285)) (node (node (lf 1062952877763625100) (lf 1117009263874179112) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 62128917192721) (lf 81372987424776) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507192107241) (lf 7674728333653995716650) (lf 132507192107241) (lf 132507192107241)) (lf 1008895936393117712))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 10939072540) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 516135) (lf 1144037459110920232) (lf 516135) (lf 516135)) (node (lf 123709085573265) (lf 846764700003172360) (lf 123709085573265) (lf 123709085573265)) (node (lf 132507124990184) (lf 8707908131370195288106) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 13624254603) (lf 954870336271843392) (lf 13624254603) (lf 13624254603)) (node (lf 134702859493557) (lf 8265069192104676802624) (lf 134702859493557) (lf 134702859493557)) (node (lf 1007709) (lf 9002776796880513089548) (lf 1007709) (lf 1007709)) (node (lf 1121531563521933528) (lf 134156391448686) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 12147925125) (lf 9150359758868735950864) (lf 12147925125) (lf 12147925125)) (node (lf 139100905971885) (lf 950340894631034892) (lf 139100905971885) (lf 139100905971885)) (node (lf 1990851) (lf 114359142055956) (lf 1990851) (lf 1990851)) (lf 3277077)) (node (node (lf 319495) (lf 1135012667535654940) (lf 319495) (lf 319495)) (node (lf 7969930299079227113608) (lf 1098994318696153126) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7315742763) (lf 6936741473815424745508) (lf 7315742763) (lf 7315742763)) (lf 3408225))) (node (node (node (lf 1089541) (lf 136352529055772) (lf 1089541) (lf 1089541)) (node (lf 532497) (lf 9371810775139363586092) (lf 532497) (lf 532497)) (node (lf 1990867) (lf 93467615510536) (lf 1990867) (lf 1990867)) (node (lf 68727597867061) (lf 107764085456946) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 94567664820362) (lf 1080973874818842696) (lf 94567664820362) (lf 94567664820362)) (node (lf 11437260579666500304918) (lf 9372026958916594040896) (lf 11437260579666500304918) (lf 11437260579666500304918)) (node (lf 8389402717) (lf 8781587004781436207116) (lf 8389402717) (lf 8389402717)) (lf 2089211)) (node (node (lf 118759605043336) (lf 8855337954478412857360) (lf 118759605043336) (lf 118759605043336)) (node (lf 1441187619047702584) (lf 950350790370050062) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16443580645) (lf 936839992696242214) (lf 16443580645) (lf 16443580645)) (lf 3211569)) (node (node (lf 31338833158153) (lf 1080980466318344220) (lf 31338833158153) (lf 31338833158153)) (node (lf 7315529741) (lf 1062965522885083192) (lf 7315529741) (lf 7315529741)) (node (lf 139104396091627) (lf 8707709969688055742500) (lf 139104396091627) (lf 139104396091627)) (lf 3244397))) (node (node (node (lf 13221601413) (lf 116559171977256) (lf 13221601413) (lf 13221601413)) (node (lf 12148170899) (lf 7822284277342989189172) (lf 12148170899) (lf 12148170899)) (node (lf 729159) (lf 6051198665889813790732) (lf 729159) (lf 729159)) (node (lf 136905641074869) (lf 129754720993336) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1140957193) (lf 1144037463741677664) (lf 1140957193) (lf 1140957193)) (node (lf 16711622837) (lf 9372081009808703979598) (lf 16711622837) (lf 16711622837)) (node (lf 12986944728738600517712) (lf 1044923084413141012) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 1139548160517701820)) (node (node (lf 12751995022) (lf 109955994943516) (lf 12751995022) (lf 12751995022)) (node (lf 125908377182341) (lf 1044951121959649300) (lf 125908377182341) (lf 125908377182341)) (node (lf 15638257831) (lf 11946688562) (lf 15638257831) (lf 15638257831)) (lf 3350935)) (node (node (lf 3020251149) (lf 954857684640038952) (lf 3020251149) (lf 3020251149)) (node (lf 131405532717255) (lf 14161526846) (lf 131405532717255) (lf 131405532717255)) (node (lf 7584211023) (lf 97867675353126) (lf 7584211023) (lf 7584211023)) (lf 3539321))) (node (node (node (lf 40134926016521) (lf 1144008874291871788) (lf 40134926016521) (lf 40134926016521)) (node (lf 64325255864341) (lf 9298167918430513791028) (lf 64325255864341) (lf 64325255864341)) (node (lf 5973385289) (lf 6567779557548658819084) (lf 5973385289) (lf 5973385289)) (node (lf 17114800375) (lf 134153170223166) (lf 17114800375) (lf 17114800375))) (node (node (lf 936828446616682632) (lf 1080943082922541072) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 35738221977629) (lf 9372081032898448162936) (lf 35738221977629) (lf 35738221977629)) (node (lf 942187) (lf 6936777493816350752788) (lf 942187) (lf 942187)) (lf 3252619)) (node (node (lf 1368227) (lf 1144008871808172060) (lf 1368227) (lf 1368227)) (node (lf 44535120437257) (lf 950363985986175012) (lf 44535120437257) (lf 44535120437257)) (node (lf 108807751488355205487591464) (lf 1062977066146562152) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3490125)) (node (node (lf 103915460059277) (lf 1080969471201902632) (lf 103915460059277) (lf 103915460059277)) (node (lf 62128917192783) (lf 1099008065611399276) (lf 62128917192783) (lf 62128917192783)) (node (lf 1144046262788341966) (lf 134151559610406) (lf 1144046262788341966) (lf 1144046262788341966)) (lf 139651063988259)))) (node (node (node (node (lf 1335429) (lf 107214463729692) (lf 1335429) (lf 1335429)) (node (lf 909375) (lf 1144050653250650152) (lf 909375) (lf 909375)) (node (lf 132505178546321) (lf 1098966279136378888) (lf 132505178546321) (lf 132505178546321)) (node (lf 132506990739664) (lf 9003074050948594499626) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 909820592747806859) (lf 1008913531800387648) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 103915996881045) (lf 9371873836529263165504) (lf 103915996881045) (lf 103915996881045)) (node (lf 1007643) (lf 97865930522636) (lf 1007643) (lf 1007643)) (lf 1121531562716496056)) (node (node (lf 188423) (lf 8855247882485865283600) (lf 188423) (lf 188423)) (node (lf 8523358271) (lf 950357387305697292) (lf 8523358271) (lf 8523358271)) (node (lf 1876069) (lf 130851816718356) (lf 1876069) (lf 1876069)) (lf 3490077)) (node (node (lf 126455045701766) (lf 1008916274136809500) (lf 126455045701766) (lf 126455045701766)) (node (lf 8560262142083443753096) (lf 950362887414054962) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906726059) (lf 93469494558756) (lf 15906726059) (lf 15906726059)) (lf 3514795))) (node (node (node (lf 1409392645) (lf 139648916504604) (lf 1409392645) (lf 1409392645)) (node (lf 3020234769) (lf 9298059827641410191404) (lf 3020234769) (lf 3020234769)) (node (lf 102762974726248130400632900) (lf 7674692286165279014920) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 68727329169461) (lf 9003074055346641010738) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5301739535) (lf 1144024267454660680) (lf 5301739535) (lf 5301739535)) (node (lf 1515577) (lf 8265069196502723313736) (lf 1515577) (lf 1515577)) (node (lf 6241820701) (lf 127552744914956) (lf 6241820701) (lf 6241820701)) (lf 68727329366077)) (node (node (lf 33537051025429) (lf 9150593946049359642640) (lf 33537051025429) (lf 33537051025429)) (node (lf 106115490054304) (lf 950363984509779982) (lf 106115490054304) (lf 106115490054304)) (node (lf 15906676933) (lf 1098969579281874982) (lf 15906676933) (lf 15906676933)) (lf 3162419)) (node (node (lf 7046897705) (lf 1080987063388209180) (lf 7046897705) (lf 7046897705)) (node (lf 12249124504285802479628) (lf 950363987596787772) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 132507057823917) (lf 107763145932836) (lf 132507057823917) (lf 132507057823917)) (lf 3482023))) (node (node (node (lf 7231862348606289805445) (lf 131954482479144) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1482805) (lf 9298023803242437673012) (lf 1482805) (lf 1482805)) (node (lf 974919) (lf 81373255860236) (lf 974919) (lf 974919)) (node (lf 134705544077493) (lf 8560172059089269456956) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10035389073414974177288) (lf 1135043456478969976) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 12819341483) (lf 9298239993616737894484) (lf 12819341483) (lf 12819341483)) (node (lf 1585320401457315920) (lf 6567779561946705330196) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 14093884496544902529118)) (node (node (lf 1843361) (lf 131948911853596) (lf 1843361) (lf 1843361)) (node (lf 8412670170696942895236) (lf 14161182740) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577781927) (lf 1044938478381236284) (lf 16577781927) (lf 16577781927)) (lf 3522881)) (node (node (lf 59927477723179) (lf 1135001672419213352) (lf 59927477723179) (lf 59927477723179)) (node (lf 1071971074416656582) (lf 1071972722945146948) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 8523735119) (lf 101166210285606) (lf 8523735119) (lf 8523735119)) (lf 3391869))) (node (node (node (lf 9740205152083120300036) (lf 927840484519862324) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 64324987297813) (lf 9372026952319524274228) (lf 64324987297813) (lf 64324987297813)) (node (lf 8120901705) (lf 9002749775282748817420) (lf 8120901705) (lf 8120901705)) (node (lf 1144050661371822310) (lf 129755526299716) (lf 1144050661371822310) (lf 1144050661371822310))) (node (node (lf 3422740499) (lf 774698303698042896) (lf 3422740499) (lf 3422740499)) (node (lf 33538661785629) (lf 950349690455752712) (lf 33538661785629) (lf 33538661785629)) (node (lf 1892581) (lf 97866467393556) (lf 1892581) (lf 1892581)) (lf 3514795)) (node (node (lf 29140078370853) (lf 954862082686615580) (lf 29140078370853) (lf 29140078370853)) (node (lf 99135164195684672269221896) (lf 1062965521542905892) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 136904835915977) (lf 1071986464424575084) (lf 136904835915977) (lf 136904835915977)) (lf 3457359)) (node (node (lf 130304812884133) (lf 954873077803057192) (lf 130304812884133) (lf 130304812884133)) (node (lf 5436416017) (lf 16376291444) (lf 5436416017) (lf 5436416017)) (node (lf 7584211053) (lf 8707691958588081111082) (lf 7584211053) (lf 7584211053)) (lf 79169333821456)))) (node (node (node (node (lf 1335431) (lf 109964249595932) (lf 1335431) (lf 1335431)) (node (lf 7449436175) (lf 9371756731943835041836) (lf 7449436175) (lf 7449436175)) (node (lf 1080978823360086160) (lf 8781388844198808289288) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 16846332147) (lf 7231952437086679138354) (lf 16846332147) (lf 16846332147))) (node (node (lf 3020038157) (lf 1116999922857476160) (lf 3020038157) (lf 3020038157)) (node (lf 6936804533563976614036) (lf 9298113881832055013440) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 2056413) (lf 7231970430594467725324) (lf 2056413) (lf 2056413)) (lf 8523833459)) (node (node (lf 12416360585) (lf 7379562399781945344016) (lf 12416360585) (lf 12416360585)) (node (lf 17114341567) (lf 950373879980359692) (lf 17114341567) (lf 17114341567)) (node (lf 7047258149) (lf 846766900637040676) (lf 7047258149) (lf 7047258149)) (lf 3227941)) (node (node (lf 57727112241189) (lf 1144024264971190300) (lf 57727112241189) (lf 57727112241189)) (node (lf 7181295691) (lf 1062965522482430002) (lf 7181295691) (lf 7181295691)) (node (lf 15772246187) (lf 9002812838871671652388) (lf 15772246187) (lf 15772246187)) (lf 3228003))) (node (node (node (lf 4630683653) (lf 94562496643112) (lf 4630683653) (lf 4630683653)) (node (lf 7583670289) (lf 9150593961442522431532) (lf 7583670289) (lf 7583670289)) (node (lf 134705007206597) (lf 8560226073697495678984) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905641320661) (lf 103366441533496) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 13892706443) (lf 1135023667417153620) (lf 13892706443) (lf 13892706443)) (node (lf 4362543145) (lf 8855446071655795523656) (lf 4362543145) (lf 4362543145)) (node (lf 15101305045) (lf 1071944681774759950) (lf 15101305045) (lf 15101305045)) (lf 139105067180221)) (node (node (lf 10478164980977407000588) (lf 9298239956233342550032) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1630403) (lf 116009215361044) (lf 1630403) (lf 1630403)) (node (lf 15369543845) (lf 846770199171924010) (lf 15369543845) (lf 15369543845)) (lf 3326259)) (node (node (lf 10994736873683535806474) (lf 1144046255204073500) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 100949364644900102929465414) (lf 1062965523153518652) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9298240007368016167084) (lf 8781695104366632828964) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3277173))) (node (node (node (lf 9597689991) (lf 138546787147816) (lf 9597689991) (lf 9597689991)) (node (lf 33538661834789) (lf 9150512901047276126260) (lf 33538661834789) (lf 33538661834789)) (node (lf 1777863) (lf 846764700271607820) (lf 1777863) (lf 1777863)) (node (lf 9150688575524852891828) (lf 114361826410556) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 88520417992841) (lf 1144052856904466556) (lf 88520417992841) (lf 88520417992841)) (node (lf 12819259563) (lf 9150666047623862812768) (lf 12819259563) (lf 12819259563)) (node (lf 1013430876934635680) (lf 9002749779680795328532) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 115457101795695841518534718)) (node (node (lf 15100813457) (lf 864785690750451740) (lf 15100813457) (lf 15100813457)) (node (lf 13893181639) (lf 116011631378500) (lf 13893181639) (lf 13893181639)) (node (lf 66527500755017) (lf 12751994942) (lf 66527500755017) (lf 66527500755017)) (lf 3342661)) (node (node (lf 7315234853) (lf 1008905279020367912) (lf 7315234853) (lf 7315234853)) (node (lf 1071970524325265550) (lf 1062965524495695952) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 132507192058063) (lf 8560226090190170095654) (lf 132507192058063) (lf 132507192058063)) (lf 3506557))) (node (node (node (lf 9731907717) (lf 1144013269854748707) (lf 9731907717) (lf 9731907717)) (node (lf 134702591025331) (lf 7600959383852160712768) (lf 134702591025331) (lf 134702591025331)) (node (lf 1777877) (lf 8560036924712169029644) (lf 1777877) (lf 1777877)) (node (lf 13872496543863466033208) (lf 8781713142954398154832) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 46731190509587) (lf 1008885487810969616) (lf 46731190509587) (lf 46731190509587)) (node (lf 11658900736126696718380) (lf 950362884595482632) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 1876131) (lf 9002839851673342902292) (lf 1876131) (lf 1876131)) (lf 3326217)) (node (node (lf 99517413499013) (lf 1135006070465789980) (lf 99517413499013) (lf 99517413499013)) (node (lf 128106595147913) (lf 950357389050527782) (lf 128106595147913) (lf 128106595147913)) (node (lf 9150666052579048063176) (lf 16375873652) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3424597)) (node (node (lf 1062952877763674276) (lf 1135020364117164072) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 62128917192777) (lf 76974940848136) (lf 62128917192777) (lf 62128917192777)) (node (lf 7584194641) (lf 8707709972986590625834) (lf 7584194641) (lf 7584194641)) (lf 864780748316999696)))) (node (node (node (node (lf 1597579) (lf 123158389325852) (lf 1597579) (lf 1597579)) (node (lf 368657) (lf 8265006130714777223212) (lf 368657) (lf 368657)) (node (lf 696403) (lf 91268592222216) (lf 696403) (lf 696403)) (node (lf 2007157) (lf 9002857882564526833714) (lf 2007157) (lf 2007157))) (node (node (lf 95117487743109) (lf 1135014321366990912) (lf 95117487743109) (lf 95117487743109)) (node (lf 9002857884217955877012) (lf 9298167925027583557696) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 137453719142602) (lf 8707745985290935238668) (lf 137453719142602) (lf 137453719142602)) (lf 16980599019)) (node (node (lf 14564139145) (lf 8855301925681393827856) (lf 14564139145) (lf 14564139145)) (node (lf 35738356260921) (lf 1098994316951322636) (lf 35738356260921) (lf 35738356260921)) (node (lf 7852564549) (lf 801732003874881574) (lf 7852564549) (lf 7852564549)) (lf 3162411)) (node (node (lf 57727112241161) (lf 1117005965339246620) (lf 57727112241161) (lf 57727112241161)) (node (lf 1053955576127045770) (lf 950363987328352312) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8389533805) (lf 9002839860469435924516) (lf 8389533805) (lf 8389533805)) (lf 3228009))) (node (node (node (lf 11074084997) (lf 105564055535656) (lf 11074084997) (lf 11074084997)) (node (lf 7583834129) (lf 9298276000423524368428) (lf 7583834129) (lf 7583834129)) (node (lf 8117540287063797563540) (lf 130851011411976) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 139104933028053) (lf 9002947957855609290808) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 9346855575561) (lf 1080987068958376032) (lf 9346855575561) (lf 9346855575561)) (node (lf 66524816023605) (lf 9150593980134220103758) (lf 66524816023605) (lf 66524816023605)) (node (lf 794719) (lf 103363622961166) (lf 794719) (lf 794719)) (lf 139104127525053)) (node (node (lf 12819112079) (lf 9372080975723843518480) (lf 12819112079) (lf 12819112079)) (node (lf 55531042054213) (lf 950360686377500692) (lf 55531042054213) (lf 55531042054213)) (node (lf 7449927719) (lf 1062942981286101034) (lf 7449927719) (lf 7449927719)) (lf 3178813)) (node (node (lf 1053936882281627786) (lf 810742494416699432) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 100949364644899552838074382) (lf 950367286265937982) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1135039063399366828) (lf 130852890460196) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3408249))) (node (node (node (lf 13355835527) (lf 878307491996762156) (lf 13355835527) (lf 13355835527)) (node (lf 64324987412517) (lf 9298113875234985246772) (lf 64324987412517) (lf 64324987412517)) (node (lf 2023623) (lf 1062937482385784844) (lf 2023623) (lf 2023623)) (node (lf 8523817079) (lf 134153036005436) (lf 8523817079) (lf 8523817079))) (node (node (lf 114908697043081) (lf 864770297587531792) (lf 114908697043081) (lf 114908697043081)) (node (lf 137451705696426) (lf 9372081019704308629600) (lf 137451705696426) (lf 137451705696426)) (node (lf 843877) (lf 8707628896098669903892) (lf 843877) (lf 843877)) (lf 140204511707326)) (node (node (lf 319523) (lf 1008900880973791260) (lf 319523) (lf 319523)) (node (lf 13893165191) (lf 1728672) (lf 13893165191) (lf 13893165191)) (node (lf 66527500509225) (lf 13154648132) (lf 66527500509225) (lf 66527500509225)) (lf 3457353)) (node (node (lf 59926403915789) (lf 900825483422728232) (lf 59926403915789) (lf 59926403915789)) (node (lf 7583965263) (lf 1071984268823871592) (lf 7583965263) (lf 7583965263)) (node (lf 9372026984762366017742) (lf 9003056034351061729318) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3408255))) (node (node (node (lf 1006739467) (lf 900827140743299136) (lf 1006739467) (lf 1006739467)) (node (lf 134702322573477) (lf 9150485886046581620800) (lf 134702322573477) (lf 134702322573477)) (node (lf 16711885001) (lf 6789167508031340363788) (lf 16711885001) (lf 16711885001)) (node (lf 136905775456441) (lf 129757942218856) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10182981059645553156100) (lf 1143993478645350416) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 16980123837) (lf 1062965519663857672) (lf 16980123837) (lf 16980123837)) (node (lf 1892515) (lf 104463537258516) (lf 1892515) (lf 1892515)) (lf 3260685)) (node (node (lf 1026915284114751620) (lf 954868679756480540) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128106595131529) (lf 950367284655325222) (lf 128106595131529) (lf 128106595131529)) (node (lf 1117024664621465800) (lf 8781397866791225835556) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3359067)) (node (node (lf 352295) (lf 1144030862041055272) (lf 352295) (lf 352295)) (node (lf 123709085573321) (lf 747685508200841224) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507192107217) (lf 8560172049193664806954) (lf 132507192107217) (lf 132507192107217)) (lf 1008913528579162128))))) (node (node (node (node (node (lf 1106053) (lf 13086556188) (lf 1106053) (lf 1106053)) (node (lf 319503) (lf 1117024657037197352) (lf 319503) (lf 319503)) (node (lf 132505178595473) (lf 936836692550746120) (lf 132505178595473) (lf 132505178595473)) (node (lf 1085498367919587536) (lf 8781695107665167712298) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 11476787339) (lf 1008911876090232867) (lf 11476787339) (lf 11476787339)) (node (lf 101716973625493) (lf 8855365002464456196160) (lf 101716973625493) (lf 101716973625493)) (node (lf 761883) (lf 93467883945996) (lf 761883) (lf 761883)) (lf 1121531563521933496)) (node (node (lf 14295408773) (lf 9297933711458680799248) (lf 14295408773) (lf 14295408773)) (node (lf 1135012671898681516) (lf 116009215295500) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1990819) (lf 127553281785876) (lf 1990819) (lf 1990819)) (lf 3293461)) (node (node (lf 843815) (lf 1144019866924613660) (lf 843815) (lf 843815)) (node (lf 8560226109437932765320) (lf 14161330214) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040960235) (lf 8560054952304818077732) (lf 16040960235) (lf 16040960235)) (lf 3440993))) (node (node (node (lf 872488965) (lf 138549404860444) (lf 872488965) (lf 872488965)) (node (lf 925761) (lf 7600959372857044434988) (lf 925761) (lf 925761)) (node (lf 1728659) (lf 97865662087176) (lf 1728659) (lf 1728659)) (node (lf 66528306045013) (lf 9002947954557074407474) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 94567463469188) (lf 1117002671837872200) (lf 94567463469188) (lf 94567463469188)) (node (lf 11437512784544570687526) (lf 9298276011418640646208) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 6510321693) (lf 9002947933666353479692) (lf 6510321693) (lf 6510321693)) (lf 2056435)) (node (node (lf 118759605141640) (lf 9150485859658302554128) (lf 118759605141640) (lf 118759605141640)) (node (lf 106115691421857) (lf 950357387439915022) (lf 106115691421857) (lf 106115691421857)) (node (lf 15638241477) (lf 1044926383753330726) (lf 15638241477) (lf 15638241477)) (lf 3244337)) (node (node (lf 57728185999397) (lf 1117009263874179100) (lf 57728185999397) (lf 57728185999397)) (node (lf 7315431437) (lf 1071972722139840568) (lf 7315431437) (lf 7315431437)) (node (lf 132507057873069) (lf 9002857874867945439268) (lf 132507057873069) (lf 132507057873069)) (lf 3260781))) (node (node (node (lf 11074183301) (lf 123156241842216) (lf 11074183301) (lf 11074183301)) (node (lf 16308936883) (lf 8265006135112823734324) (lf 16308936883) (lf 16308936883)) (node (lf 974937) (lf 6567707499954620760076) (lf 974937) (lf 974937)) (node (lf 139104664461525) (lf 134152767569976) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 44531361882121) (lf 1117024662070427760) (lf 44531361882121) (lf 44531361882121)) (node (lf 16711688377) (lf 9150593983432754987092) (lf 16711688377) (lf 16711688377)) (node (lf 12986944728738600517712) (lf 1062937482922655764) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 9335178535360133824700)) (node (node (lf 1556622) (lf 113254932480028) (lf 1556622) (lf 1556622)) (node (lf 1026937276696404162) (lf 1062965520469164052) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16577847527) (lf 846777895753318456) (lf 16577847527) (lf 16577847527)) (lf 3375425)) (node (node (lf 7315234859) (lf 1008900880973791272) (lf 7315234859) (lf 7315234859)) (node (lf 113813078204559) (lf 950373883738456132) (lf 113813078204559) (lf 113813078204559)) (node (lf 8523735147) (lf 7674674288259443916838) (lf 8523735147) (lf 8523735147)) (lf 3187075))) (node (node (node (lf 9740061023700435124228) (lf 864790095440904244) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 33538661720085) (lf 9371954894725486215220) (lf 33538661720085) (lf 33538661720085)) (node (lf 8120901717) (lf 6789140486433576091660) (lf 8120901717) (lf 8120901717)) (node (lf 16712130791) (lf 114362363281476) (lf 16712130791) (lf 16712130791))) (node (node (lf 936836693155233928) (lf 1116971880478375952) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 68723839311925) (lf 950336496316022792) (lf 68723839311925) (lf 68723839311925)) (node (lf 876611) (lf 7231925398996240449556) (lf 876611) (lf 876611)) (lf 3285391)) (node (node (lf 1400995) (lf 864790088797028380) (lf 1400995) (lf 1400995)) (node (lf 57729259970569) (lf 950367284521107492) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807751488355205353373736) (lf 1071984265401319528) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3359055)) (node (node (lf 130304812884139) (lf 1116998268757737512) (lf 130304812884139) (lf 130304812884139)) (node (lf 53331750412305) (lf 15839420524) (lf 53331750412305) (lf 53331750412305)) (node (lf 1144045712696983758) (lf 8560090984400371990570) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 89619861569552)))) (node (node (node (node (lf 1597573) (lf 105564055535644) (lf 1597573) (lf 1597573)) (node (lf 909327) (lf 1144052852273938472) (lf 909327) (lf 909327)) (node (lf 132506252353681) (lf 10738532360) (lf 132506252353681) (lf 132506252353681)) (node (lf 7852679219) (lf 129753781469226) (lf 7852679219) (lf 7852679219))) (node (node (lf 1155085) (lf 1080969474624847936) (lf 1155085) (lf 1155085)) (node (lf 134702859460773) (lf 8265096213702441074752) (lf 134702859460773) (lf 134702859460773)) (node (lf 104576584825608356753915930) (lf 6936804511016068513804) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 1121530463204868280)) (node (node (lf 10805747849) (lf 9150395787665754980368) (lf 10805747849) (lf 10805747849)) (node (lf 8523358271) (lf 950360685840629772) (lf 8523358271) (lf 8523358271)) (node (lf 7315726437) (lf 134150351650836) (lf 7315726437) (lf 7315726437)) (lf 3522845)) (node (node (lf 126455045701766) (lf 1080973869248479260) (lf 126455045701766) (lf 126455045701766)) (node (lf 1663051) (lf 950363986925699122) (lf 1663051) (lf 1663051)) (node (lf 16846282987) (lf 6789203550022498926628) (lf 16846282987) (lf 16846282987)) (lf 3539297))) (node (node (node (lf 2483134469) (lf 139651063988252) (lf 2483134469) (lf 2483134469)) (node (lf 7583670313) (lf 9371846803936382615596) (lf 7583670313) (lf 7583670313)) (node (lf 102762089264516544363790356) (lf 8560136001704948105224) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 112434528969722038816768052) (lf 129754318340146) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 9731956875) (lf 1144024269602144328) (lf 9731956875) (lf 9731956875)) (node (lf 4362543157) (lf 8855365006862502707272) (lf 4362543157) (lf 4362543157)) (node (lf 1024093) (lf 129751768203276) (lf 1024093) (lf 1024093)) (lf 14020088513050675347548)) (node (node (lf 33537051025421) (lf 9298167898639304491024) (lf 33537051025421) (lf 33537051025421)) (node (lf 1597507) (lf 950367283044712462) (lf 1597507) (lf 1597507)) (node (lf 15906676901) (lf 11141382182) (lf 15906676901) (lf 15906676901)) (lf 3227955)) (node (node (lf 7046766601) (lf 1117015860944044060) (lf 7046766601) (lf 7046766601)) (node (lf 12249124504285802430476) (lf 950367286131720252) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 139104396091565) (lf 8560226089090658467876) (lf 139104396091565) (lf 139104396091565)) (lf 3506545))) (node (node (node (lf 1105927) (lf 136350381572136) (lf 1105927) (lf 1105927)) (node (lf 31339638579237) (lf 9371810779537410097204) (lf 31339638579237) (lf 31339638579237)) (node (lf 581655) (lf 738678309214519308) (lf 581655) (lf 581655)) (node (lf 9298276040563618513108) (lf 107764756545596) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 79724190736521) (lf 1144050655733727352) (lf 79724190736521) (lf 79724190736521)) (node (lf 16845889725) (lf 9372026969911710318676) (lf 16845889725) (lf 16845889725)) (node (lf 123709890896033) (lf 6789140490831622602772) (lf 123709890896033) (lf 123709890896033)) (lf 14093884496544902398014)) (node (node (lf 15100813457) (lf 136347495235612) (lf 15100813457) (lf 15100813457)) (node (lf 1026937276495052932) (lf 116009618112550) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15503777959) (lf 1062952876890751036) (lf 15503777959) (lf 15503777959)) (lf 3547567)) (node (node (lf 59926403964941) (lf 1144008871808172072) (lf 59926403964941) (lf 59926403964941)) (node (lf 936862535504150670) (lf 1098994320709419076) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 140203907735787) (lf 103365233573926) (lf 140203907735787) (lf 140203907735787)) (lf 3416479))) (node (node (node (lf 9731907719) (lf 1008913530995081268) (lf 9731907719) (lf 9731907719)) (node (lf 103916265447603) (lf 9298276004821570879540) (lf 103916265447603) (lf 103916265447603)) (node (lf 15101272277) (lf 90169349013516) (lf 15101272277) (lf 15101272277)) (node (lf 2039929) (lf 130855037943876) (lf 2039929) (lf 2039929))) (node (node (lf 12013707411) (lf 810727101253877776) (lf 12013707411) (lf 12013707411)) (node (lf 68723570810909) (lf 950350789967396872) (lf 68723570810909) (lf 68723570810909)) (node (lf 1925349) (lf 7231952420594004721684) (lf 1925349) (lf 1925349)) (lf 3211529)) (node (node (lf 88253503491431971867082756) (lf 1008905279020367900) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 99135754527527676485877768) (lf 1071972720797663268) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 136905372803301) (lf 1099008062188847212) (lf 136905372803301) (lf 136905372803301)) (lf 3490127)) (node (node (lf 130303739076749) (lf 1135017065582231592) (lf 130303739076749) (lf 130303739076749)) (node (lf 7584096337) (lf 720652915320127496) (lf 7584096337) (lf 7584096337)) (node (lf 7584211049) (lf 101166478721066) (lf 7584211049) (lf 7584211049)) (lf 810727101253836816)))) (node (node (node (node (lf 1597575) (lf 116559171977244) (lf 1597575) (lf 1597575)) (node (lf 11142328850567259275278) (lf 7379562415175108132908) (lf 11142328850567259275278) (lf 11142328850567259275278)) (node (lf 1080987069898670224) (lf 90169080578056) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16443662515) (lf 8707691962986127622194) (lf 16443662515) (lf 16443662515))) (node (node (lf 3020136461) (lf 1135012667535654947) (lf 3020136461) (lf 3020136461)) (node (lf 9002857885867424759972) (lf 9371900858127027437632) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1728715) (lf 8560136003903971360780) (lf 1728715) (lf 1728715)) (lf 8523833451)) (node (node (lf 14563844233) (lf 7600923328666862616592) (lf 14563844233) (lf 14563844233)) (node (lf 17114341567) (lf 1044951121422778380) (lf 17114341567) (lf 17114341567)) (node (lf 7852630117) (lf 1062939682751217700) (lf 7852630117) (lf 7852630117)) (lf 3260709)) (node (node (lf 3825541159) (lf 954876376337989660) (lf 3825541159) (lf 3825541159)) (node (lf 5302214667) (lf 1098994319501459506) (lf 5302214667) (lf 5302214667)) (node (lf 9224444023324234301610) (lf 97867541135396) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3309923))) (node (node (node (lf 4630814725) (lf 107213926793256) (lf 4630814725) (lf 4630814725)) (node (lf 4362412049) (lf 9298167914032467279916) (lf 4362412049) (lf 4362412049)) (node (lf 134705007206549) (lf 114358336749576) (lf 134705007206549) (lf 134705007206549)) (node (lf 136905641320629) (lf 104465953177656) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 13892706439) (lf 1144030864524427348) (lf 13892706439) (lf 13892706439)) (node (lf 8120705081) (lf 9150539936938691559502) (lf 8120705081) (lf 8120705081)) (node (lf 16980386013) (lf 10738581518) (lf 16980386013) (lf 16980386013)) (lf 139104664527069)) (node (node (lf 10478164998020038606868) (lf 9372026932528314974224) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1663171) (lf 950349691261059092) (lf 1663171) (lf 1663171)) (node (lf 1892455) (lf 882798996190953514) (lf 1892455) (lf 1892455)) (lf 3359031)) (node (node (lf 11611234443) (lf 1135043453861691420) (lf 11611234443) (lf 11611234443)) (node (lf 100948774286038799349235726) (lf 1071972722408276028) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1080994218402152620) (lf 127554355527716) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3309941))) (node (node (node (lf 11208302727) (lf 139648916504616) (lf 11208302727) (lf 11208302727)) (node (lf 33538661834773) (lf 9298086853637220974644) (lf 33538661834773) (lf 33538661834773)) (node (lf 2023641) (lf 882793497290637324) (lf 2023641) (lf 2023641)) (node (lf 9298262528114529304756) (lf 127555966140476) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 114908697059465) (lf 79167521783824) (lf 114908697059465) (lf 114908697059465)) (node (lf 16845889707) (lf 9372026976508780085344) (lf 16845889707) (lf 16845889707)) (node (lf 123709823844512) (lf 90169885884436) (lf 123709823844512) (lf 123709823844512)) (lf 140204310388927)) (node (node (lf 15101075617) (lf 900814488306286620) (lf 15101075617) (lf 15101075617)) (node (lf 15503794375) (lf 129756533358700) (lf 15503794375) (lf 15503794375)) (node (lf 66528037642313) (lf 936856485370658884) (lf 66528037642313) (lf 66528037642313)) (lf 3375433)) (node (node (lf 4094009357) (lf 1080962874132037672) (lf 4094009357) (lf 4094009357)) (node (lf 1712209) (lf 1098994321514725456) (lf 1712209) (lf 1712209)) (node (lf 140203907735759) (lf 8781587019075087368230) (lf 140203907735759) (lf 140203907735759)) (lf 3539325))) (node (node (node (lf 13490004101) (lf 1144013272338382900) (lf 13490004101) (lf 13490004101)) (node (lf 103915996995749) (lf 7822320312737077985344) (lf 103915996995749) (lf 103915996995749)) (node (lf 15101272265) (lf 8781397853597086302220) (lf 15101272265) (lf 15101272265)) (node (lf 13872496543862660726840) (lf 129756331606096) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 29139004465157) (lf 1080943082922639376) (lf 29139004465157) (lf 29139004465157)) (node (lf 11658900734476825231388) (lf 950367282642059272) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 1925351) (lf 101165002326036) (lf 1925351) (lf 1925351)) (lf 3178765)) (node (node (lf 125906229502117) (lf 1144013269854748700) (lf 125906229502117) (lf 125906229502117)) (node (lf 128107132035269) (lf 950360687585460262) (lf 128107132035269) (lf 128107132035269)) (node (lf 1117024664621465828) (lf 6789149506826970382372) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3473749)) (node (node (lf 1062944631225090188) (lf 1008922871206674472) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53331750363153) (lf 720654014831771656) (lf 53331750363153) (lf 53331750363153)) (node (lf 7584161873) (lf 103365502009386) (lf 7584161873) (lf 7584161873)) (lf 864770297789153296)))) (node (node (node (node (lf 1335443) (lf 131952334995484) (lf 1335443) (lf 1335443)) (node (lf 532521) (lf 8855301941074556616748) (lf 532521) (lf 532521)) (node (lf 942163) (lf 7231889363602151653384) (lf 942163) (lf 942163)) (node (lf 66528306159701) (lf 103366038880306) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 774698310208405636) (lf 1144019869408149568) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 9002857885867424645268) (lf 9371954901322555981888) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1810525) (lf 8781532961585907662860) (lf 1810525) (lf 1810525)) (lf 2072827)) (node (node (lf 101165808386184) (lf 9150449830861283524624) (lf 101165808386184) (lf 101165808386184)) (node (lf 4362592317) (lf 14161117196) (lf 4362592317) (lf 4362592317)) (node (lf 7852564517) (lf 828753601639153702) (lf 7852564517) (lf 7852564517)) (lf 3244331)) (node (node (lf 3825541157) (lf 1135020364117164060) (lf 3825541157) (lf 3825541157)) (node (lf 7315480645) (lf 950367285863284792) (lf 7315480645) (lf 7315480645)) (node (lf 7584194605) (lf 101166076067876) (lf 7584194605) (lf 7584194605)) (lf 3309929))) (node (node (node (lf 13221568645) (lf 105557613084712) (lf 13221568645) (lf 13221568645)) (node (lf 11216124835160998084624) (lf 9372080991117006307372) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 9003002018649834406036) (lf 134149546344456) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139104933028021) (lf 114361557975096) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1140973581) (lf 1117015863829921888) (lf 1140973581) (lf 1140973581)) (node (lf 66524279119913) (lf 9298167932724164952142) (lf 66524279119913) (lf 66524279119913)) (node (lf 778319) (lf 747685509006147604) (lf 778319) (lf 778319)) (lf 1139548161054703836)) (node (node (lf 1310862) (lf 94560953106460) (lf 1310862) (lf 1310862)) (node (lf 97926681115941660810297348) (lf 950362885400789012) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040927463) (lf 1098971778305130538) (lf 16040927463) (lf 16040927463)) (lf 3244349)) (node (node (lf 1417261) (lf 864785690750451752) (lf 1417261) (lf 1417261)) (node (lf 114912858300559) (lf 950373883335802942) (lf 114912858300559) (lf 114912858300559)) (node (lf 1957999) (lf 134151425392676) (lf 1957999) (lf 1957999)) (lf 3424633))) (node (node (node (lf 13356032135) (lf 1116987273641484332) (lf 13356032135) (lf 13356032135)) (node (lf 64324987412501) (lf 9371900851529957670964) (lf 64324987412501) (lf 64324987412501)) (node (lf 135254427451590) (lf 1098966279404814348) (lf 135254427451590) (lf 135254427451590)) (node (lf 991351) (lf 8781532989073698357310) (lf 991351) (lf 991351))) (node (node (lf 114909770817677) (lf 900799095143366672) (lf 114909770817677) (lf 114909770817677)) (node (lf 137451571396778) (lf 9298276037806919712880) (lf 137451571396778) (lf 137451571396778)) (node (lf 876645) (lf 9002776801278559600660) (lf 876645) (lf 876645)) (lf 140204243271870)) (node (node (lf 352291) (lf 1080958476085461020) (lf 352291) (lf 352291)) (node (lf 8486430125394151096454) (lf 950350791846445092) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108807751488355205487820840) (lf 1044949473497514064) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3375437)) (node (node (lf 103915460059301) (lf 927847081589604392) (lf 103915460059301) (lf 103915460059301)) (node (lf 5436465169) (lf 1099005866588143720) (lf 5436465169) (lf 5436465169)) (node (lf 1144046262788374758) (lf 127554489745446) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 3441023))) (node (node (node (lf 2885787659) (lf 927847087293972544) (lf 2885787659) (lf 2885787659)) (node (lf 134702322573461) (lf 9298059838636526469184) (lf 134702322573461) (lf 134702322573461)) (node (lf 1777865) (lf 6936741460621285212172) (lf 1777865) (lf 1777865)) (node (lf 136905641238745) (lf 134155988795496) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 12147925139) (lf 7084324422609508073488) (lf 12147925139) (lf 12147925139)) (node (lf 12685058221) (lf 1071972718918615048) (lf 12685058221) (lf 12685058221)) (node (lf 1990891) (lf 9002893894868871446548) (lf 1990891) (lf 1990891)) (lf 3293453)) (node (node (lf 1026919682161262724) (lf 1008911876090232860) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 128107132035209) (lf 1044951123167608870) (lf 128107132035209) (lf 128107132035209)) (node (lf 1117024664621449416) (lf 91270471270436) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3391835)) (node (node (lf 516139) (lf 1080987063388209192) (lf 516139) (lf 516139)) (node (lf 132505178595529) (lf 765699906710355976) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507192074449) (lf 107763548586026) (lf 132507192074449) (lf 132507192074449)) (lf 1080971122617221136))))))
set_option maxRecDepth 524288 in
private def p26596 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x142a7adc4250d42186a791cf231eb53d9635283190dc13d8e210843e9ec3108421d4f5d8f1a1e2a4e4c22713913cae16289bc9e473be4787c1491e6135562938e6c906f0d4c1dd47c786b2117a320c4b70d85158e2b78f0e8a1b14fc29187c6828735544e786a5028635544e786651e4620cc36c8641138a24fc2b1850d09e218dc30b817b137a03e470f8da919f6093c0888e348ac73d744df82eb05ca3caa286c4811eba050c6aa89cf0cca3c8c3378833106220dc7b08f590ba6143429285310a661a3472b8e4f1b52046c0b8818b18621c4c6e783670f92061c3cd85628c833d746aa89cf106620dc31a86411eb23d864e48227137d3d7e31b86430a153ad61758d52828735544e783191aaa273c3328f2310661a9416e86e11d6a050a7aecd551e2a273a7adcf15137d3d662e785d30a153d5e24081229eab02bc09f4f539d263d461928f4f8f161e343a54f4d88fa15cc3464f1d9e3a1dca7a5c7831e4f1f6c3ec4d559aaa3c9c0a589be9e4f35547938f49829a271a7a2c2eb1df93c9e7a289c50c3a3a4c3c187db0fb23c9c4de863f139a3d1e3498f338982198418686ce9aab3d144e2861d1e6635544e6863f1e2226f44e38f2101f224fa793c93f1def03e47934d559e8a2714799861d1dee0c446aa4ef7862626fc77b8f369e1b052478684ca9e8b3d2431e89cd1e8e271c25286930c8a26f430e893f05de3d127a4cf490c7a27347a389c70d2619144de84c10c3a3d2c177893e9e97129435887cd0f9e1e1426581531e193d2631e89cd1e8e271c2528645137a18744df82e71e6d3d1e31e89cd0c8a26f430e893f09660bbc7a38f37137d3d1e0ab8f3e9e473c8c4e286450c7a3d1c7a489c702ae0c1a7a4cf471e46271431e89cd0c8a0b8c30e84bd094a0c1c78a89cf0d261ac43e687cf0f0a1f7426584c907ae111c23486cd1382054c2df88ed07f627242b9860a9e8f3c8c4e2863d139a1914171861d127e0c1c2598f15139e1a4c79f89c71e8b1ac43e687cf0f0a1f7426084c9088e3d0e3678f418612050279fc4731e7b12d426b4f3b8d9e3ce63ec87db0e8e0c9279bc661061a3c7a79ac6611e3d3cce25584a1139a3c444e34f3186320502797c35507153ca63e787cc8eeb1f443ba84309e473c8c79489c702a23cb618981408eb31f3c3ac4f299e4624fc256841d0c3a118c7968f2908613cb62318f19139e24fc25687730f9e1e1426084c89e5726f431f89cc8eeb1f043ba4f2981f20be44de4f23937e3c644e7893f05c60c347914f27895a3c82792c09302753c8620e8f209e4712b420e861d0cc23c7c4e6863f137a3c6c07c89c71e43118c21885671d253c7e26086931dfa1b3c3e68f1d8f9e1f7278dc479029a3c1278bc6a51e2d3c6635286651e2f0c6436d4f158d4a1994789c3150db53c4623c8f049d3f1ac42648e9f0f993c3e33285690a161a8c2e786d89e1b0fc44764f0b8c3a1ac2784c6330c76142a783c7cf0e113c1625b84d69e071e2c3c687c29e031f6c3a34eff8cca1b6a77ec6930d613bee2408833106e048c093810501fe04fc02a8023015e3be611288ec9def0bac49f4171806e05c22a7c0831d6515362a7854d08bd3bd62c985de831f05942a7818e9de701040534ef18106027a777c53108721962776c5230aed3bae29185b68d7b07c435e47258e4a1c4a054c6b90a5616ea052c0a5001202a275cc54b0b263ae2774c5451d99134622a845709a11d063d487409dcf14fc2ef4ee5896a10fa771c08703791af602080a70d7a0c1a770ce8f014d3b7e0b482750c2e092a3a9c7810ea53b7635c83068f4717ac3d14edb86b2008a76cc33108560cfa76bc1311dab01f405f80989da711c422f47c78bf615e20c7c05f031d164602485908d0f1a1c22b868e8f3b1ee43ce46f98f921be22dac52f0b691af635e86b51d1d1cb63e3872c8f6f18c407d86eb0f6d1e8e2c185390f23168c364c4eb0f461f1c3c846c18d821254364434f86660d3a768c53f0af11ed629f85768ea31d443d487b49d9f058c02181eb02f13b3602d818c8e4b1f243924ecb8026042a764c163009614d40bf4ec7866a01741e5854906bd3b162d98ec38b12162c24e4ec18c2e194275fc0070012063427b81bc8f671cb43e387b28e6316340de46e78dce1cc237bc71d0ded3af6199804b0a6a0d2a383c333009614d41a646eb8dd61c1a38ec7c70e393aee2c685b69d73063400881bc8dff1e0437f4eb782c6012c29a817c8e2b1ee438a47958a3600cc0b946e58dca1e542754eb5810e3ace2c981bc8b7b12d423784d48b7316e427785bc9d6314b435f4eaf9412281c31189f889a3134436c849b07991d763d6875c9d5b11dc20584d48aff005c0038531069915f62bf84ed0af9304e0cd819118253aae23c84d69d53164c2f0438d8d521a9c2854387871a11541c34591866610e4298834e8b1f16442c7849c9d4f11fc0924ea588fe049a2b3c7850acb1f3c3b944dd8ace13742b24ea3894e04d42638ea18e123a7e3e787849d3b0e441d546ed8dda1dba74cc47707fa3a6424984d29d370d541e94e9986aa0ff41e74e978d4a1b722f2c69f0d8d178e2f284f70bc516c629285748b5316a42d8850a9d2b0b240914e93897a118c25084c89d23128c1f883aa9d1f021424e4e8d8a0613bc02381809d1703bc1254e8982b605c2743c0410141) (q (ReplayFast.packedGroup 6 0x1df60aa8722887f197434984670c4619cc3de87cf0f9a1674357412d9442050c15c8217144604b450d84b5087e11b450b8409029a135221fc4b50842197410b8a230d2613043be8a11021210fc30e86750f761f6c3ec86cf1fab0c247e9c14d02811df632e869309660bbc3128f990d610e7e0a684d6825b197434984c10966107423386230cea1eec3de87db0f9e1df43b987cd086210b435886af025a0e7c2474fd18f161e343e18fa09f9f2894510846b0cba085c5118fcd862220c27b6c1631ed93f2e07981228d3b1a7434d850a9f931f043ad4fa59f4a1a1a7e2c5ab1f891c3e3a7870e9f8f0b8c3614fc58b4a142a7e1c1491f8301e40904fbf896e272a7dec2850522048a7ddc6770f763ee63ed84c10fb21b3a160c2c106491cbe3dc872e9f6f3c0c33b4fb58c7e3ece16286869f473e8c47f4fb186760dc2325c4750c953ebe04783ac885f107421749c7938e1efa7d6c093027110ee21d83410b6d3eae1a9836e9f2f12c47cb4fa982aa3ab239bc4730e6d1c8e11d88fe8dd300143c086e88c97192c3914eb382ce3aca7d3c5230a15273621084b913993e962fd86c0836306c460b4fa3814a024c1f88c589f43197c15c867681cf11fc03c80e901ce020405380410241085e7a782169e4b12c479247798f1a1de260dc74f0e01305661c8c15032a306a3b3c7db0ecd240e11c823712051cc60b387309f230c447d04f4f896e34460a68f868f573c9c3d54b4f8d0a3d6c2b14137891a121409b473788421cda3ccc449088e0aaa3b7c41d08ce03e431484ad086119f625e88371e9e3e4210bc2171d3619f418c876e8e73199c2b4868486bf117c342857306bd19f61808739144212040a1818314220ac4512885b10ba088c1108a1f11fe052409f80b3016228640c485cd1a3e2d3c69587990cce19f42f38d2709de068c0bd8d108f33117c2a485e706be163c2b986bb0d091ce60a18a110cde0b2439c814303060ac442d8149027e02c40c48dcc842f1e6410b4ee5868210ea3ccc69f06320b6c16e81690632051c04381bd0b263a5a10bc2170f32050a10bce9b042d2706162863f0d823e8c34447378c7a3b92391c42109722702227c149027e049c09180af089d085e39b8a21042e050c24087230e713e8e2d585a51e011c8e0a48f550e45085e50e82170edf050439dc14911fe08840a142178d3e050c0c18309042e1ce611088fe842f052409f80ab016628641ed85cd0cc2130439c82168e47216c42e82ad0562049c0918a11089f03fc0374217854e0aac120844f05be0eec0d98771042e1d3c391473989821cec39c878d0f821dbc3ef83b909121b5239bc1430e6e1e6610f8a248e6f050c74d873681db13ac07687990e8a1cd27d0c18305553a6e10f81428e6f2874253846b09821a7c26487830fb61cdc74d82db0482197415c818306220a9a74dc78b0f1a1f0c3c187db0fb21cdc42d865d09820c2436985bf0b9a170c15c81831432287c33b82a70aba090450b82df07fe3a6c1aa8087079a0e640de4f9f83660b7a7cec42113813e6e32e8693061e3cea7ccc6751f1b3e343e64f859f0a19d279dc4c11e753e5e04981349f2b04040114f938c72142a7c8c2bd1f1f0b941924831897a129434988309f1b1f3c3de470d8e1a1e343ea4f8b88ea048a7c4c41d0c4610c27c3c47b09ad3a9603c8ea49f0b15943de406f80ea01bc0114f838c5219d27c0c65d1e3d3a7e25e846b094a3a7a7bfc41d067610b27bec03901453dee3ed87369ef33c9c3dd4f2d8cd219ac2854ef98e7a0bda4e6c475087d271e3e089c69397102423b84d2938f1e1c264474d8e9e1d32476c7e10edb1eb43b641438286052c47649c59d220ebc24586ad027126fe185832491db23b40a1493f814a024c630483788d6129c26448358b3a155c73e4143927e20dc0a1847b138d050e796814290631b3c7a584c88287050c4e58831106a26fc4e289cc939f103c26c4837927e20dc4e6cf31139d20de79681431396197c4188835137e0c344e289c7106e3be24e2c2b7061a130432f846b094e13243c1878b0fb61e3439b87d90e961f0c79986d3064a19d433b86950d2e14e41728511138713ac3cc87450e6a0824076c2a7055603b412149c1821210fa41bc1431396130409f80ab0166270c2e686d30fb21f843ed87ad0f961db441b849f096a12dc4e289cd0c463d1241bc4d51d5a0f5c41b89c0898b11a41fa84c49eef15142bc4f75880e0f4a7b9c56f1ede142a7b8c4c10cc23caa7b7c5a50d3a1afa7b6c52902f53dae23483f7098d050e0a18efb82963cb2772c4b9087d26f62108ee48287050c476c14911da08944df4143927e26fc4de89cd05d6354c18389bf02863bea4dec9bf0286352c15789bd06023d261918d529e7301e42bc4f2b86221b3a0a1c2c702853c8e3e087389e03199c331850a8287050c7808f489e1b1a4c17589c89e0324fc4df8f23139e0c3425389bf1e46273c0a182ad09820b144de82e5064a1d2c3c6878b1e19050e240814293930c3479c8f3290673c043ec4143937e0ab40a18833127e2724342865b0cce05040c58f2b1e46273c17283090982354c1928d2f059a1d1c6a087db04261f6436949c9927e26fc0a082c5137a0b940a188331aa635d44e482cb0ade35140bd825d1a313da62eb83cc9ecf0c5c0a046a387861782350c6a30d42) (ReplayFast.packedGroup 6 0x1a6436e44eb8dd213aa6b7c5c30da5356e293834a9aab020c053436b86d619ca639c4b508de134a62fc59d0bf1304e025853503010dae226836a944b1a6436c437186e21b62511c3910769287e22e868c943b01241a54a1b8b861b3250cc5c306221b4a50bc5c10769240e2938346906f001437d47cf86aa0e0a3e4c03f0f8314b41a547bf807600fc21e405980b2117a3dcc7670ebd158e23a85628877108421d44bd897a3a8a3d8c6611f211eb62508f208f5308ac48147a1897a3daa0b8c52102e11e5e2598f448f2b12f441b479382ce3ae23c0c199182513360b38ebe897f056c3ca4431897a1332121c161048506d60af81b4867f0cc419f417382b605ca1dbc4bf076d107620e8430885b107421644cb897a132a367c4c10d9d1b4626086d08d9b130436646d589821b521dec4bf07790eee25f83ba876b12fc1da43b9897e0ee20b7c15b02dd00163dc80048e071ee438146f18f721bc2371c7c90dc51c4e3e487128ec71eb43b1477f8f821efa308c7cf0c21123e3e7848e8ec31f3c3b047458e8a1e823aac7450ea91bce3c086f28e0b1ea438246118f621842275c79709d51b8e3c984ea891f1dfc24740058dc60012262c4bd0989131e25e84c68da7130436944c989721322508c47f1f85271e0b38ee2938b0594766454f82ce153a47fc54b1d5106060b1818082ff058c0bf434786660d1a1a6c3330699186e212861a81e3109c078417b82c605ea0bec16302f905e60b18178831b05940c6418b82ca062a0c4c1650311110e2108442887b108421e4441884211021cec33707390d26199834886970ccc1a541bd82ce06f2125c169049521760b48e8a90b71a6477f47db8cd23d6a3ecc1651dd11f3634486870e72198c7b9478d86ae117a3bac5b90ee716746b8476588fa15cc342475b9eaa008a391cf790ce9132621086471dc90dc632386391eb104b62d28f2c80cb050c10b812d06da01941b8847308421324508864502121a1c220837d1d4d13263b28a2286e3085c511812d058a2844177830706da11cc21083710cf6354c72e8111088233ec75b826d1b510dc610b8a23025a0b1450882ef060e01941b684730842050c6a9845f023605240c788ff0e460294049857317e231cc0ce8c9680cb287450b806508d212f4096836d08e6108410b8a23096613243c387c10eb61dcc508864502121a1c2208553067204941f4806306e11dce10b8a2302861d9612682ef060e0ac471a40658eca085c511812d058a284417783070236050c0a488ff00ca30c23b2c217144604b41628a1105de0c1c6a945638246049c080806e873f0dd422f436d825a0db42b1874f073e055439147598c5a1dd21cfc12d06da158c3a7839f0e451d3e0a687008e47287c39181428e0311f42bcc40909b5158e1b68217025a286c23e85630af2050a347c319028d15e62bc80f914220b140798a1f138e048a2bcca1f143a118c51184b3097a13243c287cf0ee61e0c3ed87d9083a10c462f89c71e61158e50e8217144604b450d836d0af203e450882c501e615cc23184b3097a11f4264878f0e9e1c043c287cf0f9a1dcc20e885b10ba1a34343856308ba196c30e8a25024a20c4216869300c601e418483390d6223fc0a38383026202ac1eb80cc8af315cc23184b3097a11f426487850f9e1dcc20e84310c3a18b450882c50d1d0db60968481143627140a68a1b0286285c10b8a23025a27141b68579142e288c50d836d143e156c3ac47098faa1e343b24579944618b450882c50c3a287c50b87090d0e199c2dc85790b3a0cec6aa4775883a12cc17787748ef31de43ea4759943e285c50d8a2310ba16e42ce833b1aca35bc6ad8525068d0db6259814d08ca136c1eb840f080623fc50c833b00ca024c1a98e9d06da1d643b04c5f9446287425e8a250d26317c384477d88ca1df2510c5290af1271e0a48722938b04b44e28f191449271610b8a230d2628740968a1708ca12cc25e84c90f0e1f043ad87830fb61f644e2861d0c5a284416289c7097a285c0a1814911fe0fdc0328a210aa61a2c62fc65b1e5528862328fb0938f1a4c25e86611e85271610b8a23143a1194259877d897a13243c287cf0ee63dfa3bac6b101f21dd231bc1831b9d158e33282c50d121a3431b85628e1318743168689058a28422bfc5591f4104b65108217144612cc0a1812d08c211ec23f8a1d142e15744e2439f8816039a096c39f143e1c240a1877d1e6204b21cfca21042e288c384839f096a286c311814d1436050c26d840f081223fc0528a1700ca024c19d8bef18be315c01f857f00f51c265108217144612cc0a18a1d08d61c2450f8559138b3f443c5c4bd09911c260a1821714420ae4511846b096612f426487850f9e1d8438489c7143610847d1878b0c3a1894508810908820ce40a488ff07e2024c4e2478b944611ac25984bd09921e2c3c687c3087d3e8e511846b096612f4264878b0f1a1f0c3c287cf0ec2271c50d84210cbe19d433b861d0c4a15745088a170212110419c8fc111fe3e8c1f8809307fe3a7450c49c788d612f4259862309921e2c3c687c309af0ae421fc65f0ce904b65108a250cba085c51184c10966050c096846108f611d423f8a1d1436285c311855d138e19ca096ca251f9e28740968fcf143a085c5118a21144a12cc0a18a1f0ab210fc50d84b509ae))) (q (q (ReplayFast.packedGroup 6 0x43662c990d8a043118c81048318cc2118c41850d98a96179a86bc6ad12a11146017816e854f120434642a5854e114415250d580523a2283ec5390a2a41f486946a38b0e152c2fe86a2a1a700bc74450d186f23af2867c5cd0da143361a983e1076d432e30b824a8b6313e431a85b0a13b00e4067909c955f0f6c1f48aaea193161c2d950c7879a0f54862c0d7083534166828db304c238fa861c473097218f47b0434d86fa149c01f834ca18311a41f084c6a12b11a484a47a38a1e1e8a370c05b0dc142fe1f285c1217b11143668447089a131c7fe83b4888b1f843f1876d1eba0ed422284c69fe7170450b86611fe501d623a8075020e04821a5c03f0a4e0df41a54d6d8b1a14bc0f185b69acf35b42f98d66a177078402180a6902b20842ab8814a173078c854401b801a006c05350b78a5a14c43604559931e15644a24df3834630460cd81af1821368e6d18da903a6326a6d1c1d103ae31ba6c3cd871be607046d14d87838607446c350b5885627ea00ac015002e3cb2859c03d216314bc0be50af829605026c9c2b91b2542b6299817aa157010c0bc4eb18972191c7588f609b73362c0e38db8a08b09746874fb798de076c6dd4e19849e34626f4d0450ced364e23585591f6e1e2a6c0cd81038e07046c94d8f8032042a6c0cde903aa3602671cce31b1e36541328ccc9b1f098c1308cea99c73864671826d1b1d31960e281c118c931ee63d81d31b0142a6297817a890f0104085413b8a962712099c133090e04ea2a0c5410cd9429e235878aa14b12e42d586470d7d428e25183ef098d428605b80b50045427e022909d8102028284dc60d07861812371c6e30ac14266023804b0879178627785e08dc30634335854b0dc10dc636283710d85425e2389038a12b129426342d982d2059c16c50938c2e42462958650a11f001c050508d8a9a0632845c39b004542262c5839ca10f11c41c55085837a164c2c686089a57081c695508386223caa840c041008a10f2795c5cd06a60e4479586d486e31a640968370a093010c824507f810202e2789c6a51e2541f62b0907b8e8a1c6a83cc4ff0ca941de33088308f5b18b43d64f4389423d0a751c40d01d112f623184ad07e2024c26384bd0f0a122c3b08565075a3a8c20e50758ac201a4839c6f30f3d41c61e18416a0df00e4050506d87b641ae1c883b89fbb119c7ee50698b5e1b1250bc3eb07220d4c50b506788ee102c1c550658c463e12831c4770816136a830c5af0d81417e19d8d5c9f0b3e142164e7b9cf638a412e8db2a0bb1c5437d505b8b421aca82bc5af03f536166c281c103a6074463f4d85a0ae318c0eb8d84a0b307040ea81d11be9415e0e281c318d132160e081d3190941562998180a0a701241a750518da63de433b504f890a1e2a826c6d31e973d2c26345438a86150422f504b8cc23ee67dc84c6a09314bc0f781809fe318a42548ff08ef31de477e47238d261c8c36750478cea411678184c6a087186442e5041801206f281fc40309b140f60f48730a07706e42854c4186ce35725fbcc41018a2fda81cc35507fe0e2a81bc3fb099540d681383828c931b6c36e8669025a3d6432486c09f733ee43c145678ace1dba816c3f1205940ce3118674a06311f42b983829d471874751502f810e008a816c093097940ae34987588b6b16342da5029810606f2813c03f069d409619b849ca0473d7474950218942131a7e6c6611f993dc63498f70a03f14fc292850aa03b165404581bca027010c0c04f3d8cba19d250dc52b0eab161c285473b8d4a0b6a2edc693143517663aa871a86db176c2ec850a80cb019423d873b1e7a0db27fcc0b5027d0dbe2ab846d0cba0e441a985c1076a0dbc3b541458b821a4c7938ff90da202ac18481449f93024c2ce8c9898af0cec62b436f8efe3f2433b836f055a404a80dc4f90ca140662988346a02f1f0c7ae878a8c2b1854328501581e60492809c063024d40461aa83cc887f0acc21f4ee59e0e3ca4772500f89120eb2806cf5d099504b62d5812ca01701141a45009808a14c41a6500786a6288a3d7c4a108c60fa419d87ae9e873d0c20e50058aba3e82801c0ad076d400634f83010d8d25561b38c3680cb01944aa442f867610ba7ffc6611dd114d629a834e9ffb1db43c44ffb8ae60e2c1c3845d0b221d921b6c36d12a93fe679387670d261704366844d07753fde2c385b69feb11bc79e457988ee15e27f9c76d0fc21b4a7f8cf8508393fbe022834a9fdb0ed447686cc9fd702040514fe987fe3f0a7f3c0ad01993f961d687630e153f862ce8fe09fc71a9436d4fe1812632ba7efc4b709a504d62588f070ec204d424583aa813f010404f4fdd8ede18a47c24fdb89121b327ecc3990ba20f327ebc6930cba1b32759c0871d653f4621586729f9f1974367458f8b9a1b4a1e4c58f07920e727e1c355079d3f0639c869d0d853ec632e88309f470d4c1db4f918abe1b8e371879a9ee700fc1a44f6b8102029a7adc47909a53d1625086231d26159c2164f438aca1e143c54f2b91da0ed275fc4a10c523afa790c3bb11da1b423d7c42f0aca1e1426346ed8dda1eba771cee30dc13bfe32e8ee98d261b3a772c1370d613b8e2df83ba8cb314c41a546538cb213c43294ecd88f2136a392ce890e4a08fa75fc4c70ace107275cc54b03193a8e2cc86c09d17) (ReplayFast.packedGroup 6 0x1a8635086daa3c70f8454351db9a3206446974f3b9e76476c19251e181de413e023810a8f871eec82787c29df31cb477c47a78e821e9a32cc43d0cb23d8a80bc65d1f7619dc24290169f7719747dd51df808e05e28eecc0f1a32064c697424581fe0912387c47f020e1c3a827cf271eba413a8edc7491e0e04da4e7c4b7139d0d3e85b834ea3b3178c6b951d7a27e008a8eac52d0a563d82386c70d0d65474e30e8440a3a347443e14f8987d229da78eceff1e3a3e228e8cf5d2389473e02a8022a067119c819436b8c460daa802c46d2009473631184d6a39726a419d8992a09f413c7e751c985fe050a8e3c225044e24d28d7c4b1012e04e28a5c1831a5d452628a81728f5311ec8dc42338f52452c11988f689c3090c2708172a103188c8d14d7d867646bc80347d7a1020282357c3a91afa1aba387c3430f7e420484c804c8db3087c4a644d189a2175c2018493092a0f3422e86d88e171674259809307e604e4385870f0ec61f5c8a4500787b2401a8e2c46b23813e262558f88921b089c112890ca387102c2de51c1894a1e2a823c4a508d6411a8dfc40d0c1946f660791bb834234628dcc40f09b50dae1f5836a9fcb024c7f28f44a35f46648d751b7867646ba8dac2b913b946ce15c89e4a3630acc484436b89520cec2ab836a937b0e444de51af88ce12a421651ad86820e0a8d5c1e11de1422e039908a868f14b41a3436b88da0daa7d7c61d0ce51dde23b83fd09a51d760fa81f30b323eba1b5c42d0eee15943ae87bd06d546a62ca839c9d3b0f7c74e4acd8aa61f3a4dec3df076d11be23789bc94b72b3452d8a6aa34f1134511515188ee0d541fe83849db70cd476d514da27201141c2503587fa0d5423b903522991be637c86eea07f454450444d18bae100c81f84d109a535f619c861d1af946960e08da8a347197c15b8674a343148c2ba519f843e089c4ff519d8c461ac28cdc6471ec546663b68776a32f03a41e180e2a32b010c8b1501b89da406a566ca5b0c522b328c9c4f309f615da8b9c4ed22e5450e27d85050cda450a8c8c5430ae90f5627d83350a020cdc1ea4ea380f23a8a29ac04b0a69463e2fe86d8a31b42dc1a3518b850e4626023817ea30f0dfc2be5185808e06028c1c4ed0cd946062a6818a9da73c9c50c435986b23b4a8bfc1d11b7545f60b1816703e545ee2ab8e72a2ef45dc296849d0d5216ca6adc3771ab545e6077827304953e262338f88a2ef14b42c585b2a2eb14bc0bf517389ee16ca8b8c405073945be8b590909bb71a4c6ed516d89de13fc3274ddb9bb63bfa8b5c4f109fe16ca222c39107b6173422286d2a2d31734056906aa2cf0f6c21841818a5e06028b2cec9070d458e299817ea2c337dc0e88d8ca2bf1a64362515d86aa3b4a8adc761075545662d3850aa2af380c0e68e76a2ab14b48294a5b8c46189452d507989de41e221dc4710875454e3df8120a2a308e411e88faa29f1714835514d88ee0ff4797514b8f5208c40a14233847208cc0a151498d66403e242900ea28f451c31286231489451e5268629152945165ed85ef17c5450e19a842308bd450604d809d004544fe23a810102413bb61ec83e9133138367768523220d091612280f09b7336e40ea81c11c1944f622b8122a27719747c2513987160e14293834e9f07015401c807a902f11fc74a455988ce3e0a036c8171032008a035c5e90aae1562000c06b000201b289bc65d095e18941738f1ea26b197485dc5c11f871b4c7d6c8ed20d53e1623684a9067618a47c24f6788023f0a7adc669049510be254842e9b27197c6c94f4589623eb275fc46b1d7d28663308a18955f0fbc557461188c63d1220fc41f0c2105c604190ba82b7056c0b844c982a23d9a1e9c4b71eb50f4623884c886bb0f4c1e8835d21151a8633586690d423d6436e4ed388423b4a1dac3e106a60ed21e4c49d01120f227ccc65d1f323bf23c4c7b907510ebe1f883af0f124082899c149024e3d54037513187224332897c423066a1204332845e98730ccc19a84fb09e611c461c512d8c7e1b026edc7dd1e521aba6bec46f096a3d822efc3370a020cd427d84050bbd30e62bb8382982b30e460a819d035235f26dac3330a0a13cc23a843d1ec2042432845df8bbe0f3267acce319ea093c66a43d58bbe0f5261ccc391bb6064c6da4c19881a44b23c0cdf30f0235ec0d08c189bdb07040ea8dec8f131d8c3c4512d86660cd403c847f07093da62038337066a3da2818c333066a40c2895c473087944a619d8884a24f22bc19d88b88f9f0ffc3e75125808a448e296834ea243279c4f0862313d1447e55485cd1511447651f85cd1461446e0b4816705bd40f6041903ca233165c285483390661b4a88bc21b028542c602190b0a22b14a4021817ca227183c12151118346074c0a15101a20205ca887c849108e01ba886c529221700f40be51098de61c62883c4f70b6d441621589a8a207147c0b980eb0c1e4406388872d04853b5e0168ed6a17f0e4434990bea1ff0dfc03d50fda0ba05ca87dc27b05bd43e655585cd151543de2a5818aa1eb091c30d50f38a8a062a878c05b031143be01d807aa1db015c0c650eb80ae0622874c0570a8a0632873c7190de6019a872c4450da1438e2348a76a0bb417404c50e18dfe026286fc5ef21bb14e42b044398872414a86dc0570045)) (q (ReplayFast.packedGroup 6 0x7146a05287837e0292942c1bf24fe02946295283851e4152940c42b006a1ede075860f04be1eda93fc1db038a34f2629cc5d038e314a93ec5e30b8a35ca93dceb7088149e61aa87cf22ba3f6493bc3411e0117660a68ff4867f148419f85d902b51dae02d80b8883b1da43b585651e461e6420e4f218b9a3c8270ece1d20410ef624483bc969f19945a74fb98cc20ed2242c46b07c2120c86687670eda1e0c3f084c7090a3f3a241c46b0cba12242418fb8a4eb19741da472388ce188c32e8722a0b717b42f98bdc885f0e442174fdb89660bc482d43b5a18217343c187671e4e3f6c1da527389721cdc31e90c30d7e01243e04f438c463d0a938c6651fc51c260ac8ff489b71c243594139891a04e20a8c47902a2136a36ac5cd0da949be25880931d3949b634991a6a4d712e424e52698b9a35ca933c1551e2149960a48140a4c712041628124a4c3052409f520b8902482a92fc15519a149763228f9c88970524225525b861e1112872c4a307b6439292cc47d0715462629991889af31a9418c82dc832749646bc819d032549660b581a9032537ee32e86d2984337ec1b38c20a0a30c3c2e6865d20a1495e29185b29f0312ac3118f809b0b36140f98064a1fb0adc4e4493382d2059c1704233923e08a4550422f844a24ca116c23300ca08b44f2823511e108b6116822f1239022604480b895bf44a443e4acb83ba146c87e4a69a28e2a9c549862d1495296e52d8adf14d218b456552558cba1562808c5d120214596206857322ca1e02929c14d19a1288e28d81dd21a51b363b38f27144611343665251836e008a48cc3ef099523ce4798efb123146be17891aea49f0c247e74637a30218da872c5cd072243924e0c48113813e3e1578f8ea49b3b4c3c1485b8632216a925c2e3137d0c162d783049f6311ac7d843bd889a0ef2479c21f11e526fe15b89bea4930c647e9519983f20a340fb51199ffe1f7479484b30b3a47b2880c661061a3cea7f6c6651ec93d5e1628f569c3b0ee43c14da79cb236a40e58df69b2b12dc6c8c5af1a571a7c18186c499f3025c64d47bf8f7e1962675c5230d0d1b7e33286de99cb137c272910099ab108c212849709324462668c47b09b515de2be852504ea185c2bb854308e219523a8c1bf0b6d18be2158ed90ea218ba270c71f0e2a1cbc2704ccd80fe32d62c281b4831f063c22f4cb386fa3fb225fc4bf1a5632d225fc20f041232ca134c1cb097d099e008800900f5095e0f1910c84ab095c1338ce504d209546754257999a095c6d3825f1b21095e12b826b1b2933366668cd104b23352672c26719ca097467c426784da099c12d8e1ca21300ac8848068a15f053c8314fed8a4e15ea7c3c1551f0d285e23f8edb004601cc1c2442f885e46641db4317862e42ba260c0b3027d123e02a907e8897035c09f412f8b3a0e4425985c10d2613041a98a171fda1da422587611e52123c1d6812f0d65491e0a480b1027d42ee1ee90baa48b4914130825b1c35491667b824f19d9490e664825b1a89387e70f924319ae095c6cb524384ce09546764e1f9b5233ec12d8e1ea48330c41b38e4ea47f0d5c1c4523d84fe217291dc5250cf2194291cc013003202e2492c5f706d2249289ac3dd22694426884815a9bd311ac6f452379d923c2e0bf8529071111be785846ea22f087c88b523586323a5c7598146a46745d40fc8178a46300f4917c52902fd48b621384210215454e3388beca14b11d408391529f2712e48528f930d7d46261499188a457014401380bd00d1375e00480b89b4b08141068dd698d3369463452298792051a913c6a51eca3acc16e46e18dc2051a7cec4751f3903ee09880fa87731d9c79383b88adf199c331850b1e1215ba8d3cf270ece17348d386cca44b00440c6522389021a22895c65722561942910c02d0262026290fc28922c548760d190d29b3336640cd8d76999f333c12f8d9c9b4b07540e881d3193131a66d281d918d1369663581d71b4944b634c8640860b0c14896521b89460fc4265521989721a6435f4d0f9a1e391c1308dbea42f10842128656a42b0c3c6b75213829a04fa1dcc3bb077211347ed520581664812908c6d311da0ef2907c6810a4a406c2bd51ef83c60602806d00d14310fe605d91ef14f20fe454c4d7d8b7e35f2906c40f1d99482e162844e9e3f111c78f52098b1a271a903c4a50995453e1ee914ea40b053c09f442f88ca10ba7c1c0cf1f050d7e39c835e86df0f741b74f2b87b23caa901c66121053fee23e8ffa8f4312943d052018c2e195a50fc455143d47fe34982e7055e2722634c1db18d147f63c184caa3f715b434651f98a56195a8f6c6930d6530d6213842504950fd61fa8c3514f50fd61fa91eca3eb15cc1c3500da01a1f8a2b7c56f0d0d469e1ed91a68f8711ac3e145718ae247d28fbc043235547d62b5850aa04b108c81251f3922a0f9c53a51efa3de24541fd8a7aa3e30fdc1f08916a3df0fdc1fa891c883f107c27551e39242192c48c4f7580e63a9a6eac0df0c1936be1ad8f74986b0fd48f14193986a36bc0c98dd4a3db0f9453a51eb8566197c7ee45678ace3a4a7f8ca8f08ce03e41598ff0a3d344e402483849ffb187421f4445894611127acc3db20d63ff426347db8fb63d628f3c24500dd47962e0897a8d431a6485286a088873d8c22184711d79) (ReplayFast.packedGroup 6 0x1b740a88843065e054432e925b10850cbe355846b065e1f9445c882f07220f6c8b387830f0a1e1c3b387610efe197c15b91a30cee187c23f9127115e0eac1d49007012e1e8a42cc6dd02a219bc8a1484d80c60332424c319003a005c90646dd8d4a409424f831902a211ac42186dd0b7e051c0558f5890070f6c65247fd85d63a7a3cbc5cd1fad17761878f808993188c32e92a10f2d05660ac9062897f12ac1738f3682a312fc0a884c90bba08943fe45dd829a054445944c982a213240a688b2899312fc2644431801e00740504151897e10c4401815109933bec446415182a24abc0a78f1109e6140469c85b310860ccc27d84c90bba232c46a9063253e17142ce8e6a82a334e4421850109f61b2c2ee8d3902a21734424415187ae0f740a888909093053c78884f30a0234e42d988490816054473a88910b3a2272424c3330622212490186910d26409444e84b5062622d419d8e5e909321f445288ab0626167473148038862210c4018849061a198469c92130156087c85d884c909312fc10f88489007200c78c8430900712fc21888430a0213ec27988c51a72053c46585dd1e2223542d985c5204d12fe21888430a0213ec401926d10b23c642f384fb002e06340a48f1909460f6c81888af08d2131c3c18767226202ac25f48599e32210c28084fb119617742e284fb002e06347508858a4db39bc42151fd877247f2894c0ab24c142f605583b89fcf01e41c44ca58b9a128c1c890bc90073bec2188f1924da210c40183e709860ccc0078335003a4aac44e84a321862214050881108c6024c26387850f1e1d8460d926f225221f423e8ca50ae60e240318fe6994b2284421850109f6105c2ee88910b823292955d2ab086112f625e809305c604ca957cf1911414ab61d38ca89167007400b88b2a4db3bec42188031e3212941f384cb0f064aac93688a0a5570894401529d88fa0e22401cefb10863c6440188330ff142fe25190be9e873bec40848b3817204fa2c7c30d0b1d229e0c18cbe886310c445388c108f63c3c8a148a7908610c477d8f0f112a20cc4684431803a005c21888c10172484a218c01d002e10c446883191e85118612582e08863210c40083e70d96450c230847f08ea10c445388b30f0a1d8494e8824a55311fc199833523260e0a953c8b90c462352952c6231d094a8e0a48ea4a5433e34819529f829e3fd4893529d867649ba94dcdf7038e3962801c3d907220d4c80152998c46221267ac40f19c7053c2de4ccf99ea338c129825d199d3cde3168f36a06310348184c41988235aa94bc3331172430c46a5295896e220634f902490873bec440821f108549ce1869076a47b1914431520d9e1e3d0e05c81469b6b11ac7a14d9d896a36d2431c47510c533d66718cf504a2096c6ce51838b8a2a328acc4b91ec118be2d69158865b14441b3862e86570cac09e832ca23b02fc5f7508fa43e1a1283fc081211e41fa811c6132306193a6ebc10b000e375a63ec05504ce02e2633cc67038231f27c5cf5d240d3c960848f8a9a6f34dc19990c2888f47042238ee89a6f11cc69b4ea18306378a1f2c3e50b82387227fc4ff0bcd39be3308a3f8622111251ed0230fc528de3f0876d200d28c62ab8fba945f3d3c3ba49078d3e49ca3bac8610eea08944834a2da47a486a509c09324363a84099496386163e3a431c10908811dd63ba88619df60192419c66124b51dd64b18f0f147e20cc51e8a2d0cba28dc0aa8775240a49847e98a3101560c241a98391223a4842419c86310c205249058f0f24c205045098a3f01660c2488e8f8f0cc220ca516ca3d02921e543c18f271e1e050409f8a3f061202cc88e8dfa9457170c7374a299e0e3c92513cfcf091a3d123bac77520c611ec7828775014a3fd42bc8cd118c216e46b883a71aba14d41bb83791a3235ac60781a90a2a434c38c86f30002024c4af859d12c524fe7c088f292030f742ce869323da170436687ca8eeb3cc4517893f14523bec3ba8a2b120219747e99213240a0c2405590bb144d24064808a28927f3344207893e8eeb3c44516920d0ee94a160a287caa41b483449f490180ca08f448052838cc21b4a371c6270c3e1b8a92cc5c31fad24fe480893f12ad409e2ce8e808eeb1dd45144f4d8d263cae33083111e55272e23c89cb081215cc7a684b50d0e11748135055a1324152813c38324b214c4813527f8ae61204153845d0d0e0e0c1c5863d0c76409a91ecea11e8942de30b923ca0e7199c2b4868c9a3f43ac68f4fc181023a1a3e6c4b908e618f43e6415382a60cb276cc15311b1351e1728d469b931a6491a83191e1e051c6bc86dd05c20c042eb92391eb534fe0d18dc8869301241a44d3982aa483269bd0c30c7a12e485b8fc09a6b13e42bd4d33a15242b4360437189721a641b84d3180a20d9c034907309b9019e37880669a27149c7f74cc1837e44520e5c1c70395314e23a8f608c5f00d476c41cb8c5e072c6898599037e49fc62981d9008634d40bc828d0502047a317c1cb1a2616640df910d1a76143c0ec8d35037e00f49418d3f24fe314c8868d3b1d6e05e469b824d04ee0a341408d31198234cc30780350ce218bc1b18d3901ba4a12889c0eb2225072e0e58d40a527117434252918d0a198c125528f851a477e0df91dea51b011c1468178a5170a3c856528998c2)))) (q (q (q (ReplayFast.packedGroup 6 0x14126842109ce1c0c138827d0a6a1c845e98bd7051a2f1a390c3a320c91c0e01681c500fe108438180c907460e949108b6d17962f6c37d834d0e2a2bf40d0816e8e0710845e98bd516d22b2c1d380c5178e0d3457c44e7849a0714047849103661b9c0fc80050932139c381872104ea1b1c3ba872f17aa1ab45eb472f805a071403f80c9074a48845b686fb0e2a4522390cba5074a2e82381c1c5035a050a273c5530842256c22c845b08a609c413e85350d160e0c273896112ae19c419d8bce8dcf2f6400284e50dce1ba60988bba8dcf01fc01680c9038a026437d871502d246dc047824d08b6114c37386e922922dcc138827d17561a3491d8bec8dd305a48db8be08dcf05a42c381b3084a108c0f981770a16152c274c1fd170d00160028b9889cf2ea42158b9e89cb080c5f5400583661264120800505c60b7a270c1770eaa07e226fcb39040608045a4813b16410c9e21284231435057e0cd8b6a800b0c9c002815f09be405414081fd16f1137e0fe8b5e836b1cbc7b4415f864e071403f824d02d600bc0da80eb02be2cf2002c327038a01fc126800509be2cf45b0802d01d606d226fc005038a01fc126815f005a03ac0da8201164604ec1018b6e836b339427081b482bf071403f824d167e2cdc142802f1696147c0b9871109be4a82002c327000a2cf41408b3e800b071403f815f005a03ac00287330dce1c840da84e70e061ba2002c0eb005a071403f815f049a090c27484e5036a1c7c0028703809e06222c0caf305022bd2193c1c500fe057c126832709be1c448cc8581005a03ac5ac8f69048613a427282a1036a1c7c002804f1d721c0a5acc15f0e661b9c39081b509ce07f4374804f1d722e1a2c0c581064d1cd62a5850a8b030a8459c813b09c7080459044df8e3a1cb40da820109ca07f412180eb164204ec59c43278406071403f824d16922edc075832716de4664388871d0e5a06d42728242864f071403f84250846058c1478be91ed21cd437387450e4232d40da8b5917c6160426f84e303fa07fc29781ed0a162e0c5e08545064e2f7403281ad0ce2089c2af5199805e067c0b7470396f22e141478b5e851b1c0c1469199074e2bf28ccc08f17120714229929f2332049294fc143035649b61d38ba4a02b07f45bb428d8e062e240b191b7202a0a3413d92a0851b1c0c5c49015038a0a3487dc49905bd0a3614681ed167a2bac0d58142a02b114c80a4703971209340b1910d037e49b493d91b721f64a7c2158031171201fc21081312556488437d870301f94aae1108948a54f080c5c450fb82c649ec8db8b8921f64a861018b48a1f749b424c90faa53f080c5db52818e3a32d293dc3a717cd49b6886827703da49b41d38b94a4db0e9c5d290e924b70a845c0523b8ce22582827c421084e413a913c3610e0d487601f9122a41b14540ca853b0ac1480e2ff9070a36f14fc8db51cf884a108429286810ca946de21284230a461d528d4c051018201a28b3c041245941a635c9068a2631ab43ba51278072108c2138081239d444e229849c98d7070c64c4c6398c6074c0ed81c51b11318e6318c6b0382320a631c1c703aa318a858c1d303b62db27b0cebd23123d82843c3a7178d41a62959216a0cb0e945e5419d9bca39fc0ce8c3ea08b384c1098de49eff11947bf4e779cee328473383a51cd940c622c83c7093939de8188e77074632ba818c3a12559409e53f833b15290b5e16b849c818f009c0638068a04b0894113892a98cf319c0e981c51b053d2e252846b1e963f5a80bc623236d1ffe3ff889104521fe23ffc227044a1ffa3b5c08101a60f0c3b54acb805e2b2a492c0cb1249404618c922681f700b407d4fe588d6405a6ccc4ab1b310cfe28e9280806f00dc19f4fcb83a648723bec4a30ef916d60f185b49ed3097c8894f5981a6427a79bc39920213a7e309923a87ab0f540a845df8bbe054273ac03d243d39ae0f790b09cc7022c8d44e5f9ed2054271ec2251c4f087403244f7938a13dc4e3435f82a20d7a1d7c4a3075d366623390648fa712dc83447639a96065c697470d89621d8c24584890e1a3d123b1c4b101260eb47f28763091a1f4c359446f812612bc7838f291e8a04cc24680f308dd35ee01c8fea8f6f1ab43db4d67a51649ea6b0c047050e05e26abc045224a421c3e04c4f83aa076c6274d3f84b6097c6df4d039a0606440cb8d989a07340c0cf8d3e9a0735dc0d68d7a994b411466b4c4b9c4e340c1288e3c989335841d38d56988f31246258253188d235628d90d49167359c2f685ef1ac922be28b85a30f4e0bd2455c3a71c9d1ea60aa87a89147118c3ac48598ac6042a424c40f1ac52066199861d0c4a188c40688631031210e23d8fde865f12dc7c3415182a219bc424832f08f6450a197c8491df60cbc0a8866f10862234462865d228611fc2c785cd146e228a197cefb065d1ff61568fca8dbb3d84149843c877317341dc432f8dba0cbc0a8866f08ea450a3f2c4b911010cbe0a887fd065e141433784f31102193c36e8859110a227431187e490b3054432e88431156216441548ab82a222961878fb08ffb0cbc812869102a2220436e88a111aa4a9c3fe882e8fcb210c28084fb0fc90cbe261832f097521663ca87831e4e163a3f2c5e70b9a3a12197c6dd02a2210c19788a10cba28fa197c859093e) (ReplayFast.packedGroup 6 0x1e4c28581fb0a560bcc14e831f05aa2d9213cc2e30b26059c126842508462c8c592816f0a961e4c38b850b03f61d0429582f3053a0c7c16a8b2c82d70a840b582ff21ee2de20b5c0fb09ba05ac0028b8904f20a34126829904de0a143c98b8516ea2d7c0e9910285331e4c5bb427981f613740b5800517122eac0b3842104f206440cc819b16d62bb48db8295869a2db41d38b6684f30934272826f050a081c5918b271662074c0b787110e5a3da207dc16b000a2e242c98167052a09e41388289050243dc07d8b8d17722cfc5d98b790336139401681670b260a545d984230842109c0438eb302ea008c7b4804f00aa1ccc2c087530de603141968069244e2eba07dc29904f200145c4829b01f6138409e8b3481f70a04144827101f60a861038b3281f7059c2c98295049a12642488eb303c61b1c5f6813101f62e4c5ca819b21ad03ee09881d7084203ac7b487330e5a1bac39e80fb05ee10ac356853517950a6e0eb827921ee00145c4828904e209345c28b3916ea04c414d8eb303c62e047b486ad1df10a6e09881d7005a2e145ba8b251ed23b5437f8732853309e4140827109320b6a13cc005171205ac13c8b9b03be3acc3c98b29040e2dda13cc16b04f22e7459e800517120b8c0eb8131063e0a64759806516520ca405f8ed88533059c2c98425084605dc285854b040a2dda13cc0051712059c2c9829502d62e8c59e84250846109c1668b9b026209e40f1817702ea2e9428585f30a962ddc0cd894d040e2ca4043802300aa2bcc06288d716a203643064279859a164c0b3842508463acc59482d5040e0a645bb85330e6905ae0028b890b2605ac0df81d71d6609e40de82cd00222cac75c820716f109e60028b8902d606fc75982a304f10a5621284230a7e14a4285428d8f262de213cc793170d05ae0b58005171209e40ef82d10f2600145c482cd05f201941908b7b05422e3a13cd0f702d600145c4859302ce109421182790a1605dc2948295028509e60b580051712059c1268423084e14fc14a827916f22ce45bf829b064604c401687430e821bfc3948ed5164a021c75981e302ea2e0401185f300aa08fc0628aee84f305ac0028b8904f23acc102820705422cb416a8b2684f300145c48167049a108c2138175036e008c13c80550519019e11f80670e4d0a3622982ad024909e627084e5051a1d0c37f820504f20b5426f44e5840e2caa270c2071641137e1508207164d0a8e102820716590a560cb81ad16fd09e65d68b411dae2cb20b5c2ad000a2e240b3808f02d606fc13c829f03f60c9c2a582ad052a00145c4824d05aa137c8cc8b5f05462d9226fc7170e820a6c1028bad051a2d0214dcb7916720a36191813105e509e617f816a84ef2d1c0d9c3a7168505ae15680051712164c0b38eb303660b4414d879302d60ab44ab81d31646081c5af41b3800a2e242c98167053e1e4c0b5895702e7074c0eb8b6282d71094211901e800b023c0d984e504ee139c00281f302d617fc3aa8b7282d713942738005011e06cc0f98279038a137c4af400589ca13a42a584e704f205ac13b800502d206cc0478425084609f427082ad02d2071422d8453051a17f48db81730d162d2c5a2867114750a360e281b3011e126424886c7051a1dd40b9870317761ab45f6417388a60ab422d81c514361a2c0b98a3b177219c45d94a1b88a6443409249579a06050a38ec2ff00c9139e273800484f3001413c84e783fe0b2c5e2427984f22d32146cb4b167e12642488b470d8e07e4898427982d613940e2824d04f22dcc8cc87190dfe0a340fe820109cd0a360e2807f0452488213cc08f02d600140b484e503661094211842104fa09e40bb81f90b0e46dc285854b051a04c43448bdf16fe065c4a4842b0dd314d45e4468988a60ab422d868b035a454c4a7428d88a60ab422d868b08422ee41348bb3175e19c40d690b484f3001413e816b055a07140d9842108b6114c0b98bb904d22ebc215828d0d162ecc3388a3284d3108429a4173838a124415684990842116c229813112b61b0c5f686890eea188c4b0416b800a05ac5d5827116e505ae00284e5038a01fc126802f04f205ac3748269167a09d450d8b4b0a3e05cc38c86ff0e3a0262134c02f02d2071403f824d093212445d582750eaa46dc36387751436255c37d871504d205cc28f8be4943708ec0a14957a44216745da4755a2222f82397d14902e6147c5ef46e98dd200120b5c16b000a06cc04781f30dd309bc5d54279800a1ba40ff82788dd31ba40b5827709ca06cc04781f30e0607144af871d89ca137e0fe820109ce04c426f47038bfa2f9a374c02f038a01fc126851b02e64a0438844e796f204ec595427984de1ba213bc005049a139c13b826f04f22dcc5d581c523321c4438e8be7038a333226ec02f005a2cda13cc00509ce09bc13c827702d2139422d8453236e1a2c5a684dd17a62da45d08bd7034619c421086e7216a2f1a373c42108b2114c37344dd82d246dc210845908a613741d186e71791137626e81a3035a2d8226ec4dd03fe1ba61658b9c89bb1ba40ff87030ce213747e582cb16c913762fb84210e361d1426e855f07460d8429d8201068e2cbc09d8b7c8e070b2c5e146e98a2a14445b844e789ce2d32373d123068e00fc1c544e78dd21b9c2738bb1074a2ed2273c1b30dce)) (q (ReplayFast.packedGroup 6 0x100c76644d3829a3d5a266c3190e75108e02a83c301ae0d3604380b8867f0f0c20a43318a2a06a4744432d89da441a194c6330c350c9e0e58c5d1a7a072468b432188e6117a18fcc4918b10a8e245848d09b60eb2150d09d18610a761018d40853736ac1278e20853332f41038dce852b367c1288d96851f491c3ad428d88d618948e8843e850348cc6c24279801601ea0b9c14d158d05ae037812082c305344a5415f80b642320aec13b1b9d03ee023922e805b1c848438bd4800b057c126815d005a137400280fb02de1c6437f87170e822eec5a681311daa2ccc179831f16ba04f45e2415f82ba00148e440fb805a2dca002c1d3005a00145c490b1037e03ec5b79209053500b60b0816b02be057407d8005171200b40a181e3051a09e45a28bdb0262416c0b9427981f605740af816b02c200145c4802d0286078c146827902e604c45a383a7084214d45a142798be64512016c45908b606fc0eb81b31d6e2cfc5db8bb30a5e09e45d7802d0bde05f42a8803d09ee2bd459580c51a6105860b5815f01f600145c4845908b605840df8295036505860b5815f02ba03ec0028b890286078c0b08bb5168e451409881738c0a25320b0c005171205740a181e3092205ac0af80fb0932108482d8173055a09c414486c702c20a045dc8131129225441d3865f1b310a0633784210c0a3aba0b0cb49168a2cfc59d8b4b02c2183c35688550f4505ce0ae814302ee00145c481e30cde05ac0af842508420a043278173168a2d2c3388b3c82e719bc21084250c9e05cc098894912a2188c14c868917510a06248849902d600145c4815d0286078c36241b383ae076c5da417397662e6c3388bb882d7057c0028b8903be0a3c140816b053a05cc2c6852f036505ce0b98bda853b05ac229815f051e116c140868b000a2e240ef815d01f6108422c8eb713f609dc14ac52f04f205f4266855084ef2d1c5f2842b179506ce18085ba82e72f943388ba482d7108429a81db08a6057c147845b05021a2c0028b8905a2077c0ae80fb074e05ac5e68bc917222f3c5cf85830a72143c0b0860f0ce2217c7c8416b874e17b45e6415f82be09a493d8bd082bf14a40ae8005171216340f1815f0c02050c75b81d70b760c045d783a31761057e0af8005171216d41808bba82bf00145c481e302ba075c0a1415d81f600145c4845908b605ac14e819902ba057c13c81e30aa24434581415f853a06445b9415d853a06640c8842102ba057c14a8aec82bb0a740cb80fb02ba08245d3415d84ee05cc14e80fb04e20a24248826909320b8c3638be7036604c40ae820917d105760ae86ad0a2e20a41d38bcd172214f42f685830c1e1e4213bc29d033606640cb80051712160414681df050244345d14173853a065c0eb81db02e642c45da8281174905ce0eb81bf053a06640c88197000a2e2421082a102be2bb40b9834d04ee2d9a150d0b30b010a760b58b868537083c591427787460e9c5b48b6d0c0216340f38eea82d705ac0c5854521d609dc0d181a115f509de57681af16d505ae13b90ed02d600145c4827704f2114c146828102490a365da8269074e2eba0b5c005171209dc0b580fb051a059c912829b15fe27141078ae88537108c213803d21b50a665ed86ad17bd0a3613c81ab035e0a3409881d7005a09f41448b8b1746058407587d904d22ca414c8b9e851b04c40eb802d051a2ea45ef82710fb209a45cb8b31179e0584075829980fa014476a8331106d0a36248849905c61b1c098828d0fb209a414c926d173d0a66098842104e20a645ca8b910d5a441214cc131005a05840758299085614743db8be68533075c5e58b2f0d5a01f40288ed5105220da146c42117462f6c13886ad17260cfc374427982ce1094211858d0a5e142a13bc16b01f600145c484210a6e151413b81ab035e2e8c5ee827105120a045c98bdf1766058430781d7026209e40f18eb712b610ac5e4427997662f7c24c84910d8e2f6c2f685830d5a145c2d188290d9109de2a2816b01f600145c48499092209dc57f8afb035a160457982e303ae04c4138828915e22c040b0860f04f2078c57e86c70d5a20a43d1427988423adc4ad842b15ed09de0028b8909da00f40be8423084e059c02b925082d703ec0028b8902ce108c2138b4902d609e42a28b45035e2bac01e80570046021c13b427981f62d248768aeb035e2d143ec8277841e2c820b5c167084a108c2108b37034606845a28aeb0a8a0d3413b858d1f4d03ee5a68005171205ac07d8eb305fe2eea07dc16b027604c45c3820501f600145c481671d66023c17f81fb236e06fc09d8b8702be093413c86ab05ee1cfc38a845116e5057e0c8815e84f309e407d84dd000a2e2475981bf011e0bfc0fd8167236e04ec5c3824d16e60644248845302de1c6c3a291730bd217f42ea8be109a62f64776920c84f300145c481671d6603ec04782ff03f6164c21284230a1618bc193852d1d520a741e182d5177e0e8c5de416b81f605ac17181d702620a8413c828d16462c940d0854b21da2ba2146c0fb09ba00145c4808f049a01f405f8ed50df61c5414681fb0f262d7c5658b80851b059c8db828d064e152c5af81a316fd0a36126872f21ee2d7a13cc2a103ae0b8c07d84dd000a2e242c98167011e0934212842304f23b5437d86fd0e2a1d042288b5f0a96) (ReplayFast.packedGroup 6 0x211c4548bd5115219844188a65088a295a418cf0d10622e5a454c8a9140a283e10f8a0e940b1eb4456c21f140922a653389db14e60ad41758f52908f05440a48481058a113c7ab8847254603cc23187af115a41dc454484782a21204162844f043e211a4ebc183140927262b987ce92c70bac465c693139123262b9847d0f9d0ef618785cd077a163a45dc2e905d61dd2368ca6b1e9e2ef411386d117aa087c4eb8a6b177a089c36888bb1d261e0c7938f330d22087c180911b1256089447b48bb977a089c45d8a6117aa1b4245dc22511751b463688a6d12c62b5a368c8c91196482c5ed43bd877a1b425b8c21f11f924ae9308b71241522f62468f96917724ac45e88bb24152fae49888c3118a44ca5f4c69f0cc6091c1944be389323e7a535c22714d608945f0c21f11ed2f0e07c8bc297bf49347494bdd927a08dc5074bd397a612fc4854bdb844a24da4e4c2b513912f6690292131fa602ac1848bd91413087c5044bd98cc242ec10f89f497af12b43168f1f20552f5607c8ac585ca2f5a425c69305d647fc4e482ad056a089c0aa85df08f2484c09380af13ae212c8f34a6b977a2f5417582e505c649840a480b30bc62f646b982c5158a29aa5eccf491a952f5e157910097ab4994930814921e202cc2f18d531a5e35cc16682131a812f4e1868830979b0bfc3ba4bc7860641824b1ce930f1e1d344b14bc5844a243a5e1c62d09b92e661138a07843e281a505c21f141513ae2758b991d152f061128938977f087c5004bbd9e323c3c5dbc225043e23e25d9c225043624125d6cf0f045f089c1174bab85fe39225d3cf17174e2e825d4c52d070d13ae35284ea974f19ac7544ba385fe35e25d0c3191d2d0b8618c82e084cf00e413380a0973b07d45a081f8973707d48ca81f89733175c0a84b97856a0abc4ea47ad81f21eb21e4c4bb07912e4e17282eb14c902de7fc80b7004519263558d95145d13ae1808648830f061c2754b878b9a0f7c7d68fd686df0dbc77d8a91043e27e25c0c22511e50dbe77d836f15262e049248ad1061e2e1c9028ab724262e3e0558b8d8cc242ea5c0cefb06de2a4c56384a707de132c3c18f2717023c3c5c3c23d11e50dbe113836e89c302c4030436f9df613845c68a97170e12dc5c7847b02aa3ea426a8a77080a0dbc5414b879df62e3454b8a8f08d62e1a5c6cf0f171d138677d84e1029a2e3454b8fd3027e0c240559135150648145c7c22911e52e3692484e19df62a54547846b21461e0c25d8f2709c2496454b45978732165a5c5c1af1f412e1e92690a2970b00ec765807a825f0f740974b8387de40325c0ca1915a12dfe90d87831e4e3dc25bdc2ef0e1b16741f9870c96f33ec41068fd696ef3ca478391af091a3f6a5bac6870cc6195a5b9c53f0d192dc6059815096df05d482b4b6d894e40da5b5c50300452da678191a296cf372478b4b65a4c642dc3454b6195221d7c54b4b5f9b462d7681e8af282a70b1c0a94b599da61f2a5a8ca1915211d7e1fd900c8dbb024409944e18d4a0c6478b84e11d2d1abe18089c088871abc22142d79cc60b5a357cebd0db917062e08693095e16741c886cd0ebe1f2c3574ac58b8617145624443a1323d848b18442969311ec0a681208113017422c849d206202225a2c5d51b5d2d06021922e967b3c243604b3b85960a52260c14909812cde39a84868daf1b5c596c6130cd913a62748e1b1b2e098c71947118e223112594c4f11a691b263648d80964f35d41368cc889d313a46cf825d1c8d2c966328c7a8d931cec12886c896472c8c63347658b56430c78080490eca1f02591c24f04a61d02580cd57070d2bfe029853b20e92bf668c81a31ad52bee34f82de90ab0cdc42a4a33946637dc0eb8c8695f343cc57acaf51ba207fc6e04af583fa08146fc419f833e367c0d58c16833f06840cf8c2895e745840e191a4879b0cd419b83cd02a12bc66d39059038607646c4445588aa4a4a577d04102f92bb651d850a92af1edc4ab4ae989523dfa565c6090a7e183251dc4b90d3618e43614855866a21540a8404da31a0132519c1c50386326a50dca1b146607146354a33943637d40eb8c82943707640ed81c718fd1cfe6a08201196d1cd600c873e8d931b240e087348dfb1bf46dc495b884249aa4abc1431a5e476c0cd8f6d1ad5217e0ea8e0e8d6b1d6c6c6461b8d721ad430d4855880e0f3a41bc00d003e042a073c40d01cd186e30d8fc48adf12048398f090ade488a08bc117245a117a414c013000e042a3d5c4750f551ede6278d1703a631723d5c4b9182641548ac479384ca324a3adc1c1038e36ea3aac1c103a6321a3a9c5870bf63b9a39dcded0e751d0e0ff8daa8e8331b40e28d8a8e7f002c053473b9b06071c6cd47358d92071c6694295a48a0a5466b472f8012363a394cc6f038a3632390c5691e111c460e28cca8e0709b40e08cda8dd7343c37586fd84c6099466b46eb99ee09b46cf46e98a66404a364ccdd03aa332a344cfb703aa074c6574671a31248c434345f991ee167447d45b588d610fa2c1c3111f61160691c8dd685470fcc2ce82a28aa30c3482544bd87e2408407c87851e0e12f229ec785243514763d585f8888f3c9c7ae844689d3093c1298dbe89cf117422b8fe689cb407424e44e188b648a226fc4b92335113632d844d1dc513762598ee489b7))) (q (q (ReplayFast.packedGroup 6 0xd7e045812306be0bac4628ad10c962b92462c2eb0c9a022c35283191e1e24cc2758bc086bf091404581230616231456888d1119e11d4084835f02d705247aa816a918b0c645d58f0f01162eca45cd21b120922de0458bbe8c9b1934113808b045e2b840a484c10bc649a456148a782923a5243bc08b05ca0bac537464d81162eb21a2c64d068a218a3b2c6470bc91d2631e876484e709cc3a44865a18618f4199876588e61ce425c8f6f0e6e1d9434f8f92908f0c2c42547cd87b23e8a26ec74d1f1d09ce17584dc8117048c13987cd011520e691c81468f9b053479f8b808117211c139812310ca1a7c5c087e5097218f40458fc70e6e03cc562830d0cc23cec15682b5121a20e43e64865908e09cc0918b8110ca089443b830d094e191448882af1f1e1d1c3a58f7b1eba1e2c22487b111f521de4b191ff044a1914477486597021914112886490e73af40fb4865925e47fc48546b1a436284c516848b0f0a03cc24683391e52474c358448b8126486c516878509161d8474846458c8a042491e82c524c60d2c343484b9ea2486a02ec05d07960d32423c2731e3220c610f88468f8f0ffc93c470ba2ba49dc3e744458a92117a1a1c34308810e7611b89fc8547024c151870a84e70e7422282728f330c347f94445a4ce34e4365884b17b109ce1ce8123088a09cc3cc82e505d620c410f89d88f331f1c4188149098205040a8830902923d544328799055a0abc43985628f33198425383251e761d1c3a580f31ef63d74508878b08d21e640c189ee90cb3c344b191ff055a20e42b147c78f8e20c45c947c7906205242608141172e0c2419287471e4e19847a386d30b9a2afa139c7e504e5022e3f2808a8f6f173451b90ce888b19842228149098249848788a3f229627c2222c21f13ed0e761ce8445029e3fd2221c4791a72499c25a868b029e16f48e18421240a05447e99213248e3d5403a844305ae034c06b87b703ee44fc43280228d1710848ea8ec4888b048c1ce8f191a7222da1cec1231e320e74222443b8e6e18f425c84210d3e241c36186bf06063b0c3b2843a873b1aac94b88b904e7108425c873721860124080810382923d5434f84c1248e12745b5839c81171a7c180911b0972108434f849d0e6e430c024863d08e60c045f4900102061f0476191d51e02142c3e3856d00461a2c045827315f5111678c81230962229c45c88c524c24994260924721e20c240a8814900ea3d5443b82af1f1e1d1c3a58f7b1eba1e2c26584690f320f6c55884450202284243bc151029201d47aa887714b2276c01183db030644fc2258d24918b23144618b9302924984932924713ae43c47aa80751a42008c165810101e122e610f89fc914f20c445348b7959e08e44fe48a7916e22e49054857830627fa418c14902123d5a1e7c3cf02a1186e1a08440888b008c0c18856826f179c0c180970b9a31da091c225088a048c30d813717aa243a09bc61b026e055423d8f05026e1114091920517aa29bc52a86931e563c3452882ad254502c612292610162446c17446d181620ba230dc123176e091409b8155088a048c93080b10c36273c17488cd12c6213a174c1551eaa48140a882e88c37048c5cc42e980de008c0828b48826f0ba409b86d11d261e0c7938123177a0b94538861b09822f12368c2e9026e11141878f531d261e0c1128f2702461b4426082af121d1b460918bd50c37232c52a42e9824604dc5318bbd17aa2b6a09bc1370da20b8c41882e90c3620de34f911b098205442b746d1888a1b4474987831e4e048c50c8a0685d320c4174831b042d20c6175812314151b460918671088a048c187813705d62b641748a35117e2304171866124c213042b780ab157a42ec56a4137826e186e0918bb6826f186c2228e930f0a3c1c3c18f2702460c347998f53026e0ab415a80f302920914260811f1eaa0544427806e8c37048c30d8671844a24b230dc1230c362b6418081491aa5186e091844512c628022b7c24502923d54923914116de008a222c123177a087c506435f927608dc50641dd8cce198c3174123977a1b44222822503ba1604091835e885f087c47a435f97aa087c47741238b02048a193c35307b210ba091c4c102a2498487884810852048c193911683bb16045b8848108520c6c0a4926524c21304923818902a2048c193821705d20772193c5af1b222f1c248867b0d0246fc22f8ec70c0907760c48f5508520c6c10b856f01f207741938837114e215a0eec2cd0e6234cc6618d151a9e2cdc0ee8c54864f054419385a50b563c041af82cb0d721ce430d435f95f62d4c66190b706bd0c9e0e58cc71de63584193456f8456276a091c14909024a8c0918127106e19c47c180d70ade169430489570b2607da2c0cfb5058a18fc34f83011f4a1b0488d8601079a2702222c6d1085211144188579829a04fc92984030af234e42c08c7d169120c60a6813f0af234e424082c509a6049c02a90ee888b11145de883114ca29ac5e98bd5046e27625e9cbd5122129ae1128bd294cb22a4112893d0f5a244a454c225126120c62228bbd106222a474987831e4e3d1c530c225140b087c47d48a9915223f610f8a02919719842c748a985d6089446588f4906320c45ee830b05d63d4c15a8847844a23f2418c245058a12041128bea888b2ef426092650612) (ReplayFast.packedGroup 6 0x197433b85110f063c9c7bd84c124ca0c2433e8dfb1f9e14e434b86950b9a21ac43689c2830b048c2e987870efe11ac79e865d0cee14443c18f271ef60894187867d1bf63f3c3f787f10a721a5c0c240b1860616bc2f2404d84360134172408b82a202cc42a83d4809b048c15b84d524c202ac058830f073a048c18d804d042e050c1de88bb0e8e0b02026c4d50982054492381491eaa022c12282ff04de0bac325869f2236008c037810514220132175c2eb016223f2137c08b05fe135493090f10162089c137883710ae373a137c1230116135493080ab029202c4187839d077a1d1c160826f140613244fb408b873a172418d82170606022c18d82c9024602c415b842f043e05246a389d48b9302c45c98123056e0c3c2e443bd8ece3c9c1de8eff157e130449745c98cba0c947cd8747125e3c9c260858f157d0e7605880bb085d0c2e03a91d685cb086c172426f88ea04240908a1100ea3c947aa910f01e204fc13a826f04e23e0c43187c103f50ba613780f085cb0c2c1728f0f05d208941138be085d31a9418c89331e1e0ba45b38e8b09d60c0c2eb8f170693133441c8f5a85d33c3c112834905d62812172c30b06361724172824505d21a7c180864b223608941ce81490982491c7aa8151004601bc0828a11042e0136180914102ea01321cec227126d0ba62e4834905d60e72172c5c90ba61e3c3a682e905ca089c53645c98636181c2e48301106220dc10b45c98c0e17a42e987870efe1e0c3b3812308d60d2417182e5142a21e443a865f056e08948d1821f0b5e19dc489861d098249842f28a59015612e483687cd14be14e42e486e28c0f0d241758a0e861702c4185814909823c3c5608a390c0e49f456b4607898205449238f0f029202c430382ff106e3ad456e4607824602c415b88c30cbe05247aa808b0636299c7ee8ac908ea01d47ca88a689ff175c41c90ca86170c2c0589024861702c418582eb05ca089449887fb1216039c49744d5816210ba185c123056e445c26a808b06360c2c27f442f844a10ba27fce3717560b2226ac0b1063222a20c2c2090d2a03b2086c18502190d262e9878f0e9a0ba64df812285570e9c72c410d821a0aaa139c403108505ce0798b48826f3dcc1a48b4881cf0c6427540b19e9e13540738f87092a0554923813f015648140b986cb04e6176409184ff0162091487882ff05d21dd427e85031162214c00d813689ff0c3c32e8a5d14ae0adc23385cd20a20e4432685532422294c1a8807920cd135653080e7824605cc2ec808b05d61b4407385dd06dd039e17584b3024609cc2ec808b0bba1a4c1878eff0fba3ca48f68599081e11ec0aa84d50922481490992470d96450c10f84ff01ce3a8c42289d3048a450227fc2b7061e1b2c27f821f0c0e154c7dd846d13d913fe763845f0a8e13fc33646d182e60bac2ec8123044a1774479417382e608941399249127a234c3688a728ef7053c798417385d605ca368d261048a1b421cec22715c505ce0b9839c89bb11ec0a68d751aa63ef432941738246188c2338172873b1764045836f073a1ea4479439da49217641ce427384e6089409182bd0bb2022c32e8fdd11e60dbc0aa840f139e11ec0aa865d240a3f4c09f8309015644dc55c83910b9a19349088ab306a2284403c91e884e73d3c23d85d9024605349248fd3061209cc3b784dd0ef509ce126812301160c6c5698e950c4a03cc1398f8e90ef40ec16e4233895e2402117c22f046521c615b91b086bb0f341ae46d78a8e1b5a264c4c90245212e9468d6685c31a94170433180520cc2353c6a721e90ca63318328908f033c6bd47d78a2a3f2a33ec67d02451f1677d897c8f6301146ad474b87fe3cda2e9c7950245022e337808a8b9f174c2e785d702a2142a2bbc6810aed1af68b386bc8327018c0c9467197ee030488e42859f3a0a1479245979d1e1f5a154c0bf17f105ce8d187c50e9a26fa091c59702462e04091808b0b2e05cc154847b23720dba0b9c5970246022c15484c302e519362e68a370b1d165e2ec82a889bf03c40b5445d82923d542b1847502123e740b5827501e111262e881b90b2d0d7e1f385cd23f90aa622e86cb117e11d404591430ce210841af864d0cc20c3445b84a7109612e434f8847055e2b147c780f30e8e1d2c26f8f631ef63c9c7ae86390da6132c3c585bf07ae112415482410f6208c445c85af0606446c16f81b90a16150c30347b18f6223e2425c30d011621dc42382af23fe212c49c484781162f12338c45d0d9622fc23a835f01160c6c0a48f55114e450c923807501e604040118ac510e11176460808b08ba24ec1af808b14e20abc172884715b5117645f847506be193433882250116243c40086a1094e1a9418c89330616232c7c785d70e963d947ae845d0cd2132c1eb83e91fb2249c79685712359232e045890f125224e47c783db1f161d2a350c6a5063224cc3f286a08ce3022c33848c1917e0d7c045831b08ea05247878f55114e450c9238075119e3e523e6c3910f9922fe0918b810246022c5638f0f11822b42427c46923810d7e1af88bf01161b2c4278bb6918b08046fb484f88ea09140a48f5524c2491c03a914321e2008c6978183109d22fe1af88bf0116048c46088f3046e27ea460c4c11cde2ada45fc2450116048c56388c1117e11d4084816b0ce1)) (q (ReplayFast.packedGroup 6 0x2e60128007017a101406b8cbd01fa2312012c007004a11dc7d4906308163f7c25a8e5509ba02e4068809d197a3a6489c8357118a07a47548e591cb617d41d9899a8173395464d83a51cb202e422181b903e502e62d992571751009661880250172326a267c5b70b1a2bca05cc00701720b5e06f8d5281fb081c1078dcf11fe396a05ccc731caa402c7278365131e17dc2f885f51cae396c72c85230a7e46842c383d30b650096047802509ba1aac25b869f0d861b14517852b1d7628ca012c6751862009c00380bb017a06fc047802501b23fd433681e3068e36a472781a102b61c6437f80990006442419d8041934a089c3e24025800e10145dd8cbd01c6133c16b820b1c91001e33e85390da2326c003909d007232f405081b71189001e3688c9b0d9a19f447182a11caa14e40df8c31018232f4040909f0142393c003800b004a01040218cfb1b5206840ad87170e0a03f44c683ff017103f619d89a301fa11d4220824d2196387a368c6cd0cfa238c1508e55018a02fc6188cbd00aa1b441bc83ff1cb20d342fe86d7877a37da368c67d11c602fc65e8d530d9a0a8472a85390cda17f472d820d827a083472446cd8cfa238c11489ac8d670de41d18e59243a393a33ec14d1aa519d61728df687871bdc04c4315878632f4103820b1b9e39242a583151de919b60478e590c5607ea32cc7d91b9d15de2bb8e348c573af44554379874e393c1bc84d5874a395205ecc7309aa395203ec07d017a0262312ce550c430e8472746079d7a393a26ac3a5074613522f2c3c31d5104ce8cf81328bbf25e43db897a8ba7028404188c48b9347944c345c1a482395a2cfc4b722bd166e114822711b915be2e1856e8b2f0f741f58aac8af315e42f18e5b0b861714560457995762b5c2f185cd1cb515c61018df68543032406180cb0541085610a8df685f7066c0c881991cae0bec6d4456f936a17144d042e583fa080410182e48a73257447180a5012a326a28cc9830c461f12288c233133913762dc846f1cb1135672c83471c9d132625791ec854332f41508c9a88df11bc4af85a1136511be2ce859f145d110e6b6852f1bee43241dec2031cb50e761ee86cc843310dc76140b79df60e7405b804d0432278a1cecefb016e0ef478d8443037e0c1c23c804d08de34e42ef85b90992025c1ce8c9888df06fc183846e8993167c2d08aa288df06fc0528cf8888712d40a68eaa877b0ef405b43d5867629021e2c33b14f50ef67a785d9037e01341838a690ca605346a8439d80361cd459b816a854b3bec54f41878842165a0abc201197904ae2e185cd150d04361c6887681ef0f742e040b79df602dc07b8f4f009a01940268a9f021a04ac099ca990446278a095c04d148e2a3c07c83030b5e39643608cfb0c761cbc8298e4f06760e841d38a791caa326c2068e86821b013434f888d111210843a484b90e6e430c4ad8a990202041c19c838f1432040c3ee891b0962024c1f9915a816f3bec07b8f4f009a01940268a9b153e19745238ff10d3e256c25c8475084201341818a9f062202dc54c85c30d86392472d85e30dae0f1422f40b7809a291c54d82b306221a7c4ad84b90606223444480b10c3a18e408690a5027e04ac53c8817020242dc05b8e6305bd04ae09f84b9214a11d432e888d11120d8423686750f763c9c36985cd150a02dc0808658821b1a7c4ad84b908ea1974026888d1112052448d810d14f21c3c0498129150a1d2c1ff839b0ae20284797811b191d04a62e683df015a3f0a086c65d08da19d43dd87bd1e4e3c1c51340f781ee013443040f79df6055c0268a9d148e2a7c259869306223ffc3ee87df1e0e3ca47918efd0d6603dc0268a47027e12cc1888fff0fba3ca477e862d151e1a4c4468889021a246c2609247015e2a141858f2b00f229e2086c04d0442278a07bc04d153a2a7c3308311110e222c0a4891b0c4218ac7a2859b012604a4095813301ee097c132810d030e0a9217dd2311861055e0ab82fb009a3f4c909830901560e7490283bd08860f545248a4f171a290a221caa315562e3454543d5829a48149098fd307aa1a4c25980ab061201347ff86610fba3ca45e186b31dfa166430e8443152242ec5414443884212d42de8c5323860b5c069887287ab481490980ab009a2a945548443151a2a5c8a78bc30ed10ef60268cf51a722aa45258aa717ae2a4a1cecfd306120e7402683bd149a24243868a48877b3f4c184839d1fa60ef4184804d07aa248488c891c87ab3f4c1de8309009a17641ea8a95154603e450c8a290fb90f5602684b30d263ffc3ee8f2917861acc2ce8a90877b01345528aab0e1a248a1cec04d073a247c5548a4b154e3ffc3ee8bc308de2a4a1cec14d1fea15e217dc39d02af0bec0ab8d52873b19bc026814d1fea451c26e43258966189479a42eb8bde36f2172ce5b02bb057465e42c18cbe0adc33b42178c3a188c7ce836e830b424c14a41238cba35bc7bc857e81db10ac1b7404d85ca013409182b70246174c3c3877f08d63cf432e86770a2206143c7874d0f063c9c7bd86cb061e086c2c79215043e08945bc83251bf63f3c17185c70b960824348869522360b0418d824d042e03b4260808b0ade27ca076c7eb0fda03b2160c8fb098227d20c2c123056e0612137c5190f2106160c281230ba61e1c3bf846b1e7a) (ReplayFast.packedGroup 6 0x14543eb85f10e321bec00142159b52068401480d3197a46a437786f50e261d1410a8e570a2a0cc486f81bf0b6e2bca10acda903421ec410a8e4f037e056a028cc3100a239546d481a1128a0fa4003407d817a40f433a4051854230c46d48029017a014464d8da3068e395c03e87d6868f02f415080511b46326c6188da9034200a4291860100fa434c0ad816f0a3e393c1268e5d068e1f0450e85b10016092c70f4051817630c46d481a10af2034c7278cbd00a2133c72b92410dc606fc88444cf842a07a446242a1986236a40d082a11936031446b42a19b5230c405e8007014a06fc26a8361099e395415083db07de238447283550ae22c02267cda90986133c72b86370661135661880bd000e135472a82a10a72237a26acc310986133c2908e5686bb0ddc75e40bf837e05f205ec0bd1936396405f84d48557081c65e40bf817e0aac1ae8c3086f317fc18a42ab817e02f464d8e5903b60aac1bc8361074e393c1bb8e57035e146e06c86b319790de605e8c9b0c563962155cc9b004e39640ed8da90342288c03ec7190dfe01f465e80d981b2354a05fc0bd1936396426a851b186202f464d80bf03f643441558e4e817f146c61880bd193639640ed80070986236405f83a706f232f4727841b08260d2c84d451b817a326c72c81db004e03141d288d91caa0e9c33681f91c9e0d841bb8e570be6143c0d78aff11ca1acc6e783ff197a0ece02d834c85af0fc446b40bd85ae02f416b909d197a00e42e942d785ae05c40218df707661d1c05042d7986239646d480290342075446a87190de6146c16b86cd06c20c5e8d483168a3730c472c8da903aa068446a871b0e8a1c643798029000e130c05281f5010602840228e4f0742395428d8e5b0bd6395c2f99241241a46a46e7876b197917ae2ff9203083632f41b091a88a3730c40ea81a111aa1c6c3a2851b0412083c6e78cbd0fb2395c92085ea814700e406e87171de2028c6fb87478102055a38bc4c301ba07a46fb82031cb617f483881568e0b161c30546f98bfa3fda37bc1a12212014418b46e39b5214546188051034200a472792412352442437a8af30e8a437c2dbc54f1cb5085629186010b6e3fdc2c682151cb515c60d085fb1cb6050c0f485708c6f14540d080290e321c6c37987452352437c65e86371cb514866d4851518620684014841b0bfa396c2bc8e4f2482437c3cd879f0e261bcc0ad91a9037e2bcc9048cbc899f36a429186010a4206fc26745218f62393c29084c30c02106c1b081a10052435438c86f3235232f431b8e5b040640f46fb43bd807203748d58df7077a055a368c03901ba43fa1dec0430102034c05181e11bee07f46e7876b07791b3672c8e550a720e848d48e4f197a344c6a98e570c1a034449245eb8bd6437207ec0270dfe1bcc07e80988d67009c03e86f92351000e3798099000601a2351c637077917162e28df68cfb1f5c0d187190e361bfc3a28ed521be32f472d80d70c6f17f483845f1835e1e7437890df00d246a472d8053197a1a8c6e745c583fa373c1008545138a32f2018cc9b018a00c46d48da30342056c88487190006438226ec3a31ca911de06b807a882336a40ad87d70322395c8748dce871b326c0188007098636a46d1838d0e321bfc76a8cbd0822431472a438d82b61f5c0c88e571b9e148c7bb435d81c2354a18ac53f144103f600180c6804b06bc1018df70b1a0d9c28990df0f361e7c38986f30fae48ac6d48cbd03c6271a003c007004a03f423b831506ba252c1c68e6b1b52068c0c88e571b9e15ac876438d881a395472c91bf07420d2c727435d81fa0094618835d129639ac0d08da886bb30c423b8007062a103401286091296066487b8dce862b11dc07e802510362074003898d062a037406780391caa3bb45a284dd0f82393c1b18e570a4617ec1c6835d0e6a07a4317824905bd137672a8e590c1a0e8426e45798a5a3fba18acc31000e03f4012898d062a14e61b483651cae13766898e4e88ef03f400382d71caa00944d680fd000e17d42fb85f11cb2395c72d85231fee07a46fb83b384020c5e65e80d11aa50c5616b8e5481fb00940038c9b062a03f4038894b062e26b42068e550746393c1a58e570c16066c75c8dce862f088c4a540fd862a326c0128007062e103407283b312ba03f451943b39caa0e9472c83b30887078c33a43b3986236a40d0894a862f0c540128007062e10044cc89ad0af2089c2e2897f1cb60b947898df70a8e3aa218bc025135a326c72a83a50bee17c472c8e571cb61d4c18b822712fd0c5664d8025131a0ecc18a844312ba28cc6d181db007a3af472c91ef1c9e1634297833b0b76192c4d14443800e104472a80d7197a19b42fe820f1cb510461d283a31cb21f247274315876600944c68007135a0fac72a80d7082232f44d682270402083c4bf8df7062a396a1d9c025131a326c61883b3088625746d181db1d7a3964727924106ca395c3008e5488870ecc64d8c31004a2634003866d0b3216bc4d884af08860f5c20386010bfa266472b8e5b07220d4c1b3820f0f120eda221c025000e263472a80e501663bb21d9c025135a26345dd894b0ab6395c2be84810c6d03f6043908481730e8c7274025800e1ea4003802501723ea4831840b096a036c72a86b3193502e601280070172326c05ec0db1aa5))))) (q (q (q (ReplayFast.packedGroup 6 0x3641f78e5481b3000c02680d911e100ae77d8c310006013414c81d31cae06bc4f285ef0055074e8798298825b0d2c09641bd80ae120484641918b1a078c2978aee80cf019c1f483db14e902e605c881a82df281c5504157819e123a0a9caaf156a0f6455d414386de2692096ce51185a0d9c725411d87de165a076c4730c6a1a1205cc04d1111028e19a8337079d01f6291858d02ce15a478090b90a163d7c353407b96c6074c58840698d3e1392033ca7907b22a12028c12d144900c62958cea8003000487b8e5b041e028a015d0f71cb500a60df81bc804b00a487388d4800f2394026891c8003373c00380011cae066c001804d1cb217cc4f2820506263922000cdcf000e3964001804d004a01440008c31005648c401889e505860cac15540318bea17b472a80311cb500ae0008c311cb2133c0018007004a050c0fd802b1caa0dfc06e82668057019c1be86208003001c0018e590056000472a82091cb60c541bb8e4f00d20e9c64d4069899e009426a814280030094267804d0bea032c104823f1cb61c9c18a86f106c20002015ce59099e000c012814303ea00ac1b082091cb614fc76885271c9e0e8472a85e50555014672c857d00a230c48c3837d0c4901462be83611cb2133c0018025028600ac0b782091cb500ae0298e591b5207d401488d50e321bcc10480692352396c0658cbd0a7e179472a4025832206640cb8da9186238d42948e75231600ac67d8e5d0afa0df41c08e4f088203b2003ce590bd2009433780511cae1834302853b0a1e066c103855f197a1d14395807b0846001a03dc19b0a76000c0268c3101720b946fb807d1d66326c0df80c5047d014672c8003009a15cc267802b02860144618806722fa07ec0fc803d2462081c65e8055010e01ec1228153108201ba033cf83055501462b9802b099e17a41048e5b0bfe3954065823f0e4e1c5446a83a10c0e36a2015c19705f60b1471a40259cb2014472b860d0c0a066c0158067077a326c0ed8143004a07e2033c19b1cb236a40ea8143004a07d2015c0511cae066c72c850f0a7618342f48c310172019c05d91bf1d7a393c920802a80cf17a40288e570c1a14ec0cd80b91862014c72c8003009a047464d80c5004e076c033411d8086081c65e84d51fd502e66188e590a1e000c0268da903aa00a419881430e4a1c6c0fd80c10e8a32f42b08f592481014672c8003009a047405c8c3100a217fc72a8e590a7e11da028ce59099e050c304837f040e32f40288f83007a07ea05cc4cf028617a402982091cb617fc72a80cb047e1c9c38a88d51b52055c05c8c9b09ab078400344cf837e076c0ea8c9b222a36a208ece59032206640cb8da9186238d4294811d1596395423bccb30c4104765dd837f0af604742a1439f807a458a015c02b15fd016633c867f073e0162228c09700c9110e04988f0882305ec0bc84ef20810e36209860286f72794026894c86f32a6402689ac86970d2c726836918550d2e1b18365185d0d1e29d85150abe41ec869432188420c8218bc45723010a8636c8980817b166c05e420d841a089410f88d6842b034c306420d9286088446e41a18342087c110891c834323dc11289e482fb423c346416f8a521ed2025c47d02de012c23e923f007a05be839921f0e7105762a385e682af14fc294857a81fb0014588405980f6120402c40c797722ebc2158b3e817b2394112898081730d8437883a7018e393c1bb8e54814743c465e407d83c2153a028c05508ed00c61bf8378804b108c155400783fa37da001c003017a001c297803d02fa05bc003c003017a36a40038e5500fa326c6d1802f0746393c1a587c91cae0d842fb87d7034641f438c871b1cb61bfc3a28ed5241a0572003cda9000602f400384c30146326c6d1802f004a0d841bf8e570a2a19f2012cda9000e000c05e80a3193600bc6d187c91c9e10441c687190bfa1bfc72d8ed5197a08346a94003817a001c00180311936009472a80b902ae0e1c199853508e23cbc1c5835702de03f4028858d146505be22180bc82af00940ab80030062326c26e8eb71c9d055e00180311936009405e852f02c6078c26e8df71c9e0ccc29a82031cb617ec29f90c9147616a205ccebd0171009661880311936000c05e815706c205bc72b81af004a10346b68a330a35009661880030062326c062815702de395c0d78361017a14bc0d088d90df228cc72d858d004a16ec72785350c96304a0d0c0bd000e130c0df81e30d6637dc3518cbc82df02f43008d6d0b89055e61880311936031401380bd000614bc75e8e4f02ae395c92085130be21bec0b786f9004a396a0b7c1bf03c6026403f8df682af02f43008d6d1bee080c2868e5a81fb14bc0b18aed0b7501461ed89588063000c0b88df7017a07bc0218f6b02ad000e61880bd177636a40d082a1017601441b080031caa05bc64d8da3006203f47278719066614b43eb90d308a2395c28f824d06f639742c88cfb1c3e09840b486171c6a1a0432a8543086a3b0c285416f98620a84028800306c236a40b78e57070e011410a81bf1aaa2bca10ac1a100520c5c198416f817a2d741b08da9034200a45dd8571042a393c18b90d502de147c72e859119f6387c1308576862f1c643798316842b02ec37b400386c202ec6d481a1005202f410a8c9b1b4600c472783771cae) (q (ReplayFast.packedGroup 6 0x1a4c148800305c60be40ac89af21fa25fa0acc2f905220ad40ac42a385f20a440ac82c50902000c05c82ab089e0ba402682a285d3000c4bf82b586223ffc5bb87dc85572074026888c85230cdc15a8291009a0bfc10d896485230be417f82b5066e01944c382ab0522248a155c2f91142227c122924702920a0c260920b05d23d541f68a81151a2aa454b802307c2197c311810505550ad61a582ff056a013410d822511b10ad617f834b009a0cdc171828324ca49842608309059a054415a844105d210b44044441809a1a4c252802b08d215441f0899d1f02265a15ac149009a0b14240920b024e058c4048805108e0ad4633442d88ea0bfc0a492651eaa212c03a82cd014e108a1a5c4a505c60bfc17c80650b4247b4188834a88471d54394434b8f96111c3ea431385f20c4a0acc159069510565078aaa87db3d54045806e87b3118c7e6433f96b247b219bcf19066e0134133833f05fe25821e7c46321c50f060b4816705c10ef62e78fec8697000c1a5433f866e000c19f804d04ce0d2e17f895c8507284414192a2867f099c19f8bcc868747143c7874d24950cfe8e2878f0e9a492c19bc2f904ce1c72174c14908ea042479282e902d50c4e47e8a9c84cf1a9418c82668557047c1569046855347143c3877f08d64202151c23111c5099e370826685232ddc29e42858b42025c25984c70f0a1d84794900f1fb5099e18c81bf246a2bd210bc4710685072e0e58d70841f11c430d4159809a1c7209dc2b5056e253a07bcd5d074e35c2001c14d1e623bec00140a5a032240c343400381ee130c17180b70006494c909813b09a6029402a80d721dd03de00180f724ce056400180f705c6261469c82ab1301056607b925f0f52484c06b813b02b2089c1334159844e26ca07bcf4f01ee056446e8227000d056607b8159130e08f44da415982b203dc10b84af000611e417192531fa6484c68883090782124425a845f0cb63ba43ee8f29041e3bf426489a50c5a11bc17f8970842f26cc92992131a220ff419f84b5239604dc515415981ee056411489b482b303dc0ac82e3042e26044bd814d07e64a141074217800603dc0ac92531a22105425a80a5045225c40e9c4bf13490296929813b014a134a0acc9b3133e3f4c9098309171d03de00180f711d6056406c88e082b323a4349925308120cac7e983090f6d03de00182e3044a26144c381d30806056463989790f8a0fb419d80f71cce259c80c89031f65074e9298409130a1a4c7e983090bbd056620184db08f2272c2b9811b1e5d03de257828481b3053426d40a985522fd2052c29106fe3eca001c0a50696000a052c0a900060134052891f065e000c02680a9014a247c5548aa7009a05543d4920520c605bc544812f14f902a600184c305c602dc18080030152130c17180b724be112c09d40a989860b8c00180b705f2130c1718003016e013405289231242197405488f318e612d406c800701ee083c48b87d107fa1dfc195846d0aae085c33940d998e60f5c349865d0806102448b9083065502a602684291faa074a001c2e3014a036400188e7065e26dc2578973137202a40ac87091322269c142c33b08ca18b43bc842c815326dc14289b880073bec06c80a505c60a8c857814f1fea197c001897713560c4c7c28994800742bc0a78ff5077a0cdc26180030a3202a2001c14f1fea0adc11380030f5226921dec14f1e0a3d5425b84d91fea1a7c889917120f2162c35f433792ea26144c989bb13520af489d42a391d6237446d8f4f11d23f5489b40d985f20362142c7a9240a14440b740d981b202944738983215e053c9028991133a0f64113884902dd036614280d9014a0b8c9298fd3242604ec18480d7127e23aa06cc2f9014a0c044c289bb11d242bc902833713260df43cc8376814b3bec17180a501b23d3c2ec8a93154e260c2589253242602ac1de82a302dd0ef6204840314fa2a2419d87cd0f7249ba06cc0a50bb2013406c822702dd03660a69253134e10244c8813720bd029611280a5130e024c26182e3130e036405b40a59e9e0292103c10f0f7d02962ec80a4815302dc4c287c509521de410340a5814a02a206cd213029a04ec84e8c608153089426182e3016e03644c240a5844a0bfc05480bb05fe019404b80a5029a3182054c0bb014a01944c280950a3216846588caf22da02a21cec40924a50e064db804d154d0df64cf804d15150dde5048aa28697130c17182f9016d0cde32e804d240a33d44cf89a9056e163c3ef877f0ab225d410d8bcc866b15fc4784285829a12d41424331896a4972195c915009a237a10bc66f042d0c5623d812686270acc4bb42fb8256460a172c91f11e618a448442c388da28c2155c987240a1674264869312f617241ce87ca8533013411c823d11ad099e02689b512e21a4c0269205029e266c25f8f2b134a470c4c7423f8dda401a107c59d099104ee0a6813a81b302dc4b387c505661a4c92a8f8d01b1081e80b897883d31e5c48b41d3927e248209dc47b16920a0c09340d989564672015c04d132a26444c985dd1315000e255862308ce3e62000cefb1862000400180bb018a0304065822d193632f472a81e920e21b5a001cefb1862000c026802b01b2373c09d8e5b03a6395c0d785ef13c9074e015865901b33bec001804d186206644f189e50056) (ReplayFast.packedGroup 6 0x4840a880671df6013406780791cde277c0918281881a3fea091c223150d0486033812101e63bec02683d90f5e1432090c1511df6129c02680cf122e3ee419540cf89020524930926509be05ac09082cb05aa002c067828080cf04e43558efb009a131403384c1068e247c8f183b5122a0d5423f846b09820c4412288f10572048c48e83ff0a3e428489c908b1fd1147e23f80772072154c7f243b58cba11ac2608efb009a0c443f987f70d56129c232877d07d20cec30f86272042413424187850b96171c3b086e507520eac3d280970b45019e09c84c51df601340a8806701fe247c48b865d0d56478c18885cd147a1b4a033c151048a3bec253804d099e019c32e8105051e245c1da832a851f05241474067848a3bec253804d099e197428683b502a2130c48b81491eaa01bc033811f13be0ab42ae8de88a1b39bc53a44cf95123ee453e44c582721aac77d804d099e1fe48f186af17be2472232c4a7249a131209ccefb0272013428681e8827307a477d804d08ca07a409c85830a373bec02684c88a33292c289c2ef04dd132611089e683d304e477d804d03d2132445084d580ea248a264c1e91df604e4026834709aa01d60a48f5500ea158c9238023048a0b220f4cefb0272129c026834703d22aa44918a9705da05247aa9247151a197c8f58a4f01fe0914540806f00460cfe1f081050992047a0f4cefb009a0cfc0f484c109ab247c2c1892083d33bec02683d903d20e0449080ff23d629320f4cefb009a28f40f443d99df6144a19fcefb009a0f3c19f84c11f9a248219fcefb094e013419f838114fe49d4545433f809a3bec0f487e3147a3d7453b8f89212907a619f81e9123d0cfe932830b86123ffa176c4c1124504e626a84811df6013418581391556293c17787ad152e09be25386b082730c2c26a833f0bd23bec253804d0a320f6428d851f0622293444b889b0cc2486c04983f10f061e1409c8f270ec20bb436786d309121a5c34a900f0b9609bc1d5451f809a3bec240851f0a4215cc3e34521809a148417784a70cc20c4490d80930271148652084691f99147e1998fcd08d2272443e451b9df601345bf8a9487b33bec0268e930f061e147938f0707b2293407c83110cc222f43674519861612be77d84a7009a2dfc1af8a8a883b0d7c541432994861eb4545430b89aa0cfc77d84a7009a0d1c1948aab1246293c0a4926124ca130418589eb091e02ac1848a8d152e0ac40c180f9114618b4244841d219a2a0403c91648653013477d834709aa0cfc24084a7095e14642608909124223cc17786930cc20c4477487dd0fc63ca47ae91ed1fb616640328329109e24542b9870a8a333bec0268463098224248158920895f013477d834709aa0cfc25781491242245c288c693100512be2888efb009a050418485130616248448b869321c90c2e9238f55027e050425780750ac60c2c7c18023022a03c416582d50501144e0268e6f1505144677d804d0a2239bc545451188c63bec026902b1cde290a26ac4d509ba144205ac4810ae640e403b8073004602d41cd8fe88a233bec287c04d0a1b08844f544dd9df601345bf8465844227a21afc0ad06bd0cfe26e833f1df601342328aa515562dec5274465867e3bec026846516fe2a8a232c465067d13965488a490f5a2a8a19fcefb009a137425384e51242248c484891d05de0cfa272cefb009a0524260848f0bc6139455289eb05f63a82272c5e302923bec026812b1ae5137626a8efb0c8a129c02684dd08c62d8226ec4d5009a3bec253878b0f063c9c26e84e184522a9226ecfcd14320dda26ac04d1df6133c32288f312420f6449144cf858a1204045844e89930ab46f4855d13d512fe8f891f287ef247c53e8aa91512447c1fb80ad1c3912be508810100f230640a480751eaa12ba07fc079142205247aa810501fe12ba259c04d23d6290a257c48f095d0a5e0b48163052d12be0118edb09c112ae07c8ebe895338646a2448fa1e204fa23bc6670f1911be3f284b90b521d94285446785da1b7219fc59d067d1196253875e889717542e88b3c889329d43d78a82888f15cc8df44418cc20c4436a443b96a22a5a216d1a715110fb67e68898868f022c3fc40cd81260fc42358b8b0199081e23a820685f717a417d4195832a0d1a1a5c02b1db9054e01586bc823b04740a94337805602da194c6a908910c560a6831481db198c07643138c961eaa183c0030fa50a7e015829e852f00ac14b430180560c1a17fc69b06510be6015906885d300ac8b342b5800644b208bc02b1d9d040e4408102807700ec08b42a384c61c0a148c7e508750a0e0568b86846332143a0413b809a04ea015c301005505662b98fb481230fc4491402b800600ac0ac8312805700ac0ac833705f21052015c15905fe1dd4048804d04620cdc048831b052205641c082ff0eea0b8c141842d24c21304932802b01560df418484848523056417f8775012201344158827241608c611888e881230564171829105fe0be43ba89850702129c32e83110546024449042a38522056417c83810cba26142538283098229fc1da837c8123024409c90a68523056417182ff05f21dd444e8899130a482c330831112420244253921b02731e0c3c28f271e0e04e4367415982b2000c19b8291115a0564148833700060be454f41598546))) (q (q (ReplayFast.packedGroup 6 0x406114806681f33bec02e8f0f009208ba067cba7174502c6146892080cf01740248f0f1df6013448f87950f0e1dfc2358335000d017677d8061009a2a940248aa9094e364c4f5404980c23bec026804900ba3c64450889f027216043a48a4f097a2a5a02ec0490176120477d804d0162019c42d86650d1e3d9419080ab0b7e0d441e5805d1af20b8c067826f1545033e02683fb16da1e0c3b383bb0e1a2a2a058c04901763bec026806710b61a3c1e080b109ca08a402440b5809a0ca2058c6651eca44bc0158245058a13346bc9011048e02c4850836d020a05d4321829e81630b142408ea9069a14fc02a8b6480cf018477d804d09c201260308efb009a019c05890c30e6e1f9442d80490202227c147892280cf018477d804d0162216c450889f12460bb454b92612416293c4f580f9019e2a0403380b4819f02ac1938a8c816b088c55240b19e32018477d804d113e07a2033c07905022842030c6cb1df6129c026806108fe019c05a80cf02061a7c25c895b071e486c1f880930f061e140588f070ec218f431c83ab067210f40798a131f2e0b8c246810722ba15043e741079e4e398c216924f05b9040e26e80cf816a019c210806108fe3bec02680cf0d3e1f9432584b907a21c3c08181870fea24243a4891f1cde245c1ff88f102fe46041648871030635dc6388dc702da0e9403285af1b95033e3658efb009a07a43fa84c11cde21fa05ac06700c211fc05a80cf0d3e256c1c784b9094e486c1f880930f0a1d841d583ad0672166421e86c501e60b8c50940cf816a019c03086cb1df6013409c8899111e2db4257878322ba3c9c32d85da816b019c21080611df6129c261804d016a1a7c25c895b0e1e033c081891d123e0fbc2e1846b0cba048c1848147245239e41df8416820712e43878421029201e489f8102819f12e421087370202040c5c1891c816b1b2c77d804d03d222643fa888f098242fc43f40679df6013403380b50442278205ac06100ce02d406783f1020e04d40498e930f0e1dfc3c287610f063c9c23186ab1df6129c026821d0442279c41f883b0cc20c447e786d30906123434a900f0f460eac7e8902c826b0ffc23f857324fe40e408d8d62820f019c77d80bb094e1d7c0d040cf80ce3bec253804d083a02d403380611df6129c02684631d261e0c3c287871e4e1d843bf835f07e2024c083813515120c447e78483091a0eac816842b019d04d677d804d02b212f452141079df601342538106816b1b2c77d804d0272220c74987831e4e02d2083c75f150d033e26b89de816b118c3658efb009a04e444c86930eb2219c015830b05b1019e03086cb1df60134033816909fa003400f81670a061fd4441814909822844752887f0bce042c14585cd00560b1457d8893254a2262030c4a7019e04d415c842108ea0fc426587850ec206f434f87e50972256c1c783990736024c05a83ab0c8e18e419c843d01e604040838a1305c6446c285802321420d6c2a6813f040e01820dec6cb019e0ae40268efb05aa11a40de42d5894e013477d83f109961e1c3bf878510f604e404980b50c96187431e8a410b6a29f215cc04d1df6033c16a85e905721aac25383cf0f161e143b083b51c7a06fc11089e105cb024c02682e50efa0cec74883af09160e4c45743b5809a0d1e77d822113b90b5606782b9094e3bec02683cf0f161e0c79380bb0d96130c1fc841b05aa0c0c21d918d1cce1d7c1e242e581f21eba16ac04d1c4d0ae677d804d079e1b2c0dec3ed027104d606784a706be06f406780bb1df6013425f84af0d3e12e423a81870986104c4ad838f026a129c26587870efe1e143b0815114ea21fc2348749012602c41d58a8918b2187432e820712aa19ca0decefb009a033c15c887f03790ae6253835e837b3bec02684a7019e107409a80bb097e12bc26587850ec21e0c79381510d9629d422480f901260cec5218e910d5e12241fb83111f9d04d626180cf0176106477d804d097e1b2c2f1812b1cf1033e3658efb094e0134067813509820d1c3fa89150272019c23487490c96247c48483e9098e05163c287870efe10fc30e80b18972013405a80b108a104d677d84a7009a04d443f887b0fea0f8486092610f0602ac1dc4135826a054406786cb1df6129c02680670e9201d448f891524ea245a09ac6cb1df601340f4887f10f61fd444c83e106a649949308693061202ac79040cf9df6013406784c10289033e3658efb094e01341fa80cf10fe21ec3fa888f2182498417d90bd0f05033e06781350972108477d804d07ea130c0de90c30e6e01240808103028906f634f84750842054403a8eb1122a247420c891f232245ea0a2c91508ca247209acefb009a0fd436584a703d221fc43d87f5111e22648608149028a1e0a067c6cb1df60134033887f11061fd4447912907c902d623a89cd22b203cc19c813480cf019c05a81bd0982033a0decefb009a23cc48482e51ded033e06781219df60b2495140cf9df60134067891f11e6242425f84aa819f3bec253804d24c24994055830907b2133c259848523d6290205ac06702723bec253804d0902033c260834711e6242423180f9024219841888123123a0ffc2b980b524fe40e42138115037a23c40c18cd882470fbc2e1904c824303e42608efb0f5e0caa067c0cf009a3bec7378916819f) (ReplayFast.packedGroup 6 0x9fe3f4804d0ff1052e77d85050a1213cc142827f029601343f4882b047a47fc41083bd105d052e13f8285029610c40a8850109e61fe4408889d05de0a2c00184db112216cc7e4428b851e204213fc285029610c4199827f0ff22044434923d05160a3e00a82aa851722740a883330a0213cc26d88910b66024c1f9859d194632741fe8ade84ff0a140a581510a0213cc026882b04fe136c41085b30ee509fe13f82aa850b052c7888284829705340a58285855600543f48811046e201a13fc00f003a005c0108015225e20bc186833320ee47fc231827f247a01b2140c481024907e650d81f900c909fe4378015101909e62358b692389060e9218d1882b3060c0ac40659df63a6c0324275a536070c0ec8e0e84df00544074247911e013440f424190ce01344054235907a0134402422f82ce40ea0f2c1e52051064e0c98c36816f005405b421785760af44a7420f83a2076468b420784c635d20f4c1af180506f61778324834b46046814187880230e20bac66716e505b64bb801514cd02a605480c1018a310a0accdcd183a06946bf41458742376a09ccb750d1904d65f68bd108562d32091c951002a280a086c47d08ed041e333847d23f5040e6db8e41034a30ea080c2e3066d03e66be894681eb43ac8de40e7997e066c66240cf91ae254c4a6875f129503367968fe2816b13c412540b18c3245e2048c18b031213e4043c013049501de17780b680cf280400a894e80c3066c5fe404f851a2542024cd5f0336349201ac01304f10056033804900c23bec0268035002a013c04380770d421a3c05580910f2a1e1c3c7877f183603340278067002a3bec01a804d00c2012404384750a2608844e84091806a013c00a807700ce1a840268efb00c201240438475019d01de0268efb00c201240338035002a013c2608aa900ee293c235879501220512043c4c105da247c48486a10161013e01a80671df6129c026804f010e1a8434780ab016a0f9c26587870f1e1dfc60d80e701ea033606689e881eb00d42108475094e013c05a83e709961e0c3b380bb010e1a3c05580f5076e0d4422f8015063209bc171834881eb0e4405a40e78202013a067c519154d02d677d8087006a019c350804d002a01245448a43051a2a2a043c04f002a00d4033804900c23bec0268aa900ee293c546846b0f2a0f9c0a2404f82a2005401a80670092018477d804d009e1a847878921123e0a34484404f913e135200ac03500ce192c03b80150bae2e8200acefb006a192c03b8f0f0d1e00ac6bc80ab099a013402787950f061d9c06780b5010e0054081834c810f1f344ee4015806a192c03b8efb07821a3c18c8015048a00ac6bc808702a213341238109042e083c01183590cd6043471e40cf809a3bec4ef80b5806a192c03b804f0f2a1e3c60d87870efe005434780ab0199013e08080159df600d432580771e1e1a3c055802b1af201340848049123e248448b846b0f2a1e0c3c387670efe1f3448a88f109ae0f6c142906b0c3a01942df820f069a06e400a8f64806b019c01a804f016a1a645b383191e1e2e845e3830309fe0b6a05ac04f0092018477d804d15522a5c2b38a4e809f00d403380cf009e3bec030850e809f013477d80610092019c01a804f094e02d4067c3c101cd02d6450889f12460bb412281491eaa03fc546828f00de197c19f8a80809f2aa444980e6806b019c0248efb0986013403b83190d1e1a9407c803514d2194c02785d71eca1b8422d84bb093a0fc41df8da51cc1013e03b81071df60134024803514d203e434780ab0d4a0c640278a45051a2a52027c7950f0e1dfc3c285650f061d9c23580771df601343b780b5149a0f9c22690330ce606b44e8403581f23bec03b868f0156013408087950f0e1e3c3bf8c1b009e01dc77d868f015603e401a80670bae3d9422b804d02021e543c3877f0f0a1594235865b009205644f491210c2240cc339901706722b348da403580ee041c3ca878f18361e1c3bf8efb0d1e03e4055804d006a013e06689e0806b01dc787868f005635e41a68efb00ee1a3c02a804f0246041c3ca87870efe1e0c3b3878508d600ac266824101f202ac35283190092013409a844d02b227a4890883f107618446da81390ce600d419e80f50aaa033a0acc7950f1e306c3c3877f019904e66da903301e60ab475391b4826b2a2c8e689de82470fc407c410781f20406024851a81f33bec03b8f0f0092013448f88f3124211ac3ca86230f0e1dfc26b88f0819f43342448395072e107a03bc0611df6013444f813880cf033c03b847500ce3bec02e8f0f0d1e01341e0804901f2040403282351542292423587950f0a1e1c783877f08ce03cc7fe89cc82031a944ad84b908420c0c0448d7908be1654335866908dd03e60678efb009a03e40808aa3051a2922067c0771df60174787868f078200ac12284cd1af2091c5d08ba70ffe0db41a290a080ef012477d804d06de040455080770ace292203bc04d00923bec0808aa100ba197c01584cd048a22441b784630d4a1a3c18c83c1094e1e2c3c3877f019e42843708105020e11fc03b8125236627941388df30ced041e0268efb00920dbc08084a708c61e2c3c3877f020e1aac3c2876100ce29ec71e81bf05c9033e77d805d00ce033c71e41079542197c55191b32065040e13f82751ee9)) (q (ReplayFast.packedGroup 6 0x6fc39a401b837e006a196c1bf06590e3e0df86e886f306fc27b422d837e08b2120c24100c90dc60df920886df06fc945436d837e2d9a1a5c1bf06950dae0df910a86bf1d740324359837e3db21a4c1bf21590d160df9012867f34ac0324307860e01920c0c1bf03010cf60df9184823b04740324337837e383219ac1bf22190cce0df8eb2865306fc7f54327837e42a2192d05700c90c0e0df8ef2860306fc74641ed83da01920f7c1ef00c907c60f8806483d707ac0324247860601920f0c1e100c9079e0f3806483c7078c03241df83be01920dcc1b900c905ee0df817a82f306fc0bc41fb8b4e01920fbc1bf0b7107ce0df85ba814f06fc05341d383f601920dbc1f700c906862d6806482ef05dc032417383e601920a1c1bf0601026e04d8064813b0274032412b836e019206bcefb000e02ec0d0400781ae3bec00383051df6499c1bb8247025626044958077014104ae933837702aa01344da812b01423fd40e9412b848e24aa06bcefb000e035c18281551df60c140b784b71d5a050c5528a7b240a1974543812b062228dc3694143809a26d44c7865d240a19344cd40d79df60c141bb800702de035c552804d1369035e0aa814319a23f4c909830901ae05cc78e41439fea050a185c015060b3bec1bc42ef80aa484a176c04d0db10b965c481c303822d8a16ec1d919550b6e0e181d91c0908be72981d51b41083e1078d4f03aa3452007c00f045d0b5600784de857b003c85040cd801e033207fc00f01fd01d600780748577003c225407d801e01f2028c00f00a105ae007816a8573003c22e41dd801e0772155c00f0e410a8e00787da851f003c7804281801e2162120c00f0c5d08660078fc48363003c1b841a7801e2d3a0c2c00f142d05d60078f92823b003c8a04113801e1a72037c00f00dd040e0078f0881db003c22740e1801e142a011c00f0045033e81e8c2280b3040c02c81a7035230a202cc1b11b3d00c6076803108e60162018c11300623bec18081ed0056061202cc00f022614ac076802b001a18d402c858702ea142a02cc0311df60c040f68b3b0dbe3bec07681130c6a14ac018830103da00ac8b985b30b160864895849f01c2108401582e3016e049400181ed052a00ac865800b00b20a8c06740e1800609043468281143e44f427380e1218e047468242419e72049210cc11301da108421a9176822700c477d830103da1baa076c0311df60c040f6802b0dd60a54295920080633bec18081ed005603b401884810226194c274813985960502018c0ed04823bec18081ed00560864147803102710a3e0158653208613a210ccefb060207b4076802b04821a3432984e90596079c10c8425031e2bd210cc1ed00561a34329827e81db003c1478473048200ac006868701da00c434682191e010a3e77d830103da00ac8b5916f04ff21742744241a2d60902131cd8d040636f2120c02b10ba3bec18081ed0481086601582f9043247e2120c02b09d242448fc867f086e1a2a103cd4b040e3462118cc6704620904132826310ba09fc14742a38316340a147c85d0496336c66f800b04c60604665428b98c6319c35c823105460994388427f838a3112137c26f04fe385c12f8e4284ff09bc13282511c5909be6848ce904a633ca12ac437097509065918b248393000c32041699bde39140e78c92829707246cf41458b5e0192006cefb028a09bc006414582d2059c170814b028a01348ff882c8297052c0b3816915f607d618191168297013441340b99a32351412e8d74803f0134411400d81723bec120814d1fea000c0b1801f001a05a4085814b04a9061e69f8ca481733bec05c415183ea2bc4032414b8a0e13d432b8f110ca9051677d8240814325c40268efb1491022e27685e080db003c0b3902e804337bc0e38e44803b0cbc00bc0171df6291a00bc04d12dd003e00b87e51df6003c036889c801f3bec00782ab0042005400e8f42801f0514007406d809a20aa007cefb0042052c28084fb09e616cc007808b0aea01b443e889d106a2242036c04d09e6003c04585010b662084415859d00d9022e00b814b030e0542036c021029613ec2798575102a39f2007cefb0042005c0a58d9d0556003c026882b003b206413c400f9df609fc007801d014213cc28085b3113a22447f0881080433bec03640178516022c0268505029613cc147864f09f6005c41280210aea205473f40218516052c010815107fa4aa2045c08b051e3bec44e408b9df6022c0a5929911290a2e010814582a2028e2019252811713cc04580210296054477d80a3232640d2051c14b112a221443e836b1121022e0458505029613cc147864f066639c477d8ade811705440108403079a028c19984f322a240d484e85fb1ced008677d82bb05720134147882b011601340a280170576008423583cd07ae2da42634145851605442eb828f029616fc045804d0576008428284f30c9e0ccc00b882f1ce23d2c18781448117052c0458227118d022e0a5808b100208dc428406d82962094026889480430a3c25084a51169005e147814b001e008400e801710562094311806c85773bec155428f9df60a3c94a82aa851f005440881510982089413f414b9df60a3c0a5828b809a089c410414b82960a2a15cc0151021052e0a5920502a10a3e0a5808b9cbe022a142c30500c9) (ReplayFast.packedGroup 6 0x33d469c8a450426292a00ec2a3003a0a5a151c28b1df608aa14dc28b04550a5e1458efb12110a2e026821f12810a06251891880eb3bec03a404b8ada012a131d23302e5016e0b2805a84bb318c0db425b852e003212ac00d0501093e2b7805c82e728cc0b94241814a0c3c3308128814b1ea4026824f014a0b1446d8f4f039347fc47440a5809a1ea43f3824f08f2000c83980a511d212dc0e486330c760902052c7a90636494c204832b009a100c470824f00061a4c12a88db066223cc052833b1c76393c18e87b684ab000c17382af1c69093e3d4804d11ce11ec7a78d111fa6053447484b50612079c47941c988f2000c0e486c10e721a6c10c42418432044c36241d398d2074a109c47b029a082e7e9830903cd080e7a081e683f729d4026898883e32e240e181c7176905b60b68a7c80ef093403b41ed92f201dc53f41e78e461ff478e41dd802a250a02dc08100b6008a0d1c983002a2a6a0d0cc87038e32ba0cacc6103b635c20c5c0db0515062648d801511b9061635f84b90729056e77d8017051a00544c140539c6e0a6c00b402580a60092078d189073e0492057c12b004502662548d4a8113082c0ff8cb880bf47fc4a9403189021a12008c011059600ac008809103ce2bd2017c11b0681004602f802f03e207b401881fb03420044044809903ce098a04cc02b001a005c2fd85fd0a960a8c2f38c6f1cf643b41d18dad22aa425c50e4089802200bc01881ed03e2164404485fd18de36b41d18db2811300440f381ed04c5017e00881e703da35fc0fe8d8c8023017c017811100220bda02fc1ed002200ce27480168023017c019802f006216440088515028a17a40f381f10056022404c85372036152c337855f0f361c4c8698c810406327a04cc18b00bd022602f802b00620514044866f2036062a044c03302b61c6c3a2805f0062004428a85e90abe14dc0c5405f805600c40c280110aa6017c153802b0062051402f8efb0ca6068430a8185005e16440f880170132463c015800d05c602dc03a820c80bf00c40a2802f0056061407882f903ce000c12a811115ea117c0f382cf093a1cfc04483c7015e4222019c1a3002300cc008805f002e062412e8e7e831300cc0088e2a830b051400681dd079d017e02f803281e31a0c219865280bf0be418b818900be00c40d08145005603c48fc83210ca103c627c818a802300c4015800d0a8a0904212802f03da005c00884e902324602008c031028a1514300802f03e200ac00680170b2202643408653241e0444876818d086e1c3c89f80110309026610983cd1c5100ce017803103ce07c400b8033013217ec0788591032a084e109824f191a0e8c71242139c760e8c649419580561a0477d82c881e30f4400b4099806600bc0f880170132370c63a825d1bba16441d18dd2813300cc01780310342079c00b8099074607f46f3825d078902660f88cac806700cc01886011bb200c42fd860103ce39e41098e028067377c01881e703fa082470085fd1c0d00be1858f1904b600ac018814501e247e427c830b0cde07ec2f481e703da07c400b8efb021a1a041dd802f041a02ec0198d8d040636f426085e6805f335c6708c4d1a0e01fc01781950fae336438c90ed0dfe2fec0628098877700ac17180b6821b0a5400b40f1861603c412d82f9006206840fd802b001a000c31a82410ad205ac1dd810d0a920d6c209860a861707b477d801700560b2414a42eb816e083212dc1ed0273061c00b40318062000c77d8139029202f4026830b002a08a448d403183ce00ac1718efb05c2017405b80bd03da0f6400b81870a5602ec171802b016e0f9c01881e703e20f9434090c904b600cc68385ef1a19096e1758db6806700cc12d8deb191a38ac03f905d0fad0f9e00b86b9030d0f866db8d0704da39fa1ecc031023204440f383d905f20f8439f43e58d7200ac8b743e19a82057c0fe8d2e87b300c4088824707b20bde0f682f687b345ac8bc43d187a2411412e8deb042637121e8ce3104ba3a12018c017048e00c21e7c61321210f361278e3e853b0a746b943cb830e02e608880b8878b37f421c8e0885ef02e400b4187830e365c17b8e3286ab39946d5826d19f90d0e00b8341964e346217bc26d19d9085e0268216852337946bf825d1b8905b60268990802f00ac0018017002a3bec0b6422b802a259a0b6c16d0056259a0b6c02b02da089c050416d85ee00ac0268973052225d425280031e3205b4349822b12d211a41f48550845700ac17b804d12e608ac239800d0ae60d0c4b587cf0e960d541a083ba86870bdc015804d12e60a444ba80031e3214440b6429185ee00ac0268973001a0a4411542f783ea00ac026834312e908ae00a802b00060f14231822b1df6091c4b389751e3249cc0b6422b802a0f1411582f708c600ac001896712ea3c547e6816c84570054015822b12810f1600a802b12d90bde01582fd12cd0bd617b804d05e90efe0a48126877b075c58f416b890205aa1ddc28f06410ee60268015153908c66468c4d04be32c206bd1d503e5017677d82ed1302017406b41bf837e08c2032c1bf2155003e0078064876f06fc7be43b5837e1042034c1bf00d10c4e0df8312813f06fc04f41dd83ba01921d7cbc700c90eae0df873087372e740324399973601921cbc1bf1dc10e560df8b368727)))) (q (q (q (ReplayFast.packedGroup 6 0xe9c0d9826504a23b2471141b3802e07ac033801104de06cc71c83a506ba312a0d9c02b002e097c7648e1480cf06cc623404f802e000c00a804f00cd028600e80a083431a240d0817983b6075c0e28e591c1e005c1b78e8302f2011c16880c282f3076c0eb8e59005605e20d0c689034232bc0ec8c9b06de005c94782d1046106ce0d98c8b04a232420d9c26504be32220c4cefb028505f606380be80e301c4475417b93c601344a541778b26003c147844482a3058c0b38150813f115c1db809f0249049e11781d903a236c2082c51d0da501b60368f4f031101b60be892311ba05ec47984ad0312000c00a87f5124201dc4848213123e11e40bb921324a63f4c12282c509a6344409383d706120bbc08284951ffe0af403682df0fba245c13d83910ec22bcc1af417da49206220bdc5d9031105de0a68188827b010c1944135881247d208ec2af05620acc4f3410183ba278a07ecc111b6d031e11881cf1d06030e717825f1a1502fe6f58ce104be384a057c0711245025e001859e80f70a0c0eb807a80e301c400a80971df6237204bc04d002e07d40e4407180061b2c08088e28083164c302402da38e24841148aa2800b09a40168097015e01c4002827b052600ac24c817d03c20b7a016c0af00560014143827b00e202fc04b80c31df600b40f090fa805b00b41918041175d00b62cc89e9035a06ac0638b1317922bdc1bf802c818f0e841d38b15162e0dfc57340c3973e2f8c5c481e1074e2c3a05fc499015e001413d802b00e20a4c248829b0d8d025e057800504f600ac24c82df015e01c4002827b050e078c5d28b9524b6116422990f321d60e22038c071000a02bc015817b03662c440ec8b1880e302bc015845908a6025c0f891f700e203746608388812f05ec0024041874e2c42002c0af008209f4015849905be025c057800500820a242998171161e03f405f8b1906d6078a05fcb13017e0e8458a40bf9df60c8c1bf8b170be606b41bd8943081200544f14097815e01041448ea680b718046b64041812e05c4057802b008243ec1388ea68083010404b81711712058c89382a28083025c0b88b89008602bc0158163093211642488453017e2ebc0e18efb03de05dc3638bcb0d5a010408e8201165e449c1c2842708b2114c893805b07122bdc5be82a7027902fe04b80af005604d406380bf00e2037c5a9407182c6109c22c8453070a0e0c19a8070817f02bc01581630842116422988f3017e0e145d8912701862caa05fc42111e605c410e8b89015e00ac0b1842108b2114c77d81ef02ee02fc10082a71656449c1c44135812e05c45c48043015e00ac0b184990922070c77d81ef02ee0104363827708561ab408e8135224e138a09ac42708b2114c1c4838515d60a9c09a80c11642016c59c813d833240fc4f441358bf2248411c8934823b109c22c845300e20e1406f822a8083025c057802b02c6126424881ef03c205dc3638041224e2e241008b3280e301c408e40419df6108422c845307120e1415380bf11e6037c020804d16ae1ab454a40bf817e08dc11d8a90817f278411e89f8812f02bc015816308b2114c04b8389070a02fc0028135236e18046b692a7163504d621084911df612643638b1902fa26a40268a94817f04f40574097815e04d404b80bf027b04f40028b1c817f108401587c501fa14bc01e8499000a0c8c5878271017e0a6e0f182de812f02bc09a8efb00561264210804d05ee04f414d809703c6278416f8271000a2c3c0d68197162e43a458540fd805603f214dc0af0056124424c86c2826b02bc0158499084212443638efb026a013417b829b02fa2a5409ec00502790a6e58c8bb502622d1a09ac0af0056126424886c7084204d44d48be702fb05f41d38bcf0d5a2eba0becb110d5a2c7209ecb0508562c4a04bc421009a025c54a82f1162102be173803d02f2058c0be82e7007a02bc0ef8499092e109421380730046023414d813d08c102be173803d22ea05f4173803d02c6109c0fc8073015d0bde5a58b1d02622ee214dc01105350b9e17b8efb05cd0bde229845906b20e22173d04f1d4e0b9c17b81e305f10c2e11182a085f31264212842704960b7a17bc45308b20e24173817d03f21094294800f0ada0b22173c45308b20e24827817d002e0d640088ea7239e30d417382f7074e2c1458e825f16190bde5a38be504be2e52173cbcf1686097c5c842a78bfe15ac66a429b960e2d5c1d38b5482fb459c77d804308b2114c785845908a648c41c180dd250e47dc5c48163224e41240f591950932124436382a302fa007414d826b09c50a6e1008b2a82fb010c210845b08a605f414d42a384022cc214dca690532296a141c07b03a22c22115cb55166a10ac5ad417b8a5e011c05f40b582f205ec00580b480130eac00491ee803b3bec00e403f919215cc1ff847d1e5e00fc69b834e803b007406cc28b0456291a00ec2830516007406c8a42803b0a0c3a7801d015a0a2c4b38a410f9a1da43b0926f07aa1764522428385160a6c5238f4f051600741518a43149629341418a4f0d1e0a2c1518a43003a292c5268283149e02ec00b9239099a3d6c78b42a385160a6c52384d1149e100c7a78c73149629341098a44852f175c028401d9df60a2c00e8a4f12ce0a5c00a877b148d007677d829705160a8c523801d149a) (ReplayFast.packedGroup 6 0x3c5c086845700ce0492010c02f00be043c0108081027d0086017805f1d0e00bc02f810f00a6008401c806f002e00ac04d825501de026202fc017004201bc14a805f00de00a46f782cb03fe38da02fc017004201bc14a802900be3634165874280bf005c130802919c200840378295059607fc67e4053804200bc02980db00bd014e943802e804300bc0378029005607ac8248021005e07ac0159231005202c402981c71c1502c600b802f03d600ac824838f016209941298efb1a1638bc0a182d30309014e00b802f03d600ac824838f01620994129834509de13b477d8029001a071c2f98ce11bd6050c16981cf243205d402e402f80de00bc01580b9007a458c65880b500a502e6017806f1926005c6378261189a02d60878c60816300a470981c71d05027e01486b50eb6217a02fc029006f35040e08d18805f01bc02f8017005e07c414a402f813e091c04f802f0026185c01586510a6200dc0088e45074e38ea01bcefb002e00dc10b82bf02b500be02f80170162045401740b180be005c375810f040d027e047805f0052108a02fc0b1016a00ac764808f0236027c02f40b1811e00f405880b5021e00ac8b18011002e3a0c68582650236017a05ac02b011e00f405880111d9203da058c02b0302068204fc03d0056458c08783a7002e39c41328d0080bf00a40158def038a00440db803d02fe13b40fe90ed1b99014e00b87931899013e1828015130100a602f824700563bec00980290ca611d480d804f165a0b24015805f1df600a416680130ca6108416881df002e014c08e818f040a3732027c02b00be3bec01482cd0026194c23a842103be000c7f18e9f00de0694027817a80df3bec033c02b00260b2202fc05f1df60d2c02f836f0d123bec01480670056004c83c81e480cf10840c486bb00d1017e77d80298056017c0ef8067060200a40a1406780be077c015800902f2017c168801702e208c202fc2d1002e017c0c340558b260332023c94712a208cc4a94041808207e201dc1d7195900960eb8ca080273bec78c8071016a00ec1638047090200ac00682d500aa00ec009867b1e2e0b1c0a181150222004c8c48681002202ec01582e324ca4984260848f059a019c2f180b7049e36f46f18c3d1d0230540124067842a097202ac0130d7218f4240802b048e0d2404f872f06061a2201dc055016201bc0338013005600ec00881b680df015424083bf24c213040ab406780aa3bec0098481002e00ac1a481430c7a1aec35c806700de0e54364406f805600340f280690376109c174806f0249019e02a806701630b3493240679df600ac009834902861ae412e40559df6011e78c80708033015409f40139df600640098047002e017e05c84e88033004c02381388027011c00c848100560b2c93880670d0e00c494886670026063406192650162005c015800305c600d405b80bf0202017c09140bf802e02fc1f040c380ce1204343845500320b2c1688047028600440a0814702360e241c58f59036d02fe07e819d04da06a45fd40b585964992033c2d105962be2023c0670176011c165927100e30b8c01582ea80cf011c165927124ca01c2023c0190286077c0158ec9022e0044023806701f61a1c0188111022a199c332805d045201c407189c5017e030c05a8caf0be632b2061ce0f0be6382a05fce6d0be639a205ac3a7015307f46f040678032050c0ef802b1d92045c0088017017e08c403380a9199a0e9c38f8d01036a3892054c0c3002d019e0088e83074e39c2023c019028600ac76481170022120400681a7008e03ec03380a905aa01c2054c0170462031407b811b184e30fc12f8bfa808f00640a1801108aa00ac0188687001a12040d38ec9022e005c02382310152046c07b40a98032050c240802b001a069c343803108aa011c76480110c1a045c001929d013e01c4209909b0151027e015800d05a9011e0a180110c0a00ac08b918b008e044408a84ef246e02d404f8070816b183400180bb0826426c338409fa32e057200cc02b0032091c05a83b5022e005c015832723be05f200cc09f0032031c17e824724ca08b2063c01705960f2a04fc09f005600342408739048e2194063821905fe09241688423250e0e540b540c7805600344328247018e4a1c1ca839302d5031e1238689013f005c0158117048e0c9c05a91df018e0ed405f4019890200ac00b92230d0e198c00c80fb04fd006600b802b227a04949188ccf05a2092c123818b0032027c0df81c883e3043c04c41dd83ae2fca0e8cb0703ae2d4a0e7c27b23c103c60fe8d3a80cb00ac03240af808e0972014c02906261cba01dc48101e100ce1238032806f005c0018217020100ce77d8033002e00dc27482cb05a200ac17180b7028e06cc6f78e370fb208446e64037815e00ac2928eef242e194c74f8651086610a459480af1df6005c0158361023a063c01b815906ea00ea01bcd9f006e38ea019c02b00663a7c78b4033815e1a94019810d805603bc1658f5b0db502be00b86eb0a4a0044015810d1d821aec19f407180e2013405741c98dfa1cea0d9c2af0566260a0adc0031536056c1c0406783d6004400b806704de06cc0e483a719de0e941ae8cf08393005c008826f03d6019c01581c904a60e9c7648ce683930e941d38c4b06ba33fa0d9c01703d6019c008826f0056)) (q (ReplayFast.packedGroup 6 0xc64275836d1d1613fc1d7406b9e1e01ac924842f1df601b403ac221000d015618c810b1d2e1a3c02a80b3011501ae77d8f0f008e3c64035806d0f423bec00a87870efe260c2619005020101ae5de8047238a1e1c003877f2009014677d830b000d011e023805100ea01341338994808f3bec04f805100ea01344c789950132011c2688f19132601ac0b6409f9df6027c195823d00e9027e0288075009a3c3c4ca409980ea1924023405180ea0134028898f012f088c003405180ea011c04b8cd1080609040284097829a011c03acefb10f6027c2618347065601d404b80f914fa24ac04c40f99df6025c53f807515020c441a3832b013e055423d897910f606f40f38a4114ee12d415c409983da290204bcf4f013d01d6924809e80e3101c0a281410c11011e0238f0f009a01c2023c04d008e01c611288de808f13040238051106601344ca40479df6011c53c406b80d601340388995114a2632038c04d131a01c44c5846b102619bc02891c504f20a343c3861d05161dfc084886305823af42a9829f01320c6403a8f31028e0f6c209811b0766064c0034071809a0aa44c6406b809a17644c59249029a11ec026820b1329014677d81fa800f3bec028804d00d6254c187800702f6025c4a7813b08d63ec43e1822712a23cf403882a0812f3bec028804d00d6254c003817b046a025c4a88f7123fe1f8c1458f5d12560b5c90340979df60144026806b12a6001c0bd809706f628643f18f5d0501025e77d8051009a01ac4a9800702f608d4432894909463a4c41987830f0a251c79387610aca00fc799894509120fa4574833b0c3a0ea42cc801280e3187410d83ae80d73bec028804d1e1e0832028cefb0202001e77d8007009a01447a789e880a33bec003804d029a01c44ee806b0886014436584c300ee27447fa89e1026e0cec10989e709a6484c7e08ca080e33bec003804d00e2279423d80511f7e10244f4809713ce05342de820313c1025e77d8007009a01c43a789e480e33bec003804d00d608a4478406b865e3bec003804d13d20144035807102aa3b3477d804d13c227a410989e680e33bec003804d13d2338c035cefb00a2001c026840b080a103c4ee89df025e0dea028c14d1df6001c0268f3113d5001e0ae84b7000e3e1c46b40079df6001c4a98f19129e0144035400782ba025c1398efb000e01ae4a1823d06f5001e77d815d096e025c3bb89450d96250c261807111ae001c20283eb07a6253c2be806b1ce5025e77d86cb02ba12dc4a184c3128e025c03888d7000e3ea43cc8944812f3bec05d820c80a33bec0ae8fbf128a08d415a8097021e014414b861d01f225220aecefb2492254c4a8894302ba253c7a387e10eda059c261839d128a058490984db01561f344a3415d9df6250c924815d02bd059e77d837b044e250a0afcefb06f625444a182b72492254c349830d0e460b0c4a48945096a3ea414c415d844a01c2077c60101dd031677d83b91309027e77d809e809f3bec0274087810e063205cc0c5017103be077805906ca02da068cefb21f102a61de80d080ab2e8418c80550131014e037815d0152014a0aec1d922fd056e66081a0825b39ac0e54003800604b20abc00303a10106001804082a3000c0a8407b800601ea01fc003007d054e00182de8297000c2e041278006049a0a1c0030649050600182ba8273000c519412380060e6a08fc003073104760018afa8233000c1314117800607e2088c0030999043e00181b0821b000c0e9410b80060b6207ec0031b0d03ee001817281ef000c64b40f380063252077c0031c9d038600186c481a3000c5dd40cd80062fc2063c0031a41030e0018c04817f000c6f840b98006326a05bc0031ca902d60018e568163000c65e40af83ae076c01740a983aa00ba052c0031aa5027e53c801512f1026e02680151509000600180008133000c6bc40898f4e0bd2040c0030d021b0200fc01f112501c602680a512a501be0018b5e80cf0194033836503863092033c1c31bfd01960e18e0280bf3bec0364059800630c2029c0031b51011e026898c807309c4048403399820782017c0031cb100ae0018da28053000c21282e502ce1634070402780062bca010c0031a99005e00182748027000c3604011841e000e00180f31df600bc010814900ce047a001c01300be00e477d80170366014c0378011005e000c014802717ce391408c926102be02a2014cefb002e06cc0178021160630a408c926102be07f460e400380be00e477d8017036601bc123802f005200ac0068003171237bc08c807524ca49840af82cf1b8208241e48e10804f00e400b8247002200bc05d802b001a08040138033023201d4932926100ca194c165842702be07f463c81eb052100ce77d8017036632ec0198c92804f01fc01383c3199900ce01780b30072004477d802105c607ac069803300b2011c306837a80df00bc0a48cc880cb00a40158487015e042a02fc02b05c602dc029cf0f005d00e601781491df6014c01c801700560b8c7988013016e06cc0338029005605a46498def067a052a029cefb0286014c35c801700be019c375405f80560c9a029c1a10073019404f8efb02a63bec0a186b9005641240178029002e0f9c16583550072034404440399df6050c01590490d720d0a017cefb00e21a94010802905c2) (ReplayFast.packedGroup 6 0x58c029400d801a0e5a00dc0170022007406f80db004a15e489280450a5a355c3738357003611c400680b1072d0096008801d01b6000406f81c3070e011c00b8025004e00bc1b2903d1c0100be81e8dfc804f036c00081c3019d009606d80010386037c1c38047004a0d8c1b4903d183d009606d80df207a308200ec01d001a01ea00ec0170a5e0dac00e8017027200942068d6c804b016400b401d808e005c297831306d61c1c0008027004a0d9c00e4027807602d200ec1d717e9004600e81cb003a00bc0b88010803b00bc00e80268063010c0294027804e39ac017c00d2512055c034402d801a02a40348138803b020c1d5401780da003601784b900a614d400e8031001a005c023804106c600b2020c0af05ba03da00bc01d00a612e429a802f0062010400b8493096e00340ca80d507ae3d9c059860d00a901061eb8001070e011c0208171010a0b6a020c001005a0d940ec81dc805b02bc016403180a6056c017c053006200ae0c88138803b0074057801d011e00bc015852f06d500be00e81d70001007600e8041016e00bc0324041a50e037c069813e805f40f4017812702e2455a00ec01d034100b664e81d901e5007600b84b9195204e4015805b0a6a35b42978cad19421034023836706d62fd200bc21d00bd0036029800d02e21adc00b400d80a639ac009400b8016013400680c4801f08a402f400d801a025c088400d801e003408d800b0146043c0268d3900be0f7c04980ad22d21da43b88761183649bc19c801d0bb2043200ec84d0269003e006811b001601340078073003a017401680a3021e007c32e840f0722028c23d81551fa604fc0688309015648441a88353008e01e407d8ea2805b017c005804d001e01cc006801d00ba028c087811b003e19747e98309025100762f4802d001a17a4005804d001e01cc08d85c3029e48148ec400f802a002a006c00b24920134062400b81160102004c00b00120074037863f001a029c08f400b8012003c040860d00de002c00e863d088e375406e804720120252007c06f00120074038800b0c7e003c08f407180de002c004801d0c7e047c8ca8007010641bc0cf406f8012007431f8053071e0682004c01d0c7e05140378053001204e2037c145006339ac037401d802605140298e6b0272004c2d285ab02c60a3c03e8030801f05440388f19002618cc31d81b902e2003c1558acb0c0a037486c801c814f051400986330c76002c0dc812b02e2003c155906f003a152c30240959882303a042c36906c630cc0e68c1e80b303941b881388007030c0d78020800302540668001008a15e4296912508e2006c0538085017e000c02c835706e602c44ad80b8817f07dc196811312b5016604a80cd0002000c6ab8cc100dd000e04a80cd000215e420680588003035c001800081670fbc1ee80b3009a2662001c0d7019a07dc06b80cd065a03bc1e980cd01ae030400180bf1f524682077c0ef017e035c02a80cd012a037c20581f71e220cb4023801f2342155c81e80fc81df025473580cc81af02fc066809501de011c20680d700a502fe9438094805f00bc09381c702e202fa06bccc10005033604a805302e2005a04ac0950341030625b800081731c140f940b1892a162408980d6812b04e404a8d6d0055025605880950172103402380531d7a03ba05cc0e50666182a058c5230b1a02541b880e50c021d4204ac05f01720254066405980be016402980c1027a02c2025c0a10476012a092c0c318022ffc6048c0d181616142f98088809708f402540e381c619c402f4037825a00da07dc5bd229903be077814a80070e1c001804680f703ec03d806880bf022c02f408984b2145c35680890b45015602a805c823b268402680bc81373bec04d40d99df60362016cefb0059046e77d841482233bec1bb410f9df60df2086cefb204d042e77d82fa82133bec09941079df6278a081cefb1111040677d8a8281f33bec52140e19df62a1a05ecefb151902ce77d8a84813f3bec54b40739df62a72025cefb13a1010677d8984807f3bec4c040358086029a00ec781000d002e01a8145050a0034009801d0166002c040814300960104081401d828a0a1400680130c7618cc1cf825d003a00fc039834d013e046c09f401d828a004c142839f0039002e0a280130c760a14059867b010203840bf800b1dbe02f408e40e1828a02cc04080130cf6097405ec649028a0cfc24880130c7618cc0078481050a003422f817706b60e32059c481028a004c31e828520e6001c0929189105206340ac4035828a004c31d8285001a04348c4817f001605aa00ec145002618f41428035170a12040a280130c7618cc142801d016641cc00740b38026046c76f8182813f041c00740999df6261c00a8a9e803f007c045c21f000d007e77d8099123e027c045801f0346102c207804700d605bc554911f200e1db43f08a18803f3bec00f8099123e02cc25b814f09b102ce77d81a2803f3bec0d18efb0702026448f801f016601e418a80ff059102ce77d809f0116011c0358f4d1551027e77d8099123e48140d140999df61322045cefb133a0134544406d8d3e0382035c08b00da01340358f0f044a23a2045cf0f01320c64085808a81333bec036804d017901b677d80991e1e01b204cc3c100d602ec92480c5011608a4027408b8222))) (q (q (ReplayFast.packedGroup 5 0x74008801b0006008487880e28043010c0f0921f024a06bc6b28d691a8600a469d401f801206540418034803b006c0088023003e39d4010801d004e066c0128d288053161404440279aca009635680130015008e00f8e75004200f400e8e6b0a5e45d48c5836b049a039c0f18023033603c2011cd1d18a2346c30780eb00fe04c412187330e5a1bfc39e9221046e0bca008c01b04e200e400f8e75007a00848ba8010804334b40cd8d688023006c1388011012209c476480211aca316c1d38d588043066c6288d23074e34a2008c01b04e2010c0bf84ed0022008400fc01f035e0182010c4f109da021a00fcd2703323022008c01b022a43b4073801d04d6012c0508011009217d42fb8d64803b031c0cd80208037006c0d681e90336347a00dcd490356065c60490eb1a4d005e0b281ef01c6015c01e811902a6126c0468245004500061768000802b03a402f401181ba017a007c09d00bd00360a4805e801300dc94440058a52462a000c03f000a0024000839d00d50006002800908f60534258800f07621ea4909907f00be013404980011fea027c008800d0ed100461ef8f05001602b480189bd008e0d442048701162a007c22f86232046329a006c3df01260e443b08e9d075a0ce42cc833b008e102418f400180020034476844080130054002800f009a040c00d82a5062200443ef877f000e088402f801d003e00244958016803b19bc802804701fe048200dcf0f003900462e69282800b0014026804f000a492402e400f800a013400780470036038400883fd24a5006e00d8010803b01d402f401b801e0e74023400f800a003c00d801d00ba028c08e401d86c201aa00dc00f06c201340358098801f003c008c0110135005e005807701b1004602684c100be00541108106801f0014365805d009a028c007805f1a72055467a801f139e0404109800a801f013400286cb00ba028c04980bb06c20534909907f1fea040409b8c5680031a44349800b00020c1a006c3df22d100160078005215e0014902814f008e01ac006801f1e2200442ad80068023002c026810b00220474330831107d616740824011847e002c1f18c5e801b01ac0238005240a013432f855708da00343dd8faf000a4814023806b009a00342ab846d0cbe1eec33b82b3055a1d5c12d801107c63eac03183148023481407c847b01d9003608587671e4e286480380bc800b00542f4810880030004943802c8003005c000802b00a5000600b80050af2011c00880db01be40f40338000800b005c00d80050ada15ac19b4005802e006c2918005003a0032002c00500510036018800c803b005c00d85230226) (ReplayFast.packedGroup 3 0x400580090022000c2f4801700322ffc8ee80c317fa006c0cb8e6b1682300c605828904e230340148c00803300448ed8003003217ec005829c8033000c91885e9001600240528d411ae2004c73a82711aea00a46a240178016000c3008117181e0064368400b8016005c607401b97de00540648c06802f00440cc8d2e8017002c00891da8017002c009c0110ec5002e01e8003243e095c009800b014a35c43568d748023000c87480030a8a271400180e301ea00cc39f400184460002001cafd002200740018e6b0a5e005c004837906d6038a00bc1e321e2005a001c01d000643dc4594003800643ac00e4003803e)) (q (ReplayFast.packedGroup 2 0x4c0028199018e346c69280cb002a003c7358b41243e34a41388d2d0bea00a468e4005800600048dd8013000a00440cc80c7197e005c69486011cd631440988050802f004400180012376004c0028cbf0016031c00485990246045c126828904e21ec46968d1d1a46145c356842b0c1e18c43d98f688003) (ReplayFast.packedGroup 0 0x75000e003400180110016002400080632376))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26596 : (runProg 6 (evenMask 217) (s26596,get4 s26596 0) p26596).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1.H4 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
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
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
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
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4441 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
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
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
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
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h24 h27 h38 h64 h76 h78 h79 h84 h87 h93 h102 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u88 := (R u24 Z1201 24)
  have u91 := (R u27 Z1360 27)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u107 (R u79 Z2421 79) 107) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u75 := (R u107 (R u79 (R u76 Z545 76) 79) 107)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s26596 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4040,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u24 (R u23 Z1151 23) 24),(R Z5409 u84 84),(R u24 (R u23 Z1151 23) 24),(R u24 (R u23 Z1151 23) 24)⟩,⟨Z2082,(R Z6768 u16 16),Z2082,Z2082⟩,⟨Z2878,Z7618,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z221 65),Z4564,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1344,Z5760,Z1344,Z1344⟩,⟨(R u107 (R u76 Z2278 76) 107),Z6964,(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,⟨Z3093,(R (R Z7850 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨(R u76 Z489 76),Z4804,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1552 93),Z6022,(R u93 Z1552 93),(R u93 Z1552 93)⟩,⟨(R u113 Z2516 113),(R (R Z7277 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3399⟩,⟨⟨Z934,(R Z5153 u78 78),Z934,Z934⟩,⟨Z1883,Z6386,Z1883,Z1883⟩,⟨Z2681,Z7412,Z2681,Z2681⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4176 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 (R u23 Z1207 23) 24),Z5470,(R u24 (R u23 Z1207 23) 24),(R u24 (R u23 Z1207 23) 24)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6812,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2953,(R (R Z7711 u64 64) u128 128),Z2953,Z2953⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4588,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R u27 Z1362 27),Z5783,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u45 Z2330 45),(R (R Z7021 u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u76 (R Z613 u75 75) 76),Z4866,(R u76 (R Z613 u75 75) 76),(R u76 (R Z613 u75 75) 76)⟩,⟨(R u24 Z1630 24),Z6102,(R u24 Z1630 24),(R u24 Z1630 24)⟩,⟨(R u49 Z2532 49),(R Z7311 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3522⟩,⟨⟨(R u24 Z1001 24),(R Z5177 u78 78),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u38 Z1955 38),Z6546,(R u38 Z1955 38),(R u38 Z1955 38)⟩,⟨(R u38 Z2754 38),Z7455,(R u38 Z2754 38),(R u38 Z2754 38)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4276 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1254,Z5608,Z1254,Z1254⟩,⟨Z2205,(R Z6885 u16 16),Z2205,Z2205⟩,⟨Z2986,(R (R Z7762 u64 64) u128 128),Z2986,Z2986⟩⟩,⟨⟨(R u24 Z359 24),Z4700,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1431,Z5846,Z1431,Z1431⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7175 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R Z3206 u128 128)⟩,⟨⟨(R (R u79 (R (R Z773 u75 75) u77 77) 79) u111 111),(R (R Z5075 u78 78) u84 84),(R (R u79 (R (R Z773 u75 75) u77 77) 79) u111 111),(R (R u79 (R (R Z773 u75 75) u77 77) 79) u111 111)⟩,⟨Z1771,Z6202,Z1771,Z1771⟩,⟨(R u113 Z2603 113),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3602⟩,⟨⟨(R u24 Z1096 24),(R Z5318 u84 84),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z2029,Z6618,Z2029,Z2029⟩,⟨Z2795,(R (R Z7500 u64 64) u128 128),Z2795,Z2795⟩,Z3861⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4362,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨Z1321,Z5643,Z1321,Z1321⟩,⟨Z2242,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2242,Z2242⟩,⟨(R u43 (R u27 Z3018 27) 43),Z7806,(R u43 (R u27 Z3018 27) 43),(R u43 (R u27 Z3018 27) 43)⟩⟩,⟨⟨Z397,(R Z4761 u78 78),Z397,Z397⟩,⟨(R u93 (R Z1518 u77 77) 93),Z5870,(R u93 (R Z1518 u77 77) 93),(R u93 (R Z1518 u77 77) 93)⟩,⟨(R u49 Z2492 49),(R (R Z7226 u64 64) u128 128),(R u49 Z2492 49),(R u49 Z2492 49)⟩,(R Z3263 u111 111)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5099 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1837,Z6310,Z1837,Z1837⟩,⟨Z2651,(R Z7384 u16 16),Z2651,Z2651⟩,Z3672⟩,⟨⟨Z1127,(R Z5376 u84 84),Z1127,Z1127⟩,⟨Z2054,(R (R Z6686 u64 64) u128 128),Z2054,Z2054⟩,⟨(R Z2836 u87 87),(R (R Z7563 u64 64) u128 128),(R Z2836 u87 87),(R Z2836 u87 87)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4130 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 (R u23 Z1155 23) 24),(R Z5413 u84 84),(R u24 (R u23 Z1155 23) 24),(R u24 (R u23 Z1155 23) 24)⟩,⟨Z2092,(R Z6774 u16 16),Z2092,Z2092⟩,⟨(R (R Z2890 u88 88) u128 128),Z7625,(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨(R u65 Z233 65),Z4570,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1348,Z5771,Z1348,Z1348⟩,⟨(R u45 Z2309 45),Z6982,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R Z3101 u128 128)⟩,⟨⟨(R u76 Z501 76),Z4828,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1572,Z6042,Z1572,Z1572⟩,⟨(R u113 Z2520 113),Z7288,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3452⟩,⟨⟨(R (R (R Z983 u84 84) u87 87) u91 91),(R Z5158 u78 78),(R (R (R Z983 u84 84) u87 87) u91 91),(R (R (R Z983 u84 84) u87 87) u91 91)⟩,⟨Z1887,(R (R Z6446 u64 64) u128 128),Z1887,Z1887⟩,⟨(R u113 Z2712 113),Z7419,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4183 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 (R u23 Z1211 23) 24),Z5477,(R u24 (R u23 Z1211 23) 24),(R u24 (R u23 Z1211 23) 24)⟩,⟨Z2155,(R (R Z6847 u64 64) u128 128),Z2155,Z2155⟩,⟨Z2962,(R (R Z7722 u64 64) u128 128),Z2962,Z2962⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z4614,(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨(R u27 Z1383 27),Z5787,(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨(R u45 (R u38 Z2334 38) 45),(R (R Z7026 u64 64) u128 128),(R u45 (R u38 Z2334 38) 45),(R u45 (R u38 Z2334 38) 45)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u45 Z625 45),Z4886,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R Z1672 u88 88),Z6130,(R Z1672 u88 88),(R Z1672 u88 88)⟩,⟨(R u113 Z2552 113),(R Z7316 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3548⟩,⟨⟨Z1005,(R Z5181 u78 78),Z1005,Z1005⟩,⟨(R u38 Z1964 38),Z6562,(R u38 Z1964 38),(R u38 Z1964 38)⟩,⟨Z2769,(R (R Z7460 u64 64) u128 128),Z2769,Z2769⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4296 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1299 93),Z5613,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u43 Z2214 43),Z6907,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2990,(R (R Z7775 u64 64) u128 128),Z2990,Z2990⟩⟩,⟨⟨(R u24 Z369 24),Z4718,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R (R Z1461 u84 84) u91 91),Z5856,(R (R Z1461 u84 84) u91 91),(R (R Z1461 u84 84) u91 91)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R (R Z7187 u16 16) u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R Z3210 u128 128)⟩,⟨⟨(R u79 (R u76 Z808 76) 79),(R (R Z5082 u78 78) u84 84),(R u79 (R u76 Z808 76) 79),(R u79 (R u76 Z808 76) 79)⟩,⟨(R Z1779 u102 102),Z6222,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u113 Z2613 113),(R Z7357 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3615⟩,⟨⟨Z1101,(R Z5323 u84 84),Z1101,Z1101⟩,⟨Z2038,Z6634,Z2038,Z2038⟩,⟨(R u23 Z2803 23),Z7526,(R u23 Z2803 23),(R u23 Z2803 23)⟩,Z3868⟩⟩,⟨⟨⟨Z164,Z4432,Z164,Z164⟩,⟨Z1325,Z5647,Z1325,Z1325⟩,⟨(R u43 Z2247 43),Z6937,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u107 Z3037 107),(R (R Z7826 u64 64) u128 128),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z405 u88 88),(R Z4766 u78 78),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1533,Z5958,Z1533,Z1533⟩,⟨(R u49 Z2502 49),Z7244,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3325⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5118 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1856,Z6326,Z1856,Z1856⟩,⟨Z2659,(R Z7390 u16 16),Z2659,Z2659⟩,Z3682⟩,⟨⟨Z1131,(R Z5380 u84 84),Z1131,Z1131⟩,⟨(R u38 Z2060 38),Z6702,(R u38 Z2060 38),(R u38 Z2060 38)⟩,⟨Z2840,Z7584,Z2840,Z2840⟩,(R Z3980 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4152 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u23 Z1159 23),Z5433,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R Z2096 u102 102),Z6779,(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨Z2916,(R (R Z7631 u64 64) u128 128),Z2916,Z2916⟩⟩,⟨⟨Z261,Z4576,Z261,Z261⟩,⟨Z1352,Z5775,Z1352,Z1352⟩,⟨(R u109 Z2314 109),Z6999,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3105⟩,⟨⟨(R u76 Z603 76),Z4836,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R u27 (R u23 Z1590 23) 27),Z6066,(R u27 (R u23 Z1590 23) 27),(R u27 (R u23 Z1590 23) 27)⟩,⟨(R u49 Z2524 49),(R Z7293 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3488⟩,⟨⟨(R u24 Z990 24),(R Z5162 u78 78),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u45 (R u38 Z1892 38) 45),Z6506,(R u45 (R u38 Z1892 38) 45),(R u45 (R u38 Z1892 38) 45)⟩,⟨(R u113 Z2719 113),Z7435,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4253 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 Z1215 24),Z5492,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2178,(R (R Z6855 u64 64) u128 128),Z2178,Z2178⟩,⟨Z2971,(R (R Z7731 u64 64) u128 128),Z2971,Z2971⟩⟩,⟨⟨(R u79 Z331 79),Z4666,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u27 Z1415 27),Z5801,(R u27 Z1415 27),(R u27 Z1415 27)⟩,⟨(R u45 (R u38 Z2338 38) 45),(R (R Z7036 u64 64) u128 128),(R u45 (R u38 Z2338 38) 45),(R u45 (R u38 Z2338 38) 45)⟩,(R Z3181 u64 64)⟩,⟨⟨Z688,Z4897,Z688,Z688⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6162,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2556 113),(R Z7321 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3559⟩,⟨⟨Z1009,(R Z5185 u78 78),Z1009,Z1009⟩,⟨Z1996,Z6578,Z1996,Z1996⟩,⟨Z2778,Z7475,Z2778,Z2778⟩,Z3835⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4304 u84 84),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1310,Z5622,Z1310,Z1310⟩,⟨(R u43 Z2224 43),(R Z6918 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2994,Z7782,Z2994,Z2994⟩⟩,⟨⟨Z381,Z4728,Z381,Z381⟩,⟨(R u93 Z1497 93),Z5861,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2479,Z7193,Z2479,Z2479⟩,(R Z3235 u64 64)⟩,⟨⟨(R u79 Z813 79),(R (R Z5086 u78 78) u84 84),(R u79 Z813 79),(R u79 Z813 79)⟩,⟨Z1784,(R Z6254 u16 16),Z1784,Z1784⟩,⟨Z2626,(R Z7368 u16 16),Z2626,Z2626⟩,Z3637⟩,⟨⟨(R u24 Z1106 24),(R Z5342 u84 84),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R Z2046 u111 111),(R (R Z6650 u64 64) u128 128),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z2816,(R (R Z7545 u64 64) u128 128),Z2816,Z2816⟩,Z3876⟩⟩,⟨⟨⟨Z174,Z4458,Z174,Z174⟩,⟨Z1335,Z5651,Z1335,Z1335⟩,⟨(R u107 Z2270 107),Z6949,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3067,(R (R Z7832 u64 64) u128 128),Z3067,Z3067⟩⟩,⟨⟨(R (R Z455 u75 75) u77 77),(R Z4789 u84 84),(R (R Z455 u75 75) u77 77),(R (R Z455 u75 75) u77 77)⟩,⟨Z1539,Z5986,Z1539,Z1539⟩,⟨(R u113 Z2508 113),Z7251,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3353⟩,⟨⟨Z906,(R Z5123 u78 78),Z906,Z906⟩,⟨Z1863,Z6342,Z1863,Z1863⟩,⟨Z2666,(R (R (R Z7394 u16 16) u64 64) u128 128),Z2666,Z2666⟩,Z3688⟩,⟨⟨Z1141,(R Z5397 u84 84),Z1141,Z1141⟩,⟨(R u38 Z2064 38),Z6722,(R u38 Z2064 38),(R u38 Z2064 38)⟩,⟨(R u24 Z2850 24),Z7599,(R u24 Z2850 24),(R u24 Z2850 24)⟩,Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4168 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 (R u23 Z1202 23) 24),Z5466,(R u24 (R u23 Z1202 23) 24),(R u24 (R u23 Z1202 23) 24)⟩,⟨Z2100,Z6801,Z2100,Z2100⟩,⟨(R u113 Z2934 113),Z7695,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z268,Z4582,Z268,Z268⟩,⟨Z1356,Z5779,Z1356,Z1356⟩,⟨(R u109 Z2323 109),Z7005,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u109 Z3134 109)⟩,⟨⟨(R u76 Z607 76),Z4862,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u93 (R u79 Z1614 79) 93),Z6086,(R u93 (R u79 Z1614 79) 93),(R u93 (R u79 Z1614 79) 93)⟩,⟨(R u49 Z2528 49),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3495⟩,⟨⟨(R u24 Z995 24),(R Z5173 u78 78),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u109 Z1930 109),(R (R Z6530 u64 64) u128 128),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2734,Z7448,Z2734,Z2734⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4262 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 Z1219 24),Z5502,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2201,Z6875,Z2201,Z2201⟩,⟨Z2978,Z7752,Z2978,Z2978⟩⟩,⟨⟨(R Z349 u87 87),Z4692,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u27 Z1422 27),Z5841,(R u27 Z1422 27),(R u27 Z1422 27)⟩,⟨(R u109 Z2361 109),(R (R Z7106 u64 64) u128 128),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3202⟩,⟨⟨(R Z695 u16 16),Z4901,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1731,Z6178,Z1731,Z1731⟩,⟨(R u49 Z2576 49),(R Z7326 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3575⟩,⟨⟨(R u93 Z1077 93),(R Z5191 u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2020,Z6594,Z2020,Z2020⟩,⟨(R Z2784 u102 102),Z7484,(R Z2784 u102 102),(R Z2784 u102 102)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4312 u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1314,Z5637,Z1314,Z1314⟩,⟨(R u107 Z2232 107),(R Z6926 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2998,(R (R Z7793 u64 64) u128 128),Z2998,Z2998⟩⟩,⟨⟨Z388,(R Z4753 u78 78),Z388,Z388⟩,⟨(R u93 (R Z1513 u77 77) 93),Z5866,(R u93 (R Z1513 u77 77) 93),(R u93 (R Z1513 u77 77) 93)⟩,⟨(R (R Z2485 u111 111) u128 128),(R (R Z7214 u64 64) u128 128),(R (R Z2485 u111 111) u128 128),(R (R Z2485 u111 111) u128 128)⟩,(R (R Z3258 u111 111) u128 128)⟩,⟨⟨Z823,(R Z5095 u78 78),Z823,Z823⟩,⟨(R u107 Z1819 107),(R Z6282 u16 16),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2646,(R Z7378 u16 16),Z2646,Z2646⟩,Z3653⟩,⟨⟨(R u24 Z1110 24),(R Z5350 u84 84),(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R u38 Z2050 38),(R (R Z6670 u64 64) u128 128),(R u38 Z2050 38),(R u38 Z2050 38)⟩,⟨Z2827,(R (R Z7556 u64 64) u128 128),Z2827,Z2827⟩,Z3880⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4467,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1340,Z5756,Z1340,Z1340⟩,⟨(R u107 Z2274 107),(R (R Z6958 u64 64) u128 128),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3080,(R (R Z7841 u64 64) u128 128),Z3080,Z3080⟩⟩,⟨⟨Z478,(R Z4796 u84 84),Z478,Z478⟩,⟨(R u93 Z1546 93),Z6006,(R u93 Z1546 93),(R u93 Z1546 93)⟩,⟨(R u113 Z2512 113),Z7263,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3373⟩,⟨⟨(R Z930 u84 84),(R Z5148 u78 78),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1876,Z6366,Z1876,Z1876⟩,⟨(R Z2677 u84 84),Z7405,(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3713⟩,⟨⟨(R Z1145 u88 88),(R Z5404 u84 84),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2068,(R (R Z6747 u64 64) u128 128),Z2068,Z2068⟩,⟨(R Z2861 u64 64),(R (R Z7611 u64 64) u128 128),(R Z2861 u64 64),(R Z2861 u64 64)⟩,Z4012⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4048,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u24 (R u23 Z1152 23) 24),(R Z5410 u84 84),(R u24 (R u23 Z1152 23) 24),(R u24 (R u23 Z1152 23) 24)⟩,⟨Z2083,(R Z6769 u16 16),Z2083,Z2083⟩,⟨(R Z2887 u128 128),(R (R Z7622 u64 64) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u65 Z226 65),Z4566,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1345,Z5768,Z1345,Z1345⟩,⟨(R u45 Z2299 45),Z6967,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3094,(R (R Z7851 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨Z495,Z4809,Z495,Z495⟩,⟨(R u93 Z1554 93),(R (R Z6026 u64 64) u128 128),(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u113 Z2517 113),Z7281,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3415⟩,⟨⟨(R u27 (R u23 Z941 23) 27),(R Z5154 u78 78),(R u27 (R u23 Z941 23) 27),(R u27 (R u23 Z941 23) 27)⟩,⟨Z1884,Z6390,Z1884,Z1884⟩,⟨(R u49 Z2682 49),Z7413,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4178 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 (R u23 Z1208 23) 24),Z5471,(R u24 (R u23 Z1208 23) 24),(R u24 (R u23 Z1208 23) 24)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6813,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2958,Z7716,Z2958,Z2958⟩⟩,⟨⟨(R Z296 u102 102),Z4604,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u27 Z1365 27),Z5784,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u45 (R u38 Z2331 38) 45),Z7023,(R u45 (R u38 Z2331 38) 45),(R u45 (R u38 Z2331 38) 45)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u76 (R Z614 u75 75) 76),Z4867,(R u76 (R Z614 u75 75) 76),(R u76 (R Z614 u75 75) 76)⟩,⟨(R u24 Z1636 24),Z6110,(R u24 Z1636 24),(R u24 Z1636 24)⟩,⟨(R u113 Z2549 113),(R Z7313 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3543⟩,⟨⟨(R u24 Z1002 24),(R Z5178 u78 78),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u38 Z1956 38),Z6550,(R u38 Z1956 38),(R u38 Z1956 38)⟩,⟨Z2756,Z7456,Z2756,Z2756⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4288 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1279 u29 29),Z5610,(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨Z2206,(R (R Z6900 u64 64) u128 128),Z2206,Z2206⟩,⟨Z2987,Z7764,Z2987,Z2987⟩⟩,⟨⟨(R u24 Z363 24),Z4706,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1452,Z5847,Z1452,Z1452⟩,⟨Z2435,(R Z7179 u16 16),Z2435,Z2435⟩,(R Z3207 u128 128)⟩,⟨⟨(R (R u79 (R Z774 u77 77) 79) u111 111),(R (R Z5078 u78 78) u84 84),(R (R u79 (R Z774 u77 77) 79) u111 111),(R (R u79 (R Z774 u77 77) 79) u111 111)⟩,⟨Z1772,Z6206,Z1772,Z1772⟩,⟨(R u113 Z2604 113),(R Z7348 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3603⟩,⟨⟨(R u24 Z1097 24),(R Z5320 u84 84),(R u24 Z1097 24),(R u24 Z1097 24)⟩,⟨Z2032,Z6622,Z2032,Z2032⟩,⟨(R u23 Z2796 23),Z7517,(R u23 Z2796 23),(R u23 Z2796 23)⟩,Z3863⟩⟩,⟨⟨⟨Z141,Z4364,Z141,Z141⟩,⟨Z1322,Z5644,Z1322,Z1322⟩,⟨(R u43 Z2243 43),Z6933,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u107 Z3028 107),Z7812,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4763 u78 78),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1519,Z5871,Z1519,Z1519⟩,⟨(R u49 Z2495 49),Z7238,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3321⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5100 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1849,Z6314,Z1849,Z1849⟩,⟨Z2652,(R (R (R Z7387 u16 16) u64 64) u128 128),Z2652,Z2652⟩,Z3675⟩,⟨⟨Z1128,(R Z5377 u84 84),Z1128,Z1128⟩,⟨Z2055,Z6690,Z2055,Z2055⟩,⟨(R Z2837 u87 87),(R (R Z7565 u64 64) u128 128),(R Z2837 u87 87),(R Z2837 u87 87)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4138 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 (R u23 Z1156 23) 24),(R Z5415 u84 84),(R u24 (R u23 Z1156 23) 24),(R u24 (R u23 Z1156 23) 24)⟩,⟨Z2093,(R Z6775 u16 16),Z2093,Z2093⟩,⟨(R (R Z2891 u88 88) u128 128),(R (R Z7626 u64 64) u128 128),(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨(R u65 Z239 65),Z4571,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1349,Z5772,Z1349,Z1349⟩,⟨(R u45 Z2310 45),Z6990,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3102⟩,⟨⟨(R Z510 u78 78),Z4833,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u27 (R u23 Z1577 23) 27),Z6046,(R u27 (R u23 Z1577 23) 27),(R u27 (R u23 Z1577 23) 27)⟩,⟨(R u113 Z2521 113),(R (R Z7289 u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3455⟩,⟨⟨(R (R (R Z984 u84 84) u87 87) u91 91),(R Z5159 u78 78),(R (R (R Z984 u84 84) u87 87) u91 91),(R (R (R Z984 u84 84) u87 87) u91 91)⟩,⟨Z1888,Z6494,Z1888,Z1888⟩,⟨(R u113 Z2713 113),Z7421,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4184 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 Z1212 24),Z5478,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2175,Z6849,Z2175,Z2175⟩,⟨Z2964,(R (R Z7726 u64 64) u128 128),Z2964,Z2964⟩⟩,⟨⟨Z300,Z4616,Z300,Z300⟩,⟨(R u27 Z1385 27),Z5788,(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨(R u45 Z2335 45),Z7027,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3158⟩,⟨⟨(R u45 Z627 45),Z4894,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R (R Z1673 u88 88) u128 128),Z6134,(R (R Z1673 u88 88) u128 128),(R (R Z1673 u88 88) u128 128)⟩,⟨(R u113 Z2553 113),(R Z7317 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3551⟩,⟨⟨(R u24 Z1006 24),(R Z5182 u78 78),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u38 Z1965 38),(R (R Z6566 u64 64) u128 128),(R u38 Z1965 38),(R u38 Z1965 38)⟩,⟨Z2771,(R (R Z7467 u64 64) u128 128),Z2771,Z2771⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4298 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1304 u91 91),Z5614,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u43 Z2217 43),Z6915,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2991,Z7776,Z2991,Z2991⟩⟩,⟨⟨(R u24 Z372 24),Z4720,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u93 Z1493 93),Z5857,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7189,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3211⟩,⟨⟨(R u79 (R u76 Z809 76) 79),(R (R Z5083 u78 78) u84 84),(R u79 (R u76 Z809 76) 79),(R u79 (R u76 Z809 76) 79)⟩,⟨(R Z1780 u102 102),Z6226,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u113 Z2614 113),(R (R (R Z7361 u16 16) u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3618⟩,⟨⟨Z1102,(R Z5324 u84 84),Z1102,Z1102⟩,⟨Z2041,Z6638,Z2041,Z2041⟩,⟨(R u23 Z2805 23),Z7527,(R u23 Z2805 23),(R u23 Z2805 23)⟩,Z3873⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4441,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1326,Z5648,Z1326,Z1326⟩,⟨(R u43 Z2248 43),Z6942,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u107 Z3042 107),Z7827,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4767 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1535,Z5962,Z1535,Z1535⟩,⟨(R u49 Z2505 49),Z7246,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3326⟩,⟨⟨Z883,(R Z5120 u78 78),Z883,Z883⟩,⟨Z1858,Z6330,Z1858,Z1858⟩,⟨Z2660,(R (R (R Z7391 u16 16) u64 64) u128 128),Z2660,Z2660⟩,Z3683⟩,⟨⟨Z1138,(R Z5381 u84 84),Z1138,Z1138⟩,⟨(R u38 Z2061 38),(R (R Z6706 u64 64) u128 128),(R u38 Z2061 38),(R u38 Z2061 38)⟩,⟨Z2841,(R (R Z7587 u64 64) u128 128),Z2841,Z2841⟩,(R Z3985 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4154 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u23 Z1161 23),Z5441,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R Z2097 u102 102),Z6788,(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨(R u113 Z2921 113),(R (R Z7632 u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u38 Z262 38),Z4578,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1353,Z5776,Z1353,Z1353⟩,⟨(R u109 Z2315 109),(R (R Z7000 u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u45 Z3108 45)⟩,⟨⟨(R u76 Z604 76),Z4837,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨(R u93 (R u79 Z1601 79) 93),Z6074,(R u93 (R u79 Z1601 79) 93),(R u93 (R u79 Z1601 79) 93)⟩,⟨(R u49 Z2525 49),(R Z7294 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3489⟩,⟨⟨Z992,(R Z5163 u78 78),Z992,Z992⟩,⟨(R u45 (R u38 Z1898 38) 45),Z6514,(R u45 (R u38 Z1898 38) 45),(R u45 (R u38 Z1898 38) 45)⟩,⟨(R u113 Z2720 113),Z7440,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4254 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 Z1216 24),Z5496,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2197,Z6865,Z2197,Z2197⟩,⟨Z2973,(R (R Z7732 u64 64) u128 128),Z2973,Z2973⟩⟩,⟨⟨(R u79 Z335 79),Z4684,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u27 Z1417 27),Z5805,(R u27 Z1417 27),(R u27 Z1417 27)⟩,⟨(R u45 Z2339 45),(R Z7054 u16 16),(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R Z3182 u64 64)⟩,⟨⟨(R Z692 u16 16),Z4898,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z6166 u64 64) u128 128),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2557 113),(R Z7322 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3560⟩,⟨⟨Z1042,(R Z5188 u78 78),Z1042,Z1042⟩,⟨Z2006,Z6582,Z2006,Z2006⟩,⟨(R Z2781 u102 102),(R (R Z7478 u64 64) u128 128),(R Z2781 u102 102),(R Z2781 u102 102)⟩,Z3842⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4306 u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1311,Z5623,Z1311,Z1311⟩,⟨(R u107 Z2226 107),(R Z6919 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2995,Z7783,Z2995,Z2995⟩⟩,⟨⟨Z383,Z4730,Z383,Z383⟩,⟨(R u93 Z1499 93),Z5862,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R Z2482 u111 111) u128 128),Z7198,(R (R Z2482 u111 111) u128 128),(R (R Z2482 u111 111) u128 128)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u76 Z820 76),(R (R Z5087 u78 78) u84 84),(R u76 Z820 76),(R u76 Z820 76)⟩,⟨(R u43 Z1789 43),(R Z6258 u16 16),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2628,(R (R (R Z7369 u16 16) u64 64) u128 128),Z2628,Z2628⟩,Z3639⟩,⟨⟨(R u24 Z1107 24),(R Z5346 u84 84),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R Z2047 u111 111),Z6654,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z2818,Z7547,Z2818,Z2818⟩,Z3877⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4462,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1336,Z5652,Z1336,Z1336⟩,⟨(R u107 Z2271 107),Z6950,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R Z3073 u64 64),(R (R Z7836 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z459,(R Z4793 u84 84),Z459,Z459⟩,⟨(R Z1540 u29 29),Z5990,(R Z1540 u29 29),(R Z1540 u29 29)⟩,⟨(R u113 Z2509 113),Z7253,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3357⟩,⟨⟨Z908,(R Z5124 u78 78),Z908,Z908⟩,⟨Z1866,(R (R Z6346 u64 64) u128 128),Z1866,Z1866⟩,⟨Z2671,(R (R (R Z7396 u16 16) u64 64) u128 128),Z2671,Z2671⟩,Z3708⟩,⟨⟨(R Z1142 u88 88),(R Z5399 u84 84),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u38 Z2065 38),Z6727,(R u38 Z2065 38),(R u38 Z2065 38)⟩,⟨(R u24 Z2853 24),Z7600,(R u24 Z2853 24),(R u24 Z2853 24)⟩,Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4170 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u24 (R u23 Z1203 23) 24),Z5467,(R u24 (R u23 Z1203 23) 24),(R u24 (R u23 Z1203 23) 24)⟩,⟨(R Z2101 u102 102),Z6803,(R Z2101 u102 102),(R Z2101 u102 102)⟩,⟨Z2942,(R (R Z7696 u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨Z276,Z4583,Z276,Z276⟩,⟨Z1357,Z5780,Z1357,Z1357⟩,⟨(R u109 Z2325 109),(R (R Z7008 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u76 Z608 76),Z4863,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1625,Z6090,Z1625,Z1625⟩,⟨(R u49 Z2529 49),(R Z7307 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3496⟩,⟨⟨(R u24 Z996 24),(R Z5174 u78 78),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u109 Z1931 109),Z6534,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u38 Z2742 38),Z7449,(R u38 Z2742 38),(R u38 Z2742 38)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4273 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z1220 24),Z5503,(R u24 Z1220 24),(R u24 Z1220 24)⟩,⟨Z2202,(R (R Z6877 u64 64) u128 128),Z2202,Z2202⟩,⟨Z2983,(R (R Z7753 u64 64) u128 128),Z2983,Z2983⟩⟩,⟨⟨Z353,Z4694,Z353,Z353⟩,⟨Z1424,Z5843,Z1424,Z1424⟩,⟨(R (R Z2381 u78 78) u102 102),(R (R Z7136 u64 64) u128 128),(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,Z3203⟩,⟨⟨(R Z697 u16 16),Z4902,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u38 Z1742 38),Z6190,(R u38 Z1742 38),(R u38 Z1742 38)⟩,⟨(R u49 Z2579 49),(R Z7327 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3578⟩,⟨⟨(R u93 Z1088 93),(R Z5192 u78 78),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2021,(R (R Z6598 u64 64) u128 128),Z2021,Z2021⟩,⟨(R Z2785 u102 102),(R (R Z7485 u64 64) u128 128),(R Z2785 u102 102),(R Z2785 u102 102)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4330,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1315,Z5639,Z1315,Z1315⟩,⟨(R u107 Z2233 107),(R Z6927 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2999,(R (R Z7795 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨Z390,(R Z4755 u78 78),Z390,Z390⟩,⟨(R u93 (R Z1515 u77 77) 93),Z5867,(R u93 (R Z1515 u77 77) 93),(R u93 (R Z1515 u77 77) 93)⟩,⟨(R (R Z2486 u111 111) u128 128),Z7217,(R (R Z2486 u111 111) u128 128),(R (R Z2486 u111 111) u128 128)⟩,(R (R Z3260 u111 111) u128 128)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5096 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u107 Z1827 107),(R Z6286 u16 16),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2647,(R Z7379 u16 16),Z2647,Z2647⟩,Z3654⟩,⟨⟨(R u24 Z1111 24),(R Z5351 u84 84),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u38 Z2051 38),Z6674,(R u38 Z2051 38),(R u38 Z2051 38)⟩,⟨Z2830,Z7558,Z2830,Z2830⟩,Z3881⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4554,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1341,Z5757,Z1341,Z1341⟩,⟨(R u107 (R u76 Z2275 76) 107),Z6960,(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨Z3082,(R (R Z7842 u64 64) u128 128),Z3082,Z3082⟩⟩,⟨⟨Z484,(R Z4797 u84 84),Z484,Z484⟩,⟨(R u93 Z1547 93),Z6010,(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u113 Z2513 113),(R (R Z7264 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3375⟩,⟨⟨(R Z931 u84 84),(R Z5150 u78 78),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1877,Z6370,Z1877,Z1877⟩,⟨(R Z2678 u84 84),Z7406,(R Z2678 u84 84),(R Z2678 u84 84)⟩,Z3715⟩,⟨⟨(R Z1147 u88 88),(R Z5405 u84 84),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2069,(R (R Z6763 u64 64) u128 128),Z2069,Z2069⟩,⟨Z2867,Z7612,Z2867,Z2867⟩,Z4030⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4126 u78 78) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 (R u23 Z1153 23) 24),(R Z5411 u84 84),(R u24 (R u23 Z1153 23) 24),(R u24 (R u23 Z1153 23) 24)⟩,⟨Z2084,(R Z6770 u16 16),Z2084,Z2084⟩,⟨(R (R Z2888 u88 88) u128 128),Z7623,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R u65 Z227 65),Z4568,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1346,Z5769,Z1346,Z1346⟩,⟨(R u45 Z2300 45),Z6969,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3099 u128 128),(R (R Z7852 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u76 Z499 76),Z4810,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1563,Z6034,Z1563,Z1563⟩,⟨(R u113 Z2518 113),(R (R Z7282 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3417⟩,⟨⟨(R u27 (R u23 Z953 23) 27),(R Z5155 u78 78),(R u27 (R u23 Z953 23) 27),(R u27 (R u23 Z953 23) 27)⟩,⟨Z1885,Z6394,Z1885,Z1885⟩,⟨(R u49 Z2688 49),Z7414,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3759⟩⟩,⟨⟨⟨Z35,(R Z4180 u78 78),Z35,Z35⟩,⟨(R u24 (R u23 Z1209 23) 24),Z5472,(R u24 (R u23 Z1209 23) 24),(R u24 (R u23 Z1209 23) 24)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6817 u64 64) u128 128),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2959,(R (R Z7717 u64 64) u128 128),Z2959,Z2959⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z4608,(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨(R u27 Z1381 27),Z5785,(R u27 Z1381 27),(R u27 Z1381 27)⟩,⟨(R u45 Z2332 45),Z7024,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u76 (R Z615 u75 75) 76),Z4872,(R u76 (R Z615 u75 75) 76),(R u76 (R Z615 u75 75) 76)⟩,⟨(R (R Z1648 u16 16) u64 64),Z6114,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2550 113),(R Z7314 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3546⟩,⟨⟨Z1003,(R Z5179 u78 78),Z1003,Z1003⟩,⟨(R u38 Z1959 38),Z6554,(R u38 Z1959 38),(R u38 Z1959 38)⟩,⟨Z2762,Z7457,Z2762,Z2762⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4290 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1286 93),Z5611,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u43 Z2212 43),Z6902,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2988,(R (R Z7765 u64 64) u128 128),Z2988,Z2988⟩⟩,⟨⟨(R u24 Z365 24),Z4708,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u76 Z1455 76),Z5852,(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R Z2456 u64 64),(R Z7183 u16 16),(R Z2456 u64 64),(R Z2456 u64 64)⟩,(R Z3208 u128 128)⟩,⟨⟨(R (R u79 (R Z775 u75 75) 79) u111 111),(R (R Z5079 u78 78) u84 84),(R (R u79 (R Z775 u75 75) 79) u111 111),(R (R u79 (R Z775 u75 75) 79) u111 111)⟩,⟨Z1777,Z6214,Z1777,Z1777⟩,⟨(R u113 Z2605 113),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3613⟩,⟨⟨(R u24 Z1098 24),(R Z5321 u84 84),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z2034,(R (R Z6626 u64 64) u128 128),Z2034,Z2034⟩,⟨(R u23 Z2797 23),(R (R Z7521 u64 64) u128 128),(R u23 Z2797 23),(R u23 Z2797 23)⟩,Z3864⟩⟩,⟨⟨⟨Z160,Z4366,Z160,Z160⟩,⟨Z1323,Z5645,Z1323,Z1323⟩,⟨(R u43 Z2244 43),Z6935,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u107 Z3031 107),(R (R Z7817 u64 64) u128 128),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R Z402 u88 88),(R Z4764 u78 78),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1531,Z5872,Z1531,Z1531⟩,⟨(R u49 Z2499 49),Z7239,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3322⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5101 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1850,Z6318,Z1850,Z1850⟩,⟨Z2653,(R Z7388 u16 16),Z2653,Z2653⟩,Z3677⟩,⟨⟨Z1129,(R Z5378 u84 84),Z1129,Z1129⟩,⟨Z2057,Z6694,Z2057,Z2057⟩,⟨(R Z2838 u87 87),(R (R Z7566 u64 64) u128 128),(R Z2838 u87 87),(R Z2838 u87 87)⟩,Z3970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4140 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 (R u23 Z1157 23) 24),(R Z5416 u84 84),(R u24 (R u23 Z1157 23) 24),(R u24 (R u23 Z1157 23) 24)⟩,⟨Z2094,(R Z6777 u16 16),Z2094,Z2094⟩,⟨(R (R Z2892 u88 88) u128 128),Z7628,(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨(R Z244 u77 77),Z4572,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1350,Z5773,Z1350,Z1350⟩,⟨(R u45 Z2311 45),(R (R Z6991 u64 64) u128 128),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R Z3103 u128 128)⟩,⟨⟨(R u43 (R u27 Z532 27) 43),Z4834,(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨(R u27 Z1579 27),Z6058,(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨Z2522,(R (R Z7291 u64 64) u128 128),Z2522,Z2522⟩,Z3456⟩,⟨⟨(R (R Z985 u84 84) u87 87),(R Z5160 u78 78),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1889,Z6498,Z1889,Z1889⟩,⟨(R u113 Z2714 113),(R (R Z7422 u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4186 u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 Z1213 24),Z5479,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z2176,Z6850,Z2176,Z2176⟩,⟨Z2965,Z7728,Z2965,Z2965⟩⟩,⟨⟨(R u23 Z310 23),Z4618,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1413,Z5797,Z1413,Z1413⟩,⟨(R u45 Z2336 45),(R (R Z7030 u64 64) u128 128),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3176⟩,⟨⟨Z677,Z4895,Z677,Z677⟩,⟨(R (R Z1677 u88 88) u128 128),Z6138,(R (R Z1677 u88 88) u128 128),(R (R Z1677 u88 88) u128 128)⟩,⟨(R u113 Z2554 113),(R Z7318 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3553⟩,⟨⟨(R u24 Z1007 24),(R Z5183 u78 78),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u38 Z1967 38),Z6570,(R u38 Z1967 38),(R u38 Z1967 38)⟩,⟨Z2773,(R (R Z7473 u64 64) u128 128),Z2773,Z2773⟩,Z3830⟩⟩,⟨⟨⟨Z87,(R Z4300 u84 84),Z87,Z87⟩,⟨Z1307,Z5615,Z1307,Z1307⟩,⟨(R u43 Z2222 43),(R (R Z6916 u64 64) u128 128),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2992,Z7777,Z2992,Z2992⟩⟩,⟨⟨(R Z375 u16 16),Z4722,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u93 Z1494 93),Z5858,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z7191,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u79 (R u76 Z810 76) 79),(R (R Z5084 u78 78) u84 84),(R u79 (R u76 Z810 76) 79),(R u79 (R u76 Z810 76) 79)⟩,⟨Z1781,(R (R Z6230 u64 64) u128 128),Z1781,Z1781⟩,⟨(R u113 Z2616 113),(R Z7365 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3619⟩,⟨⟨Z1104,(R Z5325 u84 84),Z1104,Z1104⟩,⟨(R Z2043 u111 111),Z6642,(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R u23 Z2807 23),(R (R Z7530 u64 64) u128 128),(R u23 Z2807 23),(R u23 Z2807 23)⟩,Z3874⟩⟩,⟨⟨⟨(R Z167 u12 12),Z4443,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1327,Z5649,Z1327,Z1327⟩,⟨(R u43 Z2250 43),Z6944,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z3047 u91 91),(R (R Z7829 u64 64) u128 128),(R Z3047 u91 91),(R Z3047 u91 91)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4784 u84 84),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1536,Z5970,Z1536,Z1536⟩,⟨(R u113 Z2506 113),(R (R Z7247 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3337⟩,⟨⟨Z894,(R Z5121 u78 78),Z894,Z894⟩,⟨Z1859,Z6334,Z1859,Z1859⟩,⟨Z2662,(R Z7392 u16 16),Z2662,Z2662⟩,Z3684⟩,⟨⟨Z1139,(R Z5384 u84 84),Z1139,Z1139⟩,⟨(R u38 Z2062 38),(R (R Z6710 u64 64) u128 128),(R u38 Z2062 38),(R u38 Z2062 38)⟩,⟨(R u24 Z2844 24),Z7593,(R u24 Z2844 24),(R u24 Z2844 24)⟩,(R Z3987 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4156 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u23 Z1164 23),Z5442,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R Z2098 u102 102),Z6790,(R Z2098 u102 102),(R Z2098 u102 102)⟩,⟨(R u113 Z2924 113),Z7690,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u38 Z263 38),Z4580,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1354,Z5777,Z1354,Z1354⟩,⟨(R u109 Z2316 109),Z7002,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u45 Z3117 45)⟩,⟨⟨(R u76 Z605 76),Z4859,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u93 Z1602 93),Z6078,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u49 Z2526 49),(R Z7298 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3491⟩,⟨⟨Z993,(R Z5164 u78 78),Z993,Z993⟩,⟨(R u45 Z1904 45),Z6518,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2726 113),Z7442,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3769⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4255 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 Z1217 24),Z5500,(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨Z2198,Z6869,Z2198,Z2198⟩,⟨Z2975,(R (R Z7740 u64 64) u128 128),Z2975,Z2975⟩⟩,⟨⟨(R u79 Z341 79),Z4688,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u27 Z1418 27),Z5807,(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u109 Z2356 109),(R Z7065 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3193⟩,⟨⟨(R Z693 u16 16),Z4899,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6170 u16 16),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2558 113),(R Z7323 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3561⟩,⟨⟨(R Z1067 u29 29),(R Z5189 u78 78),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z2017,Z6586,Z2017,Z2017⟩,⟨Z2782,Z7480,Z2782,Z2782⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4307 u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1312,Z5635,Z1312,Z1312⟩,⟨(R u107 Z2228 107),(R Z6923 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2996,(R (R Z7786 u64 64) u128 128),Z2996,Z2996⟩⟩,⟨⟨Z384,Z4732,Z384,Z384⟩,⟨(R u93 Z1503 93),Z5863,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R Z2483 u111 111),Z7200,(R Z2483 u111 111),(R Z2483 u111 111)⟩,Z3237⟩,⟨⟨(R u76 Z821 76),(R Z5092 u78 78),(R u76 Z821 76),(R u76 Z821 76)⟩,⟨(R u107 Z1815 107),(R Z6266 u16 16),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2636,(R (R (R Z7376 u16 16) u64 64) u128 128),Z2636,Z2636⟩,Z3641⟩,⟨⟨(R u24 Z1108 24),(R Z5347 u84 84),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R Z2048 u111 111),Z6658,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2819,Z7552,Z2819,Z2819⟩,Z3878⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4465,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1337,Z5754,Z1337,Z1337⟩,⟨(R u107 (R u76 Z2272 76) 107),Z6954,(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨(R Z3075 u64 64),Z7837,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z466,(R Z4794 u84 84),Z466,Z466⟩,⟨(R Z1541 u29 29),Z5994,(R Z1541 u29 29),(R Z1541 u29 29)⟩,⟨(R u113 Z2510 113),Z7255,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3359⟩,⟨⟨Z926,(R Z5125 u78 78),Z926,Z926⟩,⟨Z1873,Z6358,Z1873,Z1873⟩,⟨Z2675,(R (R (R Z7397 u16 16) u64 64) u128 128),Z2675,Z2675⟩,Z3710⟩,⟨⟨(R Z1143 u88 88),(R Z5401 u84 84),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2066,(R (R Z6730 u64 64) u128 128),Z2066,Z2066⟩,⟨(R u24 Z2856 24),Z7601,(R u24 Z2856 24),(R u24 Z2856 24)⟩,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4172 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u24 (R u23 Z1204 23) 24),Z5468,(R u24 (R u23 Z1204 23) 24),(R u24 (R u23 Z1204 23) 24)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6805 u64 64) u128 128),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2946,Z7703,Z2946,Z2946⟩⟩,⟨⟨Z285,Z4584,Z285,Z285⟩,⟨Z1358,Z5781,Z1358,Z1358⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),Z7018,(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u76 Z611 76),Z4864,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1626,Z6094,Z1626,Z1626⟩,⟨(R u49 Z2530 49),(R Z7309 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3517⟩,⟨⟨Z999,(R Z5175 u78 78),Z999,Z999⟩,⟨(R Z1939 u102 102),Z6538,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u38 Z2748 38),Z7451,(R u38 Z2748 38),(R u38 Z2748 38)⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4274 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 Z1221 24),Z5506,(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨Z2203,(R (R Z6882 u64 64) u128 128),Z2203,Z2203⟩,⟨Z2984,Z7757,Z2984,Z2984⟩⟩,⟨⟨Z354,Z4696,Z354,Z354⟩,⟨Z1426,Z5844,Z1426,Z1426⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7144 u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3204⟩,⟨⟨(R u79 Z758 79),Z4903,(R u79 Z758 79),(R u79 Z758 79)⟩,⟨Z1745,Z6194,Z1745,Z1745⟩,⟨(R u49 Z2588 49),(R Z7328 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3598⟩,⟨⟨(R Z1091 u87 87),(R Z5314 u84 84),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2022,Z6602,Z2022,Z2022⟩,⟨(R Z2786 u102 102),(R (R Z7487 u64 64) u128 128),(R Z2786 u102 102),(R Z2786 u102 102)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4332,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1316,Z5641,Z1316,Z1316⟩,⟨(R u107 Z2238 107),(R Z6928 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u43 Z3005 43),(R (R Z7796 u64 64) u128 128),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z392,(R Z4758 u78 78),Z392,Z392⟩,⟨(R u93 (R Z1516 u77 77) 93),Z5868,(R u93 (R Z1516 u77 77) 93),(R u93 (R Z1516 u77 77) 93)⟩,⟨(R u49 Z2490 49),Z7223,(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R (R Z3261 u111 111) u128 128)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5097 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u107 Z1828 107),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2648,(R (R (R Z7382 u16 16) u64 64) u128 128),Z2648,Z2648⟩,Z3656⟩,⟨⟨Z1114,(R Z5373 u84 84),Z1114,Z1114⟩,⟨(R u38 Z2052 38),Z6678,(R u38 Z2052 38),(R u38 Z2052 38)⟩,⟨Z2834,Z7559,Z2834,Z2834⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4556,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1342,Z5758,Z1342,Z1342⟩,⟨(R u107 Z2276 107),Z6961,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3087,(R (R Z7845 u64 64) u128 128),Z3087,Z3087⟩⟩,⟨⟨(R Z485 u12 12),(R Z4798 u84 84),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R u93 Z1549 93),Z6014,(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R u113 Z2514 113),(R (R Z7271 u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3376⟩,⟨⟨(R Z932 u84 84),(R Z5151 u78 78),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1879,Z6374,Z1879,Z1879⟩,⟨(R Z2679 u84 84),Z7408,(R Z2679 u84 84),(R Z2679 u84 84)⟩,Z3733⟩,⟨⟨(R u24 (R u23 Z1149 23) 24),(R Z5407 u84 84),(R u24 (R u23 Z1149 23) 24),(R u24 (R u23 Z1149 23) 24)⟩,⟨Z2080,(R Z6765 u16 16),Z2080,Z2080⟩,⟨Z2869,Z7613,Z2869,Z2869⟩,Z4032⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4128 u78 78) u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 (R u23 Z1154 23) 24),(R Z5412 u84 84),(R u24 (R u23 Z1154 23) 24),(R u24 (R u23 Z1154 23) 24)⟩,⟨Z2085,(R Z6773 u16 16),Z2085,Z2085⟩,⟨(R Z2889 u88 88),Z7624,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u65 Z232 65),Z4569,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1347,Z5770,Z1347,Z1347⟩,⟨(R u45 Z2301 45),(R (R Z6970 u64 64) u128 128),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R Z3100 u128 128)⟩,⟨⟨(R u76 Z500 76),Z4811,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R Z1571 u78 78),(R Z6038 u16 16),(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u113 Z2519 113),(R (R Z7286 u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3418⟩,⟨⟨(R u27 (R u23 Z954 23) 27),(R Z5156 u78 78),(R u27 (R u23 Z954 23) 27),(R u27 (R u23 Z954 23) 27)⟩,⟨Z1886,(R (R Z6398 u64 64) u128 128),Z1886,Z1886⟩,⟨(R u113 Z2708 113),Z7418,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4182 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 (R u23 Z1210 23) 24),Z5474,(R u24 (R u23 Z1210 23) 24),(R u24 (R u23 Z1210 23) 24)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6838 u64 64) u128 128),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2960,Z7721,Z2960,Z2960⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z4612,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R u27 Z1382 27),Z5786,(R u27 Z1382 27),(R u27 Z1382 27)⟩,⟨(R u45 Z2333 45),Z7025,(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u76 (R Z616 u75 75) 76),Z4873,(R u76 (R Z616 u75 75) 76),(R u76 (R Z616 u75 75) 76)⟩,⟨Z1654,Z6126,Z1654,Z1654⟩,⟨(R u113 Z2551 113),(R Z7315 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3547⟩,⟨⟨Z1004,(R Z5180 u78 78),Z1004,Z1004⟩,⟨(R u38 Z1962 38),Z6558,(R u38 Z1962 38),(R u38 Z1962 38)⟩,⟨Z2764,Z7459,Z2764,Z2764⟩,Z3814⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4294 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1287 93),Z5612,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u43 Z2213 43),Z6906,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2989,(R (R Z7768 u64 64) u128 128),Z2989,Z2989⟩⟩,⟨⟨Z366,Z4712,Z366,Z366⟩,⟨(R u76 Z1458 76),Z5854,(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨(R Z2457 u16 16),(R Z7184 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3209⟩,⟨⟨(R (R u79 (R (R Z776 u75 75) u77 77) 79) u111 111),(R (R Z5081 u78 78) u84 84),(R (R u79 (R (R Z776 u75 75) u77 77) 79) u111 111),(R (R u79 (R (R Z776 u75 75) u77 77) 79) u111 111)⟩,⟨(R Z1778 u102 102),Z6218,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u113 Z2612 113),(R Z7353 u16 16),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3614⟩,⟨⟨(R u24 Z1099 24),(R Z5322 u84 84),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z2035,Z6630,Z2035,Z2035⟩,⟨(R u23 Z2802 23),Z7525,(R u23 Z2802 23),(R u23 Z2802 23)⟩,Z3866⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4430,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1324,Z5646,Z1324,Z1324⟩,⟨(R u43 Z2245 43),Z6936,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u107 Z3033 107),(R (R Z7822 u64 64) u128 128),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R Z404 u88 88),(R Z4765 u78 78),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1532,Z5954,Z1532,Z1532⟩,⟨(R u49 Z2500 49),Z7241,(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3324⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5117 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1853,Z6322,Z1853,Z1853⟩,⟨Z2654,(R Z7389 u16 16),Z2654,Z2654⟩,Z3680⟩,⟨⟨Z1130,(R Z5379 u84 84),Z1130,Z1130⟩,⟨Z2058,(R (R Z6698 u64 64) u128 128),Z2058,Z2058⟩,⟨(R Z2839 u87 87),Z7583,(R Z2839 u87 87),(R Z2839 u87 87)⟩,(R Z3978 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4150 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 (R u23 Z1158 23) 24),(R Z5417 u84 84),(R u24 (R u23 Z1158 23) 24),(R u24 (R u23 Z1158 23) 24)⟩,⟨Z2095,(R (R (R Z6778 u16 16) u64 64) u128 128),Z2095,Z2095⟩,⟨(R u49 Z2902 49),(R (R Z7629 u64 64) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z247,Z4574,Z247,Z247⟩,⟨Z1351,Z5774,Z1351,Z1351⟩,⟨(R u45 Z2312 45),Z6992,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R Z3104 u128 128)⟩,⟨⟨(R u76 Z602 76),Z4835,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u23 Z1581 23),Z6062,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u49 Z2523 49),(R (R Z7292 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3458⟩,⟨⟨(R (R Z986 u84 84) u91 91),(R Z5161 u78 78),(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨Z1890,Z6502,Z1890,Z1890⟩,⟨(R u113 Z2718 113),Z7434,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4188 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 Z1214 24),Z5480,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z2177,Z6851,Z2177,Z2177⟩,⟨Z2970,(R (R Z7729 u64 64) u128 128),Z2970,Z2970⟩⟩,⟨⟨(R u79 Z328 79),Z4620,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u27 Z1414 27),Z5798,(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u45 (R u38 Z2337 38) 45),(R (R Z7033 u64 64) u128 128),(R u45 (R u38 Z2337 38) 45),(R u45 (R u38 Z2337 38) 45)⟩,(R Z3179 u64 64)⟩,⟨⟨Z679,Z4896,Z679,Z679⟩,⟨Z1678,Z6142,Z1678,Z1678⟩,⟨(R u113 Z2555 113),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3557⟩,⟨⟨(R u24 Z1008 24),(R Z5184 u78 78),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u38 Z1969 38),Z6574,(R u38 Z1969 38),(R u38 Z1969 38)⟩,⟨Z2775,Z7474,Z2775,Z2775⟩,Z3831⟩⟩,⟨⟨⟨Z88,(R Z4302 u84 84),Z88,Z88⟩,⟨Z1309,Z5616,Z1309,Z1309⟩,⟨(R u43 Z2223 43),(R Z6917 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2993,(R (R Z7781 u64 64) u128 128),Z2993,Z2993⟩⟩,⟨⟨Z380,Z4726,Z380,Z380⟩,⟨(R u93 Z1496 93),Z5859,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2476,Z7192,Z2476,Z2476⟩,(R Z3234 u64 64)⟩,⟨⟨(R u79 Z812 79),(R (R Z5085 u78 78) u84 84),(R u79 Z812 79),(R u79 Z812 79)⟩,⟨(R Z1782 u102 102),(R Z6238 u16 16),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u113 Z2617 113),(R Z7366 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3620⟩,⟨⟨Z1105,(R Z5326 u84 84),Z1105,Z1105⟩,⟨(R Z2044 u111 111),Z6646,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2815,(R (R Z7538 u64 64) u128 128),Z2815,Z2815⟩,Z3875⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4452,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1334,Z5650,Z1334,Z1334⟩,⟨(R u107 Z2269 107),(R (R Z6945 u64 64) u128 128),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3052,(R (R Z7831 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u65 Z440 65),(R Z4786 u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1538,Z5974,Z1538,Z1538⟩,⟨(R u113 Z2507 113),Z7250,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3352⟩,⟨⟨Z904,(R Z5122 u78 78),Z904,Z904⟩,⟨Z1862,Z6338,Z1862,Z1862⟩,⟨Z2665,(R Z7393 u16 16),Z2665,Z2665⟩,Z3686⟩,⟨⟨Z1140,(R Z5388 u84 84),Z1140,Z1140⟩,⟨(R u38 Z2063 38),(R Z6715 u16 16),(R u38 Z2063 38),(R u38 Z2063 38)⟩,⟨(R u24 Z2847 24),(R (R Z7596 u64 64) u128 128),(R u24 Z2847 24),(R u24 Z2847 24)⟩,Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4166 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u23 Z1174 23),Z5464,(R u23 Z1174 23),(R u23 Z1174 23)⟩,⟨(R Z2099 u102 102),(R (R Z6792 u64 64) u128 128),(R Z2099 u102 102),(R Z2099 u102 102)⟩,⟨(R u113 Z2928 113),Z7693,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u38 Z267 38),Z4581,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1355,Z5778,Z1355,Z1355⟩,⟨(R u109 Z2322 109),Z7004,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u45 Z3119 45)⟩,⟨⟨(R u76 Z606 76),Z4861,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u79 Z1608 79),Z6082,(R u79 Z1608 79),(R u79 Z1608 79)⟩,⟨(R u49 Z2527 49),(R Z7303 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3493⟩,⟨⟨(R u24 Z994 24),(R Z5172 u78 78),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u45 Z1905 45),Z6526,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2731,(R (R Z7443 u64 64) u128 128),Z2731,Z2731⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4256 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 Z1218 24),Z5501,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2200,(R (R Z6873 u64 64) u128 128),Z2200,Z2200⟩,⟨Z2976,(R (R Z7747 u64 64) u128 128),Z2976,Z2976⟩⟩,⟨⟨(R u79 Z344 79),Z4690,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u27 Z1420 27),Z5840,(R u27 Z1420 27),(R u27 Z1420 27)⟩,⟨(R u109 Z2358 109),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3201⟩,⟨⟨(R Z694 u16 16),Z4900,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6174,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2575,(R Z7325 u16 16),Z2575,Z2575⟩,Z3572⟩,⟨⟨(R u93 Z1076 93),(R Z5190 u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2018,Z6590,Z2018,Z2018⟩,⟨(R Z2783 u102 102),(R (R Z7482 u64 64) u128 128),(R Z2783 u102 102),(R Z2783 u102 102)⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4310 u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1313,Z5636,Z1313,Z1313⟩,⟨(R u107 Z2229 107),(R Z6925 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2997,(R (R Z7790 u64 64) u128 128),Z2997,Z2997⟩⟩,⟨⟨Z386,(R (R Z4752 u78 78) u84 84),Z386,Z386⟩,⟨(R u93 Z1507 93),Z5865,(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R (R Z2484 u111 111) u128 128),(R (R Z7201 u64 64) u128 128),(R (R Z2484 u111 111) u128 128),(R (R Z2484 u111 111) u128 128)⟩,Z3255⟩,⟨⟨(R u76 Z822 76),(R Z5093 u78 78),(R u76 Z822 76),(R u76 Z822 76)⟩,⟨(R u107 Z1818 107),(R Z6278 u16 16),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2645,(R Z7377 u16 16),Z2645,Z2645⟩,Z3652⟩,⟨⟨(R u24 Z1109 24),(R Z5348 u84 84),(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨Z2049,Z6666,Z2049,Z2049⟩,⟨Z2821,Z7554,Z2821,Z2821⟩,Z3879⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4466,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1338,Z5755,Z1338,Z1338⟩,⟨(R u107 Z2273 107),Z6956,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z3077 u64 64),(R (R Z7839 u64 64) u128 128),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z476,(R Z4795 u84 84),Z476,Z476⟩,⟨(R Z1544 u29 29),Z6002,(R Z1544 u29 29),(R Z1544 u29 29)⟩,⟨(R u113 Z2511 113),(R (R Z7256 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3372⟩,⟨⟨Z927,(R Z5126 u78 78),Z927,Z927⟩,⟨Z1875,Z6362,Z1875,Z1875⟩,⟨(R Z2676 u84 84),Z7401,(R Z2676 u84 84),(R Z2676 u84 84)⟩,Z3712⟩,⟨⟨(R Z1144 u88 88),(R Z5403 u84 84),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2067,(R Z6732 u16 16),Z2067,Z2067⟩,⟨(R u24 Z2859 24),(R (R Z7604 u64 64) u128 128),(R u24 Z2859 24),(R u24 Z2859 24)⟩,Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4174 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 (R u23 Z1206 23) 24),Z5469,(R u24 (R u23 Z1206 23) 24),(R u24 (R u23 Z1206 23) 24)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6811,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2949,(R (R Z7704 u64 64) u128 128),Z2949,Z2949⟩⟩,⟨⟨(R Z294 u78 78),Z4586,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1359,Z5782,Z1359,Z1359⟩,⟨Z2329,Z7019,Z2329,Z2329⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u76 (R Z612 u75 75) 76),Z4865,(R u76 (R Z612 u75 75) 76),(R u76 (R Z612 u75 75) 76)⟩,⟨(R u24 Z1627 24),(R (R Z6098 u64 64) u128 128),(R u24 Z1627 24),(R u24 Z1627 24)⟩,⟨(R u49 Z2531 49),(R Z7310 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3521⟩,⟨⟨(R u24 Z1000 24),(R Z5176 u78 78),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u38 Z1949 38),Z6542,(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u38 Z2750 38),(R (R Z7452 u64 64) u128 128),(R u38 Z2750 38),(R u38 Z2750 38)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4275 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 Z1227 24),Z5508,(R u24 Z1227 24),(R u24 Z1227 24)⟩,⟨Z2204,(R (R Z6883 u64 64) u128 128),Z2204,Z2204⟩,⟨Z2985,(R (R Z7758 u64 64) u128 128),Z2985,Z2985⟩⟩,⟨⟨(R u24 Z356 24),Z4698,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1428,Z5845,Z1428,Z1428⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7174 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R Z3205 u128 128)⟩,⟨⟨(R (R u79 (R (R Z772 u75 75) u77 77) 79) u111 111),(R (R Z5073 u78 78) u84 84),(R (R u79 (R (R Z772 u75 75) u77 77) 79) u111 111),(R (R u79 (R (R Z772 u75 75) u77 77) 79) u111 111)⟩,⟨Z1755,Z6198,Z1755,Z1755⟩,⟨(R u113 Z2602 113),(R Z7330 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3601⟩,⟨⟨Z1095,(R Z5317 u84 84),Z1095,Z1095⟩,⟨Z2026,Z6606,Z2026,Z2026⟩,⟨Z2787,(R (R Z7488 u64 64) u128 128),Z2787,Z2787⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4359,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1317,Z5642,Z1317,Z1317⟩,⟨(R (R u107 (R Z2241 u75 75) 107) u111 111),(R Z6930 u16 16),(R (R u107 (R Z2241 u75 75) 107) u111 111),(R (R u107 (R Z2241 u75 75) 107) u111 111)⟩,⟨(R u43 (R u27 Z3009 27) 43),Z7800,(R u43 (R u27 Z3009 27) 43),(R u43 (R u27 Z3009 27) 43)⟩⟩,⟨⟨Z394,(R Z4759 u78 78),Z394,Z394⟩,⟨(R u93 (R Z1517 u77 77) 93),Z5869,(R u93 (R Z1517 u77 77) 93),(R u93 (R Z1517 u77 77) 93)⟩,⟨(R u49 Z2491 49),Z7225,(R u49 Z2491 49),(R u49 Z2491 49)⟩,(R (R Z3262 u111 111) u128 128)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5098 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1833,Z6294,Z1833,Z1833⟩,⟨Z2650,(R Z7383 u16 16),Z2650,Z2650⟩,Z3671⟩,⟨⟨Z1126,(R Z5375 u84 84),Z1126,Z1126⟩,⟨(R u38 Z2053 38),Z6682,(R u38 Z2053 38),(R u38 Z2053 38)⟩,⟨(R Z2835 u87 87),(R (R Z7560 u64 64) u128 128),(R Z2835 u87 87),(R Z2835 u87 87)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4562,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1343,Z5759,Z1343,Z1343⟩,⟨(R u107 (R u76 Z2277 76) 107),Z6962,(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨Z3092,(R (R Z7848 u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨(R u76 Z488 76),Z4803,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1550 93),Z6018,(R u93 Z1550 93),(R u93 Z1550 93)⟩,⟨(R u113 Z2515 113),Z7276,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3378⟩,⟨⟨(R Z933 u84 84),(R Z5152 u78 78),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1882,Z6382,Z1882,Z1882⟩,⟨(R Z2680 u84 84),(R (R Z7410 u64 64) u128 128),(R Z2680 u84 84),(R Z2680 u84 84)⟩,Z3735⟩,⟨⟨(R u24 (R u23 Z1150 23) 24),(R Z5408 u84 84),(R u24 (R u23 Z1150 23) 24),(R u24 (R u23 Z1150 23) 24)⟩,⟨Z2081,(R Z6766 u16 16),Z2081,Z2081⟩,⟨Z2872,(R (R Z7617 u64 64) u128 128),Z2872,Z2872⟩,Z4036⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26596 ok26596)
