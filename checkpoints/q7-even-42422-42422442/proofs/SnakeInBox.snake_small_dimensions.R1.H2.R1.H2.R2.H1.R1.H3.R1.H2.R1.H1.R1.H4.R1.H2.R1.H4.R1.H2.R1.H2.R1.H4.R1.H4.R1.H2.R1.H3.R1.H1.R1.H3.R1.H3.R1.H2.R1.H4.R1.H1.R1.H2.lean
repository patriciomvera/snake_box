import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1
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
private def s18771 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 1008908577555300380) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3557187621) (lf 765702099828031524) (lf 3557187621) (lf 3557187621)) (lf 6510321741) (lf 927848735823216664)) (node (node (lf 43432789811215) (lf 1144008871808172072) (lf 43432789811215) (lf 43432789811215)) (lf 173726729928748) (lf 16040943787) (lf 954870335600754742)) (node (node (lf 10330573028832560971784) (lf 7600896327959819272246) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 128107132035209) (lf 16779215068) (lf 8264952072126085890064)) (node (node (lf 57728185999399) (lf 114358336749576) (lf 57728185999399) (lf 57728185999399)) (lf 9003002018649834406084) (lf 3391829) (lf 8264961083723387158552))) (node (node (node (lf 11074084997) (lf 1008893184392364062) (lf 11074084997) (lf 11074084997)) (node (lf 134702322458773) (lf 101166210285606) (lf 134702322458773) (lf 134702322458773)) (lf 1827023) (lf 113262784528412)) (node (node (lf 88520417992845) (lf 1008922871206674472) (lf 88520417992845) (lf 88520417992845)) (lf 12819325111) (lf 17114718443) (lf 954875284275494988)) (node (node (lf 12550627475) (lf 7822338323837052616762) (lf 12550627475) (lf 12550627475)) (lf 8117504253868195217548) (lf 3482023) (lf 83565568294936)) (node (node (lf 15772115115) (lf 10738565132) (lf 15772115115) (lf 15772115115)) (lf 2023641) (lf 3514795) (lf 9371873814539030609944))) (node (node (node (lf 40134926082057) (lf 7822230222052832739358) (lf 40134926082057) (lf 40134926082057)) (lf 9076653869361651925142) (lf 1925351) (lf 1144003926154002462)) (node (node (lf 15944596496389) (lf 7822257251347178405932) (lf 15944596496389) (lf 15944596496389)) (lf 1614019) (lf 16443547829) (lf 8264825971336519286800)) (node (node (lf 123705863954585) (lf 87970326142988) (lf 123705863954585) (lf 123705863954585)) (lf 44535523155985) (lf 3522845) (lf 7822131139562495524888)) (node (node (lf 11611226252) (lf 114358605185036) (lf 11611226252) (lf 11611226252)) (lf 729161) (lf 3416479) (lf 98959536488476))) (node (node (node (lf 42334217707533) (lf 9371846796239801221150) (lf 42334217707533) (lf 42334217707533)) (lf 12416622745) (lf 1892455) (lf 954870334929666092)) (node (node (lf 2080579607) (lf 7822239241346715402292) (lf 2080579607) (lf 2080579607)) (lf 8412670172895966150788) (lf 1693418338862694456) (lf 9371657637358869921808)) (node (node (lf 1026919682631049378) (lf 6125057697579801018376) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 15101206733) (lf 3391803) (lf 7822194189957278826520)) (node (node (lf 167129056083984) (lf 11007164452) (lf 167129056083984) (lf 167129056083984)) (lf 1007643) (lf 918841536031588368) (lf 1008900880973791260)))) (node (node (node (node (lf 1335429) (lf 1144024264971190300) (lf 1335429) (lf 1335429)) (node (lf 3825639445) (lf 90167201628196) (lf 3825639445) (lf 3825639445)) (lf 6241755165) (lf 89620801110044)) (node (node (lf 10671480967) (lf 1144013269854748712) (lf 10671480967) (lf 10671480967)) (lf 69823216705567) (lf 1639370194860933164) (lf 1144021519950659638)) (node (node (lf 101715631349897) (lf 8265042165009354391606) (lf 101715631349897) (lf 101715631349897)) (lf 1663051) (lf 2089087) (lf 8264961079325340647440)) (node (node (lf 57727649128485) (lf 720654015100207116) (lf 57727649128485) (lf 57727649128485)) (lf 9003002017000365523092) (lf 3359063) (lf 7600896311467144855576))) (node (node (node (lf 11074183301) (lf 6862963501421172195358) (lf 11074183301) (lf 11074183301)) (node (lf 1098979476296204436) (lf 11409391658) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 12986944728738600517712) (lf 139651063988252)) (node (node (lf 114909770817677) (lf 7527082324569524437036) (lf 114909770817677) (lf 114909770817677)) (lf 140200551866527) (lf 1949928) (lf 1008919579315667022)) (node (node (lf 10478164980977407000588) (lf 8265096210403906191418) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 990906280989720716) (lf 3440913) (lf 900803493189877784)) (node (node (lf 3020251173) (lf 90169349013516) (lf 3020251173) (lf 3020251173)) (lf 2023647) (lf 3244397) (lf 86864103194652))) (node (node (node (lf 684626317392527492) (lf 7379517371482252951582) (lf 684626317392527492) (lf 684626317392527492)) (lf 31339772813337) (lf 1925315) (lf 107214597963816)) (node (node (lf 46732801187861) (lf 7822320301741961707564) (lf 46732801187861) (lf 46732801187861)) (lf 46734412161093) (lf 1040503) (lf 774698303697944592)) (node (node (lf 10805780625) (lf 1826976) (lf 10805780625) (lf 10805780625)) (lf 53331750395977) (lf 3473695) (lf 810731499300388888)) (node (node (lf 12819193999) (lf 7674728318260832927758) (lf 12819193999) (lf 12819193999)) (lf 14564368585) (lf 3441023) (lf 112155286634524))) (node (node (node (lf 95117487743109) (lf 7822347315643144585246) (lf 95117487743109) (lf 95117487743109)) (lf 3959840795) (lf 15638257831) (lf 878301994975412276)) (node (node (lf 12282175639) (lf 7822257255745224917044) (lf 12282175639) (lf 12282175639)) (lf 15503794375) (lf 2056315) (lf 954842291477217296)) (node (node (lf 1368103) (lf 90169080578056) (lf 1368103) (lf 1368103)) (lf 15101206673) (lf 3375433) (lf 6862999526919656341528)) (node (node (lf 102816619602099) (lf 11946688562) (lf 102816619602099) (lf 102816619602099)) (lf 1810635) (lf 1008913528579162128) (lf 1008905279020367900)))) (node (node (node (node (lf 1335435) (lf 1008919572671741980) (lf 1335435) (lf 1335435)) (node (lf 64324987297813) (lf 101166076067876) (lf 64324987297813) (lf 64324987297813)) (lf 14832804045) (lf 94568939094044)) (node (node (lf 9346855575561) (lf 918836583665713192) (lf 9346855575561) (lf 9346855575561)) (lf 12819325087) (lf 16040943823) (lf 954870335869190202)) (node (node (lf 7969822190145161576584) (lf 9371864823832450269238) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 15772278987) (lf 115457101795695841518534718) (lf 8264979093723850162192)) (node (node (lf 31339370061833) (lf 720657313635139596) (lf 31339370061833) (lf 31339370061833)) (lf 729111) (lf 3359067) (lf 7822320290746845429784))) (node (node (node (lf 11208302727) (lf 7822194193255813709854) (lf 11208302727) (lf 11208302727)) (node (lf 93696104730989123407757334) (lf 12348489776) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1585320401457315920) (lf 819744752982736926)) (node (node (lf 936836693155233932) (lf 9371756731943835041836) (lf 936836693155233932) (lf 936836693155233932)) (lf 12819308705) (lf 16577896691) (lf 1144037463741677664)) (node (node (lf 10551960982613777399822) (lf 8265096218100487585864) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 8781650092566125297862) (lf 3408153) (lf 1008889885857382424)) (node (node (lf 3288702989) (lf 765688909715030028) (lf 3288702989) (lf 3288702989)) (lf 1777753) (lf 3408249) (lf 837756396002066460))) (node (node (node (lf 900803498022609028) (lf 8264961087021922041886) (lf 900803498022609028) (lf 900803498022609028)) (lf 3825655833) (lf 7047258181) (lf 123158389325864)) (node (node (lf 117110136316053) (lf 8265060173910305767468) (lf 117110136316053) (lf 117110136316053)) (lf 125908377215173) (lf 16577880247) (lf 954842291477118992)) (node (node (lf 417827) (lf 7674476113383164837896) (lf 417827) (lf 417827)) (lf 114912858317001) (lf 3244337) (lf 1008889885857480728)) (node (node (lf 16040583335) (lf 10738630676) (lf 16040583335) (lf 16040583335)) (lf 14564270233) (lf 107212047613968) (lf 139646432772124))) (node (node (node (lf 918813498284261508) (lf 9371954882630858309662) (lf 918813498284261508) (lf 918813498284261508)) (lf 855786745484361882) (lf 1908841) (lf 927848737702264884)) (node (node (lf 12282224791) (lf 9371846808334429126708) (lf 12282224791) (lf 12282224791)) (lf 1646665) (lf 2056435) (lf 6862963493724590800912)) (node (node (lf 26940786663461) (lf 91268592222216) (lf 26940786663461) (lf 26940786663461)) (lf 1728707) (lf 3375437) (lf 7822230218754297856024)) (node (node (lf 133603213631667) (lf 13154648132) (lf 133603213631667) (lf 133603213631667)) (lf 1826971) (lf 878288798956634136) (lf 918834384642424860)))) (node (node (node (node (lf 7158066364012550996100) (lf 774706000279437342) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 134702322573461) (lf 828753594659766310) (lf 134702322573461) (lf 134702322573461)) (lf 778319) (lf 107214597963804)) (node (node (lf 10035389073414974177288) (lf 1144016568389681192) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 17114325175) (lf 1958119) (lf 954873085252239432)) (node (node (lf 3959676955) (lf 9371900852629469298742) (lf 3959676955) (lf 3959676955)) (lf 51132458639373) (lf 1148555359906676926) (lf 8265096187314162008080)) (node (node (lf 1400875) (lf 801728703997820940) (lf 1400875) (lf 1400875)) (lf 974871) (lf 3375457) (lf 8265060162915189489688))) (node (node (node (lf 1122313) (lf 6862999530218191224862) (lf 1122313) (lf 1122313)) (node (lf 105015642841239) (lf 101167015591986) (lf 105015642841239) (lf 105015642841239)) (lf 1013431976714698912) (lf 918841536971112478)) (node (node (lf 12013707411) (lf 7822239236948668891180) (lf 12013707411) (lf 12013707411)) (lf 1556640) (lf 7852433461) (lf 6641512492847125954576)) (node (node (lf 8191210140627843104910) (lf 8265096221399022469198) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 8781650092016033906830) (lf 3522841) (lf 6641539518842936737816)) (node (node (lf 7315234853) (lf 9395634188) (lf 7315234853) (lf 7315234853)) (lf 5973385241) (lf 3506553) (lf 954849988058529820))) (node (node (node (lf 13624500363) (lf 8264979101420431556638) (lf 13624500363) (lf 13624500363)) (lf 3825541145) (lf 15638241445) (lf 918841537910636588)) (node (node (lf 954862087250813074) (lf 8265096202707324796972) (lf 954862087250813074) (lf 954862087250813074)) (lf 8412670172896167502018) (lf 1144050111280365750) (lf 6641539514444890226704)) (node (node (lf 1466531) (lf 8559955857719852957704) (lf 1466531) (lf 1466531)) (lf 15101206735) (lf 3408183) (lf 6862963498122637312024)) (node (node (lf 130854635782286) (lf 101165002326036) (lf 130854635782286) (lf 130854635782286)) (lf 680011) (lf 878300893047848976) (lf 900814488306286620))) (node (node (node (lf 918828891648401540) (lf 900814488306286632) (lf 918828891648401540) (lf 918828891648401540)) (lf 3959857197) (lf 15638241481) (lf 837769597188259894)) (node (node (lf 10330573011789929414664) (lf 9371900851529957670964) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 99135164195684672269221896) (lf 17114816747) (lf 9371720687753653223440)) (node (node (lf 31339370061863) (lf 97865662087176) (lf 31339370061863) (lf 31339370061863)) (lf 64327135043605) (lf 3440975) (lf 7379517368183718068248)) (node (node (lf 8929061900174174208146) (lf 747687701318516772) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 2056347) (lf 878301993096364056) (lf 1144014369366392860))))) (node (node (node (node (node (lf 1106053) (lf 1144016568389681180) (lf 1106053) (lf 1106053)) (node (lf 3557187605) (lf 765702103854563364) (lf 3557187605) (lf 3557187605)) (lf 6510321693) (lf 954870333587488792)) (node (node (lf 10671497359) (lf 819754091852234792) (lf 10671497359) (lf 10671497359)) (lf 1564735) (lf 16846250155) (lf 1008906383028650038)) (node (node (lf 101715094462613) (lf 7822257256844736544822) (lf 101715094462613) (lf 101715094462613)) (lf 8560262142083443769540) (lf 2048220) (lf 9371756716550672252944)) (node (node (lf 57727112241161) (lf 127552476479496) (lf 57727112241161) (lf 57727112241161)) (lf 8117540287063797563540) (lf 3424597) (lf 9371765728147973521432))) (node (node (node (lf 10000375941) (lf 1144001175226744862) (lf 10000375941) (lf 10000375941)) (node (lf 828761849185206420) (lf 127554489745446) (lf 828761849185206420) (lf 828761849185206420)) (lf 2089183) (lf 116559171977244)) (node (node (lf 114909770817679) (lf 6715425585324827770924) (lf 114909770817679) (lf 114909770817679)) (lf 105015911309471) (lf 17114718439) (lf 1008918479804039244)) (node (node (lf 12550627467) (lf 9371864826031473524794) (lf 12550627467) (lf 12550627467)) (lf 936861435992506508) (lf 3514795) (lf 774702701744455704)) (node (node (lf 8633913990596238000266) (lf 6272631652368769122316) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 1777815) (lf 3539297) (lf 8265096191712208519192))) (node (node (node (lf 84122371432583) (lf 8264952079822667284510) (lf 84122371432583) (lf 84122371432583)) (lf 9076653868811560468630) (lf 1990887) (lf 1144021518340046878)) (node (node (lf 29139004497941) (lf 8264979109117012951084) (lf 29139004497941) (lf 29139004497941)) (lf 1630403) (lf 16443416757) (lf 9371630615761105649680)) (node (node (lf 10805829777) (lf 122606285062156) (lf 10805829777) (lf 10805829777)) (lf 53331750412361) (lf 3359007) (lf 8264852997332330070040)) (node (node (lf 11611177100) (lf 87970460073998) (lf 11611177100) (lf 11611177100)) (lf 5973286937) (lf 3359103) (lf 100059182333980))) (node (node (node (lf 42334217805837) (lf 7822338308443889827870) (lf 42334217805837) (lf 42334217805837)) (lf 101717040857240) (lf 16040927463) (lf 1008900885470511148)) (node (node (lf 3691192343) (lf 8264961099116549947444) (lf 3691192343) (lf 3691192343)) (lf 1630279) (lf 13872483031964266987576) (lf 774698303698042896)) (node (node (lf 1026915284114751620) (lf 738665108900970504) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 14027432081) (lf 3178813) (lf 8264916047727113371672)) (node (node (lf 1466419) (lf 11141382182) (lf 1466419) (lf 1466419)) (lf 104576584825608356753915930) (lf 927848735286345744) (lf 1144008871808172060)))) (node (node (node (node (lf 1597573) (lf 954875276826345500) (lf 1597573) (lf 1597573)) (node (lf 3557072917) (lf 11006246948) (lf 3557072917) (lf 3557072917)) (lf 15101305045) (lf 107212987154460)) (node (node (lf 13892837519) (lf 837769590141796392) (lf 13892837519) (lf 13892837519)) (lf 69823216672799) (lf 1957999) (lf 900827140340645946)) (node (node (lf 119309428072601) (lf 9371846809433940754486) (lf 119309428072601) (lf 119309428072601)) (lf 5302231115) (lf 14093884496544902529118) (lf 9371765723749927010320)) (node (node (lf 31338833158153) (lf 6789041407241773760524) (lf 31338833158153) (lf 31338833158153)) (lf 729171) (lf 3408215) (lf 7822257240352062128152))) (node (node (node (lf 13221666949) (lf 7379472335485979164702) (lf 13221666949) (lf 13221666949)) (node (lf 1499191) (lf 11945787440) (lf 1499191) (lf 1499191)) (lf 12986944728738600517712) (lf 107212987236382)) (node (node (lf 114909770817673) (lf 7600869300864496861228) (lf 114909770817673) (lf 114909770817673)) (lf 12819292319) (lf 1949904) (lf 1144027568137027662)) (node (node (lf 1302559) (lf 9371900854828492554298) (lf 1302559) (lf 1302559)) (lf 100949364644900102929465414) (lf 3457297) (lf 918817891967795224)) (node (node (lf 3020251149) (lf 765688905688498188) (lf 3020251149) (lf 3020251149)) (lf 2023623) (lf 3482023) (lf 774706000279355420))) (node (node (node (lf 7379382255801213173892) (lf 7527091324072197799966) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 3825655861) (lf 1990851) (lf 107214866432040)) (node (node (lf 117108257235091) (lf 8265042159511796252716) (lf 117108257235091) (lf 117108257235091)) (lf 55530505183301) (lf 974903) (lf 819734300642738192)) (node (node (lf 15100813465) (lf 720652915320127496) (lf 15100813465) (lf 15100813465)) (lf 44535388905489) (lf 3490079) (lf 819738698689347608)) (node (node (lf 16040583339) (lf 114358739402766) (lf 16040583339) (lf 16040583339)) (lf 14564368537) (lf 3506559) (lf 113254932480028))) (node (node (node (lf 112711552868493) (lf 8265069173412979130398) (lf 112711552868493) (lf 112711552868493)) (lf 8254873651) (lf 16040911015) (lf 878304193998700596)) (node (node (lf 10671546515) (lf 8264979113515059462196) (lf 10671546515) (lf 10671546515)) (lf 13490512007) (lf 8523833459) (lf 1008885487810969616)) (node (node (lf 12282290311) (lf 747672308155727880) (lf 12282290311) (lf 12282290311)) (lf 8265082710607389065360) (lf 3408201) (lf 7379508360984463310872)) (node (node (lf 133602945179827) (lf 12349341752) (lf 133602945179827) (lf 133602945179827)) (lf 2056413) (lf 1144021517400522768) (lf 1144013269854748700)))) (node (node (node (node (lf 1597579) (lf 1008922871206674460) (lf 1597579) (lf 1597579)) (node (lf 101716973740197) (lf 114360215797796) (lf 101716973740197) (lf 101716973740197)) (lf 1810645) (lf 107213926793244)) (node (node (lf 26939175854093) (lf 927843783054671912) (lf 26939175854093) (lf 26939175854093)) (lf 17114325179) (lf 1958123) (lf 1008913531397734458)) (node (node (lf 1269787) (lf 8265069186607118663734) (lf 1269787) (lf 1269787)) (lf 8634004080183119200394) (lf 140204310388927) (lf 9371783738148436525072)) (node (node (lf 57728186064937) (lf 6051198665889813790732) (lf 57728186064937) (lf 57728186064937)) (lf 680007) (lf 3391835) (lf 8265042148516679974936))) (node (node (node (lf 11208417415) (lf 8264916051025648255006) (lf 11208417415) (lf 11208417415)) (node (lf 105015777091751) (lf 15570108464) (lf 105015777091751) (lf 105015777091751)) (lf 123709622460577) (lf 878301993499017246)) (node (node (lf 936836693155233928) (lf 6863008545114027376684) (lf 936836693155233928) (lf 936836693155233928)) (lf 12752191648) (lf 16443662515) (lf 684626310076760080)) (node (node (lf 10551960982613777367054) (lf 9371900862525073948744) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 8191291231262545068174) (lf 3424537) (lf 1143997876691763224)) (node (node (lf 7315267629) (lf 828739301008605196) (lf 7315267629) (lf 7315267629)) (lf 6510288981) (lf 3424633) (lf 900806791724777500))) (node (node (node (lf 11476770955) (lf 9371765731446508404766) (lf 11476770955) (lf 11476770955)) (lf 31339638497305) (lf 7315693637) (lf 810742501865848876)) (node (node (lf 117110136283269) (lf 9371864818334892130348) (lf 117110136283269) (lf 117110136283269)) (lf 117111478853765) (lf 17114783975) (lf 1008885487810871312)) (node (node (lf 1351843) (lf 76974940848136) (lf 1351843) (lf 1351843)) (lf 123709085573325) (lf 3309873) (lf 1143997876691861528)) (node (node (lf 16040583311) (lf 90169885884436) (lf 16040583311) (lf 16040583311)) (lf 761931) (lf 878288798419763216) (lf 810742494416699420))) (node (node (node (lf 7527046280383705464964) (lf 810742494416699432) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 1126004372998078634) (lf 7047028777) (lf 954870335466537012)) (node (node (lf 12282159239) (lf 7822338320538517733428) (lf 12282159239) (lf 12282159239)) (lf 40136939708425) (lf 2056427) (lf 7379472327789397770256)) (node (node (lf 31338833174565) (lf 828737101985349640) (lf 31338833174565) (lf 31338833174565)) (lf 1990867) (lf 3391821) (lf 8264952076524132401176)) (node (node (lf 6863008549520194945170) (lf 13959954512) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 2056403) (lf 107212584583192) (lf 927841584031383580)))) (node (node (node (node (lf 4630814725) (lf 810734797835272222) (lf 4630814725) (lf 4630814725)) (node (lf 101716973625493) (lf 1044926379994775590) (lf 101716973625493) (lf 101716973625493)) (lf 1040479) (lf 107214866432028)) (node (node (lf 10035389090457605750796) (lf 954873077803057192) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 1564831) (lf 17114718415) (lf 1008916280780783688)) (node (node (lf 10671579283) (lf 9371954895824997842998) (lf 10671579283) (lf 10671579283)) (lf 100344237589254090412032012) (lf 1148553160883421374) (lf 9371900831738748370960)) (node (node (lf 12550774955) (lf 855771899526365196) (lf 12550774955) (lf 12550774955)) (lf 103367511432038938879508502) (lf 3408225) (lf 9371864807339775852568))) (node (node (node (lf 22541666230281) (lf 7379508364282998194206) (lf 22541666230281) (lf 22541666230281)) (node (lf 135802505322675) (lf 114361960628286) (lf 135802505322675) (lf 135802505322675)) (lf 1013431976446263456) (lf 927848736225869854)) (node (node (lf 7748434236364146507923) (lf 8264961094718503436332) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12752191648) (lf 16443662549) (lf 6715299469142098378768)) (node (node (lf 8191210140627843072142) (lf 9371900865823608832078) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 1712209) (lf 3375389) (lf 6715326495137909162008)) (node (node (lf 7315234829) (lf 828739304498331660) (lf 7315234829) (lf 7315234829)) (lf 6510288969) (lf 3539321) (lf 1008893184392282140))) (node (node (node (lf 1155085) (lf 9371783745845017919518) (lf 1155085) (lf 1155085)) (lf 12416639157) (lf 16443547845) (lf 954857684640038947)) (node (node (lf 954862087049461892) (lf 9371900847131911159852) (lf 954862087049461892) (lf 954862087049461892)) (lf 7822338331541218279556) (lf 7986815033) (lf 6715326490739862650896)) (node (node (lf 99517413499013) (lf 81372987424776) (lf 99517413499013) (lf 99517413499013)) (lf 14027448465) (lf 3424567) (lf 7379472332187444281368)) (node (node (lf 130854635749518) (lf 107762072190996) (lf 130854635749518) (lf 130854635749518)) (lf 679963) (lf 878301992559493136) (lf 918828887084204060))) (node (node (node (lf 1171471) (lf 927836086473162792) (lf 1171471) (lf 1171471)) (lf 3959857181) (lf 128108541542600) (lf 878304194132918326)) (node (node (lf 10330573028832560988180) (lf 9371954894725486215220) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 99135754527527676485877768) (lf 17114816699) (lf 6715425569931664982032)) (node (node (lf 26940786663433) (lf 8560117987306438590472) (lf 26940786663433) (lf 26940786663433)) (lf 102762974726248130400632900) (lf 3457359) (lf 7527091320773662916632)) (node (node (lf 8929061901273685835922) (lf 6789149506826970382372) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 9224371956932425629850) (lf 878304192119652376) (lf 900822184887795740))))) (node (node (node (node (node (lf 1138821) (lf 954873077803057180) (lf 1138821) (lf 1138821)) (node (lf 7852171315) (lf 828752495148138532) (lf 7852171315) (lf 7852171315)) (lf 6241820749) (lf 1008913529116033048)) (node (node (lf 13892722831) (lf 837768490630152232) (lf 13892722831) (lf 13892722831)) (lf 34638576148511) (lf 15772246187) (lf 1008913531129298998)) (node (node (lf 101715094462601) (lf 8264979114614571089974) (lf 101715094462601) (lf 101715094462601)) (lf 7969930299079227113608) (lf 16779215068) (lf 6863008529720864587792)) (node (node (lf 31339370061861) (lf 9127690248) (lf 31339370061861) (lf 31339370061861)) (lf 9003002018649834406036) (lf 3473749) (lf 7379535382582227583000))) (node (node (node (lf 11074117765) (lf 6641602572536254922782) (lf 11074117765) (lf 11074117765)) (node (lf 1098979476296319140) (lf 93465736511530) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 1826975) (lf 116561319460892)) (node (node (lf 88520417976457) (lf 6862999537914772619308) (lf 88520417976457) (lf 88520417976457)) (lf 12819325087) (lf 17114718415) (lf 1144026468625399884)) (node (node (lf 837756402512576650) (lf 7822347331036307374138) (lf 837756402512576650) (lf 837756402512576650)) (lf 990906280989769868) (lf 3547567) (lf 810731499300290584)) (node (node (lf 1417261) (lf 738667307924226060) (lf 1417261) (lf 1417261)) (lf 2023635) (lf 3228009) (lf 9371900836136794882072))) (node (node (node (lf 110511187370119) (lf 9371756724247253647390) (lf 110511187370119) (lf 110511187370119)) (lf 1515577) (lf 1892547) (lf 94568939094056)) (node (node (lf 46731190542357) (lf 9371783753541599313964) (lf 46731190542357) (lf 46731190542357)) (lf 1663171) (lf 1103514964915290292) (lf 711647907975233552)) (node (node (lf 123705863954577) (lf 1310803) (lf 123705863954577) (lf 123705863954577)) (lf 44535523123217) (lf 3408159) (lf 9371657641756916432920)) (node (node (lf 11476983951) (lf 936836692953399310) (lf 11476983951) (lf 11476983951)) (lf 729113) (lf 3383707) (lf 102258474024988))) (node (node (node (lf 95117487743115) (lf 8265060166213724373022) (lf 95117487743115) (lf 95117487743115)) (lf 1531963) (lf 16577798375) (lf 1008913530458210348)) (node (node (lf 3691241495) (lf 9371765743541136310324) (lf 3691241495) (lf 3691241495)) (lf 5302198343) (lf 1693418338057388088) (lf 810727101253877776)) (node (node (lf 1026919682161262724) (lf 6789140484234552836104) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 15101206729) (lf 3547567) (lf 9371720692151699734552)) (node (node (lf 32439284441139) (lf 11409817642) (lf 32439284441139) (lf 32439284441139)) (lf 1827037) (lf 954852740864573456) (lf 837768490630152220)))) (node (node (node (node (lf 1138823) (lf 1008918473160097820) (lf 1138823) (lf 1138823)) (node (lf 7852171301) (lf 97867541135396) (lf 7852171301) (lf 7852171301)) (lf 15101305037) (lf 10939072540)) (node (node (lf 7600770206283894702214) (lf 1008906378532012072) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 12819325111) (lf 69826438324303) (lf 918841538850160698)) (node (node (lf 119309428007049) (lf 7822338321638029361206) (lf 119309428007049) (lf 119309428007049)) (lf 13893214411) (lf 14093884496544902398014) (lf 7527109330774125920272)) (node (node (lf 57728185999397) (lf 7674485122781442850828) (lf 57728185999397) (lf 57728185999397)) (lf 729159) (lf 3424599) (lf 8264979098121896673304))) (node (node (node (lf 13221798021) (lf 7527046288075924013086) (lf 13221798021) (lf 13221798021)) (node (lf 93696104730989123407855638) (lf 1044936275599491120) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1585320401457348696) (lf 878296495940796446)) (node (node (lf 720655664502898824) (lf 7822230229749414133804) (lf 720655664502898824) (lf 720655664502898824)) (lf 17114325175) (lf 15973810384) (lf 1008922877850550356)) (node (node (lf 10551960965571011592206) (lf 9371954898024021098554) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 100948774286038799349235726) (lf 3522833) (lf 927825091356753944)) (node (node (lf 7315234859) (lf 7231889365801174908940) (lf 7315234859) (lf 7315234859)) (lf 2023575) (lf 3252619) (lf 810734797835190300))) (node (node (node (lf 900803497552822404) (lf 7600878300367170224158) (lf 900803497552822404) (lf 900803497552822404)) (lf 31339772715033) (lf 1597603) (lf 109964249595944)) (node (node (lf 99516071190661) (lf 7600977387255553949740) (lf 99516071190661) (lf 99516071190661)) (lf 97926681115943859833552900) (lf 8523800631) (lf 837748699420655632)) (node (node (lf 15100813457) (lf 6272523563778688778248) (lf 15100813457) (lf 15100813457)) (lf 53331750395921) (lf 3522847) (lf 837753097467265048)) (node (node (lf 16040419471) (lf 855771900063236116) (lf 16040419471) (lf 16040419471)) (lf 15101272265) (lf 3539327) (lf 116553870016540))) (node (node (node (lf 112711552835717) (lf 8265096195010743402526) (lf 112711552835717) (lf 112711552835717)) (lf 34638576115755) (lf 16577781927) (lf 900827139937992756)) (node (node (lf 12282159251) (lf 9371783757939645825076) (lf 12282159251) (lf 12282159251)) (lf 15503843527) (lf 8523833403) (lf 6641602564839673528336)) (node (node (lf 15503646887) (lf 6789149491433807593480) (lf 15503646887) (lf 15503646887)) (lf 696403) (lf 3424585) (lf 7527082313574408159256)) (node (node (lf 102816485367955) (lf 12751994942) (lf 102816485367955) (lf 102816485367955)) (lf 1810587) (lf 107212584484888) (lf 837769590141796380)))) (node (node (node (node (lf 1335443) (lf 1144030862041055260) (lf 1335443) (lf 1335443)) (node (lf 134702591025331) (lf 127554355527716) (lf 134702591025331) (lf 134702591025331)) (lf 1810637) (lf 107214463729692)) (node (node (lf 26939175854089) (lf 954865381221548072) (lf 26939175854089) (lf 26939175854089)) (lf 1564855) (lf 17114718439) (lf 918844288233209928)) (node (node (lf 2080612379) (lf 9371873831031705026614) (lf 2080612379) (lf 2080612379)) (lf 1679437) (lf 1148555360443678942) (lf 7822320286348798918672)) (node (node (lf 57727649128457) (lf 666609713886167052) (lf 57727649128457) (lf 57727649128457)) (lf 679959) (lf 3490139) (lf 9371846792941266337816))) (node (node (node (lf 13356032135) (lf 9371720695450234617886) (lf 13356032135) (lf 13356032135)) (node (lf 101717107859607) (lf 884784) (lf 101717107859607) (lf 101717107859607)) (lf 1013431976714764496) (lf 878304192522305566)) (node (node (lf 936836693155217544) (lf 7527091331768779194412) (lf 936836693155217544) (lf 936836693155217544)) (lf 1556664) (lf 9224480056519836713138) (lf 5829855753602429288464)) (node (node (lf 86441664369572064459407374) (lf 8265096220299510841420) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 8781650092566125297806) (lf 3473689) (lf 711652306692849688)) (node (node (lf 59926672416781) (lf 936825693676109836) (lf 59926672416781) (lf 59926672416781)) (lf 5973385289) (lf 3449251) (lf 918821190502694940))) (node (node (node (lf 10403045515) (lf 7379535385880762466334) (lf 10403045515) (lf 10403045515)) (lf 3825639465) (lf 16443580645) (lf 878300894926897196)) (node (node (lf 810731505810817156) (lf 7822347323339725979692) (lf 810731505810817156) (lf 810731505810817156)) (lf 117111747289221) (lf 17114783927) (lf 1143993478645252112)) (node (node (lf 1368227) (lf 720654014831771656) (lf 1368227) (lf 1368227)) (lf 14027448525) (lf 3162419) (lf 6641602569237720039448)) (node (node (lf 104465014505614) (lf 9932505108) (lf 104465014505614) (lf 104465014505614)) (lf 1007709) (lf 107212047712272) (lf 819749693805658140))) (node (node (node (lf 918828891648401546) (lf 819749693805658152) (lf 918828891648401546) (lf 918828891648401546)) (lf 1126004372998078618) (lf 13282128667113555558440) (lf 1008913530995081268)) (node (node (lf 1253401) (lf 8265069185507607035956) (lf 1253401) (lf 1253401)) (lf 57729259970569) (lf 2056379) (lf 7822194185559232315408)) (node (node (lf 22542605918217) (lf 1044909887320358920) (lf 22542605918217) (lf 22542605918217)) (lf 1728659) (lf 3457357) (lf 9371756720948718764056)) (node (node (lf 8929061901273753084066) (lf 15570567272) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 1728667) (lf 878296495538143256) (lf 954863182198259740)))) (node (node (node (node (lf 9463472261) (lf 819741997224230942) (lf 9463472261) (lf 9463472261)) (node (lf 134702591025317) (lf 11140464678) (lf 134702591025317) (lf 134702591025317)) (lf 778271) (lf 109964249595932)) (node (node (lf 10035389090457605734408) (lf 1008916274136809512) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 2089151) (lf 2089199) (lf 1144024269602144328)) (node (node (lf 10671579275) (lf 7822320309438543102010) (lf 10671579275) (lf 10671579275)) (lf 100344827939109294114947084) (lf 9408965512754617893054) (lf 9371954874934276915216)) (node (node (lf 15772000427) (lf 882793497290637324) (lf 15772000427) (lf 15772000427)) (lf 1827033) (lf 3440993) (lf 7822347312344609701912))) (node (node (node (lf 40133852274697) (lf 7527082316872943042590) (lf 40133852274697) (lf 40133852274697)) (node (lf 7010591510958326464662) (lf 114362363281476) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1925349) (lf 954870333990141982)) (node (node (lf 1220629) (lf 9371765739143089799212) (lf 1220629) (lf 1220629)) (lf 1507488) (lf 16443662517) (lf 6862873421732043227152)) (node (node (lf 8191210140077751713934) (lf 9371954912317672259668) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 44535523156041) (lf 3391773) (lf 6862900447727854010392)) (node (node (lf 95119232770189) (lf 101164465455116) (lf 95119232770189) (lf 95119232770189)) (lf 794713) (lf 3187075) (lf 1144001175226662940))) (node (node (node (lf 24740957921293) (lf 7822320294045380313118) (lf 24740957921293) (lf 24740957921293)) (lf 101717107974297) (lf 16443547813) (lf 954857689941966892)) (node (node (lf 954862087250813060) (lf 9371954890327439704108) (lf 954862087250813060) (lf 954862087250813060)) (lf 8412634141899923931268) (lf 1693418338862825560) (lf 6862900443329807499280)) (node (node (lf 125906229436549) (lf 882793497022201864) (lf 125906229436549) (lf 125906229436549)) (lf 123709085556937) (lf 3506487) (lf 7527046284777389129752)) (node (node (lf 26941055115281) (lf 114359142055956) (lf 26941055115281) (lf 26941055115281)) (lf 1007691) (lf 878304191582781456) (lf 927836086473162780))) (node (node (node (lf 17043571204107) (lf 954857684640038952) (lf 17043571204107) (lf 17043571204107)) (lf 3959791645) (lf 7449976939) (lf 918841538581725238)) (node (node (lf 84628054252196339615170568) (lf 7379535399074901999670) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 128107132035271) (lf 16779215068) (lf 6862999522521609830416)) (node (node (lf 57727649128487) (lf 101164197019656) (lf 57727649128487) (lf 57727649128487)) (lf 102762089264516544363790356) (lf 3539279) (lf 7600878297068635340824)) (node (node (lf 1482805) (lf 8560036937906308562980) (lf 1482805) (lf 1482805)) (lf 1810525) (lf 900827138058944536) (lf 918836583665713180))))) (node (node (node (node (node (lf 1204357) (lf 1008916274136809500) (lf 1204357) (lf 1204357)) (node (lf 64324987412517) (lf 1044925280483147812) (lf 64324987412517) (lf 64324987412517)) (lf 6241820701) (lf 1144021517937393688)) (node (node (lf 10671480971) (lf 1008905279020367912) (lf 10671480971) (lf 10671480971)) (lf 69823216705591) (lf 1639370194860933196) (lf 1144014371850010678)) (node (node (lf 101715631349909) (lf 9371783759039157452854) (lf 101715631349909) (lf 101715631349909)) (lf 8560262142083443769480) (lf 1999068) (lf 7822239221555506102288)) (node (node (lf 26940786647049) (lf 130851011411976) (lf 26940786647049) (lf 26940786647049)) (lf 9002984002601856041108) (lf 3539285) (lf 7527109335172172431384))) (node (node (node (lf 13221601413) (lf 6715389548831227346974) (lf 13221601413) (lf 13221601413)) (node (lf 1098979476296319124) (lf 11408900138) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 1843297) (lf 123158389325852)) (node (node (lf 114908697043081) (lf 7379508371979579588652) (lf 114908697043081) (lf 114908697043081)) (lf 17114325179) (lf 16040927441) (lf 954876383787122766)) (node (node (lf 1946329101) (lf 9371873833230728282170) (lf 1946329101) (lf 1946329101)) (lf 990904631520952460) (lf 3375377) (lf 837753097467166744)) (node (node (lf 3288703019) (lf 7674584201973245181964) (lf 3288703019) (lf 3288703019)) (lf 1728663) (lf 3195245) (lf 9371954879332323426328))) (node (node (node (lf 110511187435657) (lf 6863008537417445982238) (lf 110511187435657) (lf 110511187435657)) (lf 31339772813353) (lf 1990891) (lf 107213926793256)) (node (node (lf 46732801155093) (lf 7527172396562072010796) (lf 46732801155093) (lf 46732801155093)) (lf 1613893) (lf 2023543) (lf 79167521783824)) (node (node (lf 15100813471) (lf 1310815) (lf 15100813471) (lf 15100813471)) (lf 53331750412305) (lf 3440927) (lf 774702701744554008)) (node (node (lf 16040419495) (lf 9529851918) (lf 16040419495) (lf 16040419495)) (lf 15101272277) (lf 3408255) (lf 109955994943516))) (node (node (node (lf 112711552835723) (lf 9371864810638310735902) (lf 112711552835723) (lf 112711552835723)) (lf 8254906427) (lf 15638257863) (lf 1144021519279570988)) (node (node (lf 10671562903) (lf 7379535397975390371892) (lf 10671562903) (lf 10671562903)) (lf 13893181639) (lf 1693417238545760312) (lf 837748699420753936)) (node (node (lf 8412526040113556504708) (lf 8560027915313891016712) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 14027399313) (lf 3227973) (lf 6715425574329711493144)) (node (node (lf 92487031319405306755432466) (lf 1310768) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 1810643) (lf 954870333050617872) (lf 954862082686615580)))) (node (node (node (node (lf 1597575) (lf 954876376337989660) (lf 1597575) (lf 1597575)) (node (lf 7852171285) (lf 8560118002699601379364) (lf 7852171285) (lf 7852171285)) (lf 1843421) (lf 13086556188)) (node (node (lf 1187857) (lf 1144014369366392872) (lf 1187857) (lf 1187857)) (lf 1564859) (lf 17114718443) (lf 927848738104918074)) (node (node (lf 7969822190145161576596) (lf 8265060179407863906358) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 13758980235) (lf 14093884494345342271550) (lf 7822257235954015617040)) (node (node (lf 57727112224777) (lf 78074720927756) (lf 57727112224777) (lf 57727112224777)) (lf 974937) (lf 3473751) (lf 9371783742546483036184))) (node (node (node (lf 9597689991) (lf 7600833264370896437278) (lf 9597689991) (lf 9597689991)) (node (lf 93696104703966975552176150) (lf 101162317971504) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 1585320401457348688) (lf 878300893987373086)) (node (node (lf 936828446616682632) (lf 8264952087519248678956) (lf 936828446616682632) (lf 936828446616682632)) (lf 17114325151) (lf 1900752) (lf 1144030866671910996)) (node (node (lf 10551960982613777399830) (lf 7822338331533634011208) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 114912858300559) (lf 3375385) (lf 954846689523630104)) (node (node (lf 3288703013) (lf 8560054939110678544396) (lf 3288703013) (lf 3288703013)) (lf 9076798002143725928598) (lf 3375481) (lf 819741997224149020))) (node (node (node (lf 900803498022609030) (lf 7822239229252087496734) (lf 900803498022609030) (lf 900803498022609030)) (lf 3825655849) (lf 8929278100447367282850) (lf 113262784528424)) (node (node (lf 117108257235077) (lf 7822338316140471222316) (lf 117108257235077) (lf 117108257235077)) (lf 117111747322053) (lf 17114783987) (lf 900799095143366672)) (node (node (lf 1008894837821472912) (lf 6789032397843495747592) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 53331750363153) (lf 3211569) (lf 954846689523728408)) (node (node (lf 12819161231) (lf 882793497827508244) (lf 12819161231) (lf 12819161231)) (lf 15101272217) (lf 878285499884830736) (lf 123151745089564))) (node (node (node (lf 774698310208405636) (lf 9371900839435329765406) (lf 774698310208405636) (lf 774698310208405636)) (lf 94905178124557991190806554) (lf 15503777959) (lf 918841538447507508)) (node (node (lf 10671546503) (lf 8265042163909842763828) (lf 10671546503) (lf 10671546503)) (lf 8486430125394151096454) (lf 2089211) (lf 6715389541134645952528)) (node (node (lf 1035927981061849222) (lf 8560036922513145774088) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 1745107) (lf 3457353) (lf 7600869289869380583448)) (node (node (lf 133603213615283) (lf 936856485370658884) (lf 133603213615283) (lf 133603213615283)) (lf 2056415) (lf 734173610880778264) (lf 900819985864507420)))) (node (node (node (node (lf 1597587) (lf 1144037459110920220) (lf 1597587) (lf 1597587)) (node (lf 134702322573477) (lf 11006738468) (lf 134702322573477) (lf 134702322573477)) (lf 794719) (lf 100066497314844)) (node (node (lf 26939175837705) (lf 1008908577555300392) (lf 26939175837705) (lf 26939175837705)) (lf 12819292319) (lf 16040911055) (lf 927851487487967304)) (node (node (lf 3959660571) (lf 8265096208204882935862) (lf 3959660571) (lf 3959660571)) (lf 59928551710789) (lf 1148555360443547838) (lf 7822347307946563190800)) (node (node (lf 57728185999369) (lf 9002677717688710758412) (lf 57728185999369) (lf 57728185999369)) (lf 581655) (lf 3318163) (lf 7822338305145354944536))) (node (node (node (lf 7305658333200028598407) (lf 6715425577628246376478) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 135802102669479) (lf 16375513136) (lf 135802102669479) (lf 135802102669479)) (lf 1013431976714764448) (lf 900827138461597726)) (node (node (lf 10403094675) (lf 7600878308063751618604) (lf 10403094675) (lf 10403094675)) (lf 12752191648) (lf 2007157) (lf 6346364587667236257808)) (node (node (lf 8191210140627843104918) (lf 9371900864724097204300) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 8781650092566125265038) (lf 3490073) (lf 6346391613663047041048)) (node (node (lf 3020201997) (lf 76973062094860) (lf 3020201997) (lf 3020201997)) (lf 729173) (lf 3473785) (lf 927828389891653660))) (node (node (node (lf 11476787339) (lf 7822257243650597011486) (lf 11476787339) (lf 11476787339)) (lf 3825639449) (lf 15638241477) (lf 878301994438541356)) (node (node (lf 954846693886673028) (lf 9371873825534146887724) (lf 954846693886673028) (lf 954846693886673028)) (lf 125908377182341) (lf 16577781943) (lf 6346391609265000529936)) (node (node (lf 1400995) (lf 78074452492296) (lf 1400995) (lf 1400995)) (lf 14027448521) (lf 3359031) (lf 6715389545532692463640)) (node (node (lf 130854635782310) (lf 97866467393556) (lf 130854635782310) (lf 130854635782310)) (lf 761883) (lf 878296495001272336) (lf 837764092583575580))) (node (node (node (lf 918828891447050372) (lf 837764092583575592) (lf 918828891447050372) (lf 918828891447050372)) (lf 1126004372998013082) (lf 15638257865) (lf 1144021519816441908)) (node (node (lf 10330428896601853558792) (lf 8265096207105371308084) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 99135754527527676485877828) (lf 17114816755) (lf 8264916043329066860560)) (node (node (lf 57727112241189) (lf 9127198728) (lf 57727112241189) (lf 57727112241189)) (lf 1744981) (lf 3359055) (lf 6863008534118911098904)) (node (node (lf 8929043885775664726162) (lf 1310828) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 2056395) (lf 878300893584719896) (lf 1008906378532012060)))) (node (node (node (node (lf 10000343173) (lf 837756396002148382) (lf 10000343173) (lf 10000343173)) (node (lf 134702591025301) (lf 8560118003799113007142) (lf 134702591025301) (lf 134702591025301)) (lf 1843423) (lf 112163272884252)) (node (node (lf 79724190736521) (lf 954875276826345512) (lf 79724190736521) (lf 79724190736521)) (lf 17114325151) (lf 1958095) (lf 927853686511222860)) (node (node (lf 12550660251) (lf 8265042167208377647162) (lf 12550660251) (lf 12550660251)) (lf 990906280989769924) (lf 3293443) (lf 711652306021744664)) (node (node (lf 12550758539) (lf 936836692819181580) (lf 12550758539) (lf 12550758539)) (lf 1777863) (lf 3490145) (lf 8265069170114444247064))) (node (node (node (lf 40134926016521) (lf 7600869293167915466782) (lf 40134926016521) (lf 40134926016521)) (node (lf 9076653869361651925158) (lf 134154378182736) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1876163) (lf 1008913529518686238)) (node (node (lf 15944596496403) (lf 7527109346167288709164) (lf 15944596496403) (lf 15944596496403)) (lf 565315) (lf 16443547861) (lf 7822104113566684741648)) (node (node (lf 10805829785) (lf 1826899) (lf 10805829785) (lf 10805829785)) (lf 53331750412365) (lf 3440925) (lf 7379409281792660979736)) (node (node (lf 11611226276) (lf 7674728317161321299980) (lf 11611226276) (lf 11611226276)) (lf 6510288921) (lf 3219847) (lf 94560953106460))) (node (node (node (lf 42333143965709) (lf 8265042151815214858270) (lf 42333143965709) (lf 42333143965709)) (lf 12416639129) (lf 15369543845) (lf 954857684640227372)) (node (node (lf 1237015) (lf 6863008549512073887796) (lf 1237015) (lf 1237015)) (lf 8412670170696942895236) (lf 1693418338862825528) (lf 7822131135164449013776)) (node (node (lf 810742502000967812) (lf 10738532360) (lf 810742502000967812) (lf 810742502000967812)) (lf 14027432137) (lf 3522871) (lf 7600833261072361553944)) (node (node (lf 167129056116776) (lf 134150351650836) (lf 167129056116776) (lf 167129056116776)) (lf 614427) (lf 900827137522073616) (lf 954857684640038940))) (node (node (node (lf 17043571204103) (lf 1008900880973791272) (lf 17043571204103) (lf 17043571204103)) (lf 3557138461) (lf 16846282987) (lf 927848737836482614)) (node (node (lf 10330573028832560988168) (lf 7527109351664846848054) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 128107668971721) (lf 2048244) (lf 7822230214356251344912)) (node (node (lf 31338833174537) (lf 107761266884616) (lf 31338833174537) (lf 31338833174537)) (lf 102762974726248130400632852) (lf 3375445) (lf 7822239225953552613400)) (node (node (lf 3825639475) (lf 91270471270436) (lf 3825639475) (lf 3825639475)) (lf 6510321749) (lf 918841536568459288) (lf 954865381221548060))))))
set_option maxRecDepth 524288 in
private def p18771 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15822abc36d05920dea2aac5c50aad128625084d28a9715542ab4543955216ba29bc5c50b120e6a269c4cf09a6113a27dc3e11539128e1e5838485af107c1b283cd086909b62d5857a83df0d8c192403790ea1efc1368879103200dc37181ef10fe052c3a38251078a039408a841d0996103c16b888109de2bc407d852f0a6e17142d085430b7229145248285096e2b5a16bc251078a039408a841d051629142a1854b0b8a168429785cb01f62a742748af083df039408a841d077a100c21685990b8a150c522812d05060a2c1428081110221dc43d816988461294530403790f220640728115083a132c3228647029a052443f8747077a100c21682510b32167c2ce8ad10b8a16842da80bd018603142a185570b7214cc439887d148a04b427080ff05060a2c142807b096e00e44408877084613ec01b83a10a2d00de27d842306de0e141c383ed04ea09dc0f181ed03de06840cf822f14c2145c0b484a3075a0eac227803705ae006243cc4cb0286051c09f86e310fe1d1c20b83bd080610b407182510b3e167456885a10b6a02f406285b90a6621f427080ff06de12dc01e8a8710f12bce01e80fe95e3030c062887310fa2b8626184130a01279624e851884db1efc43a826d1032107408a80e515c20ec44f2887f079e0f1c3a3887d04a2031420380fb152614bc25b85c50a86103c5228a5f050a21da4f2c3b1022a10744f24aef818a03ea570cae10b5221fa576c07500be2682570c7bf022a10741de89e5880610b42cc85c50a86291414582851102279443b4a4b8996092c5254a5b84c20af24f2c293057116b61de8403085916a620f8aea84db1efc43a84cb04da0e841d183b10b5221fc1e783c70e8e21f40718251080e031407d8a930a5e12dc2e285c3081e293443b8ac70a022204274841b15c116a643a83b107460e842018a4d10ee0ea456388808753105c26584ed050e1434555842c85530da421c426d8f7e16b4440829f0c8a0aa443b84ef13da109428b8519075a133c25081370b52068c08d89e503f609b44f442a9853e109427d811f075204e452d82a88b5b109443a85ad15d621fa2d6c41b084a132c3228647077a100c21685990b3e16742e285a10b6a155c2e185b90a662bb4141828710ee047c52685ad0272037c1d380ef01d61d1c041808704a22b4452480ff0dc6006405e80c5096e00f443e887905a60e1a576c41b0996143427484ed10ee047c526829101be039c13a874703c6094411640d181a20e12575c40f086d2a3e1448119151d2ba614a82b695cf0d6c19b4ae5881a0d8421a4ae385060ad2570c2870a192b7e16489ee949b10945264add87760d3c21543a987520eb4526c29114992b6e2018a9495ab0fb456a456386de158a56cca9501c2168c097854d8aca153256bca5f10ed2b561fc850095a708b42adc5b50ab52b4620183bf152a03ec567c59d159b16d42994acb881e297a564c49b06612b1e211829f026e0fe428b451d81c60a1428e4ab39566150a28ec3bf082e046455e812e8553108c27d82a90a392b161b7838495870b3c1c04ac186de0e0255fc5a10b3d07ce05c81f2957b295407d4abb88460abc028c49d0a35013e027800300a12ae624e8514956f07a4138449583d209d2247c48f092a113a55ac24904592abe20d8aae956717142cc4a8f88362a3a558c425052e03c409b4aaf885a16642e28a8f8a86170c5474aad84f621ca549c3b906da2a4a2afc5650abd2aae2cc8aa98b8a170a553c1e904812a960488128954713d4550c4150a052a7e2cc8a46953b106c266828b0a192a6e0b68a998342113a54bc2a301e2293254ac3bf0859252e02f803d129516062c0856b8b8215aa549c37f01f62a462c085c10a612a3e09783990a192a362d0854a8a7b170429e45bf89c216f62cf85a10b7116b60738a4c8b53047409b446f88220b3c1c1446d88de11b41d7403582aa11bc01a45a78b7216962d0853680f3014c037407580ea001403c4433873e0e84219456388160e122a8c465089d0bae1758018806b00d40b741238aa216b42d241218246048400c45558b8a16ba2a7c12104e914e62d685a88a4b149429c42818502153c2aa44ff89fe0fac28342e185820b822a7c5bd0ac5122624481df0b4e16fc2a7445f82a600b422f81649517054c22e84b302ce001c0fb4a8982a62a220b1c15302c52a26012816286530b04016845f05b9057e0a9815e86470ca41f48322950f0f242098384950b12cc0fc4a8382a600b422f81629503121402c81a294ff17142a1456f8736151c2da858c8a4712cc10b84c48867107c219851507ee0cc2290c5b70b721484291856f0a6e0bec1cb80fc94fb16dc53dc5ab0add259e0be817112cd298e2108a6294f3047400c4a778b3629d62e0858094e7101c1be85838252160c538c5b50a7d29be2018129085629b629e85c10b3529ae185831a94d31084173830d06a20cca533c4f514cb066c13b4a6385ce0cda530c4fb0a310d7620f835d081a10d252fc4f50a092976186831e94b7073413b4a5992d625cc0c0897494af03fc52ac5430b8a14ba529c41d023213b40988a518a1a09ce2a585a10b9509c613983f904e1293e075811b0279293608f8136949707941164a49878a09442704a47882e0ecc1ff842c948b03940974a4388020d3418d4429877e10a2520c0b903ed) (ReplayFast.packedGroup 6 0x12040d14add94fe16640f34ad186160caa539c403167129be0f4823c94a7093458249e5881610d2076c0ed003108be126822e92cf106459b45c5882e2b42290c3c30a4117061b68a728b6b105c53745b382322c5a2d6c3bd075116ae1448a528b430d5c4f2442188422b9a2cac41715b910c620b85ac859b05ec4b34131883a04c20f3c417086105460a881e6857f0afc166432d88320cb21bfc36d06fd0dee1b6837a885f105c217450d8836143209ac41d026904b620e812c82671074099450b8836142a288c41b0a210cae20c832a87c716841f145758b5615d2295c5ab0a5516362da858c8b2716d42d9458f8b82163a2b9c5c10ae516462e2859087c716541f145918b220f8a2c7c59307c50e6e2c7839a8b1b16341cd458b8b160e6a59ec4c915e313b408c8af096770394097c41d025d2ce61df842b882e10aa3a3c3c908221d1a287c41b0a1d29262658a4885a3104c1684a8b89de2062542c14d055107ce0ac81f28a4711742914a4182b22a1225ac2171515059e0a9816682cb054c0b242d985820b6216fc2c105bd0dd61b984b481770dd405d416182a605820b7c15502dd10e620f8438886f107c21b4435883e10d21c4c36f07110e0e1b78382870f0dbc1c34313858a0c4a16dc2c105b50b7616082dc86671084199443b883e10ea177c2c305dd068e0ab81a2866b108419a433188420cc219bc421066d0ce621083388a2b108c28a4519884614620fcc15903f107ee0ac81fa83ef05640fb41f582b207d2439c159148104ee212813a826f109409b4139884a04e228bc4230a2d146e211851a85470a8c4394a8182ae2a021aec3cd06b9293e2128a4e827b109409e42e985d20eba59bc12d07be0cb2582c0e308530efc20b80ff159e10a2572c30d06492a56055804e85a30dbc25f82d090f7031c582456788ca11ea283c4c10a0d14e629c85668b3f107c572456b85ca29ac17c856b0ae514ce20b8a950b3e16742d085b50b7214cc43d4adb882e2b6a59ac1e90c8d21ee1e28259008211cc43d442d882e10b2599c24f09961382598c3c504b2010423980ff0b4e1392597c41d01c204ba596c0bd01ed2cae05e8ac4965313cc278844e8adb16d42b64b27959e03da2b2c4ef154115062b2854085af103c16b4b2580821bca43dc87b01fd2c8e2648a86957313bc55c4b2189de0abc40c4b1f89ca16bc2e1c5c50836170c2864ab988462ae258ec4ed08360a1c266850c9637100c276811705122abe5578391071e21e258cc05f133d2c5e1de84ed05122aba58ac24f1627132c27240d187960342588c09b032202621bec36d06f90506212840f079e050421b4b0f96122ab426e4b0d89920ef4201841b085a2c2e2cf85a10b722a1a584c47109512c1e0618407160b12e45494b03880e2c060628a9290f70e6427245298ada16d42944597881221ea28fc02901ad000600085970a3d2be627a8af895ff100c08a8ad9883a2b62068c4c301a12bf607080fa89470dbc20984a295f7011c1b380b295f30a9c40c4af7807603fa577c05f11a52bae377805f11692b262098a58948b10741458a44958713d443f4a87955a1382531c36d017a0dfa52cc4f50a0527961738ac88a5b159429645778b8a15da43bc4f50929040601d803f0eb503de080839101ed206621189e48f7f0db41db80c90972101c1bf474786de2b0a237c36f08dd0e0623983c1007e0b941a282fa85a30b441c046e387722bba068c36f082603420cbca1b032e2962282c35714c508be071822f030603fa11fc4150a0900de01b8a870dc608fc264814b028e1efc3a3881901c20454575887715eb13b4578c28910f3106c43c4aeb806e0a34371823f0f7e051c40c814b0e8e0384264840f09ea140457884b7070a29c612282b4870b0f141c248818812017c2998a71025115ee2bd84e0819b1304066822690ff12dc28046e38dc621fc4404a9783d209c40e3823c90ff298401b4873884a03c408f813c8dc721fc1de84170f7e100c21685990b8a170c26480370dc621dc276850d050609ec43946e38f7e132401b828d15d61d1c371887390e621f612d82b48dc713d443f83bd082e100c216859d0b6a14cc12b80c310ea03ec43e80e106de104c40c8425023e2a5c3714aeb806e0a3456bc25f056921ee02f81288dc700dc146887f077a105c201842d0b3a16d429985990b8a15dc11f814301e204fc08f813d0dc61d1c13a807b011607a443d8873068e0cb412b80c3072e03ea556c4b709fd2a5e18483fa951f12ec2274875877a291c25c85be870b03ec2d384e0847f08fc43a82b6847f1efc1c28877006e096c556423d847a0eb411f4385806e162440c828d070a107c575840f078e0f3c52f82b710fa1d1c25b824514a3101c06280e115250e161c287be90f329440974875852a00da1c2c87f077a105c01b8403085a16642e2838510ee21d440c8879150f2204530c4d505320146211805090f313b45474875806e0a5c13d82b704b621ca323c3eb07da09d21c2c0370b122064146887f0c8e1d1c070887510f2030c1c2887307420e8c12d8aa690f3105c01b8589103203841468ad1048a0aca1c2c0bd018a030c43e887306de130c1c2487589ea105c01b83ed082609d443e81e9018a21cc12b8ad08c8f00dc322c28d04be0ada2c4c425152d0aa620f82a88af729d42d845618b82)) (q (ReplayFast.packedGroup 6 0x1d7403a82d900be0b241a58575137e0d643af432585ae103c1b0832515412bd61468b348b4314440a3814d0526101c06283b905ae168436b882b007a2ab41bf85870a4a2e6407b45a185ae2ab42d08036954b1324070811515e916861dc80c5080e03845528b2505f5144614985a1171e1d8c2888757080e13fc25b8b9116ba2f222e1c5c30b312e4627f84b7171e1d8c2888757080e1cdc5c88bc98eaa03242c24b9194c21d943b1825b17722cde2d987588a2313fc25b8a470b3a164c2884a7795421d7243aca770f7d16865c782930b422e440628407171e13fc25b837f0b0e149443a8b3702861bdc01b8bab84b200ec07b4b3790ea1324419811501c22cdc12282b5051a2bd44614b3781c203142038a93097222bc12d8bc881bb105418f40d981ba001c06c4875966e0a5c0a18b99006e21f443a4b3797560ad4141828d0992291c5ea859910522aa459b4bab8a122eaa5edc03b16492e460628407172203142038bdb07322e64556857a97b72e645d34bd7869a017c2da4bbb8b3a2b345dd4ba7818a17125d0c0e304a217122d0c293018a2e3c20385a114c2237455685848b43031420385a1172322ec071825117ad16862d08bdb080e03145c88aad17412e460a18b91174e2f5a5edc0e3164222f25ecc0c5080e2f5e5568a928b430314203814f011e2e445ea8835104e108c277825116d62a4c2988acd096e29d42ce823f06fa10ac41682c9067e1404415882f07d216825eac0e1018a2bfc2e28bd3850629c25e8c40f179f13bc2814b17962e297a5e6c28d10f92a9607081150772031420382fb06fe15fc2c38a7f0a822a940964ba197420bea29dc5910a752f2e52f882894ab2954522423d8cba19843b080e1047a22b454dc0c304ae171211ec28d04b607a428f823d04e212f42608a9a8203040401b4875818a291c2e2859d07322b3407b803b10ea1bb25e4c0e1022a031420386e3152614bc25b8a7f165e2d9c141851f11852eae122825b179220cc46e88af01c22eaa5e4c0c5148e17142cd80e114ea1efc4124bc7849e00da5ddcba101ed2e9e12886ee973f022c19c47df852e2e9a2d2c1e9047a07141384511966600da149c293029a051c36487ab0e461f7c1dc82d70fb216943ea8a610fc613242888a9f0fad14461dc836d01c210742768b6702320a242a28547151a16342e582e305ca14443ee848b06b20cc4184830d0b1e10143ed4a9f881e29622d2c2d70fb200f4207848d0b490a4e39187df0fc20a4c53087e309922a7c3d58b5d0fa62e5612b887496bb0a5c43e4a9f8fc2291c2cc8a7f09921c8c0708bbb16ba1f4a149c7e10fbe0ffc39187d501c60a4c5ca87ab153e1f5c2d68b210fc52a7e1ff84f515421f6c1a68b9f006d0a4e3ea8723171e1f7c3f0825101c60ffc095814f011e2a7c27782930fae2dcc53f859917660cec55087db067e1f7424d84aa852713bc30986110526014428c84cf091e13fc26084b716c61f4a5e2c25b172d2f0e12480fa95ef096457b4bc1848a2e8407f4bbf96be166219ac35506692ef616283fa9777096c3918b670fae2ee614682b4976f16f45234bb5851e0ad25d9c3ff08552ec624d8330975f2acc52345a584a2132c5a8852f0b4a29fc2dc8b7309c62b0c3eb427384e6143a5d6c29d0a312a9e1d183a1051a2a9a5d5c4c916b92ea62ae855b151a13ee2e484fa974f047c43b451f83d221dc1138225016e147a5d2c4c909c12a7e3ef8a9f155229fc5ca87d509f61f8a5d1c5bd14912e8601d8036973f00ec12c8428973b020404c4b9b810204b25ccc259006d2d9e08c8b66972f0a5415a4b958d92050c3d54b93830e28c25c8c0e301c21bbc0a18826971f2e3c3b083bf11b12e3e1dc83b30ec52e3601d8a529717132c12584e2948b04545224b89822a04ba177c2ef075d2d160728b448aeb1014535857506f515c62c8857096eb2dd40964b878a9a16ea536ca6d0859271604089c4970b092c2704b8385ce0cc25c0cabf085d2dfe185859096fb0d8c25742db804e0b6a5bdc08102612b461728ad08b0b16141bf4089827a021e043808900312de62398b14969b0d541868b4c94bb0d5452e448d88e600da210c49f08411226246848896ef2acc2154b75872e0cb25b9c28502322cea5b8c47109b92dbe29e812894e72b3c5394b6d87560ce218dc05f06352dae07182510dc52da604085aa8af715ec1bf4b6785122cba548cacd12cd154e1d6813683bf0b9404081df12cd0bee548837e83bf15b417d400183be00042a94b4582322d125b2c26d0a912d8e0638a9294c712dc53143df84ae03ec1cc84e0864b0fdc19282df863e009c16f431b881214f42b9812907be0c6a1bac7bf097215ea0f5c4d103d60dd25b0c19f04ed2d7e53f8aa909f713ec5224b5d84ae12e4063838493cb0f1c4f24b5b96a2169c5894b59823e04f22c0c58106f5259e2a3857912cd2d5e5a885a714912d562768b5389921432595c4b716552c4e1288b1296a3038c12880fe81e70b9419640ed81e603b25a7c0e1022a04b25a6c49f06692d2e53b837a8b0b29d42cd842c8aeb15d42c24b498b3610aa5a3c0eb00310b7622d82dc968b13b4142887896870f7c1964b41885629dc1bf494f81d602ea093c127129d2cfe1c48329045109ae1358590966f13b42864a91952203e258bc4b714912c1625b838895cf) (ReplayFast.packedGroup 6 0x2fea532c14714c90b461e482d0988713d45704c41827e2932195c34305ca0caa61fc4cb04a2138a61ec11f084a13d420a83fa987713342864c39853a2a2a61bc3c708162b0261ac0630bc130ce14e82ba986313245ea4c2587f2140a611c36718490b360db8c23059a27f40c3896e825f0a242868399025d30be01d842880df002c009806f00ee30b61b180dc92b311ec026847300822562615c295057130a621183710586308626a8c20984f13d41fd4b7b85122dea5d9c35501bb0b0416280dc8cbf100419f830b0cbe2eca612c2c10586011c1e88304864f0b041628415064d308e0db8975140e05d450d4c2181d20eba5cac4c91729307e2458b08983b102c1c14c1b80ba017c416447f88c611fc2274ad995b62aac58e43d587aa0f8456c4c1985160a244594c178932124c2274c158e260a14385462d8c2617d43168aff0cc911260ab81a308920062609c00900ed304622c8a88981f0464597496187822582606c459181700840b14c098fea1ffc1438814968b12f422746d38d8a1b2c36a839f0da52b1e1268ac6892b11a40b7403188d200c40b743f187e20fbc24a426b899a2d12134c26904d5301e08a8403025130162cc8bb28b5713242d54c03877a079a5d9c3b317652c0614d8b0084a7030c12985c495bb02041a38add02613006172834306592c060a18b0097ff022c1514bf782920aca24bc4b303ed0bb624b82ed06612e761a08b9c96930eec05bc3430855015605b8055003125ae1dd81e6837b06f401280768a8713242a1496388b613fa4b0c349169106de0db818902fa06544b041b792c6063c0bb896a836b06d40db496397ee258a0dbca0b036e26e20dac1af036908a622e821d098902e611480b903f522fe37887d700be22fa5a0c3b316812bae57587d4826f04fc09b409d80be02725fec35308692fee0a585a88ffb11740b0470d8ffa018c02e870c8ffb1b3403087fc97f3014c57349a996ee04b20dac9a9036a285a2d0c5a109c92fde0c189f881b72b0406d4bf58caa185402e85d8886f102c1e3843697e714242c34bf1877a10b25f7c413097e13f25f6c40108550f661ec858c97d7014c0384be9877e0d3c01e81e7159e2d425f3c02907112f96014802d07050e7e07284cb077a0a2c1cf8bbf977e10b2595c28315fd11be2c98acd16550c1e1e4874708de12dc05e83068cbf197c2cd45498a9209b42a3841d01020b942c683d906592dbe2a2805f08122dba5f1c3c501f52cae1e28a49165603ea183c4cb060d2f8608f814e80572b1456080b9005603525efc3eb07da09da5eec19b037d09ce14582731489150e27085430a1529e61e4846e8047008c013838294e72ca4281451981d604ec09c80ef14f1134e269851a8a2f29cc37144a18a2e128428c4a77828629da5a4c2c907fe29ac2b98b4897ab13b42e14bc98522047c13a4bc3823e04e211fc31f07ee08fa5d7cbaf167516f652485bd15b52ede5db8a48888f111c262465b8992196a08dcb1d10dd03ae08d80eb026d16161ff8584929f046c4a74bc18b7e10b25ddc0e10ae92eb60cd81c097230ecc203834d0856166c53a8aad06fd2e3e00e807086eb0edc1ba455d91b215745b94b47833609c259ac3f70a312c960778b469603020c09c4ac7818a0ee408a88d4957b0a3c15c4ab9899613243fc4a778536020c09d4a65937e10dc4e1c3a107462b1a4dfc3ed07d60a7c2a989bd853e145a4d2c49d09510b6620682d89347101c0718b0093130454597443b879a0d9421d4955878a00f45a848d981ca23622aeca8d0ab923661428a4a91ab039455e8b3a919f0e8c21b48c9919206bc0d481b71355232646489a503562802464c1a70362268a460c443098922e622e816685ff0ef417f48ad81c22af4597466187aa10b217fc3b7078a1e8a17ec2ff05fa0eba232c46708ca0eba32fc5730639197622a84fe8b87170c215465b87fe15ea2e6c4c9099624622dac4e10b4316f421545878992132c3c1455f8992132c48d4507878a164c56684e5073203ea060c0810181133e1ac8438873f0f5c1ea8878870b0a3c53243378abe1732183c0e307090b661b0843885270f3421b423d9492150c58e40c19312255404b89c280ff0b9c1ab830680fb0ef42da400185260b643b0823d029a051c37a8831022a038420782d711920f0c01e84cf1172000445680c301f214bc53f812d00f6020446a8359093e0cdc1cf84348003298446d82d7119200f41e1840f01c2045432f865b153e141c460832516ce233c2a285470a92102402f834b0a7a2b34295809902522bdc04e807d00fe030405f8000899f053437a82d7119200f41e1814710622f4446d8a450a8e2b345a8423d8ec22e3c46c8403047a20c40a186f5099e2d7445680c304ae2eec21644cf828622e40718251099e22b42bac0c30b89133e12880e30dea100c32e8661099e236c2d688c1085a13d42ce8aa1159a233c03a8bc10a83017c4de44cf89de0a7c28b8519099e123c28ec4c109fd08f646c84030ec2147445c8a6111b616cc11e88c08a3b094428e88db05162bfa28ec541115a030c28e8af911811506277865d0cc22ae426784ff0982123c5d6451181862f0a16cc293080e14440a681470b421adc39b8115155a0b643aa80c90f7e161c13d85410eb204a427a805f14ed0b6616b875b076a103c35b8507064a))) (q (q (ReplayFast.packedGroup 6 0x2b6c36f86bf053604fc07381370276007c04583b107a21c5c2e183430e2932065e2845a8afb2b6c368445b88b61c3a152c11f0549153620e85790afa16342a68c8096ff12dc65a42a5854a299a22dc6d104f61bfa07dc0e304a203ea192c361081e140c27f832507ee116a5a3cabf0861226e19f8bed16fe16623a7c28f034500d601a889b008200ec38a40358e9e1e42019c03502de00cc1d74af3851e2d1a175c45708f501161e18af280330f441758019008a0c12638c08f007a31c25d4c49f095528362bb8a7f022a328a4e9c4cd175105d60ba8187143921ce43989d304062832439c20b0402275a10cc21910e533161ff84010806202a57dc36715f612ac0e982b8980f055c0a981be9353186c30c82850c1516861de85a08223100c603853d0b3610ba02ac115077a100c4d4402f8992132c472401f8222043c017801f00a9330e0108cc188b2059215dc29b057532fe25981f497df039c53b4a8f82320394142813489fb104c5f78a8f09f931be1108c6e997b130c27f44838906068a65dc2971973096c15b4a0f843a3172502ca05141e05f44fd4cb788da0bba65ac4ef081e1402659cc1709512dd62bb8a7f16e932c6200834d085d2dfe20c840116fd32061ed813498cb03144564c63880616b2623c40308590e361a381330b320e3240cc29d103130161de8c6288df094423743df878a0f7a183c251060d15261a2854885f70ee417d456b867a15aa5b6c49d09552d965b6851a825f04645548a7f09da04ba1ebc0e517010f4e1a38c8118090e360408347188e079c1eb83d3071a04c45b28c6499030d1c099496b869e25aa623c347085e04cc2cc4ab3956610ba44dc6e9007a226a330c03b0cc12e06266887896872e042e54661849a03fa22dc45b063d04ce2bb8a7f010204cc0988397168511e61de866087ab0f5407083bd0992311c640447788f211da653c3bd194d32be122824088ef11dc2274bbd86e22ef224dc1ab144d0cd624d8334995b1c3c0408924995710fc22584c499530d7c18f42a182d60a8219ac30d06690b5616a838286a30c341a88b82994f095c57e4ca5868e1004215859914fe15dc651c30b16eb02045ba4bb1861a0d545d84ca1815212ba173c2e7010921ee070825710f507be20a81ee94db100c5368c06993f104c5e7487590ea291a648c47304aa13925b0c12116c10dfe062837e802b038400a4b0780b6324200ac257160d0026004801501a93276128846f09f5326e25b8ba499332b141c483c90651031e1ff80c70972312264bc33f13e532564f0817113c5324e16486a2839f073c05646618b5e19842dc42dd87060b745624b1f89922c7a63acc750f0d19865548abf0cc1324605680b500f60cec1964c8f956610c2584cb0909c90aa620782a8991b103c28145638986158a645c115018622b2634c15902ae09c2210c41318d102160428420991309142724c878b262e1217cc2e5067a0be2642c16f03b50a6614c82ba990717242c984dc94af0954641412d81c2295c0964b7987822de2330c66116a52d865b0801896f704645bd4515900a0cf44074023804601c2219c43309360d641f483eb06620eac28a4ad1867a2b42640c599190221e2641c473071d32061eb842c8b6b0ef42da4c7f93ce257c0c389e098fb0b241db840506f5271e4dc89770122271a174c4d705d12d162608b4496af13245b4448586b22792189c485062523561a08a6a8ac70f1c2b142eb85860baa26ac4b7007a2d5a219c49b06b2133c21984348727107418580810682235409683930b1e1512156c4d5055a146a63dc30b0b01311e53f8aa9188d31e60128c5c98ef111422584d9188915ee1db857a8e9f1d3c01f86be98eb0b243c54c73807a257a638c04f12bd31be014816497532ea4145822c817302e41124c6d98da0a24142891a98db24b4145890498d729245c3cb8716e528e61018a3898d3130c59f4c67899203845984c6581020cb260acc1505120a2c3824c5b98b61dcc12a875085c3116c01382e0847703845cd4239847608e41d74c63876e0f044984c61852a098a62fc33f17d90f8614583e098bb11740b24c5b84ae09644434c5984c62ed227dc54709f5089e12884cb0b26156c524822d096e078c1134c57841e138262ac4c91539314e17288d498a3082c5094c4f91fa00f438245bf899216fa0adc15b038531361448b548c670d5c3194c4b89da0d342e14c49877a10b42ce8593159a0f7a5c2c4cb170928f61648a3c96970d241648b4b08552f062648bc0967f2b141e48b3e94970d345f64447887a111a2a5c54b14952f561448bd4953b038457848d5861602040968b6506590f8607180fb11aa14bc1f08aa9153921ee202887a988f2d4c1f08b2e85430a8453741a9941206a45124c4585860dc41d74bc3887a188e220847a8c2f058422e84fc8b030db4202858e89cf188c312801889bf186430b801885ef160417b438f89be0e3c2734633893e2e0a318c6310c6600625dfc2a51785233e09c813b07da233a0cfc4f514ce09dc0cf8072855703c4155813a917f100c5df470d8e1a22fa32dc3bd0cb51446071851095ef0f1457b4b57878a2d5a5adc3c516b530fe1e28c3e96830ffc5a04b13878a2c4a5a8c3c516a12ff62068bfc826f039c09b41bd80a606f2553c25b154d31060738c40983b0f1c60e4bfb879e) (ReplayFast.packedGroup 6 0x1adc376855d0de61bc457c86f8828b2fec20784390a0e05ac08a80e5067600041e382d70b3e0d640a288a71152314c455414597f6103c21c833b01ca141c0b582d700020f1c2cf8359028a04543af875d18a61d6a0b5c7230fa6092416b83590fb201143ee4145822a0394061846f0a8e14fc5cd8597119902765fd809c820304045fd8736820303dc07a809c81ef0aa41e780ff0b520ec435f840f099e0b6403a89a115d603dc61c86f915de1f8a07bc075134225144a380f716be13ec266826b01ca16bc386858d14be0b9425b8a490ebd03fe07f8a610fc629845fd82950eca0f14080883501c204540a28001029a0f1c65e86f91162095c06186e8828b2fec3b2843711b6005465c88b08203051c37a8cbb0dfe231207fc1011732051416b810117f6103c54280370a12013c5ed895f105e000404e850701fe05aa2bdc08b169905160808bfb05ae15ec0a286c90fb2051c638457b8f56040407082d70fb2132438d42cb8186101c165410197f61c8c2078295150a1adc0808737013a03c437a887709ae03ac21b875501b20e843b080c90972277c26484070af62904657410197f61c8c207843905ae0d841ac875d0ebe04042be44398872279400048ad82e628b20f5c4bd03d521de04e8cba906312dc1bf482f81ea00dc027825912f920b6265871a866f0cdc07181e5156920ae12f8bf68e372cc401b46f381c232722bec3410af90f3e1e785a88d7f0b6416b88c70fb20aa457686f2856f096c15b4549874629da17cc2f900721afa1edc5490b1a0f6c5cd47198a6e15fc63e404581020d1417280e1152201120efc3c3007a077a17bc3b505920cf417282f68e2b105452e421989660862387c97312da05c44b2470782920af2330ca1f031228622b5c2c90ad5185e08a83b918c9154e1df853981c61982242c21d04c504ee14f881915760fe42a94139827604e41d683f9137904960098017024a2ef2221c44308f508de1a68b8c846b1ff427f41b78a42138a04ec001028e02720b5c3c504b600dc1228437029a05ac45386ed0082121409688aa82d710dc0a683c713ca132408a80e1078a00dc12280c317c614c4292853d0b7605ac378859f007604b42cb853882d7097c21b814d009e0f1c1b7840f083e096c01b824509ea297c30b84b709c606dc2428235046e05aa07fc0e1078a03fc2978a7f16ce1bfe13d88b08deb051c2c4402d8ffa00b40af46e995fa14bc2988a7f0a7a2e6c2cb88d717fa234a36fc115115914e61ac88cc890f14e424346d7834a01d20b5c16b196d05160a282aa8da3038c237402d805a2f9a155c08305551afe172830b160e29aa0f5c4f103d5179e5d18bf086ff101c1bf45e5966a2d922bec05f141a149c5ce4535949a0e8c26b451f803a012c00680708253101c06281288a1b00e41e4830489af051c2d444918812017c46a42f188260fea16dc2f105920d2c4cf82db13dd12260418bbe86a30d440e98a6888b704545978bd315f90df622e8c6e825b0454040812c85e71044167831e81fb2c9c21640f78992106c3d58737013a0f14418836d080e0314165882501ee209c0718251174e15ec41984b7081e2b2c149882910562c742e385c914ea2b342c6837d05e603f2165c4b904ae15ea07bc25b15d1027639b87ab013a20cc22d8adb0a0e166455480f6856f0a3415940f798862b8441484e909de20d426b882704b615f415b409d8e6e1eac65e8437104a12440a680c3106a1b5c12b89e506760f1c1e282d7090a167c415882f105a306c01e830b081215ac07b82cb0a5e14c429a85770ae629ec2958ad1063a0e04244809c8a0f32f400044d781c6104c58e85c90b962afc56d8833078e11ba248c00109de2be4570882904f6209222dc45b104a0efc1228adb0aea16741cc80e30b26209c13d8a61105220d45ca84e1106212dc2098a5e88b7209412b89eb0186100c07a80010826312425b827b179503e613d88288123024407c42ef94fa0e0209ac4cb01ca0a141e080810232152409a427188463082117c4c9190631320f1c0e5022a2e02023c4911705010e0218047020a0bba066c01f03c608bc00f840f0e320ef436882710d7e310436f88bf0e0e0a345ef80cd0dfe09fc0cd86f484e31b4406686ff01ea095c56d80c301b21674566850701ee1ba40ca89d4845f296400f40cd803e0a3c15c801f019a078e57c871a819b09c435f822f0e32051c36f80e10da2007c26480cd0e0e0a2c1288a450a8e164c2ad822d03c6191c58b422f803e116c00f827115161c6c26486bf078a1b442de8adb096e16642ce85550b262b3458986e9045e078c3238a5e84e3007c090c2611769033600f828d0bce179412d81e914de09c428680e90482135c2688877034205ac22780cd0241143600f828d04b6147c00f828d04b629bc0b6801f03d20a3413885e70bca12f42608a9888b72f34383401f990230e438d801f0e32132422d85c90b2614342d482bd07623222286cc810dd2007c38c847308761c5222dcc390e361324640870f09da116c58e850d0e0e328e1418cb8990330e438d801f0e321c3c0a3814b0dbe315435f471785360ae22bec28316a5007e2be801f053a1c6a2bec01f15161c6a00fc70f19021c1c58e85cb157e116c00f82610afa1afa00fc70f19021c1c58e85cb157e133414384ed0bce17943688b1b0806)) (q (ReplayFast.packedGroup 6 0x7ee16d827107a2002c009831500e20b2c185841908960dc400b82c3001e0ef42008c5f0b32166c0fd860b084a099c15481130b020b9c27342a985520a7c09b426789da08e6590862883f7099408b805f1286250413485911332099c0fd823913350b6e165830b003e106409f85690c1618fc1de8c5f0b360b9c53a863d0b021efc276862f0c8609842f14271862a007c1658013001e0dac138813f0ad2023416d860b0ba618dc31f805f12c20b9c31e42db8016004c18a807106160b0416d834101022dd44c689c90b320c6402f861d0b2a189a16dc30b0ba217a42ef8403077a16cc62f85eb0b3229fc2bb8b730656176c24582ac84e30c5400f836b05960b04009800f04e20b6c095808d0bfa17a42ef833f15bd0b6e1388377062a007c1b582cb0ae21c5c305863700be0b6a2b8c2c10bd2177c19f8a3c84e30c5400f836b059615c42e782cb0026003c095808d0bfa17442f48403077a0cfc2d9842b0bd61664138869594fe2dcc2ed45fd868227122e7c2cb003e0c541b582e70ae3002c009831500e21ab431280cd067e2c62173c01f05960b041e58413070602f429a85d306820b9a29ac42501ce2c8463b850984be1632173c5690c1618fc02f807c803f2fec00f42a995621aa200fc01f01830534154401f803e0b2c20c869f086a03042f685f10bfe17f42e78117081229940a3830b0c0e10dc276860306da0b242b840c18d3e002c007804b086a004c038801f018214240a3860b0ba618dc17386b70c791426005800f00960b0400b8013086e035c284861d09ce1744164803d12b9142628480cd12961a62284c2c1018a273c4c882c900be177a060c6390d2a17840a38c72803f107c13282cb0256007c0a6869f086a1adc060840f0249030627484ef0a12030429a8625019a1a6401e857c8183187c55286a4803f1bb40058017086e035c21d82d90256099416582c10026003c377808d009603042e885cf0bc2177c00f82c9018a273a377c6ed0876002c0078369009a02d2376c00b08760b64009807106d2002c222843f001e0ae423d804d095a074c05945098a1217fa374cb730bf219a42ed469f8582002c161800f079a0d9434f46ab8d562b0235fcc930d591ade160800b002e307461b86ab89860352354c0e718ed1a9e277812486470d8c035832284e30dc416183cb04e11a7e02483048d2f0d7c17945718ae21242347c4ef08461054092467f87662d2a338c29b0569193e32786748cd3046411d464f84f6189a31dc3430bbd18862cc8c5e8c0309ec33445e3853a0ad22e2c285050e190a2d4cb431639163609f82ba8b172ddc5c445698232045c3054537853604da29ac30b023210642028581072615145b385ea8a130c2c08c84190c06173c30385810a8a2dea1c9c0e10725133e01e8956864f01bc193448d8616187a237c119175d0fd627a83f4886b0d8406e43f5884a047c5de42cb886a19c4165840f08261aa431088750d4d0b2e21a867107ea2be435584c905820b2c3008bfb0d520ef43108875188e1a9c2ce83cb0b262b0425b84e104aa193a165c3f515f21aac21a80f508de1aa433884c90582002c00b862101aa030c20182cb18922c14353446f89ea0b04005844b002e10fc28080d5183a131221ac3f509ea10d4300846f0cfe094424686a7099e142425b85350d52107c5de8621023e294431d4535899e142425b848d0d4e10d4300846f176e19fa267c48d0d4e10d4300846f0cfe038c128840f099d142652f83f4899f1aa45d38620891b10d4300846f0cfe038c12882c10826130c1c48621186e02f42e286a888df2f341fa443587ea2be43558c4117f6098431d86a9073e19fc14682b30292178c551843487eb0fd461c86aa87eb11bc3548bfb0c020f14246867f04a2103c00b868f0016111421f800f050e18841fa86df0c76051c21b829301ae1a5c4ac864e88df123433f868f08de1aac2d684030c4111be2378671091a19fc3478b21151613bc31d828315c204645d786a6891b11bc5e2867088df11bc34742ab82860aaa237c27b0c4110e621280f1188910d634f86a9069a100461c86ab085e16cc2cc868f16be0a3c56b867e87eb0b0405e80c5183a1a9a1e7c11516de2e221d7c3f307de0eba1e1c9e702fa278a1d6c3ed18490e6e27a86470a050d265f28cc0866f104c560431f881a10d20efc0e103bd0be6054807485cf045c1e182c900be03142e0426d89da2d4c5558bf084930cf4172836d080a0b242c58537073615cc2b4826d05f107562398b1e823b0a6c1158033828610940418489160229dc0ea83f5023a0e8c1d68033088211ac0d181d883ab050c0418489160207540ed811d15cd05ae0ab815501060a6c0ea4145830a287207bc0f70c22184c20a850306c610541fb84f1063e12bc255845708fd03fe14384cd066e2c7207bc0f705561f5207bc09d0fc21f8c07b84890fad03de3ed8401077a132c27682870b860cfc1a487dd05ce1f6204ec09d01ee051c29a8bc7028e1afc5328bfb09ae0ec407f80e3105903fe3ac8765050e13b42468b1e813b03dc09580ff081e2fec04e82930eae1afc0808c710ddd04062a484d681ef03fc07b810117f605340008507078e051437787570faa228c070811501860f1412b8afd0a5e14c453f853d1736165c45b8bfd116905165fd8001078e0534283840f028a) (ReplayFast.packedGroup 6 0x100c3ef867301863122063c3bd0532031c52386150b3a1f7c2c98a490c31097634085bd0c4907de06a82c506e230f42f68603077a0b2c2ff8c5f0b36167453a85930f7e17dc3ef83bd0bf22ccc2f940d5877a007c2fd81f704ba03543484299818a161212ec3bd0792186c56d85bd0b3a19ec2c98439098e138412c864a81ab03542c241f7803e17ec099869101aa007c3488a470b3a2b3425c866b0bf60ef407d8b5d0cf5052e20983f481bb007c31a80dd0296005c005844b087e2af45da8261020e059431781f710e5052e06e814b0c7e007c31a825d0c1610c42cd8a7514be104c57a863d0f7e18ba12ec44b087e097456484c484bb09745cb40dd82960b2c31f829906760cfc06e8638853317c400580170c160a6431b81330c7a035c06289dd13a20d9c0a742998be218fc30584030a6618aa0a5c01f153e18d2024c3cd0582002c161800f08760d94182814d02960122133c68b05921a32124c41f058a0dc42078c26826304540984239877e030c22d413987762b442bb862081ab031430d40b785062e2204fc14d086d007e05b801f013e181431382c100160b1400b800f01aa17a409c86a3082a32a427f804b0d3600f432784c301ae1ab4062895a8273027c00f80d50bd2189c08b80b70c0a099416584190016004c18a830b0812017c1a08071047204e409986b10d5a13b41b6853b025108e62f486050016003c025836b0d3600f44a840d5816e007c04f860504ca04e435882390c7e035414382ab0d0903560a186050c4e002c00b80d501ae1ab4062829b139903562a480d48473027c00f8265016e181409c86b1154a189a09cc62708462c845458a6109de18fc1418685024a094420986170d59027e05b826505960ef404f8139185a092411c842316422a2c53084ef050604942098267181e151c53f8acd0b32317c33e8b6b0d41099e59083bd0c72099c5678c5e847330b412483bd04721a9462f827b0b3219dc53f82990c86050c38b4299981e2dcc141887d0d1108e661684030b5a08e417382ab0cf908e626484ed08062fc42cc8aa90a16122c2cd8b1b022e0ef420c830b113616044a28143047218f2124c3bd0bfe30e430384ed18be166c185811704ca106444d8581128a24fc3018143082617c40928b1b09de181a09cc09f0272100c61c85eb0b6616b42e985db052e09ec43e85d88273027c20183bd016e0b2c1a3842b0b3229fc09c82490532181c5908a610dd217c214cc403077a0d1c215859d159a166c53a859914fe19a413386af106213fa133c00b002e004c0078b2114c218f45b586308493100c1de83470856166453f8265049209ec334841301aa0e741338b21197a19da133c6a70c85092613286070846104c59086a68473111421f813303f711ec2544139813e100c165834709920ef427685c305061324556840314e216d2099c3c901ab104c160800b002e1aac1c1409f816e0994160800b058a112c00b8013001e17b404f83fd08020ffc14c861f09ce1744654861d009632f401e81f901aa18544bc820312b5027e05b85ed0596027c2e883471672166453f86690c160a6c11c85d10bda0d1c59c859914fe19a4305859d0ada15dc00580170026003c2d684df026601ec024860f04b230bc01d8381072e260430e832d06be1232099c0f1075a04f204fc00b002e004c007809f0996132426f8a610c51027e2f681330c3a183c12c809f0c1616cc61c8628813f0d9c1de82c10016005c1618013001e099c1558a77013e137c1d18629050e0c0c2388b1e813f050c1b382c1058a0b0c14f89bf138604e41828303013e11c419085a1067e187a099c1330c522d242cc8a7f04ca206453083f9160215a430589a9165d04ce1a183bd0016005c009800f09da16cc2e1860b050e0aac26f40b7859604cc6118249077a02dc30e834303f618a4264829917aa2fbc3054299880209c6616861e83f7308c30e83bd0016005c009800f04e2137c2658b210016005c009800f09be0994222860b135207ec03d849d053a32120fdc0e505ca1064547854d0a8e0f6460040b7849204cc16580b705b60a6426584c903f61a2214cc403077a308c0fd82990c861a743448b7306862dda14cc403077a002c00b8013001e13b458d86370c620d0c2e285c2816f09c459080b684e3052412f8298816f308c1388601016e09ec31740b788060ef45b9855d14fe19b42cc80b684e305241308c32849304cc00f82cb04e22fbc31f868501ca132c611869b0782052420c8c2d0d460924356855d01a219d2138c13303f70a54415413385b6007c09981fb0d4617a4165863f010209c42d586b084e30994347413383f60994165827105b604cc195831914c226a2195c13305062a2c20181330506171419585b315ae1a22195c00b002e004c0078ad70c6104ce1a383bd04ca0cac201842b0b3204cc31c868f1862190a195c569077a2b7430543198c162d5c31442e78d4a16cc31c42db827e1c5a138c1fb0bc209c42e9813f027617ac2e884030b5a14242ed42718ba2100c132812b0b661a3c2f541fb803e0b2c009800f04e20f440fd812b0232023416d83bd080216cc6528c5f0bd61664614869485b704640058013062a01c418586270bd2194402f834101022dd413d85270cea2c44130898a83f709c41e881fb0a6a174a0fdc27107a2007c0fd85350c7d)))) (q (q (q (ReplayFast.packedGroup 6 0x117c62e8323000e002c19680a306ce0d6c19e833f068212a424581c719662e5c14a84f109a212ec122850304860ff406f830505fe012c5b182f7068609ec40a42f7925215d43ff404b85ee13241a1878b0f0a1e240258786868713b42a142f785ee1cca182c3050e721da459e8774860b0c143f28b0311d10c161828a931606035c62a87ac8683129c14a847b08d2076a19fc28d07350cf65208a590826148a199c0ab198612ba196c0af039a12aa195c3f705da2ca2193c8890e92221c1ea881a86431c943d683d50fd5002606c800906210bc61b782f0863b31fc01b4319992a279a186c8af11621f4c4528b1b1049015e02b81cd061a068a189c35b06650c4659484fc810f0324061878a80ef021c28c401d803a01da186c4ab09520d9c5e14305908223e42d988f686072b6447042d586060b544584303850e0a2c41c42f784f61e3a173c41307110b7e218890485ab09f447642cb88ca11ea129c83511ba1d9401b80e104a50b0612a8036857f105403a4241874e0e9412042a9843a1ff214fc0e1077e037214cc0fb0b9109c61de8b8484cf0984027425d89ea2d82124c20f170908de06288810dc504962018a5281f72b3409280bd01f5086e10d8886842f085c62e41d789ee13e424784d282ab05540ab81d6844f12a422b84551581086e44681e5112d0866004887284230d4c18682df15c908363ea87e305161eaa031c063006d08061b9836f032d06ae0d582010366069c4d84201836206ae0d581bb035a26aa0d5c9b7035628920fbc32906fa2b020cfc3b50aad065e22a84c4832713442a8418d87660a6207dc3c501f5060e20282f68303100411b417f880219fa0a5c3b906fd011e188804680b3016418941339766007a092c0e3044d044e1e08c90821f03944e9406b80d6070a06ec4030b15035e3ba80c50fd50356505820d0416080451b89d5043228aa063c0290436057a060c17b02f21c3a046c41105a901f603e808d032e064c0c8896e811b01f44b68a19032a287a03ec07d011a05ec0be897a811b01f44b98183145901f60bc818102fe25d2031c07d00c628140bc8181140d01f603e8661030a063450d407d93f627e40c989fc80c705c40bb88ac80c3114c24382be80970edc1b6841905ca1c6200fc01f00960184039861280c3012c063801f09ea0184031866480c3007c165807d00960184616808d067e01cc32c408d88060ef4215859d159a166453f8af900e6199c1cf828f157a0ad432b814904b617d411c865480e713d4031c3ad0709018603e81150096007c165800b00262a8c0388061077a018c6528bad0cb1018e5d685d680c3002c009801f154601c402580c7175a1992025c0c7003e01f409582cb0026003c0d28063011a0184037832700962be403986a30bd202041a08a0d0a4e026c0ee865080e7012c13f80c10bd617641cf8bcd0bb501860308aa30c3d018603181a50016004c18a80730ba20204030898e80c7018c138800b002e004c0078af90c4e18a41de8c5f09920e7c2ce84df0b262b345dc8bcd048a097c30a84e10bda083c6534063985a018c351840315f21a941cf8bf10cfa16642ce8bb914fe2b3412f825b0bfe08e43374063834a01bc005843f00c6035461183670266058c06b833f134e06bc4da40d78016005c06b81a500de1ab430280c5132a06bc4c940d581aa0cfc19e869a81ab018c0d2806f022a30b41608a590826301406e80d50d5a1afc2e0899d018a052430240d580c610241858c5f0b3615cc06a831c81bb018c34d86990cbe03560d989b8818f2a7c00f40c18102263a025c05d186901261b3847a803f01f4095801f0596004c00780490d26012c04685dd0c3602041a383bd022a100c652842b0d1a16742b689cb06be0354345404b803e0124349807d0596012c0a4861b0bf6100c060819f0d15030607083670c960964060833f185a1a32060c40305820b0c28b84290a1a1a42025c01f00921a4c165804b0d160d9c6168c970d19012e00f80490d260ef403e82cb068604ac20c82c103ce25144f9894913e216641b1868d0616100416486910c3604542c884e908260492024c0c1009201f4095801f0596004c007808d17f61a2c2ee80810016003c2fd804b099d01f6063801f01ba17ec30d807d0d261adc34880c50016005c06b82c113b610d416b826681bb01f4063810f0c0a037400580170296035c31386ad018a044c342825102832ab44d1411382961ab41628371187a1a8c313800b0896004c21f85890fbe050c33a84c50bd201c425c805f132d043e06e811f0491031e06e8c4101ba01f400f81410d2501f606e8425003e0b2c16082c5089611141de80c71882039c09f81f70d160f4462282a907da044c30d8b2109b2097c611810f0bba02f41a38bd700fa1a3402d835f064107de0638c41077a007c1658bef0bba186c201842d0b3a15b406ac3810c95031e063801f01aa1a2c2fd861b0806067e299864a81ab0b2c06380d50286097400580170296035c148811f084e0b142258371087e07dc3ef84c5187a0a940cf836b042107de06380d50286003c222816f054a07da12ec3470c75084621f800b02ce270451f89dd142608445fa4221958208841c141f78016003c0258445087e11ec0b182cd0c9219342f98be90ba9035614882b8818f2ab406a814b01aa07dc063862504ba) (ReplayFast.packedGroup 6 0x29d413e87870f16067c3c241398a06010427a848300a60fe458084f309e213bc01c8009049a06d43ab8765073e1cda026c0b1015a0d9c026401d8072010405b872b027213cc240801d09520d9c1ad84710e521cb427f8503096e104c0c1872e827300e402080b70e561c8c00e836706b61ca439681a3027213fc0da848b0952091c12641a385f2014c059cabd0345007602080b7095607340fd80b10166014c00e40b795460d8c54084ab17f207ba035c053034500e605b8039077e010400484ff096e07ec19d836306ce0d6c054806b036a08e42548471048e0934279850307fa104c215859d0b2630fc3f887ef0fe6060c3fa424d89fe11740b187fd000a130c3a78218848f1174221423989fe08e425e81d984c6076211cc4ff08ba05320fdc4ff0082055c00484ab095e028c24081cd0cba01bc0578c0d036a0004309831080df12040ab806f00a62d1462c81a2816f00e40208009057202dc0e584aa816f0ae41b380b700a61d3c21e8441090207ea05bc363067613fc25b82bd00d60aa40da406b877e1f543ed8ba317d9012627a821d0426191c28040398082055c0048039009202dc52c84ff07d208e42558481039a00440358bb4847313fc19d829f05060e6c15c84b5015203b205bc0411502012401c8157001213fc25b80b7048e08e419d84ab0902073400881cb00d60ad211cc12b08060efc215829f0b3216741418a7f159a2a2c11c82d511c1091e27f80490072010428e84bd029a12ac254833b06ce0a7c14182b90432019423d4219856a0ae411480ed836a0002024c0390256109c02081570012104c52c84ff0a06012c5e784c3097e120c19f800500a612ac45c833b036a0a7c1868c1904a500e601c84270082104c52c83ad09fe140c5e78b01098612fc241800500a6059c0da80f9061900e627f8039087a110424084ab009212a201cc00900720eb42018b0101da213a01cc4b7018a2d0419d84af08e212ac02081cd029629d42d88403077e00e41cc81d9048a138a0ecc1cb056900e60628b0305f6091401c82b5015e014c3a7404183360102076c4b70bcd02de0708a51029609142bf82b514fe02da035c0a3168a098a020c3ad1602010461c806b05060ae407681278012098a076c4ff0a3a12f410e81c301520534255406b8082091427f84b70012049c13180ed0a3a12f410e806b029a12ac254833b06d20d9c1ad847105fe0764158855f049a21b45c384e283b33314215859d0b26132c27140ed8082049c27f84b70012098c28e84bd043a01ac0a684ab09520cec1b3835b08e20da4076414d82ae0cfa093c04109fe00242618262824b11c419f84a8808313fc25b8009056a0af4141814d028630e40e584ab09520cec05480ab06c60d9c1ad84710386049c20984c306920ec40208323024a1004215859914fe076410c877683b3076441b87af04f6211a0eccc0f053e1fb2092c8510f021fdc4718c5b1915010602081250f1a1dcc2ae8742824b038c09281d916e6151c2c98c3e83b307644214125912e23ac4008859048e322a020c2f7008230fc2d7847914fe200c4c4885a8083038c61f81d908f20c9c19088f10082049217bc2f7099613742d7847914fe2dcc3a242f78ed21e3c23c8b8a824f13fc15a81cb095211c4255833b18720a0c25b82ff01da049c1588cc5085616642cd859d14fe29d42c9837b05ee30fc63a878485ef2dcc61f826d0e890ac615882f70f3e060c3cc42f7867a0bda158c89d0f26201c563885e824f0bfc12682b1024e24c2126c929060a1e2a093c2ff05621e8c43688131142093436f8041024d0ac6662842b0b3229fc5b985e70e8103b6076831306460ac448b8919198a09b2191c7f11096243c14f877a856310140c182b086271fbc4848779053e2122158c84d122616cc48a42198f0209b43c141d98a962e2a076c90111fa240c0c188fe801300245cb406388c611ac03140a38956118c25740658152328423184aa8097104c27884bb0a0100461618313003d002612d8c2b05620194209804b09fe140c25f84bb09e603b40df80a3119202a40378ca10956118c23f847b001229e400840a3837e028c19f816d82b2086432940a38956028c0ec40ed82ae0cfc25580a306ce076c0b681fa80cb012c61580ed00ca0002076cbc501d907c6550836306462df20cbc479174903b661581f101da33140a6804b028629845cb824509fe065c25b84b30682036417f834310e60d9447c8a510ee90d962df8c468687036417f887317821faa1a0c0d906860d043d6434390e61ce44228841018a196a1a0c7bd0e3e2e543dc419789fe065c0da41f1809630ac0a1814d14c22e5c12d81f100ca00041a080ed95422df4278865d098a13fa032cb9704b60a540e181bf00ca01a427f8ca10152055c0ce8cab0cba064c25580ed098a071c259824286830d941a0827f068507c66158b9700962f740f8800086cb1eec13f8842867f127c00f8c1683e3096c27f833f036a07c40cbc19719410d0e47588fb154a1dca1a0c7e90e62203443d881280230044609404b978a012a19ec14b0afe29fc4c4886b10ca060c42f42f790020bdc409432388fe12aa182c92b07aa215a17bc8110f76205c08c8b6709da15144068165883231ea025c23509fe1174025806902c9012e6158235066613fc22e84b702a6050c0a68a610382)) (q (ReplayFast.packedGroup 6 0x142a02ac42705fe004420a840304ca015427f83ad097a02d405d82b9056a053c1148215043e02cc00082190162010205dc28305362bfc037884e816b1dfc2d687a4816704cc0e181bf00da019c0ab8b250176022202ac055014309ec47c406f880610b42cc8a7f15522dcc08d405580aa09ec181405584f61dc2021c0430142009a021c04300de009c02a80af9206029612f8b9680ab02bc4958819053a0fe409b885701ca2db4052833b00a902be1cf82db10ad02b6104820f174902ae19c801e8087009c02180a195461ffa021c0430142009c5e28aa3080623a406180a9955a3122021c043004d029e2458b08814b01ec5b6833506c632b2050c06f12061ffc3c58aad0b7901be551802680872a8c3c540279016010c4868027124209ec5e288f2808730e449b8043126a202c0138c631241009e0218935077a029406680270b3a2b3405080a710c63104526879701be01ba053c043126a30e440580a1126e0e7c053890d0c8a1e5a052c80b0142029461c8937008624d41cf890d051a029c4158796814f010c49a8c39126e0e7c48680a101c22a6c15b88f2814b122443140a18142010c49a8cc510160034066889f077a0294122825f04b61e5c47980c3007603f2052cb970143243444f8c39126e010c49a83bd073e218c62081430f2e03340138acf0aa501be57b889e8087019443182d7125e2fec3cb804300de24da03eca5516a101be07084c91662227a032c1470e2d010e0218bfb0f2d010e5328a6115f2218c486892116fe31aa018c03106520882018cbe503ee317464c4027998a10b200ec3bf01f90036004870704be052415c84ff001a12bc254835b003a010c1f283e700620194013807c80cb144c25884d8806313fc004814914b6010c20984470572003425784a9002231e40328031039606fa032c1a503460102021c0090292296c15c870704be0034257835b003a12a427f8503179e0fcc1f784f109b2074c01380ad18f20034254800902920ae4257835b0a061c1c12f801d179e074c1f983ef09e2136401380ad039601040df8030804f0434021401d893212a2006c4ff00220024383825f02920ae40068a5b17f619742b3847b1182119c20983cb193e0d2452c8503197e0ebc081810501ce0b741c1802703860074439830c802300341b18b7d0146004200ec0ad03922322008c41508f60bac22a823e801b00240a48afa8013002400681bf02a6070403484ff003a02a403280a10956004462e84931689018e0ff820913ad0076004800d037e13fc0e08069141e0af2004c009003a00940af851d02c5007600e800d00120104018c03700c601bc5198177031e2874018897680df06240c38171130600c45114063942a282c0ca817d12d227fc018c0a5014e0ae40e884ac8013003401888c9003a002425484af06b6007c27f8063000201bc15e406389fe104c25f84c30a0605b4594826300c501f60e980ac80230b140084031846a14740b180290042000c541801d16fa0034004808f006205bc230807d015626e4006849a815706c40d389af129a26b417a8451032a11d409181e080fb01f415e8421000101f610e82e70002073c15c4031803a08d428e81630052008454180ab006e01f410e82e700020f0c4fa401d8062304400e80ab801a06aa00ec01d006202ac0a181530cba0274000804b01660ad4141862d03e20584059865d015e1082059c413046a031c541821d071102ae6068c11016900c600680090156232401b80c10062003405588c9001202cc0004031801a02ac4648009006e03b406a8031024e28c40b88a20824f05cc0a240ed9422282c0c8817912d200c44ff40ab801a02ac15e80a5008200dc06a8a11141606444b440d581aa25f40c2897681ab062c5c940c1863200c463f40b785860b14198801e81570074006800909fe0104255806f84c600dc26180010572074418c401d801a007405480a718220c74020c04100de069c0d98a0280df28240d68a00808306bc0dc81a8803b13fc1b3800d001206ac00e82bd090a197423d803708d20c6200ec00d035613fc1ad801f06d2197400481430156000420984c314b2140c5e7830d02c205b406a8b2908d2098c01b82c101822882006c0090082003427f801d14b2104c000806f036a12d4147839a803b00340208009003a000405b8ca1095208e40da40b781da01be00684ff008202dc00482f900ca01bc25540ed801a1974020801d000213fc0da8c0d065a0d9c12386230499015e02b89b3036626ea02bc1bb036228ba006c041016e03b428e84ff097a2af402b814d095612a41b3800c81db049c15e40b983da153a00ec009003a02ce65e82628163014c04fc4830a0500e6636885110b20a1c438401d88260104025809f003a02dc00480390a3a130c59f80b9015f034c0b1403980720136026827b04f21f82026c8c304fe200201cc8af0fd209f4475401d8272104c27f801d00720d9c02684a90cba230423d404d803a00240ec403989fe010400484ab0146073403780af01620ccc076401d89fe04e41f48157003a12ac0518481039a00445a2401d803a04e420984ff097a010401c80a9051e086201ccabd003b109c09c841305fe13fc25e851d096e007401c8041016e053425484ab06760d9c0c182b9039200365e180b303460034002804c8307100c000842b0b36) (ReplayFast.packedGroup 6 0x12a2088c6c70e4200f43e3410d94ea31f201fc6c1007e1e4a046c17b13fd00660468018820b0a2c1eb4103963a1b442e4410185de295a015c3a3092e00aa07ecb71196503ce0a382b881db09541ba40e784960dd205ac0b514bd037e48d855d125903564f0820713d1033e13e878e80670a6c019406d858601b2046c3cb011900ce155803280a70d140ef402388160f1c0e181bf00a6008a066c47107821372049c09312ad00661af82f3061e29e4167835f01960062036c43f089601b2055c2c3058a02aa063c1d70941030613d8886816b066c00d408d819e0232059c27b0e0502be1698386814f241c13d88e4814309ec47d40678592019a023c357008e0bb45a2404980920892044c4b702fd020e1ac8ba880db0cfc1628b9f003d019e02f8a4280c313341394055881a0842024ca630445009e033806d164a022200dc1bf18f20702008c27b1085002600d800900921ee462087ff0022009c5fd8b21014a0034409881518122ae40668401077a312a024c01b00922be440a800917f6204c1cf80a50fe9012600d87ff003600245fd88130022009c20085b300c1006e008802700aa0034066834d0092002400d8c4115f221bc20484c9176a091455685b480930124008802700aa006c004800d019a0d3402f8af9196204442cc859d0b260a3c15a824504c2020c5af88e1077a173462b4083923223e41de824880ab002400d8c410022009c5fd800d15f221b4066893d00aa23dc024891701ca291414584cd079e151c101820915a501560048121003501260528008806b2fac0df401b80120b6c0088027081200245fd800d019a006c42b8929069a30e44958bfb125210bc2cc8b5f015d006e0048bfb001a033400880270812006c436834d085e1664554827b1082098415a828316aa30e4437401b80122fec00680cd0022009c2048c39014a00d458d834d003500d648b826b1279006e55980a080130024024801b028e10ec4028011004e0a6c01a88cf101e145403d808306161f3406680f30af215b41c0401b8012012400d8a9f0ffd006e0048061014e00260248a9f0036002201ac1470536022c467401b8092103c0a382930022009c08080cd00be268428f80c080130124008802700aa006c3c5885705ae002448e80cd069600f401a805f0166249200dc0490022009c16b8009019a006c3a08791069600d43ce8c3906b21e9414480b5052a28ea01ac0cd006a15f200dc011004e0024066805f00920b5c00d80d510ba031c43440b386b202ca06ac01b00120334008802700be012416b8c3918aa0334013893b1266031e1ac834b007a02ce4e0851f1301006e00480cd0022009c02482d7018e30e400480cd10ba02cc00d884f0b922b344aa40b3972e096c05940c7881e10241c984e90a0502ce13d8840814321bc5b9891880ab045408b88568093015400880490012021c02a404980120a4455e82a50ce201d400081b5009208d2043c14f157901f6566853880df060401b405585fe004401380b3080201543ff878b00fa23a4043825701fa002403780cc80fb0154059878b0022009c200807d12060024066834d171a225203ec0550ffe02cc03e878a80df00ec44a40558022009c059840105fe01bc050872f0fce095c063881509da16cc02a84c90f720aac066834d196216842cc84711552142c24584a8818f2c8453087b90aba1fd2050c009019a32c42ce859304f61dc427f84b70b7a238453080a1172e09145d2406f8022009c059806f00120334658859914fe2aa40638815163a2f143fa406f8022009c05982ff01aa2f140378009019a32c42ce84ff0b2612dc33882450b9a138206ac011004e02cc200841700122c84066814f00be32c44d089450b3213fc15e821505c227dc4f489f1062e09a2063cb2114c21ee45b987f48167204c49480c70f4630e449e80b3122e2ab411e40b3987224f45ae80b280fb096c5ae82b51656215a021c3550e2a258c1954011954600445fd80430ffe0044206878b06c20b64542831f028e0d7406683b110ae247401e807d01aa240a03ec25100fa04b4495843312490356021801105b2051c42b878b01c20d7448e8a611256132459888948023010c18a8011154624a2021c3250aca0c540088813127a010c06a82bd027e052443680cd0b5601ec0408b4d1271010e02183150022159449e87170165010e18a80110f46159449e80b3025613fc25b823d122e2d7402188f681ab0984063c27b11ed030601a895e817703ec2a340b58e8209ac3bf40b38f46315443640a78e5e31543dc40558e5e03fc3fa404384f6204c0a387b88037046c4274011804e010c00d805500220b6c397401180aa2c8440a84ed002203341df80b3099215ec5cb880f048a0d1c0f385990b3a2aa42c980a681670efc02a8b21102a09943fa8c09099a094423c8a8680ab004402a80a50f721fd413580619872205202ac0cd0f721cbc1df80e100aa1fd45308b3d102901565b98547159a14e43e6401b9872010c00d82db014a01544378919191e2dca02ac403163616b4427401b804e015424e8819053a146c1d58bb1003e05545b681d706c60d7c4d2845708b200d40278969130e25fc4c2847d0036018202ac04300aa009a037c06f109e2c6c48c40558806109c17f842d0b321674554859300aa2e5c122825b014213b426480a7814e))) (q (q (ReplayFast.packedGroup 6 0xa1c3d740b5852e03ca03ec07d0b91023e1ff8b8c811b169c57b4035806a02d203fc08f00fe05d404640b5851e299c1f680b4804b00945c782cc8053283c01440d789fe283c0e140a9877a0d92048cb470b71023e03f896902e225c203fc97702ea282a034c03b0131019e1e081d4806b066c5798213037d00be01a808f00120ecc0138403084e10b42ce859300ce30e403f8069157a2ed40a7824504be04240838091019200bc543409194da275404b895a80d300241d98035080610b403f80911872019c2cd8a750b3229fc04787bf00d2029406580a911d9032e09780da80d3009c213814f01b201a43b4407f80ce00241d98403006a10b42ce85930b3629d42b9808f004e109c0658aa3157a2ed40a7825f021604243df881b106e20f458a8b7916662e44238883b06f201fc248883e819730e403380090766100c01a842d0b3629d40478027084e1efc06580a501130a540a782b880cf00241d98403006a10b42cc8a7f011e009c2138c39178a047c06b828301fa0f4c0988b8900f60e6407280670d0e2454021849f1222141427f80891215019e1d98403085a166c2b9859915522d545a9850f0cf224041ee848b0086141447f806711f903f628e8403085a16742c98027026e214c3208643099613fc25b84bd01f904de201842d0b3a164c2cc8aa90992143c2458b0e81af0ad406b82b8823f2ed406b8abc81b72d7c46f40d5966e1d92065c839106e0ea442240c5840a043a048c59d159a166c29e859914fe045406280e1169e02440944035801221d4004803501aa003457c80db0e060e7c37d80a5001a03540048027084e1ae406280ca81b7009c43a86d881af09840a740d5806a00340908427004e021a069c14f056d02ce0ac8153009100d661c8035001202cc00688750df9032e06c814f13a102ce01a80b3001a1c4c1cf8bc50e0902ce013800d0db900d600480cb006a00340598a6115160a0c08b827b175e1bea01ac035019730e406980cb001200345238b1b0b3229fc5b980a50e15034e0658117001200340698a6115160a0c57f8baf0d75034e0068b1b02aa1b0a065c009004e003406580d318721b82069c261023d032e00680270806109c0a786b5018a032c3708a6117421b6a065c5ad04da328c36d40b3801a2c6c05940a996e6239201ac00d0069026e13d873880d32c6c13d80d713a100d6013803384f61b62014c0350385009e5908033004e310409f80690136091405483bd0862166c2ce8a750b26034c3df800900522e145d289068053104c1e584b7094607cc065802901a9034e1228c4111da2e9425b80cf95aa14da054c09b048a01a4019827b077a10c40178b0a813716340134069804e04fc13082ba80530df422f802901b500ce28480279642009c04d8c59013600cc1df806908062b6c2cd859d0b262b3405480c304f614444838705172a095c1ef8009003a12dc6278747079223fc19b82c7069a0c6a054c03315b61674566809b077e01a401384030152098c06780d3023f100c571826c819f2b6c2ce8acd014e2fa45b580cf11e1034e46f8be916d6239c067c0090792033a054c7030df60ea437e409b813600cc06184030151026e019809b09fe296425b841301a5026e14b803315b616742c980f1004e2e5c122809b09fe0eb425b801b027a07342548471071d026e5cb8245004e01a401983bf15b616742c9809b159a100c08f8413046a02c401b8bab0a6602f445383c9158a326c45840b1808202c40da411f80660024556818c81371c0c3728259164500ce019802704c619c2019c09b00660a4408f84f504ee1094218859b14ea1efc00482f117fe01665518058813700cc151807b0522047c03480270d7210c42d1852d14ce2ffc3aa876f00ba0d1c04d81dd0e9100ce5908033026e1e3c09c877709fe0ef421884b7190e167209cc297077a04e209bc27b00672c840ad800900d2009c35c81370ed21dd43b384ed022e100c20b8b1d075216a42e5838b07760d341f180330eda0c2434b4137804e1dd420183bd17e216742c98137172d056e013815b0ece2c841d9876908060ea43ba415b9642009c3ba8297076604e6201842d0b3a164c15a813789fe091464d40cf88261b42034c2ab0286009c14d8263056500ce3b5827b0f09009e2138033053601b403486710a3a13fc1d684bd043e087410a81c3037e253c0ab819d004e0cfc6598b45095611a423b813903b501a60b5806d0536050c034403382e60a6c019811f0ce213d413a821509fd00ce0ad829b0066100c5458b5d019e09f409b8899120e2e340c08347124615ec49341738a0e1c5a0adc15b0ce105560aa84fe82b70914586406980ee01a40ad416f8aa600da021c043154100c6205803080db113403640438266010a0aac4b70986034a09bc71304fa1be2069c18d0011031e14581e2815f034c1e480ae80a3127414e8155093a206414e8051018e0fac09b416d82960022073c4cb01cd05a615784a5011617920b0c4a50559057e1538168828b0ed40a240938126254a040c4711965014e20e80e5099615bc5b9404585ca0d1420c83c501c20204022805312ce136c1ed40eb878e1b4203bc0eb00ed052638f826b0e4d0516202856a8273022c1b541378742089a096c32f00b1049e1808a948043008462e4031878e00c2091c00b002604cc038411b838e) (ReplayFast.packedGroup 6 0x30e4031813f17f6005407980070c12182c3d787bd077a0ea45aa840107fe172c3da8009157e00644b587b2800f018c09f807317f630e40798003056a0a0c1de8007001203440258c0709fe12dc25f833f095211c41178108800f0ffc237800680cb09ec41b406380060af2030cc1502561b4c0448061022a09ac59d8c8f0e3901863848b1b0e15016e4e38093012a025c4c7404789da008201ac0631472276200ac6c5002a1b2a014c10d0011008614c8b5280371b3407e86d4802b0e7c36a4003801a000a003c5b30ff1000e01080070052000c01a801504b6222c61c888f17f61d2c55280651039005601480070006005400d804700b60f1c26b806104f6222202dc009000e00a4023801b002a2fec001824504c602d402d8061954a09ec40d405b97b20384411404797f6036a00dc007002a00840018060802b00a40108007000600d412286e71116006c44280b50186207c1e28015022a2bf4004852f0a62279453f853d0476165c4498353112100860038029000609145fd840f0042011c02d8069078e158c26b80bd00fe040c41183c5050a1b7a03fc75304d61cd2034c05b000e008408b802900060914004814117f601943a984ed020a1cd202dcbd1005100860148bfb000e000c01a82450e9a30e444c8047078a016c00483c70ac6135c05e802080b700d45fd874d01c609145ec4021903e0a2c36f40078052000c01a87c50042001c3e18a610fa2132405a8a9d0f510086001860d0c1e00a45fd8047191a0b5c27f851d00422ca43e38111043a002419280a303861f241ac805b028a1f2a023c02917f608ac13140298006011c0348029006a225c446825b018100a6034802901ea00bc013814f09fe0ae42618c6080d3000c3e78029077e011c00182450f86183c306825b14c21f043e88b950012104c27f8503096e12fc5948ba5014616e419d8066808f00a402384ff096e038c11580f5048a098c58184c30011019e55f8c02808f00a400180350f8a13fc25b8047164208f43e8404798d61ea2014c003006a011c27f80290036001c01784c300c309ec3a4825f1105001e00387c2808f000c01a804700c21d4444b826101810186603802f08262f3c27f84c3004e100c25b822b006a091403085ad04f60282030c0a90201011e00187cf09fe12dc01a82450e421f1413087c1077a132c27085af0aaa2aa446c8b1d0f522c843e8403f89de2b82014c75104be223200dc88b04be1d32003c25f0e41000e003825b0036323416b8c0700420c9428e84ff005213c4133821d0006002c659849500fd00c62cb8237004b02f42b180088037001c12d8261006a091400d8c070a3a13fc1d684b7043a130c25e81c3037e002417f802f00b6048c0a684ab095211c461c80250062052c53a85b10992138a018c41b08e20cec203836d098600bc13082ff096e096c1228bf30f021e34360811709da138c2d785b10b6e29fc2c8852b148a0c243a18031007e0d7c023879902ca1e7a018c09900f60a6c0ed813d01de1252012c91b13461e9a011c03b00fa2c741d882ff0b92104c2618acd165a2b1200dc00704b6098401a82450a3a13fc25b821d098612f40df800905fe053425584a9067611c461c801b004a00c4030806700461fda033c5390a4a16ec61f4061847a1b2a018c80100472ae401140258e62161c011c3ff0b41006e40b86d50ff2023c3994007800e323427f801b09e200841928229098a00a40e1865d000a046c012402185ae0f1c2cf80310045001e030826300ce30e401a82450042109414b802701e2301c27f83ad003612dc09e807b039a022c0e284ab095201b40ce833b08e21974100819304860bf452082cb000e0ec406b805b010209ec062877311ea23bc0348529070102063c6871111d624b448f803b018613240db402180c2098c0a782b909fe08cc010406185b630e40338bfb180e097c122808100c1028627f88fb108a19dc01783bd01ca0a1420984bf01ba140c594833b0145020627f84b70102036405480108103028427f84b7005e100c1de804b097e10b42ce859316660e3c344808080c313fc25b8bfb04be30e401a8245020202a442c8905011a307c030410191da24b44838091877a02445c240d989da045c58d810504f6238a062c27b0e01023604684c9071e13941de8905018a23aa046c5af0b722d7c55f82de81131c443898705073e1b72033c0d904c6022405a8c39006a091464682d709fe13a425b810b023202342648067078a150c270848b0b5e12ac5548359189a1edc3d681010f65019e38f87290512019a046c7eb0e661ef440480e1011a295a08cc6b30daa1b1436783c508e608ba085c72710061ec463387fa811303641318089052e0ae40788035180e13fc1d6801b027a073425584a900da06740e2865d024e064c12184b303f2001c10b807e8113036404482628043279c4f1831902f600844af40fd8d66315436240d9987200d4122825f17f6042c09f80f309fe12dc06c80fd0f75036608483bd01b2065a083c1070fd5042e5fd825f187200d412282b905060a6c07984ff003612dc0cc81cb095211c408587bb0fee1fa440b811911b2079427685590ac209ba085cab9077a138c2d78aa916aa04263f587f9020f15743de40fd8fee15743f440f3900620043f6839f0f6101f603e8b1c81b7298413140d98512)) (q (ReplayFast.packedGroup 6 0x840008b2111ba1d8c1288037023a1bdc0118abd1185008607184cb0cc619942618021006e2cc4465829b015e01da010c143004100ae0148025005600bc013803f005a1cdc41a8ad9188620a2016c02f007e10c42cc8a7f077a22fc5b98c43118900ae0128029004e00bc5e28757104e2bfc01f88bd18863062014c09d178a0094014802d117500a6012809d005600a4016c0d1005d00a6014802d18722372016c037076e2c742e485cb0b262a345998a45096e033c419402b804a098404e80d1005e230c01b824f1546003446880750a821bda012c00d004900a60688008804b02743f0802d013a1f8401287ab073e30e43f14025813a009401587e3005200c40b487aa806300ac3f180290062057c3eb40318d9202743f0894500621f5401587e3077a00a45b9805314fe0b8c2cc8bb114961f6a018c02b0fc60584014402b813a1f8401587ab073e00b2015c09d0fc200ac016c01b0fa900ae04e87e1077a00a4364808b177e1f5c58e82870b962afc52589ed12d61f6c1a887d8805302743ee86c90fc2006c01487ab071a30e410640298d921f743f083470051009609f802480531f8400d87d50c2600a43eb802b0fc62c7403385ca8057014409d813f000100a63f0801b0faa310439183bf03ce1674566816e804b0004010c0210fc21b2409f801b004a1c8c3ea806f0fb5009609f801b0e461f545f483070fb10086212836f004e04fc01088af082601341488be109ea2f2413b83fb00b2022c5ff8a4f00562d62010c42506de00841e4802501e20ba401386630cca0b445948ae0804b0084013813f0ec6009c45d83c9007e104c26188dd0206297c4614021804e04fc3b186f7119600f4338825b117600dc2398b5a803b069c0d98a2880372e5c12f825b048a0074001842714c2006c012802708060c340108bbb01f100965cb825f14c2006c00e80030fc61f5c3918c550f5600940a180f6804b000c00d8a610fc62e5c12f8723003a1f5c62a87ab01e2109412d87d3172a0024209802d0992184c3088037048a1b2401d8025009e1f644b4834f08e6044c1058520804b104c1b783c905a20ba4539401b803a2e5c12d8003001a08d40da82bf0161001e00e8b9704b6097c01280070e4e09e43924007803a2e5c12d825f14c20094213800d029e006c4f381dd000d00960178413000600b4058402181aa1cda00ec00d051a109c00e825b0fbe2adc53781c5038e02ac069828d09ea02e40f5825b03d2090463483f114de2adc55380d101d2002423683b307fe291c2cd8a7500920a840d0825d02ba113a00ec02115460294001823500ea13d4146842705722ee40da8be1029e091436487d300021c8c01b87db04ee109415182f1007610041a6812d18a20072010c027084e02940434019836a01e40204003801a000a00ac629005e1ac2003c7a90f8a31543e84003800e000c5cb4011880e1efc0648582800f018c00180070022008400a81470e761ebc61c807310a60ad442384ed05062d4c2e38a7500ca006427f40218006005415a828300c6051c00380731872004401283c5005200c401984ed01fe01f4010881a80670b5c27f84d510a900c636286dd008e00ca014c06304a2038c0a380030dc21ef442d811704f6211407d853f0062219c1ae84ff09aa2182012c4cb0e3e1cf43a285f10bde2c7404d85c90b26323416b851d09fe13c439f8cb3096e033200cc4b7098605b200ac063000e000c338814e8023001c0018011002a01cc61c8029056a0a0c01a803901c2006408a8025099221e42748c8c804b038400c8687004a24441ae890b008a010c48a40259312151429e811501c2017c1e78129004a029a01cc70b18aa1c1201ac6bb0b0e1ddc3c18b6901061df2014c905123631543c040198ff22ae457887ec802b001c61c80730006005420782b5050600641e28251005200d427d826b07c2164c07d80ad0fc900d6095880316e602ec083402984a203945c486170a8e03ac00440198256006464682d709fe13a401480c7029100a625b878f0f2a15745b980350eea15143cd84c3005100d62ae877506ba13fc3ca84c3098204d402a87a080331af413586c2802b04ac0a78062802304ac0038063084e053a003c06317f604fc00380150032214461c887100e621640088b1d01a217244368593076e20845568b32803300540038063027e2fec20e8115187200643848683123613240398039120a2da406c8b5515e204bc276891301a2171c1ca857f0012101c2c7830909fe18cc02184b7121231f44874019802a001c08a8063027e30e45fd807300722cec2a3855b01ca000c265803501a200642ae824b01be28c41168231011a05f410d40358996045459d85470b26151453a807318722fec0018009080e039c1db80190166147427f84b7097a049426e401991d6036447d4015800e018c09f8bfb0f761fdc61c881704d601cc400400780c604fc0018c3900e60ad414180070806005400c885304da211a00cc015000e00bc02580d10826100c00182b5050630e4031813f180e140c27f84e9096e12fc19f84ab067610bc2cc859d1552164c61d8271108900560398007005e034402581f50806000c15a82831872045400a84310b3229fc59d8b890722029c55780cb09d200d455080bd16362f5c47f401580e630e45fd8060800f000c15a828300e6) (q (ReplayFast.packedGroup 4 0x3a002c011000613fc22e8163000a103c04f800309fe117454480208027002c338401180162ed2007c6d3005e1bac12787088017000c15484fe800f001c5944009800600040ab81530081001e161801f010a002c0098007002e10fc0078009000611246218167003100260058013026601c40104007800e006c0368c3900120054017800d004e1a1431f81150006000400f82c5058617a402e80110cea00a419c825b0006000414a8a97004500a612d863f00f616ac14a85a50d25009e31f80e704d62d7c33a86930a5e2dac0908604800f006c0368c390c52182c31380030002001c1cf86188037007c1ac801a804b06e4505402384fa1a4a010c1ab0382000200ec01d144e06b451a401b893e02da00cc019000330e400d809d11ba132400088af004a008400480ed006d008600d8001013a22bc564804c803700040128027005e006c0108827104a104c13d882909ea21fc0484021804a006c00080211146008c13d88b2804700bc20983bd188e16742c98af909ea22f42648037077a095443f84e0804300941de8c470b3a164c2cc8a7f005e00041cf8b73082630e445888c5158609c2000c09d178a07f40128029005622ec3b183c504a2000441981151872237462a810507c2043c27580bf05020542000cbc5013a00ac45d80290ec6) (ReplayFast.packedGroup 2 0xd0006001400084f51542003a001c0010012002c00e8003087a110400381bd002206cc0124007800e2a82008ca17035e28d2007c6d70369000e0d2806a8003000c000400b836a001600184ff08ba2a2460587fd0986002c00082b5001a004c61c80050356072402b8bc500b6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18771 : (runProg 6 (evenMask 217) (s18771,get4 s18771 0) p18771).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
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
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5950 := (m.poolC false [63] [40, 46] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  intro h16 h30 h32 h60 h64 h78 h84 h87 h96 h118 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u88 := (R u120 (R u96 (R u87 Z1236 87) 96) 120)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u126 (R u120 (R u96 Z3305 96) 120) 126)
  have good : Claims4 f s18771 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5143 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u30 Z1312 30),(R Z7411 u88 88),(R u30 Z1312 30),(R u30 Z1312 30)⟩,(R u45 Z2331 45),Z4096⟩,⟨⟨Z309,(R Z5326 u84 84),Z309,Z309⟩,(R (R (R u30 Z1541 30) u32 32) u62 62),(R u113 Z2720 113),Z4492⟩,⟨⟨(R Z591 u16 16),Z5656,(R Z591 u16 16),(R Z591 u16 16)⟩,Z1882,(R (R u126 (R Z3207 u94 94) 126) u128 128),Z4833⟩,⟨⟨Z998,(R (R Z6873 u64 64) u128 128),Z998,Z998⟩,Z2202,Z3708,Z4997⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5203 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1353,(R (R Z7530 u64 64) u128 128),Z1353,Z1353⟩,(R u109 (R u107 Z2419 107) 109),(R Z4164 u78 78)⟩,⟨⟨Z381,(R Z5403 u84 84),Z381,Z381⟩,(R u87 Z1609 87),(R u87 Z2828 87),Z4628⟩,⟨⟨(R u109 Z663 109),Z5726,(R u109 Z663 109),(R u109 Z663 109)⟩,Z1991,Z3335,(R (R Z4905 u78 78) u84 84)⟩,⟨⟨(R u87 Z1083 87),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u87 Z1083 87),(R u87 Z1083 87)⟩,(R u107 Z2229 107),Z3763,Z5041⟩⟩,⟨⟨⟨Z161,Z5241,Z161,Z161⟩,Z1409,(R u113 Z2511 113),Z4250⟩,⟨⟨Z470,Z5458,Z470,Z470⟩,(R u113 (R u65 Z1714 65) 113),(R u126 Z2990 126),Z4746⟩,⟨⟨Z810,(R Z6037 u16 16),Z810,Z810⟩,Z2053,Z3458,Z4931⟩,⟨⟨(R (R (R Z1145 u88 88) u94 94) u118 118),(R (R Z7026 u64 64) u128 128),(R (R (R Z1145 u88 88) u94 94) u118 118),(R (R (R Z1145 u88 88) u94 94) u118 118)⟩,(R u60 (R u43 Z2250 43) 60),Z3875,(R (R Z5075 u78 78) u84 84)⟩⟩,⟨⟨⟨Z263,Z5284,Z263,Z263⟩,(R u96 Z1451 96),Z2575,Z4348⟩,⟨⟨(R u43 Z519 43),Z5592,(R u43 Z519 43),(R u43 Z519 43)⟩,Z1782,(R (R u60 Z3075 60) u64 64),Z4783⟩,⟨⟨(R Z931 u84 84),Z6779,(R Z931 u84 84),(R Z931 u84 84)⟩,(R u120 Z2089 120),Z3591,Z4960⟩,⟨⟨(R (R (R Z1226 u23 23) u32 32) u56 56),(R (R (R Z7306 u16 16) u64 64) u128 128),(R (R (R Z1226 u23 23) u32 32) u56 56),(R (R (R Z1226 u23 23) u32 32) u56 56)⟩,(R u45 Z2311 45),Z4020,(R Z5097 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5164 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u30 Z1319 30),(R (R Z7430 u88 88) u118 118),(R u30 Z1319 30),(R u30 Z1319 30)⟩,(R u45 Z2338 45),(R Z4122 u78 78)⟩,⟨⟨(R u87 Z343 87),(R Z5351 u84 84),(R u87 Z343 87),(R u87 Z343 87)⟩,Z1588,(R (R Z2756 u56 56) u62 62),Z4512⟩,⟨⟨Z608,Z5675,Z608,Z608⟩,Z1890,Z3211,Z4844⟩,⟨⟨Z1002,(R Z6885 u16 16),Z1002,Z1002⟩,Z2206,Z3716,Z5005⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5211,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1359 u94 94),(R (R (R Z7629 u64 64) u118 118) u128 128),(R Z1359 u94 94),(R Z1359 u94 94)⟩,(R Z2456 u64 64),(R Z4188 u78 78)⟩,⟨⟨Z394,Z5435,Z394,Z394⟩,Z1614,(R (R u120 (R (R Z2888 u88 88) u118 118) 120) u128 128),Z4656⟩,⟨⟨(R Z693 u16 16),Z5738,(R Z693 u16 16),(R Z693 u16 16)⟩,(R Z1995 u118 118),Z3394,(R Z4912 u78 78)⟩,⟨⟨(R u30 Z1100 30),(R (R Z6945 u64 64) u128 128),(R u30 Z1100 30),(R u30 Z1100 30)⟩,(R u107 Z2236 107),Z3813,(R (R Z5057 u78 78) u84 84)⟩⟩,⟨⟨⟨(R Z188 u84 84),Z5249,(R Z188 u84 84),(R Z188 u84 84)⟩,Z1416,(R u113 Z2516 113),(R Z4268 u84 84)⟩,⟨⟨Z478,Z5475,Z478,Z478⟩,Z1742,(R u60 (R u43 Z3005 43) 60),(R Z4753 u78 78)⟩,⟨⟨(R u96 Z820 96),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u96 Z820 96),(R u96 Z820 96)⟩,Z2060,Z3464,(R Z4939 u84 84)⟩,⟨⟨(R u87 Z1188 87),Z7152,(R u87 Z1188 87),(R u87 Z1188 87)⟩,(R u107 Z2270 107),Z3883,(R (R Z5080 u78 78) u84 84)⟩⟩,⟨⟨⟨Z285,Z5292,Z285,Z285⟩,(R u30 Z1472 30),(R u113 Z2605 113),Z4424⟩,⟨⟨(R u107 Z548 107),Z5602,(R u107 Z548 107),(R u107 Z548 107)⟩,(R u107 Z1818 107),Z3105,(R Z4793 u84 84)⟩,⟨⟨Z936,(R (R Z6792 u64 64) u128 128),Z936,Z936⟩,(R u120 Z2095 120),Z3652,Z4980⟩,⟨⟨Z1281,(R (R (R Z7352 u16 16) u64 64) u128 128),Z1281,Z1281⟩,(R u109 Z2315 109),Z4032,(R Z5122 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5173 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1327,(R (R Z7452 u64 64) u128 128),Z1327,Z1327⟩,(R u109 Z2360 109),(R Z4130 u78 78)⟩,⟨⟨Z354,(R Z5365 u84 84),Z354,Z354⟩,(R u96 Z1601 96),(R u120 Z2816 120),Z4532⟩,⟨⟨Z616,Z5686,Z616,Z616⟩,(R u109 Z1930 109),Z3237,Z4854⟩,⟨⟨Z1006,(R Z6901 u16 16),Z1006,Z1006⟩,(R u43 Z2214 43),Z3733,Z5023⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5216,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1385,(R (R (R Z7651 u64 64) u88 88) u128 128),Z1385,Z1385⟩,(R (R Z2460 u16 16) u64 64),Z4206⟩,⟨⟨(R Z403 u88 88),Z5442,(R Z403 u88 88),(R Z403 u88 88)⟩,(R u96 Z1657 96),(R u113 Z2921 113),Z4708⟩,⟨⟨(R Z748 u16 16),Z5802,(R Z748 u16 16),(R Z748 u16 16)⟩,Z2043,Z3433,(R Z4916 u78 78)⟩,⟨⟨(R u30 Z1109 30),(R Z6967 u118 118),(R u30 Z1109 30),(R u30 Z1109 30)⟩,Z2242,Z3859,(R Z5062 u78 78)⟩⟩,⟨⟨⟨(R Z193 u84 84),Z5253,(R Z193 u84 84),(R Z193 u84 84)⟩,(R u60 Z1423 60),(R u49 Z2525 49),(R Z4296 u84 84)⟩,⟨⟨Z501,Z5483,Z501,Z501⟩,Z1771,(R u107 Z3041 107),(R Z4762 u78 78)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z6725,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z2076,Z3547,(R Z4947 u84 84)⟩,⟨⟨(R u87 Z1192 87),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u87 Z1192 87),(R u87 Z1192 87)⟩,(R u107 Z2277 107),(R Z3980 u78 78),(R (R Z5087 u78 78) u84 84)⟩⟩,⟨⟨⟨(R Z295 u78 78),Z5306,(R Z295 u78 78),(R Z295 u78 78)⟩,(R Z1513 u94 94),Z2628,Z4444⟩,⟨⟨(R u107 Z557 107),Z5624,(R u107 Z557 107),(R u107 Z557 107)⟩,Z1837,(R u126 (R u109 Z3137 109) 126),Z4802⟩,⟨⟨Z990,(R (R Z6805 u64 64) u128 128),Z990,Z990⟩,(R u109 (R u107 Z2139 107) 109),Z3671,Z4985⟩,⟨⟨Z1293,(R (R (R Z7382 u16 16) u64 64) u128 128),Z1293,Z1293⟩,(R u109 Z2321 109),Z4056,(R Z5130 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5193 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1343,(R Z7502 u88 88),Z1343,Z1343⟩,(R u45 (R u43 Z2393 43) 45),(R Z4144 u78 78)⟩,⟨⟨(R Z375 u16 16),(R Z5372 u84 84),(R Z375 u16 16),(R Z375 u16 16)⟩,(R u96 Z1605 96),(R u120 (R u87 Z2820 87) 120),Z4600⟩,⟨⟨(R u45 Z634 45),Z5697,(R u45 Z634 45),(R u45 Z634 45)⟩,Z1961,(R Z3261 u128 128),Z4889⟩,⟨⟨Z1042,(R Z6921 u16 16),Z1042,Z1042⟩,(R u43 Z2224 43),Z3758,Z5031⟩⟩,⟨⟨⟨Z141,Z5236,Z141,Z141⟩,⟨Z1398,(R (R Z7696 u64 64) u128 128),Z1398,Z1398⟩,(R Z2485 u128 128),Z4224⟩,⟨⟨(R u65 Z440 65),Z5448,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R u96 (R (R Z1675 u88 88) u94 94) 96) u128 128),(R u60 Z2962 60),Z4738⟩,⟨⟨Z774,Z5838,Z774,Z774⟩,Z2048,Z3439,Z4924⟩,⟨⟨(R u30 Z1113 30),(R (R (R Z6981 u64 64) u88 88) u128 128),(R u30 Z1113 30),(R u30 Z1113 30)⟩,(R u43 Z2246 43),Z3863,(R Z5067 u78 78)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5263,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u60 Z1433 60),(R u113 Z2552 113),Z4340⟩,⟨⟨(R Z508 u78 78),Z5494,(R Z508 u78 78),(R Z508 u78 78)⟩,Z1778,(R Z3047 u124 124),Z4771⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6759,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u120 Z2083 120),Z3574,Z4955⟩,⟨⟨(R (R u87 Z1198 87) u88 88),(R (R Z7256 u64 64) u128 128),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,(R u45 Z2306 45),Z4000,(R Z5093 u78 78)⟩⟩,⟨⟨⟨(R Z299 u78 78),(R Z5318 u84 84),(R Z299 u78 78),(R Z299 u78 78)⟩,(R u30 Z1524 30),(R u120 Z2666 120),Z4470⟩,⟨⟨(R Z587 u16 16),Z5642,(R Z587 u16 16),(R Z587 u16 16)⟩,Z1859,(R u109 Z3145 109),Z4812⟩,⟨⟨Z994,(R (R Z6838 u64 64) u128 128),Z994,Z994⟩,Z2175,Z3683,Z4993⟩,⟨⟨Z1305,(R Z7399 u88 88),Z1305,Z1305⟩,(R u109 Z2327 109),Z4076,(R Z5137 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5147 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u30 Z1313 30),(R Z7419 u118 118),(R u30 Z1313 30),(R u30 Z1313 30)⟩,(R u45 Z2333 45),Z4100⟩,⟨⟨(R u87 Z334 87),(R Z5340 u84 84),(R u87 Z334 87),(R u87 Z334 87)⟩,Z1572,(R u113 Z2725 113),Z4494⟩,⟨⟨Z594,Z5657,Z594,Z594⟩,Z1884,(R (R u126 (R (R Z3208 u94 94) u118 118) 126) u128 128),Z4837⟩,⟨⟨Z999,(R (R Z6877 u64 64) u128 128),Z999,Z999⟩,Z2203,Z3710,Z5001⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5207 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1354 u94 94),(R (R Z7560 u64 64) u128 128),(R Z1354 u94 94),(R Z1354 u94 94)⟩,(R u109 (R u107 Z2420 107) 109),(R Z4166 u78 78)⟩,⟨⟨Z388,Z5431,Z388,Z388⟩,Z1610,(R u87 Z2831 87),Z4632⟩,⟨⟨(R u109 Z664 109),Z5731,(R u109 Z664 109),(R u109 Z664 109)⟩,(R Z1992 u118 118),Z3337,(R Z4906 u78 78)⟩,⟨⟨Z1093,Z6933,Z1093,Z1093⟩,(R u107 Z2230 107),Z3764,Z5042⟩⟩,⟨⟨⟨Z172,Z5242,Z172,Z172⟩,Z1412,(R u113 Z2512 113),Z4252⟩,⟨⟨Z471,Z5459,Z471,Z471⟩,(R u113 (R u65 Z1720 65) 113),(R u126 Z2991 126),Z4750⟩,⟨⟨(R u96 Z811 96),(R Z6040 u16 16),(R u96 Z811 96),(R u96 Z811 96)⟩,Z2054,Z3460,Z4932⟩,⟨⟨(R (R (R Z1147 u88 88) u94 94) u118 118),(R (R Z7056 u16 16) u88 88),(R (R (R Z1147 u88 88) u94 94) u118 118),(R (R (R Z1147 u88 88) u94 94) u118 118)⟩,(R u43 Z2251 43),Z3880,(R (R Z5076 u78 78) u84 84)⟩⟩,⟨⟨⟨Z267,Z5286,Z267,Z267⟩,(R (R Z1463 u84 84) u124 124),(R u113 Z2602 113),Z4350⟩,⟨⟨(R u43 Z522 43),Z5593,(R u43 Z522 43),(R u43 Z522 43)⟩,Z1784,(R u60 Z3076 60),(R Z4784 u84 84)⟩,⟨⟨(R Z932 u84 84),(R Z6781 u88 88),(R Z932 u84 84),(R Z932 u84 84)⟩,(R u120 Z2091 120),Z3598,Z4961⟩,⟨⟨Z1254,(R (R (R Z7319 u16 16) u64 64) u128 128),Z1254,Z1254⟩,(R u45 Z2312 45),Z4024,(R Z5101 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5166 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u30 Z1324 30),(R (R (R Z7433 u64 64) u88 88) u128 128),(R u30 Z1324 30),(R u30 Z1324 30)⟩,(R u109 Z2356 109),(R Z4124 u78 78)⟩,⟨⟨(R u87 Z346 87),(R Z5352 u84 84),(R u87 Z346 87),(R u87 Z346 87)⟩,Z1591,Z2787,Z4520⟩,⟨⟨Z610,Z5679,Z610,Z610⟩,(R u45 Z1892 45),(R Z3232 u64 64),Z4848⟩,⟨⟨Z1003,Z6891,Z1003,Z1003⟩,(R u43 Z2210 43),Z3718,Z5006⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5213,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1360,(R (R (R Z7642 u64 64) u88 88) u128 128),Z1360,Z1360⟩,(R Z2457 u16 16),(R Z4192 u84 84)⟩,⟨⟨Z397,Z5436,Z397,Z397⟩,(R u87 Z1615 87),(R (R u120 (R (R Z2890 u88 88) u118 118) 120) u128 128),Z4672⟩,⟨⟨Z724,Z5742,Z724,Z724⟩,Z2017,Z3395,(R Z4913 u78 78)⟩,⟨⟨(R u30 Z1103 30),(R Z6959 u88 88),(R u30 Z1103 30),(R u30 Z1103 30)⟩,(R u107 Z2238 107),Z3830,(R Z5058 u78 78)⟩⟩,⟨⟨⟨Z189,Z5250,Z189,Z189⟩,(R u60 Z1417 60),(R u113 Z2518 113),(R Z4272 u84 84)⟩,⟨⟨Z489,Z5476,Z489,Z489⟩,Z1743,(R u60 (R u43 Z3009 43) 60),(R Z4756 u78 78)⟩,⟨⟨(R u96 Z822 96),(R Z6715 u16 16),(R u96 Z822 96),(R u96 Z822 96)⟩,Z2062,Z3465,(R Z4940 u84 84)⟩,⟨⟨(R u87 Z1189 87),(R (R Z7162 u64 64) u128 128),(R u87 Z1189 87),(R u87 Z1189 87)⟩,(R u107 Z2272 107),Z3885,(R (R Z5081 u78 78) u84 84)⟩⟩,⟨⟨⟨Z289,Z5293,Z289,Z289⟩,(R u30 Z1473 30),(R u113 Z2614 113),Z4428⟩,⟨⟨(R u107 Z551 107),Z5603,(R u107 Z551 107),(R u107 Z551 107)⟩,(R u107 Z1819 107),(R u45 Z3117 45),(R Z4794 u84 84)⟩,⟨⟨(R u87 Z979 87),(R Z6794 u88 88),(R u87 Z979 87),(R u87 Z979 87)⟩,Z2097,Z3653,Z4982⟩,⟨⟨Z1284,(R (R (R Z7361 u16 16) u64 64) u128 128),Z1284,Z1284⟩,(R u109 Z2316 109),Z4048,(R Z5126 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5178 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1335,(R (R Z7478 u64 64) u128 128),Z1335,Z1335⟩,(R u126 (R u109 Z2361 109) 126),(R Z4132 u78 78)⟩,⟨⟨Z356,(R Z5366 u84 84),Z356,Z356⟩,(R u96 Z1602 96),(R u120 (R u87 Z2817 87) 120),Z4536⟩,⟨⟨Z618,Z5688,Z618,Z618⟩,Z1939,Z3255,Z4858⟩,⟨⟨Z1007,Z6902,Z1007,Z1007⟩,(R u43 Z2216 43),Z3735,Z5024⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5217,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1391,(R (R (R Z7681 u64 64) u88 88) u128 128),Z1391,Z1391⟩,Z2479,Z4208⟩,⟨⟨(R Z404 u88 88),Z5443,(R Z404 u88 88),(R Z404 u88 88)⟩,(R u96 (R (R Z1672 u88 88) u94 94) 96),(R u113 Z2928 113),(R Z4733 u78 78)⟩,⟨⟨(R Z749 u16 16),Z5806,(R Z749 u16 16),(R Z749 u16 16)⟩,Z2044,Z3434,(R Z4920 u78 78)⟩,⟨⟨(R u30 Z1110 30),(R Z6972 u88 88),(R u30 Z1110 30),(R u30 Z1110 30)⟩,(R u43 Z2243 43),Z3860,(R Z5064 u78 78)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5257,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1427,(R u49 Z2528 49),Z4318⟩,⟨⟨Z505,Z5487,Z505,Z505⟩,Z1772,(R u107 Z3042 107),(R Z4763 u78 78)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z6730 u64 64) u128 128),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z2077,Z3550,(R Z4951 u84 84)⟩,⟨⟨(R u87 Z1194 87),(R (R Z7201 u64 64) u128 128),(R u87 Z1194 87),(R u87 Z1194 87)⟩,(R u45 Z2299 45),Z3984,(R Z5089 u78 78)⟩⟩,⟨⟨⟨Z296,(R Z5314 u84 84),Z296,Z296⟩,(R Z1514 u94 94),(R u60 Z2648 60),Z4448⟩,⟨⟨(R u107 Z558 107),Z5626,(R u107 Z558 107),(R u107 Z558 107)⟩,Z1841,(R u126 (R u109 Z3139 109) 126),Z4804⟩,⟨⟨Z991,(R Z6819 u88 88),Z991,Z991⟩,(R u109 (R u107 Z2140 107) 109),Z3672,Z4986⟩,⟨⟨Z1301,(R (R (R Z7387 u16 16) u64 64) u128 128),Z1301,Z1301⟩,(R u109 Z2323 109),(R Z4060 u84 84),(R Z5131 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z5195 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1347,(R Z7507 u88 88),Z1347,Z1347⟩,(R u45 (R u43 Z2394 43) 45),(R Z4148 u78 78)⟩,⟨⟨(R Z377 u16 16),(R Z5384 u84 84),(R Z377 u16 16),(R Z377 u16 16)⟩,(R u96 (R u87 Z1606 87) 96),(R u120 Z2821 120),Z4604⟩,⟨⟨(R u109 Z657 109),Z5701,(R u109 Z657 109),(R u109 Z657 109)⟩,Z1965,(R Z3262 u128 128),Z4893⟩,⟨⟨(R u87 Z1070 87),(R Z6924 u16 16),(R u87 Z1070 87),(R u87 Z1070 87)⟩,(R u43 Z2225 43),Z3759,Z5035⟩⟩,⟨⟨⟨Z158,Z5238,Z158,Z158⟩,⟨Z1399,(R (R Z7807 u64 64) u128 128),Z1399,Z1399⟩,(R Z2486 u128 128),Z4228⟩,⟨⟨Z455,Z5449,Z455,Z455⟩,(R (R u96 (R Z1676 u88 88) 96) u128 128),(R u126 Z2978 126),Z4739⟩,⟨⟨Z775,Z5842,Z775,Z775⟩,Z2049,Z3451,Z4925⟩,⟨⟨(R u30 Z1115 30),(R Z6997 u118 118),(R u30 Z1115 30),(R u30 Z1115 30)⟩,(R u43 Z2247 43),Z3864,(R Z5068 u78 78)⟩⟩,⟨⟨⟨Z247,Z5267,Z247,Z247⟩,(R u96 Z1440 96),(R u113 Z2556 113),Z4345⟩,⟨⟨(R Z510 u78 78),Z5498,(R Z510 u78 78),(R Z510 u78 78)⟩,Z1779,(R u60 Z3061 60),Z4772⟩,⟨⟨Z926,(R (R Z6763 u64 64) u128 128),Z926,Z926⟩,(R u120 Z2085 120),Z3575,Z4957⟩,⟨⟨(R (R u87 Z1199 87) u88 88),(R (R Z7277 u64 64) u128 128),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,(R u45 Z2308 45),Z4004,(R Z5094 u78 78)⟩⟩,⟨⟨⟨Z300,(R Z5320 u84 84),Z300,Z300⟩,(R u30 Z1525 30),(R (R Z2678 u84 84) u124 124),Z4472⟩,⟨⟨(R Z588 u16 16),Z5646,(R Z588 u16 16),(R Z588 u16 16)⟩,Z1862,(R u109 Z3147 109),Z4826⟩,⟨⟨Z995,Z6843,Z995,Z995⟩,Z2176,Z3684,Z4994⟩,⟨⟨Z1306,Z7401,Z1306,Z1306⟩,(R u109 Z2328 109),Z4080,(R Z5139 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z5159 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u30 Z1314 30),(R Z7424 u88 88),(R u30 Z1314 30),(R u30 Z1314 30)⟩,(R u45 Z2334 45),Z4104⟩,⟨⟨(R u87 Z336 87),(R Z5341 u84 84),(R u87 Z336 87),(R u87 Z336 87)⟩,Z1584,(R u113 Z2726 113),Z4496⟩,⟨⟨Z599,Z5658,Z599,Z599⟩,Z1885,(R u126 (R (R Z3209 u94 94) u118 118) 126),Z4838⟩,⟨⟨Z1000,(R (R (R Z6880 u64 64) u118 118) u128 128),Z1000,Z1000⟩,Z2204,Z3712,Z5003⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5209,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1355 u94 94),(R (R Z7574 u88 88) u118 118),(R Z1355 u94 94),(R Z1355 u94 94)⟩,(R u109 (R u107 Z2421 107) 109),(R Z4168 u78 78)⟩,⟨⟨Z390,Z5432,Z390,Z390⟩,(R u87 Z1612 87),(R u87 Z2833 87),Z4648⟩,⟨⟨(R Z665 u78 78),Z5732,(R Z665 u78 78),(R Z665 u78 78)⟩,(R Z1993 u118 118),Z3339,(R Z4908 u78 78)⟩,⟨⟨Z1095,(R Z6934 u88 88),Z1095,Z1095⟩,(R u107 Z2233 107),Z3795,Z5046⟩⟩,⟨⟨⟨Z176,Z5246,Z176,Z176⟩,Z1413,(R u113 Z2513 113),(R Z4254 u84 84)⟩,⟨⟨Z472,Z5463,Z472,Z472⟩,(R u113 (R u65 Z1723 65) 113),(R Z2996 u124 124),(R Z4751 u78 78)⟩,⟨⟨Z812,(R (R (R Z6289 u16 16) u64 64) u128 128),Z812,Z812⟩,Z2056,Z3462,Z4936⟩,⟨⟨(R u87 Z1186 87),(R Z7062 u16 16),(R u87 Z1186 87),(R u87 Z1186 87)⟩,(R u60 (R u43 Z2252 43) 60),Z3881,(R (R Z5077 u78 78) u84 84)⟩⟩,⟨⟨⟨Z276,Z5287,Z276,Z276⟩,Z1466,(R u113 Z2603 113),Z4352⟩,⟨⟨(R u43 Z531 43),Z5597,(R u43 Z531 43),(R u43 Z531 43)⟩,(R u43 Z1789 43),(R (R u60 Z3077 60) u64 64),(R Z4786 u84 84)⟩,⟨⟨(R Z933 u84 84),Z6783,(R Z933 u84 84),(R Z933 u84 84)⟩,(R u120 Z2092 120),Z3620,Z4965⟩,⟨⟨Z1255,(R (R (R Z7331 u16 16) u64 64) u128 128),Z1255,Z1255⟩,(R u109 Z2313 109),Z4026,(R Z5116 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5167 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u30 Z1325 30),(R (R Z7443 u64 64) u128 128),(R u30 Z1325 30),(R u30 Z1325 30)⟩,(R u109 Z2357 109),(R (R Z4126 u78 78) u84 84)⟩,⟨⟨Z348,(R Z5358 u84 84),Z348,Z348⟩,(R u96 Z1599 96),Z2801,Z4524⟩,⟨⟨Z611,Z5681,Z611,Z611⟩,(R u109 Z1918 109),(R Z3234 u64 64),Z4851⟩,⟨⟨Z1004,Z6895,Z1004,Z1004⟩,(R u43 Z2212 43),Z3719,Z5007⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5214,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1383,(R Z7647 u88 88),Z1383,Z1383⟩,(R (R Z2458 u16 16) u64 64),Z4196⟩,⟨⟨(R Z400 u88 88),Z5437,(R Z400 u88 88),(R Z400 u88 88)⟩,(R u87 Z1616 87),(R (R u120 (R Z2891 u88 88) 120) u128 128),Z4676⟩,⟨⟨(R Z746 u16 16),Z5746,(R Z746 u16 16),(R Z746 u16 16)⟩,Z2018,Z3399,(R Z4914 u78 78)⟩,⟨⟨(R u30 Z1104 30),Z6964,(R u30 Z1104 30),(R u30 Z1104 30)⟩,(R u107 Z2240 107),Z3854,(R Z5060 u78 78)⟩⟩,⟨⟨⟨(R Z191 u84 84),Z5251,(R Z191 u84 84),(R Z191 u84 84)⟩,Z1421,(R u113 Z2520 113),(R Z4280 u84 84)⟩,⟨⟨Z499,Z5481,Z499,Z499⟩,Z1756,(R u43 Z3018 43),(R Z4757 u78 78)⟩,⟨⟨(R u96 Z823 96),Z6718,(R u96 Z823 96),(R u96 Z823 96)⟩,Z2064,Z3467,(R Z4941 u84 84)⟩,⟨⟨(R u87 Z1190 87),(R Z7180 u16 16),(R u87 Z1190 87),(R u87 Z1190 87)⟩,(R u107 Z2273 107),Z3886,(R (R Z5082 u78 78) u84 84)⟩⟩,⟨⟨⟨Z292,Z5298,Z292,Z292⟩,Z1477,(R u113 Z2616 113),Z4436⟩,⟨⟨(R u107 Z554 107),Z5607,(R u107 Z554 107),(R u107 Z554 107)⟩,(R u107 Z1827 107),(R u45 Z3121 45),Z4800⟩,⟨⟨(R u87 Z980 87),Z6796,(R u87 Z980 87),(R u87 Z980 87)⟩,(R u45 (R u43 Z2103 43) 45),Z3654,Z4983⟩,⟨⟨Z1286,(R (R (R Z7376 u16 16) u64 64) u128 128),Z1286,Z1286⟩,(R u109 Z2317 109),(R Z4052 u78 78),(R Z5127 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5182 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1337,(R (R Z7482 u64 64) u128 128),Z1337,Z1337⟩,(R u126 (R u109 Z2363 109) 126),(R Z4140 u78 78)⟩,⟨⟨Z359,(R Z5367 u84 84),Z359,Z359⟩,(R u96 (R u87 Z1603 87) 96),(R u120 Z2818 120),Z4592⟩,⟨⟨(R u45 Z622 45),Z5692,(R u45 Z622 45),(R u45 Z622 45)⟩,Z1943,(R Z3258 u128 128),Z4870⟩,⟨⟨Z1008,(R Z6905 u88 88),Z1008,Z1008⟩,(R u43 Z2218 43),Z3739,Z5028⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5221,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1394,(R (R (R (R Z7684 u64 64) u88 88) u118 118) u128 128),Z1394,Z1394⟩,(R Z2482 u128 128),Z4212⟩,⟨⟨(R Z405 u88 88),Z5446,(R Z405 u88 88),(R Z405 u88 88)⟩,(R (R u96 (R (R Z1673 u88 88) u94 94) 96) u128 128),Z2942,Z4734⟩,⟨⟨Z750,Z5823,Z750,Z750⟩,Z2046,Z3436,(R Z4921 u84 84)⟩,⟨⟨Z1111,(R Z6976 u88 88),Z1111,Z1111⟩,(R u43 Z2244 43),Z3861,(R Z5065 u78 78)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5259,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u60 Z1428 60),(R u113 Z2550 113),Z4320⟩,⟨⟨(R Z506 u78 78),Z5488,(R Z506 u78 78),(R Z506 u78 78)⟩,Z1775,(R u107 Z3044 107),(R Z4767 u78 78)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z6732 u16 16),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u120 Z2078 120),Z3553,Z4953⟩,⟨⟨(R (R u87 Z1195 87) u88 88),(R (R (R Z7237 u64 64) u88 88) u128 128),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,(R u45 Z2300 45),(R Z3988 u84 84),(R Z5090 u78 78)⟩⟩,⟨⟨⟨(R Z297 u78 78),(R Z5315 u84 84),(R Z297 u78 78),(R Z297 u78 78)⟩,(R Z1515 u94 94),(R Z2651 u56 56),Z4452⟩,⟨⟨Z565,Z5633,Z565,Z565⟩,Z1853,(R u126 (R u109 Z3141 109) 126),Z4807⟩,⟨⟨Z992,(R Z6824 u88 88),Z992,Z992⟩,(R u109 (R u107 Z2141 107) 109),Z3675,Z4990⟩,⟨⟨Z1302,(R (R (R Z7391 u16 16) u64 64) u128 128),Z1302,Z1302⟩,(R u109 Z2324 109),Z4064,(R Z5132 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z5196 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1348,(R (R (R Z7511 u64 64) u88 88) u128 128),Z1348,Z1348⟩,(R u45 (R u43 Z2395 43) 45),(R Z4156 u78 78)⟩,⟨⟨(R Z379 u16 16),(R Z5385 u84 84),(R Z379 u16 16),(R Z379 u16 16)⟩,(R u96 (R u87 Z1607 87) 96),(R u120 (R u87 Z2822 87) 120),Z4620⟩,⟨⟨(R u109 Z659 109),Z5719,(R u109 Z659 109),(R u109 Z659 109)⟩,Z1967,Z3263,Z4897⟩,⟨⟨(R u87 Z1072 87),(R Z6925 u16 16),(R u87 Z1072 87),(R u87 Z1072 87)⟩,(R u107 Z2227 107),Z3760,Z5036⟩⟩,⟨⟨⟨Z159,Z5239,Z159,Z159⟩,⟨Z1407,(R (R Z7822 u64 64) u128 128),Z1407,Z1407⟩,(R u113 Z2507 113),Z4232⟩,⟨⟨Z459,Z5453,Z459,Z459⟩,(R (R u96 (R (R Z1677 u88 88) u94 94) 96) u128 128),(R u126 Z2979 126),Z4740⟩,⟨⟨Z776,Z5856,Z776,Z776⟩,Z2050,Z3452,Z4926⟩,⟨⟨Z1127,(R (R Z7000 u64 64) u128 128),Z1127,Z1127⟩,(R u60 (R u43 Z2248 43) 60),Z3866,(R Z5072 u78 78)⟩⟩,⟨⟨⟨Z261,Z5279,Z261,Z261⟩,Z1442,(R u113 Z2557 113),Z4346⟩,⟨⟨(R Z511 u78 78),Z5502,(R Z511 u78 78),(R Z511 u78 78)⟩,Z1780,(R (R u60 Z3073 60) u64 64),Z4773⟩,⟨⟨Z929,(R Z6772 u16 16),Z929,Z929⟩,Z2086,Z3578,Z4958⟩,⟨⟨Z1213,(R (R Z7282 u64 64) u128 128),Z1213,Z1213⟩,(R u45 Z2309 45),Z4008,(R Z5095 u78 78)⟩⟩,⟨⟨⟨Z302,(R Z5321 u84 84),Z302,Z302⟩,(R u30 Z1527 30),(R u49 Z2682 49),Z4484⟩,⟨⟨Z589,Z5654,Z589,Z589⟩,Z1869,(R (R u126 (R Z3205 u118 118) 126) u128 128),Z4827⟩,⟨⟨Z996,(R (R Z6847 u64 64) u128 128),Z996,Z996⟩,Z2177,Z3688,Z4995⟩,⟨⟨Z1307,Z7406,Z1307,Z1307⟩,Z2329,Z4088,(R Z5140 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z5160 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1316,(R Z7429 u88 88),Z1316,Z1316⟩,(R u45 Z2336 45),Z4120⟩,⟨⟨(R u87 Z340 87),(R Z5347 u84 84),(R u87 Z340 87),(R u87 Z340 87)⟩,Z1585,(R (R Z2755 u56 56) u62 62),Z4510⟩,⟨⟨Z603,Z5662,Z603,Z603⟩,Z1888,(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128),Z4843⟩,⟨⟨Z1001,(R (R Z6882 u64 64) u128 128),Z1001,Z1001⟩,Z2205,Z3715,Z5004⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5210,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1356 u94 94),(R (R (R Z7577 u64 64) u88 88) u128 128),(R Z1356 u94 94),(R Z1356 u94 94)⟩,Z2435,(R Z4172 u78 78)⟩,⟨⟨Z392,Z5434,Z392,Z392⟩,(R u87 Z1613 87),(R u120 Z2872 120),Z4652⟩,⟨⟨(R u30 Z688 30),Z5737,(R u30 Z688 30),(R u30 Z688 30)⟩,(R Z1994 u118 118),Z3392,(R Z4910 u78 78)⟩,⟨⟨(R u30 Z1097 30),Z6940,(R u30 Z1097 30),(R u30 Z1097 30)⟩,(R u107 Z2234 107),Z3811,Z5050⟩⟩,⟨⟨⟨Z185,Z5247,Z185,Z185⟩,Z1415,(R u113 Z2515 113),(R Z4256 u84 84)⟩,⟨⟨Z475,Z5473,Z475,Z475⟩,Z1731,Z2999,(R (R Z4752 u78 78) u84 84)⟩,⟨⟨(R u96 Z813 96),(R (R (R Z6291 u16 16) u64 64) u128 128),(R u96 Z813 96),(R u96 Z813 96)⟩,Z2058,Z3463,(R Z4937 u84 84)⟩,⟨⟨(R u87 Z1187 87),(R (R (R Z7117 u64 64) u88 88) u128 128),(R u87 Z1187 87),(R u87 Z1187 87)⟩,(R u107 Z2269 107),Z3882,(R (R Z5079 u78 78) u84 84)⟩⟩,⟨⟨⟨Z283,Z5291,Z283,Z283⟩,(R u30 Z1470 30),(R u113 Z2604 113),Z4368⟩,⟨⟨(R u107 Z545 107),Z5599,(R u107 Z545 107),(R u107 Z545 107)⟩,(R u107 Z1815 107),(R (R u60 Z3078 60) u64 64),(R Z4788 u84 84)⟩,⟨⟨Z934,Z6788,Z934,Z934⟩,(R u120 Z2094 120),Z3635,Z4979⟩,⟨⟨Z1279,(R (R (R (R Z7342 u16 16) u64 64) u88 88) u128 128),Z1279,Z1279⟩,(R u109 Z2314 109),Z4028,(R Z5121 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5172 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u30 Z1326 30),Z7448,(R u30 Z1326 30),(R u30 Z1326 30)⟩,(R u126 (R u109 Z2358 109) 126),(R (R Z4128 u78 78) u84 84)⟩,⟨⟨Z353,(R Z5362 u84 84),Z353,Z353⟩,(R u96 (R u87 Z1600 87) 96),(R u120 Z2815 120),Z4528⟩,⟨⟨Z614,Z5682,Z614,Z614⟩,(R u109 Z1925 109),(R Z3236 u64 64),Z4853⟩,⟨⟨Z1005,(R (R Z6900 u64 64) u128 128),Z1005,Z1005⟩,(R u43 Z2213 43),Z3721,Z5011⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5215,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1384,(R (R Z7648 u88 88) u118 118),Z1384,Z1384⟩,(R (R Z2459 u16 16) u64 64),Z4204⟩,⟨⟨(R Z402 u88 88),Z5438,(R Z402 u88 88),(R Z402 u88 88)⟩,(R u87 Z1618 87),(R (R u120 (R (R Z2892 u88 88) u118 118) 120) u128 128),Z4692⟩,⟨⟨(R Z747 u16 16),Z5790,(R Z747 u16 16),(R Z747 u16 16)⟩,Z2026,Z3432,(R Z4915 u78 78)⟩,⟨⟨(R u30 Z1106 30),Z6966,(R u30 Z1106 30),(R u30 Z1106 30)⟩,(R u107 Z2241 107),Z3858,(R Z5061 u78 78)⟩⟩,⟨⟨⟨(R Z192 u84 84),Z5252,(R Z192 u84 84),(R Z192 u84 84)⟩,(R u60 Z1422 60),(R u113 Z2521 113),(R Z4288 u84 84)⟩,⟨⟨Z500,Z5482,Z500,Z500⟩,Z1768,(R u107 Z3037 107),(R Z4759 u78 78)⟩,⟨⟨(R Z825 u78 78),Z6721,(R Z825 u78 78),(R Z825 u78 78)⟩,Z2067,Z3546,(R Z4946 u84 84)⟩,⟨⟨(R u87 Z1191 87),(R Z7181 u16 16),(R u87 Z1191 87),(R u87 Z1191 87)⟩,(R u107 Z2275 107),Z3976,(R (R Z5083 u78 78) u84 84)⟩⟩,⟨⟨⟨(R Z294 u78 78),Z5302,(R Z294 u78 78),(R Z294 u78 78)⟩,Z1492,(R u113 Z2617 113),Z4440⟩,⟨⟨(R u107 Z556 107),Z5620,(R u107 Z556 107),(R u107 Z556 107)⟩,Z1833,(R u126 (R u109 Z3134 109) 126),Z4801⟩,⟨⟨(R Z986 u84 84),Z6801,(R Z986 u84 84),(R Z986 u84 84)⟩,(R u109 (R u107 Z2129 107) 109),Z3656,Z4984⟩,⟨⟨Z1287,(R Z7377 u16 16),Z1287,Z1287⟩,(R u109 Z2320 109),Z4054,(R Z5129 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5186 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1342,(R (R (R Z7485 u64 64) u118 118) u128 128),Z1342,Z1342⟩,(R u45 (R u43 Z2383 43) 45),(R Z4142 u78 78)⟩,⟨⟨Z365,(R Z5368 u84 84),Z365,Z365⟩,(R u96 Z1604 96),(R u120 Z2819 120),Z4596⟩,⟨⟨(R u45 Z628 45),Z5693,(R u45 Z628 45),(R u45 Z628 45)⟩,Z1949,(R Z3260 u128 128),Z4883⟩,⟨⟨Z1009,Z6915,Z1009,Z1009⟩,(R u43 Z2223 43),Z3756,Z5030⟩⟩,⟨⟨⟨Z139,Z5235,Z139,Z139⟩,⟨Z1395,(R (R (R Z7687 u64 64) u88 88) u128 128),Z1395,Z1395⟩,(R Z2484 u128 128),Z4220⟩,⟨⟨(R u65 Z437 65),Z5447,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R u96 (R Z1674 u94 94) 96) u128 128),Z2946,Z4736⟩,⟨⟨Z773,Z5827,Z773,Z773⟩,Z2047,Z3437,Z4922⟩,⟨⟨(R u30 Z1112 30),(R (R Z6978 u88 88) u118 118),(R u30 Z1112 30),(R u30 Z1112 30)⟩,(R u60 (R u43 Z2245 43) 60),Z3862,(R Z5066 u78 78)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5262,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u60 Z1429 60),(R u113 Z2551 113),Z4324⟩,⟨⟨(R Z507 u78 78),Z5493,(R Z507 u78 78),(R Z507 u78 78)⟩,Z1777,(R u107 Z3045 107),Z4769⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z6747 u64 64) u128 128),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u120 Z2081 120),Z3572,Z4954⟩,⟨⟨(R (R u87 Z1196 87) u88 88),(R (R Z7247 u64 64) u128 128),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,(R u45 Z2301 45),Z3992,(R Z5091 u78 78)⟩⟩,⟨⟨⟨(R Z298 u78 78),(R Z5316 u84 84),(R Z298 u78 78),(R Z298 u78 78)⟩,(R Z1516 u94 94),(R u120 Z2660 120),Z4468⟩,⟨⟨(R Z586 u16 16),Z5638,(R Z586 u16 16),(R Z586 u16 16)⟩,Z1858,(R u109 Z3143 109),Z4808⟩,⟨⟨Z993,(R (R (R Z6828 u64 64) u88 88) u128 128),Z993,Z993⟩,Z2155,Z3680,Z4991⟩,⟨⟨Z1304,(R (R (R (R Z7394 u16 16) u64 64) u118 118) u128 128),Z1304,Z1304⟩,(R u109 Z2325 109),Z4072,(R Z5133 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R Z5197 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1349,Z7526,Z1349,Z1349⟩,(R u109 (R u107 Z2409 107) 109),(R Z4160 u78 78)⟩,⟨⟨Z380,(R Z5391 u84 84),Z380,Z380⟩,(R u96 Z1608 96),(R u120 (R u87 Z2823 87) 120),Z4624⟩,⟨⟨(R u109 Z660 109),Z5720,(R u109 Z660 109),(R u109 Z660 109)⟩,(R Z1990 u118 118),Z3325,(R Z4904 u78 78)⟩,⟨⟨(R u87 Z1082 87),(R Z6926 u16 16),(R u87 Z1082 87),(R u87 Z1082 87)⟩,(R u107 Z2228 107),Z3762,Z5037⟩⟩,⟨⟨⟨Z160,Z5240,Z160,Z160⟩,⟨Z1408,(R (R Z7842 u64 64) u128 128),Z1408,Z1408⟩,(R u113 Z2509 113),Z4236⟩,⟨⟨Z460,Z5456,Z460,Z460⟩,(R u49 (R u1 Z1688 1) 49),(R u126 Z2989 126),Z4745⟩,⟨⟨(R u96 Z809 96),(R (R Z5950 u64 64) u128 128),(R u96 Z809 96),(R u96 Z809 96)⟩,Z2051,Z3454,Z4928⟩,⟨⟨(R (R (R Z1143 u88 88) u94 94) u118 118),Z7016,(R (R (R Z1143 u88 88) u94 94) u118 118),(R (R (R Z1143 u88 88) u94 94) u118 118)⟩,(R u43 Z2249 43),Z3868,(R (R Z5073 u78 78) u84 84)⟩⟩,⟨⟨⟨Z262,Z5280,Z262,Z262⟩,(R u96 Z1445 96),(R u113 Z2558 113),Z4347⟩,⟨⟨Z512,Z5587,Z512,Z512⟩,Z1781,(R (R u60 Z3074 60) u64 64),Z4778⟩,⟨⟨(R Z930 u84 84),(R (R (R Z6778 u16 16) u64 64) u128 128),(R Z930 u84 84),(R Z930 u84 84)⟩,(R u120 Z2087 120),Z3579,Z4959⟩,⟨⟨(R (R (R Z1223 u23 23) u32 32) u56 56),(R (R Z7292 u64 64) u128 128),(R (R (R Z1223 u23 23) u32 32) u56 56),(R (R (R Z1223 u23 23) u32 32) u56 56)⟩,(R u45 Z2310 45),Z4016,(R Z5096 u78 78)⟩⟩,⟨⟨⟨Z305,(R Z5322 u84 84),Z305,Z305⟩,(R u30 Z1536 30),(R u113 Z2718 113),Z4488⟩,⟨⟨(R Z590 u16 16),Z5655,(R Z590 u16 16),(R Z590 u16 16)⟩,Z1880,(R (R u126 (R (R Z3206 u94 94) u118 118) 126) u128 128),Z4832⟩,⟨⟨Z997,(R (R Z6868 u64 64) u128 128),Z997,Z997⟩,Z2178,Z3707,Z4996⟩,⟨⟨(R u30 Z1308 30),(R (R Z7410 u64 64) u128 128),(R u30 Z1308 30),(R u30 Z1308 30)⟩,(R u45 Z2330 45),Z4092,(R Z5142 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18771 ok18771)
