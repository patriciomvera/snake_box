import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s20133 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 11543707672) (lf 57349) (lf 57349)) (node (lf 1071961176731336846) (lf 7010402333927667777544) (lf 1071961176731336846) (lf 1071961176731336846)) (lf 1585320401457348696) (lf 3490065)) (node (node (lf 2885787659) (lf 927828389891932190) (lf 2885787659) (lf 2885787659)) (node (lf 5302198343) (lf 140748226986004) (lf 5302198343) (lf 5302198343)) (lf 13282196226605860044900) (lf 3391821)) (node (node (lf 1237015) (lf 14227767360) (lf 1237015) (lf 1237015)) (node (lf 131405666967695) (lf 8707718983484380266544) (lf 131405666967695) (lf 131405666967695)) (lf 17114734831) (lf 3441023)) (node (node (lf 1324114369164140578) (lf 9298077857433082495048) (lf 1324114369164140578) (lf 1324114369164140578)) (lf 974919) (lf 13872496543863466164312) (lf 1597560))) (node (node (node (lf 1335435) (lf 17046683672) (lf 1335435) (lf 1335435)) (node (lf 1466517) (lf 7674593206973476683784) (lf 1466517) (lf 1466517)) (lf 942187) (lf 3522847)) (node (node (lf 11610988677) (lf 9371900839435329765406) (lf 11610988677) (lf 11610988677)) (node (lf 57729796874249) (lf 1044931881311469616) (lf 57729796874249) (lf 57729796874249)) (lf 16040960235) (lf 3424599)) (node (node (lf 2080595979) (lf 123158993305676) (lf 2080595979) (lf 2080595979)) (node (lf 6510223439) (lf 1153035866567475262) (lf 6510223439) (lf 6510223439)) (lf 13577312605488510795824) (lf 1597464)) (node (node (lf 1450121) (lf 9298113889528636407886) (lf 1450121) (lf 1450121)) (lf 6510288981) (lf 141304224768237) (lf 138549404860480))) (node (node (node (lf 13221568645) (lf 1144026463994478616) (lf 13221568645) (lf 13221568645)) (node (lf 21207416893) (lf 8560226073697495678984) (lf 21207416893) (lf 21207416893)) (lf 8929278100447367282850) (lf 3260715)) (node (node (lf 1006739465) (lf 16912842876) (lf 1006739465) (lf 1006739465)) (node (lf 5302231115) (lf 1062957274937262148) (lf 5302231115) (lf 5302231115)) (lf 13429788193594314358860) (lf 3342697)) (node (node (lf 10551960965571011592206) (lf 131956428636256) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 132505178595529) (lf 141303419117745) (lf 954870333990141982)) (node (node (lf 97318390243469) (lf 116009886548010) (lf 97318390243469) (lf 97318390243469)) (lf 761883) (lf 141304358953151) (lf 112161125761100))) (node (node (node (lf 11208302727) (lf 10603642910) (lf 11208302727) (lf 11208302727)) (node (lf 614467) (lf 1153018271025725452) (lf 614467) (lf 614467)) (lf 16443547845) (lf 3408193)) (node (node (lf 3422740499) (lf 1144046258291196016) (lf 3422740499) (lf 3422740499)) (node (lf 130306155323589) (lf 7674701308757696561188) (lf 130306155323589) (lf 130306155323589)) (lf 9298240007368016167084) (lf 3408249)) (node (node (lf 1351843) (lf 927853678659469376) (lf 1351843) (lf 1351843)) (lf 1728659) (lf 66528306045013) (lf 1597504)) (node (node (lf 16040583345) (lf 950373881993625642) (lf 16040583345) (lf 16040583345)) (lf 6510321741) (lf 141304157569248) (lf 138551552344184)))) (node (node (node (node (lf 548871) (lf 112155286749208) (lf 548871) (lf 548871)) (node (lf 167133284139057) (lf 765699906710355976) (lf 167133284139057) (lf 167133284139057)) (lf 123709622460577) (lf 3293461)) (node (node (lf 11476770955) (lf 900806794946347038) (lf 11476770955) (lf 11476770955)) (node (lf 13490512007) (lf 1062939682751217700) (lf 13490512007) (lf 13490512007)) (lf 13282196226605860028488) (lf 3359055)) (node (node (lf 2080563207) (lf 16912449600) (lf 2080563207) (lf 2080563207)) (node (lf 8781650092566125297806) (lf 1153035865627951152) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 140203773452495) (lf 1597475)) (node (node (lf 1892519) (lf 954873080219074632) (lf 1892519) (lf 1892519)) (lf 1777875) (lf 1693419988130267224) (lf 17046986878))) (node (node (node (lf 1089541) (lf 8053587992) (lf 1089541) (lf 1089541)) (node (lf 2007189) (lf 7674638242969750470664) (lf 2007189) (lf 2007189)) (lf 1990885) (lf 3260709)) (node (node (lf 1171471) (lf 112161729380406) (lf 1171471) (lf 1171471)) (node (lf 99135754527527676485861384) (lf 140749300826160) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 16846282987) (lf 3375457)) (node (node (lf 1269899) (lf 139651667968076) (lf 1269899) (lf 1269899)) (node (lf 5436448841) (lf 1153049061109858372) (lf 5436448841) (lf 5436448841)) (lf 141303419363565) (lf 112161125400600)) (node (node (lf 163830118498314) (lf 1135023662652391508) (lf 163830118498314) (lf 163830118498314)) (lf 6510288969) (lf 140754468946156) (lf 918844288233209928))) (node (node (node (lf 13221666949) (lf 1144027563506122776) (lf 13221666949) (lf 13221666949)) (node (lf 69823350956087) (lf 1153035862943596552) (lf 69823350956087) (lf 69823350956087)) (lf 7047258181) (lf 3227955)) (node (node (lf 5436219407) (lf 109962706485320) (lf 5436219407) (lf 5436219407)) (node (lf 13893197963) (lf 1071971071261786192) (lf 13893197963) (lf 13893197963)) (lf 139104127639725) (lf 3162479)) (node (node (lf 105014166282383) (lf 16107110512) (lf 105014166282383) (lf 105014166282383)) (lf 132506252353741) (lf 9445818463007429755056) (lf 1135014319085289502)) (node (node (lf 792728653582860428) (lf 116011631378500) (lf 792728653582860428) (lf 792728653582860428)) (lf 679963) (lf 9445881521099733975230) (lf 1008922877850550356))) (node (node (node (lf 13355835527) (lf 10603724830) (lf 13355835527) (lf 13355835527)) (node (lf 1613893) (lf 8781505939988143390732) (lf 1613893) (lf 1613893)) (lf 7047274535) (lf 3522881)) (node (node (lf 7748434236364146507923) (lf 13690830902) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1062963875027697860) (lf 7231979452087373643814) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 1957999) (lf 3506553)) (node (node (lf 1351717) (lf 954876376337989696) (lf 1351717) (lf 1351717)) (lf 102762089264516544363790356) (lf 16980549861) (lf 13826023502)) (node (node (lf 16040419495) (lf 1098994318964588586) (lf 16040419495) (lf 16040419495)) (lf 8389369933) (lf 3252619) (lf 900806791724777496)))) (node (node (node (node (lf 1138821) (lf 13422362648) (lf 1138821) (lf 1138821)) (node (lf 16174686381) (lf 882793497022201864) (lf 16174686381) (lf 16174686381)) (lf 1013431976446263456) (lf 3473689)) (node (node (lf 13624270987) (lf 9298077834343338311710) (lf 13624270987) (lf 13624270987)) (node (lf 57729259987013) (lf 140748629737510) (lf 57729259987013) (lf 57729259987013)) (lf 15638241481) (lf 3539279)) (node (node (lf 1261021641035644936) (lf 116561655005256) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 44535523156041) (lf 140753058463804) (lf 44535523156041) (lf 44535523156041)) (lf 62129856946281) (lf 11544059928)) (node (node (lf 15637815463) (lf 8265069198701746569292) (lf 15637815463) (lf 15637815463)) (lf 1728711) (lf 16980599027) (lf 112163272884288))) (node (node (node (lf 2483134469) (lf 927851479636181016) (lf 2483134469) (lf 2483134469)) (node (lf 65425170161715) (lf 140746615652360) (lf 65425170161715) (lf 65425170161715)) (lf 1990887) (lf 3211559)) (node (node (lf 10671480971) (lf 1409088) (lf 10671480971) (lf 10671480971)) (node (lf 128107132035209) (lf 17181179964) (lf 128107132035209) (lf 128107132035209)) (lf 15772246187) (lf 3490145)) (node (node (lf 10403094669) (lf 13825409102) (lf 10403094669) (lf 10403094669)) (node (lf 62128917192777) (lf 1153052360450097232) (lf 62128917192777) (lf 62128917192777)) (lf 141303419363537) (lf 13087211544)) (node (node (lf 11611234443) (lf 950352988990685192) (lf 11611234443) (lf 11611234443)) (lf 5973286937) (lf 14093884496544902529118) (lf 1080973874818842696))) (node (node (node (lf 1006706695) (lf 1144030862041055256) (lf 1006706695) (lf 1006706695)) (node (lf 17047216286) (lf 1152999579327774732) (lf 17047216286) (lf 17047216286)) (lf 7852564549) (lf 3424567)) (node (node (lf 5436219401) (lf 112161729740876) (lf 5436219401) (lf 5436219401)) (node (lf 59928551661581) (lf 140753058922600) (lf 59928551661581) (lf 59928551661581)) (lf 139104396091597) (lf 3375473)) (node (node (lf 8191210140627843072142) (lf 17046683768) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 1080987069898670284) (lf 16443662515) (lf 442403)) (node (node (lf 1062944631225090188) (lf 17181179987) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 104576584825608356753915930) (lf 141304359002353) (lf 1135023667417153620))) (node (node (node (lf 1677795335) (lf 116558836432926) (lf 1677795335) (lf 1677795335)) (node (lf 117111747322053) (lf 792721504877281294) (lf 117111747322053) (lf 117111747322053)) (lf 16577798375) (lf 3342661)) (node (node (lf 1243006692703223812) (lf 16107044918) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1062963875027648652) (lf 1153049059365027882) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 13503584177088541573222) (lf 3391869)) (node (node (lf 1315106069256880132) (lf 116556286296128) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 972894631594852500) (lf 2023543) (lf 15033172003)) (node (node (lf 12819161231) (lf 116012436029500) (lf 12819161231) (lf 12819161231)) (lf 778271) (lf 3326211) (lf 1144001175226662936)))) (node (node (node (node (lf 1204359) (lf 15033171992) (lf 1204359) (lf 1204359)) (node (lf 1378164161560985618) (lf 140748226887688) (lf 1378164161560985618) (lf 1378164161560985618)) (lf 876645) (lf 3359007)) (node (node (lf 5167489035) (lf 9298086841542593069086) (lf 5167489035) (lf 5167489035)) (node (lf 44535120437257) (lf 96767761154096) (lf 44535120437257) (lf 44535120437257)) (lf 8255283307) (lf 3473749)) (node (node (lf 1261056275853262856) (lf 138551887888456) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 53331750412361) (lf 8781532989073698357310) (lf 53331750412361) (lf 53331750412361)) (lf 62129722695761) (lf 13086670872)) (node (node (lf 15637815461) (lf 8855446073854818779212) (lf 15637815461) (lf 15637815461)) (lf 1630359) (lf 2072701) (lf 123158389325888))) (node (node (node (lf 4630814725) (lf 1144024264971190296) (lf 4630814725) (lf 4630814725)) (node (lf 11437512780695877238806) (lf 8707718961494147710984) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 1925315) (lf 3326247)) (node (node (lf 113810124955783) (lf 14228488276) (lf 113810124955783) (lf 113810124955783)) (node (lf 8560262138234951729288) (lf 1098982773421408318) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 68727060930637) (lf 3195235)) (node (node (lf 10738679948) (lf 131955623329876) (lf 10738679948) (lf 10738679948)) (lf 114912858317001) (lf 132507057856689) (lf 10940039198)) (node (node (lf 97318390292621) (lf 950352989393338382) (lf 97318390292621) (lf 97318390292621)) (lf 15101272265) (lf 115457101795695841518534718) (lf 1135017070347386952))) (node (node (node (lf 4764852231) (lf 1144052852273938456) (lf 4764852231) (lf 4764852231)) (node (lf 175926223011888) (lf 140748226920460) (lf 175926223011888) (lf 175926223011888)) (lf 16443580645) (lf 3244349)) (node (node (lf 1225023082331226120) (lf 1144030865128407124) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 100344827939109294114947084) (lf 1153012775078117412) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 139104127590573) (lf 3277173)) (node (node (lf 303139) (lf 954873077803057216) (lf 303139) (lf 303139)) (lf 696403) (lf 2007157) (lf 13086752822)) (node (node (lf 16040468651) (lf 950357389318963242) (lf 16040468651) (lf 16040468651)) (lf 1663131) (lf 141304291885296) (lf 131952335061104))) (node (node (node (lf 13490004103) (lf 138549069316126) (lf 13490004103) (lf 13490004103)) (node (lf 8412634141899923931268) (lf 1153018271159943182) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1908841) (lf 3424585)) (node (node (lf 1220741) (lf 112155286831158) (lf 1220741) (lf 1220741)) (node (lf 100949364644900102929465358) (lf 140749300006960) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16175194347) (lf 3506557)) (node (node (lf 11611185285) (lf 1144052852273938496) (lf 11611185285) (lf 11611185285)) (lf 729159) (lf 8523800631) (lf 16107044899)) (node (node (lf 855780697633505422) (lf 140751650029648) (lf 855780697633505422) (lf 855780697633505422)) (lf 1826975) (lf 3244301) (lf 112161729380376))))) (node (node (node (node (node (lf 155653) (lf 138550008840216) (lf 155653) (lf 155653)) (node (lf 1071961176328683662) (lf 7674485120582419595272) (lf 1071961176328683662) (lf 1071961176328683662)) (lf 1585320401457348688) (lf 3522833)) (node (node (lf 2885804043) (lf 954849988058808350) (lf 2885804043) (lf 2885804043)) (node (lf 6912860231) (lf 1153018271562596372) (lf 6912860231) (lf 6912860231)) (lf 13282160193960349040712) (lf 3440973)) (node (node (lf 2080579607) (lf 15033172032) (lf 2080579607) (lf 2080579607)) (node (lf 131405532717199) (lf 8781505959779352690736) (lf 131405532717199) (lf 131405532717199)) (lf 16175194319) (lf 3473791)) (node (node (lf 1324114368157466630) (lf 8855365006862502707272) (lf 1324114368157466630) (lf 1324114368157466630)) (lf 581655) (lf 1693419988264583272) (lf 16912449571))) (node (node (node (lf 1597579) (lf 112155286831128) (lf 1597579) (lf 1597579)) (node (lf 2007219) (lf 7010528434717234380808) (lf 2007219) (lf 2007219)) (lf 106994141370981130044981282) (lf 3178789)) (node (node (lf 13758472325) (lf 9372080983420424912926) (lf 13758472325) (lf 13758472325)) (node (lf 99135754527527676485877828) (lf 1062946279820984368) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 16846266603) (lf 3490135)) (node (node (lf 1270031589404983306) (lf 131955086458956) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 7583965263) (lf 1153049060707205182) (lf 7583965263) (lf 7583965263)) (lf 13577312605488242360368) (lf 13086752792)) (node (node (lf 1908913) (lf 8855446074954330406990) (lf 1908913) (lf 1908913)) (lf 5973385289) (lf 139105067245805) (lf 138551552344128))) (node (node (node (lf 10000375941) (lf 954876376337989656) (lf 10000375941) (lf 10000375941)) (node (lf 173731159212093) (lf 8707800026287440527368) (lf 173731159212093) (lf 173731159212093)) (lf 1876069) (lf 3211569)) (node (node (lf 3288457229) (lf 17047060606) (lf 3288457229) (lf 3288457229)) (node (lf 7181279307) (lf 1071964474192019524) (lf 7181279307) (lf 7181279307)) (lf 139104396091627) (lf 3178861)) (node (node (lf 10551960982613777399830) (lf 15033368672) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 132506252353743) (lf 9445818464107210014896) (lf 1008913529518686238)) (node (node (lf 130304007577765) (lf 116010289201200) (lf 130304007577765) (lf 130304007577765)) (lf 778315) (lf 141304358887615) (lf 112163273244748))) (node (node (node (lf 13355786375) (lf 86865714003998) (lf 13355786375) (lf 13355786375)) (node (lf 1614019) (lf 7231979437793722482700) (lf 1614019) (lf 1614019)) (lf 15369543845) (lf 3440961)) (node (node (lf 10134659219) (lf 139649520484472) (lf 10134659219) (lf 10134659219)) (node (lf 114912724033677) (lf 8560145024297365651492) (lf 114912724033677) (lf 114912724033677)) (lf 8855504637150434525356) (lf 3424633)) (node (node (lf 1368227) (lf 112158239719488) (lf 1368227) (lf 1368227)) (lf 1744981) (lf 13724936101522781798484) (lf 13423108168)) (node (node (lf 16040468623) (lf 1044951123436044330) (lf 16040468623) (lf 16040468623)) (lf 8389402717) (lf 3162371) (lf 94568603435032)))) (node (node (node (node (lf 155659) (lf 8053506072) (lf 155659) (lf 155659)) (node (lf 1450157) (lf 792721504474628104) (lf 1450157) (lf 1450157)) (lf 141302345441441) (lf 3375385)) (node (node (lf 13624254603) (lf 9298059819944828796958) (lf 13624254603) (lf 13624254603)) (node (lf 15503843527) (lf 140748495519780) (lf 15503843527) (lf 15503843527)) (lf 16175145191) (lf 3408207)) (node (node (lf 3691241495) (lf 17046683712) (lf 3691241495) (lf 3691241495)) (node (lf 8781650092566125265038) (lf 1153049059767681072) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 17114718439) (lf 138551552344099)) (node (node (lf 15503515783) (lf 8855446071655795523656) (lf 15503515783) (lf 15503515783)) (lf 1777863) (lf 2056315) (lf 17047249022))) (node (node (node (lf 1409359877) (lf 138546787123224) (lf 1409359877) (lf 1409359877)) (node (lf 16443023509) (lf 1153018270757289992) (lf 16443023509) (lf 16443023509)) (lf 1876163) (lf 3309861)) (node (node (lf 2080497671) (lf 131952938975286) (lf 2080497671) (lf 2080497671)) (node (lf 128107132035269) (lf 140749435043890) (lf 128107132035269) (lf 128107132035269)) (lf 16040943819) (lf 3408225)) (node (node (lf 10671579283) (lf 116562057658446) (lf 10671579283) (lf 10671579283)) (node (lf 62128917192781) (lf 1153055658179723332) (lf 62128917192781) (lf 62128917192781)) (lf 132507192107217) (lf 116559171977240)) (node (node (lf 163834346430498) (lf 1144030862041350228) (lf 163834346430498) (lf 163834346430498)) (lf 8120967257) (lf 139105000128748) (lf 954873083104755784))) (node (node (node (lf 13221798021) (lf 1008922871206674456) (lf 13221798021) (lf 13221798021)) (node (lf 69823350956063) (lf 1153049057083326472) (lf 69823350956063) (lf 69823350956063)) (lf 7047258149) (lf 3277107)) (node (node (lf 3288440841) (lf 1144024268058640456) (lf 3288440841) (lf 3288440841)) (node (lf 8634004080183119200394) (lf 1098992669026058320) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 130307900154029) (lf 3211631)) (node (node (lf 8191075032088930599054) (lf 138554572243056) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 132506252353737) (lf 1990771) (lf 1597612)) (node (node (lf 1062946280693907620) (lf 116012436684880) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 1007691) (lf 9445881521099197104318) (lf 1080980471888609364))) (node (node (node (lf 11208417415) (lf 109961766567966) (lf 11208417415) (lf 11208417415)) (node (lf 46734412161093) (lf 1153035863212032012) (lf 46734412161093) (lf 46734412161093)) (lf 7449927719) (lf 3547567)) (node (node (lf 1220629) (lf 13825065014) (lf 1220629) (lf 1220629)) (node (lf 936861435992506508) (lf 7674701309857208188966) (lf 936861435992506508) (lf 936861435992506508)) (lf 69826572574799) (lf 3539321)) (node (node (lf 160531180961796) (lf 113257751363648) (lf 160531180961796) (lf 160531180961796)) (lf 102762974726248130400632852) (lf 16980549845) (lf 14227767331)) (node (node (lf 12819193999) (lf 140751649718314) (lf 12819193999) (lf 12819193999)) (lf 794719) (lf 3260675) (lf 918821190502694936)))) (node (node (node (node (lf 1204357) (lf 13690830872) (lf 1204357) (lf 1204357)) (node (lf 1466419) (lf 936836692550746120) (lf 1466419) (lf 1466419)) (lf 1153045214564909216) (lf 3490073)) (node (node (lf 13624500363) (lf 9371864810638310735902) (lf 13624500363) (lf 13624500363)) (node (lf 40136939708425) (lf 792727003643379754) (lf 40136939708425) (lf 40136939708425)) (lf 16175145161) (lf 3375445)) (node (node (lf 10330573011789929414664) (lf 123158724870216) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 53331750412365) (lf 7674728344649111994430) (lf 53331750412365) (lf 53331750412365)) (lf 62129856946257) (lf 11543273496)) (node (node (lf 1368201) (lf 8855365009061525962828) (lf 1368201) (lf 1368201)) (lf 2023635) (lf 16980599019) (lf 113260637044800))) (node (node (node (lf 4630618117) (lf 954873077803057176) (lf 4630618117) (lf 4630618117)) (node (lf 11437260579116744491030) (lf 7231979435594699227144) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 1892547) (lf 3227943)) (node (node (lf 113810124955787) (lf 13423181896) (lf 113810124955787) (lf 113810124955787)) (node (lf 8560262142083443769540) (lf 882809991307231294) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1941613) (lf 3514795)) (node (node (lf 10805747853) (lf 138552290541646) (lf 10805747853) (lf 10805747853)) (node (lf 6510223433) (lf 1153055660595642472) (lf 6510223433) (lf 6510223433)) (lf 141303419363505) (lf 138549404860440)) (node (node (lf 15772000427) (lf 950373879711924232) (lf 15772000427) (lf 15772000427)) (lf 8120901657) (lf 14093884496544902398014) (lf 109962102505544))) (node (node (node (lf 2617319431) (lf 123153356161048) (lf 2617319431) (lf 2617319431)) (node (lf 35738356260913) (lf 7010429357724455305228) (lf 35738356260913) (lf 35738356260913)) (lf 7852564517) (lf 3506487)) (node (node (lf 1225023080049508360) (lf 1080977171810222158) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 100344827939109294114947140) (lf 140753327358060) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 139104396091565) (lf 3441009)) (node (node (lf 8191210140077751713934) (lf 139654889193596) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 1080987069898670280) (lf 16577880243) (lf 1335350)) (node (node (lf 1062946280693858444) (lf 950352990869733412) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 2056403) (lf 141304359002337) (lf 1080987068958376032))) (node (node (node (lf 1677795333) (lf 123155906297886) (lf 1677795333) (lf 1677795333)) (node (lf 117111747289221) (lf 882793497424855054) (lf 117111747289221) (lf 117111747289221)) (lf 15638257863) (lf 3293511)) (node (node (lf 1243039678052057092) (lf 983094) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1695823) (lf 1153055656434892842) (lf 1695823) (lf 1695823)) (lf 13503521126143666995278) (lf 3416479)) (node (node (lf 1417381) (lf 1135023662652096576) (lf 1417381) (lf 1417381)) (lf 1098997070630109332) (lf 8523817079) (lf 15033720928)) (node (node (lf 16040583335) (lf 936853181668393022) (lf 16040583335) (lf 16040583335)) (lf 1843423) (lf 3350935) (lf 11543167000)))) (node (node (node (node (lf 1335431) (lf 16107044888) (lf 1335431) (lf 1335431)) (node (lf 16308920467) (lf 7010501413119470108680) (lf 16308920467) (lf 16308920467)) (lf 942181) (lf 3440927)) (node (node (lf 5167489029) (lf 9371873817837565493278) (lf 5167489029) (lf 5167489029)) (node (lf 57730333745221) (lf 855780696961564720) (lf 57730333745221) (lf 57730333745221)) (lf 7315742763) (lf 3490133)) (node (node (lf 1261056275853246472) (lf 139651399532616) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 62127843434569) (lf 8560226103384309628990) (lf 62127843434569) (lf 62127843434569)) (lf 62129722695729) (lf 286744)) (node (node (lf 1351817) (lf 1135019264605880396) (lf 1351817) (lf 1351817)) (lf 2023575) (lf 68727329366077) (lf 131954482479168))) (node (node (node (lf 9463472261) (lf 927853678659469336) (lf 9463472261) (lf 9463472261)) (node (lf 11437512784544503480342) (lf 8781505937789120135176) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 1925283) (lf 3162411)) (node (node (lf 13892706439) (lf 15033794656) (lf 13892706439) (lf 13892706439)) (node (lf 8560262142083443769480) (lf 140750240350270) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 13429788193594314408036) (lf 3309923)) (node (node (lf 10335977612) (lf 14228062292) (lf 10335977612) (lf 10335977612)) (lf 123709085573325) (lf 141303419347153) (lf 13087522846)) (node (node (lf 130304007577771) (lf 950352989795991572) (lf 130304007577771) (lf 130304007577771)) (lf 123159866671304) (lf 141304358985975) (lf 1008918479804039244))) (node (node (node (lf 2617434119) (lf 11544018974) (lf 2617434119) (lf 2617434119)) (node (lf 1597507) (lf 738667308729532428) (lf 1597507) (lf 1597507)) (lf 15638241477) (lf 3277117)) (node (node (lf 1225023082331209736) (lf 1080987067414872160) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 100344827939109294114897932) (lf 765702100633337892) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 130307497500845) (lf 3309941)) (node (node (lf 319523) (lf 109959216431168) (lf 319523) (lf 319523)) (lf 1745107) (lf 66528306159701) (lf 524323)) (node (node (lf 11879637135) (lf 116009885728810) (lf 11879637135) (lf 11879637135)) (lf 2056347) (lf 141304291885280) (lf 131954482544752))) (node (node (node (lf 109960357789828) (lf 139648580960286) (lf 109960357789828) (lf 109960357789828)) (node (lf 8412670170696942895236) (lf 8707800029585975410702) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 66528037642343) (lf 3457353)) (node (node (lf 14295408773) (lf 13422362688) (lf 14295408773) (lf 14295408773)) (node (lf 100949364644900102929432590) (lf 7231979457584931782704) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 132507192058063) (lf 3359103)) (node (node (lf 15369347237) (lf 7600977402648716738632) (lf 15369347237) (lf 15369347237)) (lf 974937) (lf 17114783987) (lf 16107462768)) (node (node (lf 1071961176731369638) (lf 7674476113383164837896) (lf 1071961176731369638) (lf 1071961176731369638)) (lf 1843297) (lf 3375377) (lf 113261241024536))))) (node (node (node (node (node (lf 90119) (lf 139649520484376) (lf 90119) (lf 90119)) (node (lf 1450033) (lf 1152999579059339272) (lf 1450033) (lf 1450033)) (lf 1585320401457315920) (lf 3178773)) (node (node (lf 9597722763) (lf 86869472182302) (lf 9597722763) (lf 9597722763)) (node (lf 98531217785703672605851654) (lf 855774099891798052) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 13282196222757368004680) (lf 3457357)) (node (node (lf 3691192343) (lf 16107044928) (lf 3691192343) (lf 3691192343)) (node (lf 8781650092566125297862) (lf 1153029268558086192) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 140203773485263) (lf 3506559)) (node (node (lf 10847144912192639614982) (lf 9298086864632337252424) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 974871) (lf 1693419988264583256) (lf 16912769148))) (node (node (node (lf 1597587) (lf 113254932676632) (lf 1597587) (lf 1597587)) (node (lf 1351829) (lf 7674611221371986198536) (lf 1351829) (lf 1351829)) (lf 1892581) (lf 3195173)) (node (node (lf 13758734477) (lf 1409078) (lf 13758734477) (lf 13758734477)) (node (lf 99135164195684672269221896) (lf 1071953479075741744) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 15906726091) (lf 3359067)) (node (node (lf 1302683) (lf 13691191372) (lf 1302683) (lf 1302683)) (node (lf 53331750395977) (lf 8560226106682844512324) (lf 53331750395977) (lf 53331750395977)) (lf 13577312604388730732592) (lf 109962102112280)) (node (node (lf 1908873) (lf 1135020364117508174) (lf 1908873) (lf 1908873)) (lf 8120901717) (lf 141304224719085) (lf 139648916504640))) (node (node (node (lf 13221601413) (lf 113257751363608) (lf 13221601413) (lf 13221601413)) (node (lf 1564735) (lf 8781587002582412951560) (lf 1564735) (lf 1564735)) (lf 7315726437) (lf 3162419)) (node (node (lf 3288457225) (lf 918844286689706056) (lf 3288457225) (lf 3288457225)) (node (lf 13893214411) (lf 140750643003460) (lf 13893214411) (lf 13893214411)) (lf 132507057873069) (lf 3244397)) (node (node (lf 10551960982613777399822) (lf 138553498501216) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 123709085556937) (lf 8892402629997261095088) (lf 1080971123556745246)) (node (node (lf 130304007577741) (lf 14161281084) (lf 130304007577741) (lf 130304007577741)) (lf 680011) (lf 140204578824383) (lf 1135019267223158860))) (node (node (node (lf 10134610055) (lf 918821190502891550) (lf 10134610055) (lf 10134610055)) (node (lf 1630403) (lf 7674701295563557027852) (lf 1630403) (lf 1630403)) (lf 7449944167) (lf 3473729)) (node (node (lf 12013723795) (lf 524342) (lf 12013723795) (lf 12013723795)) (node (lf 130306155323533) (lf 1153055656032239652) (lf 130306155323533) (lf 130306155323533)) (lf 9298240007368015970476) (lf 3449251)) (node (node (lf 1400995) (lf 1135019264605519936) (lf 1400995) (lf 1400995)) (lf 64327135043605) (lf 16980549875) (lf 13423370312)) (node (node (lf 12819194023) (lf 1062965521945559082) (lf 12819194023) (lf 12819194023)) (lf 6241820749) (lf 3219847) (lf 10603446296)))) (node (node (node (node (lf 77978150488493595035746308) (lf 139646432886808) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16174686381) (lf 87970057519112) (lf 16174686381) (lf 16174686381)) (lf 141302345375905) (lf 3408153)) (node (node (lf 10403045515) (lf 9371846796239801221150) (lf 10403045515) (lf 10403045515)) (node (lf 13893165191) (lf 936839992696242214) (lf 13893165191) (lf 13893165191)) (lf 15638257865) (lf 3440975)) (node (node (lf 10671546515) (lf 112163608428616) (lf 10671546515) (lf 10671546515)) (node (lf 8781650092016033906830) (lf 1153051258790969392) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 17114718415) (lf 107212987154456)) (node (node (lf 1368229) (lf 1135017065582624840) (lf 1368229) (lf 1368229)) (lf 2023641) (lf 8523849851) (lf 109964249595968))) (node (node (node (lf 2483101701) (lf 139646432968728) (lf 2483101701) (lf 2483101701)) (node (lf 134152365310100) (lf 7674647250169005228040) (lf 134152365310100) (lf 134152365310100)) (lf 1876131) (lf 3326245)) (node (node (lf 5301723143) (lf 11543707702) (lf 5301723143) (lf 5301723143)) (node (lf 114912455598217) (lf 104464342564924) (lf 114912455598217) (lf 114912455598217)) (lf 16040943787) (lf 3440993)) (node (node (lf 10671579275) (lf 123159127523406) (lf 10671579275) (lf 10671579275)) (node (lf 6510223437) (lf 1153049061915164752) (lf 6510223437) (lf 6510223437)) (lf 141303419363561) (lf 116561319460888)) (node (node (lf 1342130965958639626) (lf 1144052852273938552) (lf 1342130965958639626) (lf 1342130965958639626)) (lf 6510288921) (lf 140754468897004) (lf 954873085252239432))) (node (node (node (lf 7231862348606289805445) (lf 116556286296088) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 69823216672799) (lf 1153051256106614792) (lf 69823216672799) (lf 69823216672799)) (lf 7315693637) (lf 3326259)) (node (node (lf 5435924489) (lf 927853684967718988) (lf 5435924489) (lf 5435924489)) (node (lf 1679437) (lf 140751448309840) (lf 1679437) (lf 1679437)) (lf 139104396091621) (lf 3285391)) (node (node (lf 8191210140627843104918) (lf 139654083887216) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1008921229322191048) (lf 7852679219) (lf 139649520787582)) (node (node (lf 8707655931444491223180) (lf 122609506451536) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 614427) (lf 9445881518900173848766) (lf 116559172272212))) (node (node (node (lf 13356032135) (lf 112160789856286) (lf 13356032135) (lf 13356032135)) (node (lf 97926681079912863791333380) (lf 1153049057351761932) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 6912794663) (lf 3227973)) (node (node (lf 46730922074131) (lf 14227767350) (lf 46730922074131) (lf 46730922074131)) (node (lf 1062963875027697804) (lf 7231979454286396899370) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 69826438324303) (lf 3187075)) (node (node (lf 160535408844834) (lf 1135020364117164096) (lf 160535408844834) (lf 160535408844834)) (lf 134704470204565) (lf 16443547861) (lf 14228414548)) (node (node (lf 16040583339) (lf 950373882396278832) (lf 16040583339) (lf 16040583339)) (lf 778319) (lf 3293443) (lf 954849988058529816)))) (node (node (node (node (lf 1597573) (lf 13825064984) (lf 1597573) (lf 1597573)) (node (lf 1378131176212152338) (lf 1062937482117349384) (lf 1378131176212152338) (lf 1378131176212152338)) (lf 1153045214564843680) (lf 3522841)) (node (node (lf 7453250302387237781643) (lf 7822347315643144585246) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 57729259986953) (lf 936842191719497770) (lf 57729259986953) (lf 57729259986953)) (lf 1080992019110461640) (lf 3391829)) (node (node (lf 1261056275853262868) (lf 131954818023496) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 62127843434573) (lf 8560172060188781084734) (lf 62127843434573) (lf 62127843434573)) (lf 62129856946225) (lf 13087637528)) (node (node (lf 1908903) (lf 927853681478058060) (lf 1908903) (lf 1908903)) (lf 1728663) (lf 17114816755) (lf 116559171977280))) (node (node (node (lf 2483200005) (lf 109959216431128) (lf 2483200005) (lf 2483200005)) (node (lf 11437512784544503578662) (lf 7674701293364533772296) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 1892515) (lf 3260711)) (node (node (lf 13892706443) (lf 13691617356) (lf 13892706443) (lf 13892706443)) (node (lf 7969930299079227113608) (lf 936853186835775550) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 62129722712141) (lf 3539297)) (node (node (lf 87971266199692) (lf 139651802185806) (lf 87971266199692) (lf 87971266199692)) (node (lf 7583965257) (lf 1153055660864077932) (lf 7583965257) (lf 7583965257)) (lf 132507191877809) (lf 138551552344088)) (node (node (lf 1053936882281627786) (lf 1004417075240370184) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 15101272277) (lf 14093884496544365527102) (lf 109964249989192))) (node (node (node (lf 4764803079) (lf 138546787581976) (lf 4764803079) (lf 4764803079)) (node (lf 175926223028284) (lf 855771899526365196) (lf 175926223028284) (lf 175926223028284)) (lf 6778560549) (lf 3522871)) (node (node (lf 10035389090457404407816) (lf 1080980470345105492) (lf 10035389090457404407816) (lf 10035389090457404407816)) (node (lf 100344237589254090412032012) (lf 140753461575790) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 132507057627309) (lf 3457393)) (node (node (lf 15100813471) (lf 918844280247222336) (lf 15100813471) (lf 15100813471)) (lf 1080987069898653896) (lf 16846315699) (lf 548918)) (node (node (lf 11879669927) (lf 950352991003951142) (lf 11879669927) (lf 11879669927)) (lf 1728667) (lf 141304358904033) (lf 123158389522528))) (node (node (node (lf 4899020805) (lf 131951999451166) (lf 4899020805) (lf 4899020805)) (node (lf 8412670172896167502018) (lf 936836692953399310) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16040911015) (lf 3375433)) (node (node (lf 1220755) (lf 16912449590) (lf 1220755) (lf 1220755)) (node (lf 100949364644900102929465414) (lf 1153019372953288752) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 13503584177088541573198) (lf 3441021)) (node (node (lf 1351813) (lf 1144030862041055296) (lf 1351813) (lf 1351813)) (lf 9002984002601856041108) (lf 8121147447) (lf 15033172035)) (node (node (lf 16040386703) (lf 936853182473699390) (lf 16040386703) (lf 16040386703)) (lf 1827023) (lf 3547567) (lf 1409048)))) (node (node (node (node (lf 1597575) (lf 983064) (lf 1597575) (lf 1597575)) (node (lf 133052920774802) (lf 7674584199774221926408) (lf 133052920774802) (lf 133052920774802)) (lf 876647) (lf 3473695)) (node (node (lf 1207006482449645572) (lf 954849990474891294) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 57729259970569) (lf 882802294725836848) (lf 57729259970569) (lf 57729259970569)) (lf 8255299691) (lf 3539285)) (node (node (lf 1269787) (lf 113263388508236) (lf 1269787) (lf 1269787)) (node (lf 5436465225) (lf 8707800055974254477374) (lf 5436465225) (lf 5436465225)) (lf 62129454063665) (lf 1335320)) (node (node (lf 1908901) (lf 9372081008709192351820) (lf 1908901) (lf 1908901)) (lf 9076798002143725928598) (lf 14020088513050675347548) (lf 10939727936))) (node (node (node (lf 10000343173) (lf 112158239719448) (lf 10000343173) (lf 10000343173)) (node (lf 21206925373) (lf 7674728314962298044424) (lf 21206925373) (lf 21206925373)) (lf 1990851) (lf 3195179)) (node (node (lf 13892837519) (lf 16107536496) (lf 13892837519) (lf 13892837519)) (node (lf 8560262142083443753096) (lf 936856485370658884) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 13429734148749317144652) (lf 3178857)) (node (node (lf 10738630796) (lf 138552693194836) (lf 10738630796) (lf 10738630796)) (lf 132505178595533) (lf 141303419347121) (lf 900827138461597726)) (node (node (lf 130303739125925) (lf 116009483894820) (lf 130303739125925) (lf 130303739125925)) (lf 761931) (lf 141304358985967) (lf 1080976071694614604))) (node (node (node (lf 4765048839) (lf 1080958479173025822) (lf 4765048839) (lf 4765048839)) (node (lf 565315) (lf 7010501415318493364236) (lf 565315) (lf 565315)) (lf 16443613413) (lf 3350935)) (node (node (lf 1204243) (lf 1144037462198173792) (lf 1204243) (lf 1204243)) (node (lf 130305886871749) (lf 7010555471708161441828) (lf 130305886871749) (lf 130305886871749)) (lf 139104127393965) (lf 3252619)) (node (node (lf 352291) (lf 1135017065582231616) (lf 352291) (lf 352291)) (lf 1728707) (lf 68727597867109) (lf 1335360)) (node (node (lf 16040468647) (lf 950363986388828202) (lf 16040468647) (lf 16040468647)) (lf 1126021966727823514) (lf 1157564759124345056) (lf 1135039060579942512))) (node (node (node (lf 1138699) (lf 900806791725056030) (lf 1138699) (lf 1138699)) (node (lf 8412670172895966150788) (lf 1153055654555844622) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 66528037642341) (lf 3539273)) (node (node (lf 1745045) (lf 13690830912) (lf 1745045) (lf 1745045)) (node (lf 100949364644899552838074382) (lf 7674701315354766327856) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 16175194343) (lf 3383707)) (node (node (lf 1368103) (lf 8265060189303468556360) (lf 1368103) (lf 1368103)) (lf 729111) (lf 17114783975) (lf 16107724912)) (node (node (lf 1071953479747289230) (lf 1152998479547695112) (lf 1071953479747289230) (lf 1071953479747289230)) (lf 12986944728738600517712) (lf 3440913) (lf 116559775957016))))) (node (node (node (node (node (lf 155655) (lf 442392) (lf 155655) (lf 155655)) (node (lf 7583834161) (lf 7674512142180183867400) (lf 7583834161) (lf 7583834161)) (lf 141302345441489) (lf 3277077)) (node (node (lf 10403029131) (lf 1134993975837982750) (lf 10403029131) (lf 10403029131)) (node (lf 13893181639) (lf 936838893184614436) (lf 13893181639) (lf 13893181639)) (lf 13282196226605860044872) (lf 3490125)) (node (node (lf 2080563219) (lf 983104) (lf 2080563219) (lf 2080563219)) (node (lf 8191291231262545068174) (lf 8707800048277673082928) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 17114718443) (lf 3539327)) (node (node (lf 1368199) (lf 9371873840927309676616) (lf 1368199) (lf 1368199)) (lf 103367511432038938879508502) (lf 1693419988264484952) (lf 16913031292))) (node (node (node (lf 7158066364012550996100) (lf 116553870213144) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2007205) (lf 7010555456314998652936) (lf 2007205) (lf 2007205)) (lf 1925349) (lf 3227941)) (node (node (lf 918828891447050372) (lf 109962706092086) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 99135754527527676485877768) (lf 1098975076840013872) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 15906726059) (lf 3318163)) (node (node (lf 1269907) (lf 138552156323916) (lf 1269907) (lf 1269907)) (node (lf 62127843418185) (lf 1153035866970128452) (lf 62127843418185) (lf 62127843418185)) (lf 132507192107241) (lf 109964249595928)) (node (node (lf 1044931881714614408) (lf 1008922872817385556) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 5973385241) (lf 140754468946164) (lf 139651063988288))) (node (node (node (lf 11074183301) (lf 1135020364117164056) (lf 11074183301) (lf 11074183301)) (node (lf 35738356211743) (lf 9002947931467330224136) (lf 35738356211743) (lf 35738356211743)) (lf 7852597349) (lf 3195187)) (node (node (lf 5435940873) (lf 1080973873275338824) (lf 5435940873) (lf 5435940873)) (node (lf 13758980235) (lf 1044949473497514064) (lf 13758980235) (lf 13758980235)) (lf 139104127639757) (lf 3342701)) (node (node (lf 10551960982613777367054) (lf 139653010145376) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 132505178579145) (lf 9445818464106941382832) (lf 1134996726899245086)) (node (node (lf 130303739076749) (lf 122608298491966) (lf 130303739076749) (lf 130303739076749)) (lf 1007699) (lf 9445881521099734106334) (lf 1135019269370642508))) (node (node (node (lf 11208351879) (lf 954849988058726430) (lf 11208351879) (lf 11208351879)) (node (lf 1663171) (lf 8560145011103226118156) (lf 1663171) (lf 1663171)) (lf 7047274567) (lf 3506497)) (node (node (lf 12013756563) (lf 13422362678) (lf 12013756563) (lf 12013756563)) (node (lf 130305886822541) (lf 1153018272770555942) (lf 130305886822541) (lf 130305886822541)) (lf 9298240007367613317292) (lf 3473785)) (node (node (lf 1466531) (lf 1144026463994478656) (lf 1466531) (lf 1466531)) (lf 102762974726248130400632900) (lf 16443662549) (lf 13691805772)) (node (node (lf 11476983951) (lf 1071972721200316458) (lf 11476983951) (lf 11476983951)) (lf 8389369941) (lf 3227907) (lf 86865713807384)))) (node (node (node (node (lf 1106053) (lf 524312) (lf 1106053) (lf 1106053)) (node (lf 1974449) (lf 855771899257929736) (lf 1974449) (lf 1974449)) (lf 1153045214564909264) (lf 3424537)) (node (node (lf 11476787339) (lf 918821193455861790) (lf 11476787339) (lf 11476787339)) (node (lf 1646665) (lf 1062940782262845478) (lf 1646665) (lf 1646665)) (lf 16175145189) (lf 3457359)) (node (node (lf 10671546503) (lf 113263120072776) (lf 10671546503) (lf 10671546503)) (node (lf 1712209) (lf 1153055656837546032) (lf 1712209) (lf 1712209)) (lf 1974385) (lf 11543011352)) (node (node (lf 1450151) (lf 9372081006510169096264) (lf 1450151) (lf 1450151)) (lf 1777815) (lf 17114833147) (lf 112161125400640))) (node (node (node (lf 4630585349) (lf 918844280247222296) (lf 4630585349) (lf 4630585349)) (node (lf 34638307680295) (lf 936823494652952584) (lf 34638307680295) (lf 34638307680295)) (lf 1925351) (lf 3162407)) (node (node (lf 5301854223) (lf 139649520484406) (lf 5301854223) (lf 5301854223)) (node (lf 128107668971721) (lf 114359947362364) (lf 128107668971721) (lf 128107668971721)) (lf 16846250155) (lf 3473761)) (node (node (lf 10805797005) (lf 131955220676686) (lf 10805797005) (lf 10805797005)) (node (lf 7583965261) (lf 1153051260938453072) (lf 7583965261) (lf 7583965261)) (lf 132507192074449) (lf 131954482479128)) (node (node (lf 1342130965958639626) (lf 116009886015530) (lf 1342130965958639626) (lf 1342130965958639626)) (lf 8120901705) (lf 2089087) (lf 1008916280780783688))) (node (node (node (lf 1105927) (lf 1135023662652096536) (lf 1105927) (lf 1105927)) (node (lf 17114325151) (lf 1153055654153191432) (lf 17114325151) (lf 17114325151)) (lf 7315693605) (lf 3359031)) (node (node (lf 5436219405) (lf 1080976072298594380) (lf 5436219405) (lf 5436219405)) (node (lf 59928820162629) (lf 1062977066146562152) (lf 59928820162629) (lf 59928820162629)) (lf 132507057823917) (lf 3342703)) (node (node (lf 8191210140627843104910) (lf 16912449656) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 1080978823360118984) (lf 16577896691) (lf 139651064365182)) (node (node (lf 1062946280693907596) (lf 130856044986478) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 1007643) (lf 9408965512754617893054) (lf 116561319755860))) (node (node (node (lf 1122313) (lf 113260301500446) (lf 1122313) (lf 1122313)) (node (lf 97926681115941660810297348) (lf 1153055654421626892) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16040927463) (lf 3293509)) (node (node (lf 46730922074117) (lf 15033172022) (lf 46730922074117) (lf 46730922074117)) (node (lf 1062962225558880396) (lf 8560145027595900534826) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 69826438291535) (lf 3219847)) (node (node (lf 1315106069256880132) (lf 1144027563506122816) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 1098997070630109380) (lf 1135041812513980628) (lf 14228676692)) (node (node (lf 16040419471) (lf 936845485892304944) (lf 16040419471) (lf 16040419471)) (lf 1040479) (lf 3318163) (lf 1134993975837704216)))) (node (node (node (node (lf 1138823) (lf 14227767320) (lf 1138823) (lf 1138823)) (node (lf 1378164161762451490) (lf 1098966279136378888) (lf 1378164161762451490) (lf 1378164161762451490)) (lf 843877) (lf 3293467)) (node (node (lf 1155085) (lf 927828392710619166) (lf 1155085) (lf 1155085)) (node (lf 57729796874309) (lf 140748898172970) (lf 57729796874309) (lf 57729796874309)) (lf 7449976939) (lf 3424597)) (node (node (lf 10330573011789929414664) (lf 13422755912) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 5436465229) (lf 8707746012778725933118) (lf 5436465229) (lf 5436465229)) (lf 62129856913457) (lf 10939187224)) (node (node (lf 1450149) (lf 9298086866831360507980) (lf 1450149) (lf 1450149)) (lf 2023623) (lf 1144052860663513322) (lf 116561319460928))) (node (node (node (lf 4630683653) (lf 1135017065582231576) (lf 4630683653) (lf 4630683653)) (node (lf 11437512784544503578646) (lf 8560145008904202862600) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 1990891) (lf 3309863)) (node (node (lf 10671480967) (lf 13825835086) (lf 10671480967) (lf 10671480967)) (node (lf 8560226109437932765320) (lf 1044939577892864062) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 68726792478797) (lf 3162467)) (node (node (lf 10738679956) (lf 123159530176596) (lf 10738679956) (lf 10738679956)) (lf 7584096337) (lf 141303419347177) (lf 139648916504600)) (node (node (lf 97318390292645) (lf 950352989259120652) (lf 97318390292645) (lf 97318390292645)) (lf 14564368585) (lf 14093884494345342271550) (lf 1135017068199903304))) (node (node (node (lf 2617368583) (lf 139646433427480) (lf 2617368583) (lf 2617368583)) (node (lf 175926223028272) (lf 936836692819181580) (lf 175926223028272) (lf 175926223028272)) (lf 15906709733) (lf 3195197)) (node (node (lf 1225023082331226124) (lf 116559776251988) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 100344827885064449117683724) (lf 140753864228980) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 139104127590605) (lf 3482023)) (node (node (lf 15033704606) (lf 927851479636181056) (lf 15033704606) (lf 15033704606)) (lf 1728595) (lf 9224480056519836713138) (lf 1597494)) (node (node (lf 11879669903) (lf 950356289807319082) (lf 11879669903) (lf 11879669903)) (lf 2056395) (lf 141304224686305) (lf 1135030264486920288))) (node (node (node (lf 4899151881) (lf 10604183582) (lf 4899151881) (lf 4899151881)) (node (lf 7822338331541218279556) (lf 140748226936846) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 9076870068535266164902) (lf 3408201)) (node (node (lf 14295408787) (lf 17046683702) (lf 14295408787) (lf 14295408787)) (node (lf 100948774286038799349235726) (lf 936845484885508144) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 13503584177088541540430) (lf 3473789)) (node (node (lf 1876133) (lf 138546787582016) (lf 1876133) (lf 1876133)) (lf 1098995421161226388) (lf 7986896951) (lf 15033983072)) (node (node (lf 16040583311) (lf 1098994320709419076) (lf 16040583311) (lf 16040583311)) (lf 2089183) (lf 3178765) (lf 109962706092056)))) (node (node (node (node (lf 1204363) (lf 16912449560) (lf 1204363) (lf 1204363)) (node (lf 1466533) (lf 7010510420318724866056) (lf 1466533) (lf 1466533)) (lf 942183) (lf 3490079)) (node (node (lf 11610988683) (lf 9298113863140357341214) (lf 11610988683) (lf 11610988683)) (node (lf 57730333810761) (lf 936845490254381104) (lf 57730333810761) (lf 57730333810761)) (lf 7449960491) (lf 3359063)) (node (node (lf 2080595987) (lf 116561923440716) (lf 2080595987) (lf 2080595987)) (node (lf 62128917192783) (lf 8781587032269226901566) (lf 62128917192783) (lf 62128917192783)) (lf 13577312605488510992464) (lf 548888)) (node (node (lf 15637717129) (lf 954876378753957966) (lf 15637717129) (lf 15637717129)) (lf 1777753) (lf 14020088513050675216444) (lf 13087211584))) (node (node (node (lf 11074084997) (lf 1135019264605519896) (lf 11074084997) (lf 11074084997)) (node (lf 173731159212093) (lf 1153029265873731592) (lf 173731159212093) (lf 173731159212093)) (lf 1597603) (lf 3244331)) (node (node (lf 927828394254614662) (lf 1409144) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1663051) (lf 1044942876427747396) (lf 1663051) (lf 1663051)) (lf 13429788191944845590604) (lf 3211625)) (node (node (lf 1302559) (lf 139652204838996) (lf 1302559) (lf 1302559)) (lf 123709085573321) (lf 141303419314385) (lf 918841536971112478)) (node (node (lf 130303739125901) (lf 116009618112550) (lf 130303739125901) (lf 130303739125901)) (lf 1007709) (lf 141304358985919) (lf 1080976073842098252))) (node (node (node (lf 9597689991) (lf 1144008873956327454) (lf 9597689991) (lf 9597689991)) (node (lf 581699) (lf 7010555458514021908492) (lf 581699) (lf 581699)) (lf 15906676933) (lf 3375425)) (node (node (lf 3422724115) (lf 131952939040880) (lf 3422724115) (lf 3422724115)) (node (lf 112713566560397) (lf 1153018272636338212) (lf 112713566560397) (lf 112713566560397)) (lf 9298240007368016167116) (lf 3375481)) (node (node (lf 417827) (lf 1144024264971190336) (lf 417827) (lf 417827)) (lf 1990867) (lf 68727597867093) (lf 548928)) (node (node (lf 12819243151) (lf 950367284923760682) (lf 12819243151) (lf 12819243151)) (lf 6510321749) (lf 141304291786976) (lf 1144046259834699888))) (node (node (node (lf 1812045835) (lf 918821190502973470) (lf 1812045835) (lf 1812045835)) (node (lf 1630279) (lf 936836693356052500) (lf 1630279) (lf 1630279)) (lf 66528037642313) (lf 3375437)) (node (node (lf 14295408773) (lf 13825065024) (lf 14295408773) (lf 14295408773)) (node (lf 114912858300559) (lf 8560145030894435418160) (lf 114912858300559) (lf 114912858300559)) (lf 140203907735759) (lf 3408255)) (node (node (lf 1324087979878400006) (lf 8855355999663247949896) (lf 1324087979878400006) (lf 1324087979878400006)) (lf 778263) (lf 139654554599654) (lf 1335416)) (node (node (lf 1071961176731369614) (lf 720654014831771656) (lf 1071961176731369614) (lf 1071961176731369614)) (lf 12986944728738600517712) (lf 3457297) (lf 131952938975256))))))
set_option maxRecDepth 524288 in
private def p20133 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4c512427d83722edc5c084ae80270d9451e804f143a0564229803502e2189c36e86590d8a004c22f8a430b360902009c365147a0d8c0128013009e2874229827d175e0b34521859b093612fa004c00913f512160ee81d5148a2ecc51240098442281c121804f143a05641118a4708a600d40b886290d9a181c0c081670346063c5208a21043a004c01280dd01e60d9451e836308d2013c50e815908a600d40b886270dba17e431286ef0d7e188c376862f0bca0274166827d04ee117c1478a43090a120c2ad80088487013c50e81590446291c2298221140e00d40b886270dba17e43628a2f0302059c2148437087a152c2aa81a3031e29045108a490a662e8452182430b32137c27082cd037607145c3424382ce06041108a07145e088c5238429086e10f42a58555034629040c78a2114922e84521804f143a0564229803502e2189c36e86c50a6611a431486cd0db217e431186ed0c5e158c12189fb0bca0274166820b09c517960278a1d02b21792121c36504852e860278a1d02b2114c01a81710c4e1b7436284690c521b3436c86250dde1afc4d989b50b36158c1b18365147a2e8400489fb008a09f416684bf010e126c5128bb7837206d2004c04f143a056401a81710c4e1b7423485f90c461bb435b862f176e00240028423096a02725dbc469009e28740ac81829743120c260828f059a09d25bfc51116fd14ce0278a1d08a6143c299853d17412e9e2888ba6975719641204b8793f62e1c5124ba1948a290c2cd8b7e96fb09741b2826e830306040ca8ba1144a2df431186ed0c762eac0418a0303ea29145d9c49f16712e865208a29030207a40f28a45146a145c5178b7d04a618945d082089757013c0c68a1c83030604376862316fb013c50e86cb0446291a014c45d009e28740148039006a00c451e8a0713f6098c1b68baa8d970564229816c830328840b3804f143a056431782210446281c52381810d96289259fca4508d6127c5df4243947a01145d74181809e28740ac8a2f006a05ac31386dd0d8a114c0c084ad094e2ee459f4181809e28740ac8a29145e00d40b586270dba19642fc86250dde190c12189fb0186280c04781b516fa074c0f78a35148a094c23582090306145c0028a4108ae0602121c04f143a0564514803502d6189c36e86590d8a114c04481b5037e290c2cd8b3f03da28d41298242967f290c5228b3f16ff125c25d4b7d96fe28a2365c63b0c5e06ac0d4841d0bcb00140c1418d82b206a20c0c04f143a00d40f581b5037e28d44fd8a2f04a6090c04e82090b320b3428784de80fb05640b5404f831a087c510819d148211a45d98a2502ba28b45e0863d0bca18c40c08b7d045e280c51a8bc3145a28845d98a2502ba065c0ce8a4108d22f0431e85e50c6206041178a3516fa280c0c1804f0d9601f451481f7148a145c27982f3176e02fa5e0ca21033a29042348bb3178228925e1c1f717752f060ae81ab03521084002800b03062e3c10c4bbf82ba18bc31d81830db700140d6407d80fa1b6a2f4c15d035101f603e8bb3144a05742f48bb58c62179431e81a88bd301f45df8bb3144228940ae818116fa08bc5018a3503ee291424f81ad0c7e17a43248bb4977f2884234819d14812ef637e86de9777127c5224bb98b36290a2f1c5e300192ece5d986da976f05245094bb397662ed60c68a2102b6089c1128a47140e153406f821897670634510819d148211a432385e50c622ec60ad8181030608bc02b8a3503d6280a257c4af07b92ebe1b18365147a2eb61318bab85ce09f25d4c6ed0c89185608c85f58bea185236dc21f145917be2b180f30bde1b6a5d3c49708ca12ec21186c30dda1ada5d2c06907392e8e131827c96ff07ac5bf4ba18dde190a363c4230c621bbc35c45f38be61b1a5cfc6ed0c5d2e762f486329737137c25184a507b92e662d28a48972f037c10a45f7972217da5cac6310bca18f40d6446384c6012c23182789727170c2ef460982b606022f7c5ef0c112e46376863a971f18c43778646971b27ec0998a1297172db409d4b89876e0dca336c5f90dba19b25c3c08101392e1636e86269707113c01a8170970312c404981b496ff030c50144e7876a1042272c4e5084e139a5bec15d00ae060a5bdc6fd0c31260e23784d692f72dec4bd897f062e260a4bdc32f064625ea5bdc33506520c744c94b7980a611a40c14199892a066422b81d096ef15cc2c38b7584ae102e37186e50cc510261f9840b0812171c1eb830496e71b5c33d4b71844204f25b7c3f306760b141834b5f824a052a5a8c3f516bd12ae5a88153057b04b401342b7857a0e2c15b44a9895612a41ee4b6d824e04a40134b6b8d5612263798694890f122420b8486812b04b404a4b698de61aaa5b3c2c105a92d96127891a96c7093c49f437f870a0dfc2d94b6187e60cfc5afc28706152d7614383f3067e0c1a5adc3f3068a103a5acc3f10766040c0a38b5782322d5630c86fd0c152d4e2d9861f0d661c125a8c10d0256054a26bc4590929131e26384d708812d3e26484d908812d361d985849697091c5a14b4987d60e841ef8400968f04940a64b4587c20cb42014b438216050a5a0c3e1065a0b5259fca45148614545144b3d87d60cdc1d6840496770f841f5832d01170eb41fe4087810e022c1ee4b3982ba06aa59bc15902dd) (ReplayFast.packedGroup 6 0x1102313c5d10b1e189a5d5c58f049e2eaa209c3f30bae104a5e4c5870dbe1bee37e83ef0df616ca313c3f70c4d192636e8648978f15d42c34bc187f22f025e2c4b30b512f0e04b82d89783093c0a64bbf823619d21b4c35906d12da61f88b689777046c2fd4bb98a4a1b8c37286d28bdb003435385ec88430fc42104bb7820604525a1c3f1049a2d0a34dcb730c2119ae359869a8c0719ac30145fd8222183c2fe411b8dfa1a22088c11b06fa04425dac5d714412eae1fb8baa9767183c331436f86b60dba004c35b00112ec635a866904b12ebe12482549757174428085ca97431b5c36a4b999576094c5584b8786822d420bfc3f102fd1bc65c386f096a70fbc5a94b8987662e225cacb3f0b09107e1f7841e81ef03fc07b4b8d88fe0a9a4fdc3eb07c616344fd4b89822a020c2c24b878de61b8234bc6970b012d4e5a9814297030d642af836a86e715ac1b94b69828605c60b8825696ab2db409a4b3f89121b82523c35b171129161ac826b06cd193e37e864e94871b842c24a418ac61b7a517c2810d3f1bf434f8386945b15ec2be8440945317e412b4a25879e110a510c3f306960ee420746698cd619a250ec7030d1f1b5c3474a0780ee0462501c56b0b4d27ee2d985e50801038611a823b01c208624dac5d3082526ce1d786db88fe161a1fec3a906620ff236cc3330d6301dc001469787020a9a34ac349081d19be37e86fb0a65108621081030d6a050c310c66b0c41194637286508cb7045432ac6ad0c1f1b94307464b89722cd207bc0f7004d05fe0bf81428c33197c33386fd0d66186435881430782100220cc249083214ca0b7c16f0df5191e30584e7022919161af85950aad190e1ad837286df09c41b7464186b60dba31ec6b30d6118ee5aa81148c6b0fdc12785010b9918ce1fb824f0b9118be04b813a8a0f141c28584408c4f14042e341ad874e0d640d6461f8cd61952309cb4904aa17e635886b30ccd07560ea86948bcb1aa42b1c6fd0df5155626885a88a670fbc2bc82490b65139e0758136890b1aa45a4444387de15e412685b288430eb4200441f8b66106637d86fd0cbe095220bc3f308250b7e14382ba835306a42cf422f8de61bc210bc69504131bcc33b42038dca1a5a0f9c35907420dac0eecb6b1691075637986fe835b0dac08a81ab8d2a1bcc30641a996d21bc20c8c6b30c3d06362c281858d621acc374417f84aa05c630c816f8dfa197a027c3f309cd00a601c816e80170edc1b8400984e20dc2003c3b30231000e0018a29001228b40278a1d02b2001c51080290c461bb431d864502e2086400580df031a05fc5034171800628a40278a1d02e2290401486250dde190c31186ed0c76001c51081a9146a056421081ab144a07a452285170412094c517417f944a079c50180c3171905c600381951441039e0d9844081071ba400fc6b30c25001e0278a1d001228b40d48a35045e056401486230dda18bc322817f000e0852001c009145a007c523854d009e2874229815901ce28940b88a2103b607cc5018083035e18fc36e86270c92000a0b8c0e7144a0024516801f148e15340278a1d035228d40ac822f042e192c36686350c8205c450181e3148a127c23581ac82e3020c02b82df035d039e0048a2d003e291c2a6804f143a06a451a815903ae07540ec8a0314422914117805708d6085c5c78184803f013c50e8419003e110c227844b1486290429c80e70376129c5cc84e081cf106400f81a9146a0024516804f143a28940c88a0303b62884073822f0c7e1b7420d815902e106460d481dd009e287420c801f0896290405481910405077620c801f082e06a451a8009145a013c50e815903b207740f18a251442280c117805701062e540c24419835228d40048a2d009e28740ac841d03e628841178419148a07640f18a251406015c0418bb5030910660278a1d02b207cc510841d001228b40d48a35045e127c51281d71406015c0c286310dde191c210821683e707540ee8bbb1449007e0d48a35001228b400f81f3045e28840ee8a4508ca064452041f3809e28740ac81f3148a07640ee81e3144a28845018057010606bc31f86dd0c6605fa0f9c41f001228b40278a1d02b211ac51081d503b628945018083035e18fc36e81718c92085a00fc04f143a007c01a8229140d007e0048a2d009e28740d48a3502b205c431186ed0c5e18ec0d58485144a28840eb822f003e280a0d6c6db0309000e0b88003043106a60278a1d02b206b451081e503e607c45128a45140610640d441ad835a28940278a1d005205ac3118a030dda07dc59f41ad801228b40f68a4508d62ec40d6862e897f010c01341b5894e02240df81b4883318fc36e8627005106b63768623005106a624f81ac8053013c50e8159005105ae02b815902d6060c20b841d02da06a40d6416b82b218bc31886ed0dde188c31e816d083206b2014c16d0d9605ac2278a470052290a257c065073910261c5838d0811126e366865a835b020c0d640e7809e28740ac80e685bf10740c241a99722188a073cbb301ce06a213ec6a70cdd090e5cf86228303189c36e8baa81cf020c52281e31405004e16f83dc8013088c5238221140e28bc0c0816704860024009821c803f015c0c24013809e28740ac8453006a05c431486cd0c0e059c06e80e701e6007c4d989b504fa)) (q (ReplayFast.packedGroup 6 0x12e416c45478686140c2a34ca180822e8a64fc6f3030a2d2206cc6b50c06036264ec3df07fd326e2af8c1499330e6c0a94c2180ee11fc6104a258e02289264bc5730b09325624684910881324e0c28bec992316342b9859d0b0214442d84c1d983a0462647c0af02813236338862c8a132c141b28a828a0b14242828440825b04b4059814a99171bd42ce4c89815e301a5fcc3e516ce2fe41b346878d0e1c12643c3870e01318e6318140990b18843754c838c7a1002640cc57027531fe143830498fb0f2c16c42a38d4a19e41514c7b8d0208bc625c4b918960b4a1e8c2c107a131e6022827698ef0f641764c7588c209ea639c2810d9931c613d845f05d931be0a98c6d816202dc0134c6b979e04da634cb6d026d1ae614086b898cf31142d54c658d1e1aba631c38305ed3186286830498bf0bec17c8383079a050262ec3970619316e5ca836a98b313a42d84c57808a09e2335c66b0b39044e08180af022631563078c1698a702e45af4c5187360532627c34b077210420d5c1ab06d5313616c8c4b87961672624c229026d08f611e849b0bd52f4e5e98c16988f0ec42ac837704d2304e60982a4988b0f5c1774c43808201ea620c06f057105d60ba80a68c67163c3194c3f80be01ea61ec58d186b15cc61a4c3b82061ae605786b88b9317242e3824509d2051c17c8c398d1e187261bc3850b0930d627585b0986713442aa84cd18630f5c17682e9008a09ea617c3cb0b6130b61e785b29857021c0534b4396f6158c512ca2516850dce1da837298530ed42074c278d1e0be2612c58d184715cc2d84443888629045f64c219816020c5e34c1f807a01ea60ec5f50e0d135e01d82ea88b3116426b84310add306e286830898330aa410b8366982f186c34686b8982b302c0418bec97bb0e9c1ac810307e215d45f686df0dc21a7c244827f17ba0d9a600c24d1802110a609c3830231304601d80a7002e01ea607c5730b652ef62ac8bbc860712a418182ca981b0edc1b94c0b820a0462604c57313f5301e14082f68c2f185c35f4c05808209da34bc47f0d2d300e22e84e098031c140c8814697ff2e8c22f84610b552dae5b5836697fb2dec0a04bfb86d21224355840097f31a1434c4bdb87ca09ac5ed8368971b0a045c64bf7821a009a5fac57317e716342d94bf1897214825f7c3ad04312fae1c78b5e972f118413c4b3f967e0d9a5c1c2c50609290e1d3855f07ce0dac0d68489070a290a149c575074e0d642af83e717da1b7c370869f09120a4c1b34b7f85820bda5a2c3cd05ed1bf608680e88dcb163c2e546d788b609e20d5c1ab02250a8e15185808c0b1a9436b86e504d215641bb45e38bc61812379c55f17d91b8e08c860f0dc51bbe2c785c88ddb061410c42a387020a8a372c47f0b111b8e35682188dbb2dec35482188daf19e4352847f05460e042c346cf8b1e171a366c2c105e91b2622d827482ef05dc0ba8ba28d8300f402083708d77046c33f46b987da2faa35bc3eb168918661f5861889570fe425541f387be07ca014c45500511ace2228b7e8d4f057c5cb440582b22e0a0a2c3f1028908661f58404842b057c10c41af82be08520c1c15b030505760ae81ae84db0974136426f84ba09ba0b6c15902d90bde1f682f686d70d641b5436786b20d9a201c3eb080516ce1f785b282830fc40a0414787e2051a2dac3ef0b6916c61f785b08b730fbc2dc42fd87da0bf217dc3ed05f50bd61f682f485f30fb417c45f18d6617c2300c6b30c01179e36e85e68c2f1bbc30b46578dde195a312c6ef0c491a1636b86848bff1b5c2ff43878dca0e1a352c6e50dc51a06379868087a31bf41e8465d8cba1b3a351c65d0d8119c632e8670850b1a9c14241238d4e048a303c6cd0c0d108e37684228bc71bb42f146a18dda1b22211c6b7084519ce35d84228c2f1ae421143d18d4a0f421c3c6a1070d17c63518386850b19cc14241238c2e048a006c5f1001917ae2f5800c8bcf179c00643fd87d60ff20a1c3f102850ffe1f583fe86df0edc1b745b787de16da5f6c57516992d2e1f88b4a80170d6c00549b587ee26d25afc3f916bd09d6131827484f7098c13d455786be155a074c36101d110561f9841488230fcc208440f87e6103a1bbc35b06ed0dc61ad837086eb0d6c1ba42cb84ce0b2a13bc26304ed09e61318278860f0fd4183430987ea0c22182c3f506090c2e1fa830a861b0fd418645cf87ee173a2e3c3f70b8d172e1fb85ca843b059c10e415187f205425a3c3f9168d052e1fc814a829b0fe40a6414f87f2053a2e4c3f70b9117361fb85cc8df30ee437c46458af619120dac16503692d6e1dc8b5a82a70fe40a94b2f865612e45974beb82820f3417b408b875a0fac08c865501152fa61d68be516912f9e16282ec97cb185435a4be3948216125f0c10504752f7e2668bdf0b510dce1ad80fd06e52f7e2618a2c899b13342b485ac97bb09a415a46f987e60d1420846878d661a1a335c66b0df11a561f9869484130a045b382a504121a025edc217054519ee36b83810cf60a9a200c3eb08012f6608c80830b0d2f5e19d82e897ab0fc408181428dab0fdc33186650dca1b5c37186d50b0e148c2b884e90b8d2f4e307811882df05bc12b4bbd81d6190a344cbbd0d112f462c9859108812f3e1ed85aa8cf31b9433c4bcd8caa04425e5c4cd0986) (ReplayFast.packedGroup 6 0x64420fc007018a051a0bfc24b02fe0f3c20f46538206194c327801f0322197c0038d97828e031412b450b8ba6163c2d485a7099213642b2850a9aa705cc08285750d4a19446a98bed046e03ac2ac8213045936561f481030dbe1b843748b7b0d0208bc00f859d000e0f3c63e80c102812c1e551840d160d31f61df8c7c8df715cc125825716d2197c1e786fa9b27092c57ccc0f079e2f5257bcaf9081a2bda6c8cb7b0ac605141e78c0e9ad30ed46b44d8f8766161a5ecc3b317b11bbe2e986ee8de31bc42ce4b5582ca2d5404480269b1b02846c5c0f9027904a6094809f02712e8e2168435092a012a15dc2bb056a116e22d8ba28b07160c1bd85889b13140c63f4d878ae62cfe27585b7143a33923a4c3e5074a11fc1358b3f0b1119ae1d2866a8e8f1d1c3a480268c67105c1c68632897f04dc07a84bf0271361607e81369b07140c5a84d8187720cfc2084d7f87d209ac5ca4d7d8ab235e26bdc38b082135e61da8d7781fa190a6bac4eb062a1482363c54d0d8e060a6b9c3ef0ac61a7c1e38c0e821f0f941b440e3821e038c0134d53820a15d41d986a50c1e19446b78117047611e4037817d02e6069a2aac5d70aa930561d98c149803042c6004bdb87462f6a253c4a71aa534ee1248d3a9ae3112c0b649a79096269a6b7c3b3178d302e1d98c0a9a9f11846a748338b1a14ca0acc3b3106500a60ac80289adb0ed41b84d0189d60bd42da43fd86160c241468d0086070ff419886af17421492048c3dd01220c0a35dc6bb05a535ae1318d6981fa0dc26b3c6ff1acb08bc2ce4687862a1a1a5ebc26304ce2f5a320c3b50c81165e2cb83dc8cd7157c3354d6381fa15ac6354d618b4e357e1ed81369abb0f6c2d447af8f5e1f4a6adc385028535662c783f71aaf099c1ae812507b9332e1f083130582332c64e4d5589a616b26a9c1bb09c519ae1f3866b06d52fc61978bf09aa313a42a1c4790a85353e1b6827a975b157c45c46dd8dba051a210c3bf079e108227ec04508be2eb227cc4fd09f21102172c3f507e60b925bcc15b16f134fe0ad802d08962de41218b36938f0fe41fb82511a7e35044e34d4d97622d226a5c54d04293526114813a9a8f092c436406180c2017c0fe4d2b8b4e34ac2d5487d910609ac43e4d4187ee0fe46a08d471a76242a6a3cd4111c92f660818bd8897b125c25e4d4582e607226a0c3f91a82350e125824910c135061fb88f707ee0fe4123887a9a470a5c6914d3f87e60fe40ab4d3d87ee0fe41284d3b849a21a269cc0531a5d34961fa83f91a4934de3118b9f0c1134d624f815c99ef112c28b846519ee05b2699c51708ca120a698c057030534be23581829a5b132c2204d2b89a6177a694c085017d0d36147834c9a4f015c23481829a4b021411a4c9d8742327211ac05f017d08ce11a83850465348e232844b19ee00c60188b369a430a0418c82f689f713ec145830487530ea410c4ba7888a2e9a68fc0a502750a8e1d7847f054534162b98d049a170eac68582189a3b2e843574d0b9a161aba68dc45f08c216b268cc7530eae28b268bc58f0b511ebe3ea847f0f5d0b961728350847f08fc32c8b85166d345630186b499a70ed420b480d8b5e20346694d138566069415a4d1187561002687c38d0c692ef61f0832b07fd02ce05c80b3004d2e260628a768c2f0eb419980770432178e32a8c0a801b0034137425f8c2e120a025c16302c2069a023c04700960dc2028c02b17aa051c1e48121023e01441c380f304be178a285ca2d0882142c2e346ed8d4a183c5de46db87560cc437686da80130edc1b780090ab203ac5c44d0d82b6057c11c4d0b97421482665cccb0d550f1630e868f0c360fc41e242a9876611fc03b81190d360aa21e2c0af05020e1c1e282f69a130ecc08a4d07876630825dec3b3177a2fb217ac3cb05e92ef65de81148d0f0b0427582d90d0e16c25c4c575171134162c28a410b61340e2c783dc9a030b240134cff876e002267ec4a50595335607480269947010c0228370857b33bc0a8814f021e0af2161c32f19450a161998cd480ab0f1416082c30d3e19cc02a828499f70eb42004cf9966e33de2418cf58d4618b2679c243030527ee2bc89fa99e3323413646fd82561bf2677c10d168d33b60928136831b06342004ceb89ba16a2674c30106a1339e1898ce585820be2671c4d30b5133861eb85ca97ef043c5fb4833874a0ebc4194cdf89d2171a517c3ed145d2e562af8b9499bb09ac5624b95972a0d9a089c2810225336e2ba8cb899b3134c0e9484b8756212a66bc4d3039518ee081863b17a9335603b808a99a715e4405411380ee044a668c3bf0801333e2db85e58bca0ffa425c3a50766212a666c3e506d511ce23984710739269e42683ad134d332e34082d899930ce41754cc789a2134c0534cc5820a0452661c57319710da61358368998316345f185b2997f16140c283fe901b15cc2ba880c98b7157c62d4cbd87661a943078587070a04525fcc26b17f132ee1a184148c3f187c3834cb9874a32de2af83e718b52e260828b88996b0d2420a4cb38772105a658c337080532be123810b0c320952650c30b0716103a618cca1056515565da834909a230c42aa4cad89d2150a655c55f0b0932a6008807a8fef1fe45ad87f68ce313a42e5400d8ce20032653c08f004d329605e830c9947))) (q (q (ReplayFast.packedGroup 6 0x163c2d385a90ab215a46cb88f11b2e130c68c86268b93040c2e4824b0b062be42ac860b000e01dc48a88b30bae35522e4c103059a253448d893f0bae0ca403b826b1a36001c593860b06862dec08d86b9126905fe2b9817e88870cfc14383b918620b7a154c75d0ec2004408183b306e624042218905065e045447d83b90b92242c2e9858f081e169c2d4833f0aca0aa447f45c9865e040c2b985c911fe13ac0578ce50d221a3c310870302820f3c2d845c98ae6040c08a88fb0b92289447245c987661a943078587023211e403782de822b0cbc08a444392020b345da85d711f6346c194826b17a60d0c59342a9858202bc2e4857d169d045613582a88023110c008811517ba252c10388f517fb040c6fa4bdd820635942048919183231ec49941158022110c08183b312a615cc12586fb15f2160c36f860b0cfe15642c380071a1235e423c806f127a0f941b280cb00ee03445b3891905be24ca008c4430206004408a8c2d1aa637dc5ee84b9065e365c5fe4d53985a040c6a98d951bef157c49c820711da37d62ba82471bc318dc6d8c66304ad3656143833f07720b346cb850d18fe23c425c832f040e2294689820b1b8e2c1a6a9cc2d0206354c6ca89110abe365c6d84d9587d201dc003860d0c2212245d08d950abe24e425c82071b3711fc2924d958766020c52289389aa70cbc1948914985b0fa40818d6508123064616855f122224ac63dc077015e0a0462a8006985b30646cb88e702060ecc03b80070c1618345bd811b09121ae4522892a98330ca418b890e822b004408a876b927e157c60c4115822a160c2af876a8b070ecc2b9824b185900466bc8d690ab209a46a98d970022160c63d84b9065e2ff65fe88ea98f735e42ac8d69002235945eecd9711e1160e6cb83e902062f7425c832f1b2a160c23c82df00de001c63d860c802315646cb8103059a2e5c00780110082366c6d8c8e7010623c26cdc13f0baa102405f88eb1b4e02bc5024d539af215646cc8c199b2e23da5eecd6511e12f661e781408eeb083c1a185030a89110e22189088cf702a42748b608887354c221867b1202157c6b28905065e12e41f48bfd11fe1dd40378db08eeb0cfc48083b917ba239233dc3e902060ecc48088fb0abe01dc194826b06ce3064349847f16f6046c48286b9081223fa27fc11917b219ec30844098baa13fc1a18cbb0812103a221c7751202242c2af84429aa735a41348d790ab20fa41d98d9b1bc2359448284b9065e354c378858507961b8434082d29bc323ec03b8db1982a23926cdcd790ab21dd44858443888623926b2c5d51441354e2ba88e497fb0fa408183b3015e354c1c086f10b0a0f3c5fe86de9aa702bc16083e91b360bdc1e78d650d15020e1d9807708fe0464041858297a7040c47d88ff00ee02bc1408bd2971f08341a584930a891dd62c6890a80b3016408f81210bd717ac30380f08ee315d42c2402b8056206222bc457092918de352860f0ca235bc5f68d09000e08dc11d854d01be2e3a015cdb11206040c1d983f11bc222ec6a98de511de1dd43b889410aea081c5b482570792047c090865f0cc60e1c5bd864f0d4a183c0a3823b1ade3424003805916f200ac31b4d538206354c1028df49aa7378447789471aa628926fac6fb128d2e3e10a8b8f16f136c64a289031bc2040c1668de711de15d46cb86530ab2157c11b8db1126d37ce07e8dea9be3157c6cb459f8abe167a6f3c0eb01fa379c4a24bdf8ba22f7c3134def87b204ea6f6c5690aca141a6f5c56d0c8537a607580fd1bcf290c49b46378bda18da08ac10307660fc42b9824b0b1a16cc57c87010e0a1b7c30581910b0a001c08a855f00a12be65bd856315f137962c785d119c5378e34786989bc3091c4774ddf87b604ea2cbc43d0872099c2cb4ddd885610cc24a447388e612526edc30d0a620c1a6ecc6930d32158c3428c0f1baf0f2c16a4dd580ee286268dcd1b04e930b62c286df16f6158c6168bd49ba7049c10e4dd183aa3332640c377148e36e46404dcf86ee291c09e8db918ad37361da8643172e35b213cc2ad0d8209e26e5c13107b90b6e0b0816503910b5e16b83bd05b5372623f8b2c8daf29044d942ab85561b5a5c0c3a51701371e22f84a509bd09be01c845504de09f43158b369b8b115c24a842f09bd2e265c48aa885130a2403c82b89b87061c0d34dc1815e0bda6b3c58d1acd36fe21384370add36f62148db49b77040c6474d679ace2fd26dcc45d08be0dda214c429086e137a378c6f10b09029e04480a69b6f03f44764db588ba15ba512c61b144936ce146830c9b63291c1bb821308c608b26d7ca47126d36b605d80269b571aac1e5868105a936a60e580a69b4f01dc4734d838682360a6d2c4c5088105d604481749b130d046c440e3824a2d1c0a7808501c52d3e5a788b096d70c941358b6b07fd06362b9818c9b470c24186828706a9367e1ee84a91b3d368603b8c469b3f14341654d9d8caa33ea634cd8d18d11d262af87489b1731e46c582769a87091c47b4cdf9a8621ea16fc3b9067e0b7a0b8c171028d199633186650d4a2e842c285210ae2337a5bbc24b0df60df45bb4d9b858202bc0a08c3905ed2ee65dc8586960f2c1c5864d9396f6158c6c94d97848e040c60a8bed0dbe1bac5bd86691b2d3666081824b0df62fd438087050c1e) (ReplayFast.packedGroup 6 0x89c5558a8b00fa188c3158ba904fa06bc10a85751936106c5ca829304d905662ba824702b21c9a148c3310c0909ce0758cbc811701342f0808b06c60e942af8ad71b7a2b4c139892116ea23a2139c55f074a12e40158b7511e1022e026808b1246204c1d988e9123e248407e857516ea1b6c2ac8a471219022e02685e107d209cc25c8ad309ca10a41488103076600ac393832b02e61ab40458a8b0c1e00b403e8d090c52181c07980dd01be08745554291902e00ac07e83ab1b9e15645ba880684e70fc449c802b01fa0eac3938a810d521ab45bd860f1036040c08c88f10ef215d4123805082b318dc35640598abe0f9c1d2835907e215d4123810b0ee22e5465c86df04ba00dc5bd864f0d3e2d2c0a38d0d00b101360268d99009a306437f848907f605641f38b8101d604f43fa802b014a204a0acc04d0b5e05645ec881682b30fec041c02b102501360268083069232d402785d50ed62082041c04d0df2020c2ec8415061e0cec410891b0e3624d2041c6f904e6056422c8103052216242af80828b131be44888c2111d90a4608186f9122a24e403b83e70abe001c305860d0bea2dec08d84890dd60d9c2c48291052e30ec360892e88b309cc37c88170abe206c22c830f06762044403871f1029116622c88108d8314345e14459866a11fc5658459158d09ce0278d6901fa0b8c09e404784e61b0402342cb8972157c5698dbd15ad041e04382ca809b041c409804d11d237c448f4c4d840e095a026cd790ab2365c4744047808e013261bc31118e530c61d5824b0ae6040c6c98421185b1aa459f8b5297c70eac3934bdf87ce2e025ecc04f19a60d242ec4bc3867635ec5c14b7786660ea25bac7710dbe1ba45bd863d16962cfe1e084009457029409c42ed89aa0294176472787c61002392c3ab197d1c7e05783af0aea091c08583c5028d1c6e0818c7a8e330df461b47178aea091c31b46f186262dfa377c3ab195d1b5612688e48bd709ac2f5468b8abe2422344c2c10de117ae1d283e506cd118e2c78bde84eb1a4c34c85630d0a375c2d9417594c228ac0608a7882e302bc16084628213117c13a402b8056041e00881710dde2cfc08381090d1217ac2e9858f102e201c1d281750b4d1a262c78bb50e4e1c945ef410982e2041c3778011021217ac19483af0ba6163c40d847f0daa19ee12b8247100d05d62ba82470ab21bda084c01102e2041c2e9858f081204242ba85a71bca15640ba43698ad2159422041098b1e1c5c38c8bde820f1bbc008810706d204222f5c20710350426410824b1036081c12b865f0ae6204433d810886d300440b88107176a2042083c6ef0022041c410881b040e11fc5bb4107967e05c40088369020d05d60ba87fa820f208440b871f0e3620542b9810686d3175c1948343051e0b3440b826b1a362c9a084c81b0d122052083c3e5074a0d6418b82c107e20a0413586b90d161a343408489070e0b541b481070212026c04c85ea8cf715cc2b18d910cf616da59fc37302e11aee1dc833f081d1a2619780af167d14960e581c909662f0a0b8c01102e2207a231c14718721bc20bac3af0d721a242c2417182e21bbc008852508c6205c40a881b074a0c5c10388070aea091c0858175023a2da2231c52508c60ee419f840f0bb205c400886ba8def2dd42c246bb902e206c1d2832f0a1a31fc1ec81750aea201a292c4631aca05c43778011102e20841d286ba82e335f40b880110a4a35a413483e9102a206c16080af062e12e4169867f0d0a2dec08d86f70de216741c18bd897bb12c41654bd3840e0962292c17108c61bbc0088d650a492d8618b8b668a4b205441082c1015e15cc60c87010e061a94347858506f21bc20b8cd7d08c60cfc61483b91ad61bbc00885250bb235e407e8deb0ace1c7440d8505040e201c5b08247021602a40b8452588c61bbc1f4852517ba12cc24987748a4b1024008882088c71bbc00884630a4a204235dc55f0ae62f8c60c45258a4a2f4c0ac83e9102e205413586b91bc60d9a292c6bb17a6149440d4c1984962fd235dc4090d762f4e2af88168d7705641f48817104209ac5e944638022306440883e90022118c40d84b90d75118e008846307d21aee1948d6904d2205416086bb0d71306600888110dde30646be8525840e0ca425c847f0a4a1b4c35283af0b113066008881b1832118e25982cd0fea35a407e846301c208440e94c19903635f420483e910422f761258d6697a7092c5fa81d506cd2d3e2af8d668de30c5c17b46ef8022203a35cc32905823222332c06f034d194e1da86428b970ee4143833f05690b5e04b82d68b93183c1228db081b70ca406d44c38bae338a15dc63714490aa6340822f189905fe15d8045056905d61f284b90abe316c2c286f101d61b8409d8681012e31f208ac17302e903861da8ca31b99004600882a901c204541dc817f0ba6163c20785a70b520c3c2ac845d0966163c2e983b3040e365c3328257048a1bbc2e584a11a3105fe08182070df62ff447b411581c204542e9858f0b4e156408180838106365c473411581c2040c1b98115040e1bea08ac91b022a24fa070c59909862ed41b9893901c225342e9858f0b4e23c42ac8d9681c3040c3bc85730496160c0bf8af90ca6156c36f860b0482363c00386590c922e744788b7901c1130e1b985c90ba6)) (q (ReplayFast.packedGroup 6 0x914617419791820ee437c88b51162081c28784e508220c3c25c8b070346065c0c781a1159e2a245478d3f1429090e1218b78984f313c45e46d180121f8a12fc5610ab6097a343cc3d058213ac34386d10e06030c6134c8f89d634121e2c3c5070e0f246474c7f850235fa62ac0af063a0a040818c55140d30ae135820898230d0463f48cb8caa33122aacbb51196201403b836302aa04942aa89291a32304409c42ab85c60aaa383c4830e0e1af2009c045002630aa5bec03716f9307e06f8d4a8e0f2e7c5bc451386ca00dc28944ff82060ecc23f833500ee13fa376c5750c6d0df61be8a068c43166464c44598aea11640d7461d820a1bb22dac24b0b690be631087070c3a1a3c05784eb05f104d660f807b007604d261bcc37021d365603b831d01a533065fb839c96d30e942af857319812aae2b580fd06ee280c5b48aaa9927324c6884c378d26046c61b4ce18e3234225d9cbb3022131766708c5c98f30cec1754c47988e03ac0884a57851e09ac1948a5718f22af25fcc3af0abe2fe262dc0a90a1a316a6c9c58f1405364608186fa9b0f183c6d846018c02199a633c4dd18cd10a621482ee800b11ac24f80049aff092c08181709acf15cc2db4d658dc600aa6adc24f017a173c1eb83db061a0e640a94bcd979a1002601c24711e50aa6601809707ca12e40d7855f05521b82601ccb901d604f2336c66d0139041e08383dc811b023409280be97e336fc60145c782c605940fe45bd87ee16f46cf40918b1e04941fc8155136a174c1c4838d071e171c0488b5e8da313ac191858d17e21b446abc11b0ac61b341c085b08a3303e428c4c098756302262dc33b18b535560aa841699331b8c0044049868e0122639c1550c6517be64c85ce8aab0d2426885d70b5216b42aa83d718e515366dc83770c860b9c1db8c568a27153406f85ee897b144c25e45538a9e154c116415d88a600d459b4005830600140ae4d538772103a503c3b1140d04ae095814a9a9f02f46a1c12502a53466166836304d6362c5084d158bae32ea686c0f9014204ea078c0df01e134062308c56862b0c546c3433d9a2a035a176c2c5067a0bb228cc13301c511162228469054214642414ce381ee194a1bec37d07060a9a4e6c1251b09272e4e589cd07b9337e1fc8d5684330eac10c4cbf8236158c17c4cbd8abe160a617c125029d0f462bc823a85f70fb41f083d085f30bec17c8381185d28760aa8c4e85fb1ab42b98105049218da0a2c147028a0e0c1c283cd079e0bf450e85b8968f05545a34cab840e2ec4658437f8496158c5bd837e97b3242c2758904877b2d1435483bc8c67174c31947178e2e337a1e1c3a117b10b7616e8dc6821f0e8c087405587860152149c10505250f1618e83c499370e9464d41ab874e06aa104c3110411317662e85cc9873092c27585b496a7042c5a943bd815e0c84655821907820ef41bc81451872370265ac4d505dd0dfe0a28147079e0dfa655c32108062d14354465b8cb608622dacb7b0ac616d42db83cf1ab5328e32d8b3c9913099c13182ee990716dc1c08d0098fb0eb46574c7b8c16183c5bd86ad19f60f045ea4b538af22d4a639c46105d12d1608d8b7b015e051c0a28383168931c60818146985b0eb439340ed875603b2210c42102060eac2b98af918592ffe0228bfe82b315640ac4c63848e095a28fc47f0a3d317e268834705d1316e1628308989713742d54c3b866e0862610c1031a112f661ef8366979f0d841af821c9793081c45546e3827e0fec0ab42b389260aca1e5c11b16f60f3c1e58c6281470ccc03b86e2808f028c023415984d2056205ac0b51b592f0e26e8bcf1a3d2e06274852096eb0f6409782ee96d316b41ed82e70275195e32b863096af02bc62f469780ee1a5a59fc0fd1b412b5e07e837686d70d9c1b5826901d62b1e6f782ea955715ac07e8a030b5a0f6c6404a818ab21dc2523c44f166d01260248d4e8e371c6c12a465d8b0a03b636f80ed0dd118ee31d8bb70782367231cc65d0c711de664186668ed715cc5e444c7898e16aa38dc3ab0e351c7e0858247028d1c6e32f866701db158c31e80ec8e2f092c6a146ff805620ba360c4930bbd186e07e856b1b9e358a302c28106220a922c4c6830dea056222cc4590dd1160638086a50b0112be5fa81d517bd116631e8be288530f6409c441b82062d5c0a0433180d212ba148c05f004d06be1d28caa82b30fa462540ef875e35fa076ccd1181d029e63882ea80b30b8c63c4051848e042c5b4400980b2002447a881f0022249c00480510c362d2c08e8139014a230202cc00900b22512045c03b014d016602c8009075623d440f8575021618dc30d86ad167e2f5202cc009048e23d2026c0d104310026004804d00b22064026802b1242379c07788ba80b3022c40383ab0e4e1aa45bd80591696205c08e8d8481170eac39386ad00a21d4c3ab81030c1e04640378bb701d622941068da702e6124c0d3818718d101460818716801301341f885e101160b340d78103076600241f3855f148603b456b4009809a05641d9810307e2002439386a90d5a2dec327860f1a12001c07582910aea091c6868050852323b467f829111cd00261d9893711de0024610891282b30ecc08188f102b225020d7c1af00b2201a0d7c81701fa1fd4077c0a5027903b607780ed0446) (q (ReplayFast.packedGroup 6 0x214148469786660cdc4bf463b86b60f7231bc3a31489189e197833712f917961f183ab0bca30922f5c55f0bd5028e1d880a28a2b0f9c28a43a980720ea22e4c3b31989144e228851282270ec408945bb87c218da2cbc45116f900262cc80088127024c5ee426197ae002a02ac26100a9161e1d786968a2b0e945ca4509875a18ea277c35d0b2d139e12586d488ab081c02882570782199c31e8cb0877b112c01a8cf887531154678802886eb1424587436f86de145428b8ace86df2a8c2888aa08633221c441855f11090bd62868d5a85d3093c28680bd18ba356c2dd85ee822f1c4c3eb4113863a044a080c38d0d9d002e3b08101001604fc3c087690046007405f81170eee0c841de82470ead045e3b0813f0e4231543b282b30efa0514191878b0ba6002420682e90e290406080800b0f021da43bb802b0e421d9c5ad8c550ec9040600586e3001604fc3b48023003a1c42005c7810e420ecc00587770e7604940aa8cdf0202163c3c386c70eae1dbc2ba84e7196d04063c087210ec21cec005877719be162c0aa812507660fe43b4826306ba09943c5859705ea0e3c08084130eae357c3be82490a6603ac275876b0e02172423c860f022e1d9217ac7810f1615cc1ae873b07f2049400587770b2e337c2c581550ed22d1c0a582450152303c38086a505ea175c3be89b3062a1d9437c876685eb1cec092800b0eee05541ae83f90b2e1e0439087610f16337c2c58b47048a303c38086a5076615cc2c2855902721dac00a8023196616b43b28cc708fe189a139c68d0e020bd212fc575020a1a7a005c73b0f020eac3b4826304ca1c8418c800b00de0dbc20086ad0752156412f876f076e0ae41ba847904e5097e3b4878106320ea41d5836f08020a3c2af87870d5a1a9435485630e12096c6ac878b19be15cc2c58587186a16c427784ed04bd0ea63c083ab0ed20dbc20086ad0d4a1dc43ab436f8756098c133836e80170eac131826700160dbe1df83e107be0f8c3b3876f0f0e0dbc62f8d590ab21df4647878a801704941d5826304ce10045e686a90d561ab407585630d021a94307800b000e1dbc1c28719035e0d943c38d5902761e2c66f80970b162d8461a876718be1df218cc7210eca0c641d486ad0c1e19e43528281075601dc05182a502221c641b28c470edd1ba637487ac85d3098c133843908560ba4175872d814a138217cc32305f11c56215843909be1d9c3c3873b0efa02bc25c8a7a8cab19543a547138abe1f22388c0bf015e29da387c72d0abe1cd2376c7cb0abe1f72374c55f0f71045e62081168dcf1d0c01587ba8c4f1f6c3ef8573075e1da414088f10c4e1cba36bc3b71ad51b362af87968d8f0ed46b5465584c6099c0528cb48567098c13283b906960aca323cd0f1aa918de1d08b6a8c670294644460d8ae606ba27bc33d07fd13d627a841d09ed148e2678da486930a0413582c10c0a2efc17b419b820a342432a8d1081c723041a4819b01c6055405688b10ba6175c29140e391820d240cd80e31161155608286cc81c70554056863301c6148e3fa85230c1a007c45e45239002237c4718105040e092436640e38c6618340568d15082e0e3c45b828107da0e7c669855501c6200446b8105024a0d6429140e38c4e1c54388812501c5189e1248105140e35cc30545558c66334c2aa88d88c1b15e42ba88e283370d244608155115a02b40cd85d70ba622ac4578573003e1fca0cdc0ad0fe601dc50c819b032606945458a9115a235c42348d368693216c4608637114a0fec30687ff06921fe401588008693175c5da869506920ed4619460d9162091c1fd860d00560aec3238bb50bae230c2048627071a1a544668c551189191e1fd86c711c2174c5ad88c700ee31545ac8c5b11a50aee2ba824702160aea306c6470c1a237c5da88c88c1b042c12386cd046e281c305860d16f61a0438f8b4b018603241e083cd0dae12cc16c88d109a2237a36bc5a90b1e230a31bc8b107f6143c45f802b0c6e1fcc5e488a909fe364445388af0ba62d6a31bc3fb005622c431b85d3048e042c1be820718c61fdc368c6ed0cc518de2ba82470216081c63186fb0cc618dc40246cd80ee0ec46c38118881704142ba82491bc10df62ba82071366102c631423782062d0c11b42f585020c6c27582f51845007e03b847f066a26cc37386e916e6007c1be46c791be00ac46746478bae237a2e4c5730dae359a2dac0eb1841148e34f8646890b16d424242378c16281a0a2c3230289065e2b1811b09d60c8c641414783ee2a920a2c24b09d60be4057814481c72d7c05b80b1097d02b64598c2701c61be43fc83b91162360420887fb061e02b440188010da21fcc2ba82a9139a1ff2056c20708220c3c38787130ff20fec4da8801100a00ac2b984eb0fc630e438087030d4a19443478ba119ca1b342918d75015202b41c18379050611f425a8c2f048a1fcc3b883d10d8e08da071cc270df20ee41fd8d810822065c4da88b5116e22c41878207028e1d3c3a688e300560ecc42f88af024a04dc07c813901d6038c2e48cc49513078c0f08c2e828f051c54485730af222b20a3c103015e092c17c814695132a3c32f84eb040e30e4381868f19ca02a45448256987316dc583c24911492a3e275811b0ac630e465f86cd01520e042db8a89848a30bc42d44e58152) (ReplayFast.packedGroup 6 0xc44603416f849205ba2e1c2690411165619a86b08aff046c34443138626339c6328402860f0c1c00544bf897212fa2abc16302ca07e21a4c3a306220d222a7c3db1a5514c612488ee852b0a541338ca5001514be1028cac8a5b162c337452186762e0a28ec20b1a89146e140831102362dfa28bc5d50d29144626d8d2c8a0f09ac44444bb85020c445ed439b86762f9a17ac211097509f65cc8aa882a3093c0a88cef001609f20a8c24f05ea02f41cd815088c3173423085ce89f31b3c2648a2c89a3093c0ff41a983521c9a260c50d0016141a25fc32b0a4104b609680b9004d12ee267848f0a91126e30080d689330c744b444778bfa034a230c58f0bc109ce19a82730cf20ecc03b8b8c888b185433e441d95a6071452c441b8c7a1ada20cc573065e12e42c683e90d0d03265308a51019229aa202c07708350efe6d18350871b0eac1c64185830a1dc21cac30d00150e4618f8cbe84ab09241d6825507221062026c3ad0a6605bc08287010e0a183c31e804d02310e461df8778871b30ec2fc8c4c8713081c5d8416f82de14ca1a9c54f0afd0cf61c5838d08ed0c9614a81fa86030994133830500150a7e1f28636852b140c00584f885230f5c27d8bd084fb31b415e41018202105a13dc33b0829036619b80d91679090e19b833d1679089e2ca854f0b9d0896515822387b633aa10fc3d70b8a0c320facc1f16f208e20f0cc0310ed077e0928bf718a612fa0e6c36917a2169a0c9c3b10cf2183c609417782ee032406889fe82ef282c0638a7082d3086c2ab40f3934e212c1d083a710a503c60b1816503f503361568c0480b311ac3044039966e188c5c885e8806b00d436a8038806b00e44ed803513a60d6c4dd8059044e27a42cd89e5038e13f445c836513bd01664dd80cd006a274c10f89d907a6089c4f485ab118200e401a805913a503364dd8039006a274c1ad84fd13be087c11389d90a2627a202cc35b0a26277c0528176807300d44e9822501e500d602c81a1006a26ec01c81690daa072201ac05901e226e401a80cd13c601f43118b9f1a4e064c4ea40f1806a03344f1844b00b200e40b48391071203c44e081cd13ae01f431686a3039200ec1488c3f02c60a3c68989d51a660a540ed89e70a1e090c67441cd83420162078c05901e227a401a835b008231d414781a1019a278c22589d700fa18b40e686a313aa34cc38840f1806a03344f1844b166e016407889df03be27540d081cd819a278c2348059008218b43518623173e00e40b4835b13ae34c44dc81cd04f60a3c15681db0a3a27820e6c42d08be0a440e641df832601620edc44b08d2120a078c039006a03344f1844b166e18ac13e8623173e01640b48597051e06840c989d508d234c44dc8c3f00760722066c1a500b3016407881a313ad01664d8803902d2278c06682a100b2278411181d0819b278c4d8802d00fa18b4351844b01e2275c066803907a60e4c0ed89e708ca120c287851113d627940e285df136e077c2e741db81e2275c06683d5072a076c4e0815703c2054a0edc0f113ae26c4016807d0c462e7c0ed40f193621c244d880f1018a26e2078c9b1040a07d407889e3053e14bc14780cd06020d4a14fc9b1040a07d4078829f13c507d64d881f5019626da0fac9b1018a26e406681f513c60a5419283578a5e33a2192c9e313620a7e016807d0c462e7c4f38d39032a27520fac02d00fa03144dc862d0d46188c5cf844b1a66279c0fa8b7913a903c601c816900b2088c0e640cd819a03c44d84295859a0b8c1d489de848710344f540f193ae03c438440cd936200b401c81a3031e01f44f189d50c5a1a8c07889e1088a03344f281c5136d03c607889ea84470d6c147829d13be0b8408441db83c6076c4f38d3913a903c620689c080b30d6c02c40398072063c4ea81a313c6088c4d880f108a600b41218b368447068401c40f181e200e438989e901e20d6c4f585a517e103c64f289e9007208141ea88b10452088c4dd89d9006a101431186291752181c24d8295117e1a9c07883b30ee2312437581550cd2318c42d429593d2088c4ec822913760d6c14a88bf11761a9c45c8c9f01e10a5612089da81e70f5409d403993ae276c458825313ba27ac1e9829513ce170c01c89e901e616642d580e30a52177a079c9eb118217642cd852913c900e64ed89eb06b614b44f188b104a6277414a89e70b86112c0b6862d0d4617cc31486070c462ea44e089af06be0e441c48559053e15bc2ed84610452088c20689df1a2626ec4ec8039116603cc45f429f8ab2279c4f585990b4a038c4f285df0a3612ec2608531083a12644f0848309020a7c1928d0511b90a5629689e3089605b431686a30be618a43038623175227ac4d7851708ca33dc24082950ab208a411189bb13b200d431880f381be230407880f30d4e0a4c60a429586b627a414a8bad11810a561d789eb135e0f4c1ab835b0b3216ac07184d10ffe235447888db020a2d245f486a9052a097a268c28f06b6134429d810913c20a5c4ef46318b32169435989e48a5b276c4f5819513aa06944d888b1005a094c4ee852d13ce34e4318862500f914b629685c30bb2177c2cc80e28e2714f44f54059851e0a7415089df00b22782388c1f513cd1c2606889e083bf030406589b903be275a36ac13313810a4601d835d06c2))))) (q (q (q (ReplayFast.packedGroup 6 0x10fc21584090ba616a436c84e30a1a0e5408086e507fa07ac28e46d9801610f421f82650856130429042d18016099c1328ddb01520fec00a801d00f6098c0ab873d00ee0ccc32a86d901a6284439f853b05a228523fbc0a90b991fd626e86328f930a5c51b47ad8016098c13380a51991036619a8077040e002c13382651692036435780a917422e0418641cf839e004a36ec00b04c6099c63c4657814a004a201c7eb080518e63eb832d0f8d186612884e7153507462818300830b074400940ad875606145f140138fea22c44528013015a091c42d40ad914a004c458885b020a02b41d68c7b0c32046412b85b5818a034436e43d191962d22009c125015a0eb41e88667002618f42da43d187a222c44528105015a195c46080a3116622fc05683ad0e4e1ab464f86388caf2eac2cc8105015a0eb445e88bf167a2f4c2ba86a90d5a090432786a50c1e19646b785b78ee233140fa811880270f442c788a507ee02b41d683fb0cc6199c307863d198a2d2407588b90d8a0d6c009856b06ed0546021815082bf056c0af823287a30f44461405580aa2d022dac72711810f463fa88bf116202b445283ad05fb013417e8cd081c70e841ef84010d5a183c35485630c9e09242bc83d10b6d02b645888bf0b6a230c45d80e3015a2c1c5b445b58fea22ec45f88b10cae17543d685b50fee216a2dac0e3015a157c42e88f1048e326c5f685b50dbe03145bd8c708f5b04940aa813701d622fc07180ad19b6229232bc8bb0f92216c3fa83f11176038c45288bf015a00442af8c15116a0a4c5ad88b28c731eb445c460795f2182c61043d1875a27ec082825507a2046412086571a7116d607183b3015a157c303419380ee2ddc1998192815b02b445c45179832160c38085590c1e16d432940ad8c7202b40aa851710b518e628b885b02aa18e228bc517116118e614782e3809e03f46b4813d05c6038228bc3fb00560ed431c87f5116a230c28b88bd0fef081c5fe88a48c73038c60c87010c1e1c140c887f5083f092c081841f1b2107660ec81d70b99189e31c86268fe726b4015899c8c4f189c4c58329133105d6015880881ff05d407f80c5019629422c0c3a50ae6157c2c08bf48fdf0f8439247ed87ca06aa3f5c3e107be247a3f4c0fd02791de63bc8856863702bc18d4649875a040c5f28cfa82f710043548877168623ca073c1d3039e05ec073439588560e5225dcc371aa212ea13cc173045907d63248b9d03e90136124804c819b09e4066412b86c204aa343c2e70d0d0a5621f82948bf30b342fc431387c20c4a3f1c0bd001631b23d6c3b70c39064e0c986ac85a70154169472f8c4225420d4c3e3035118d61278c510c691b2628080f08b0f0cd403b86a50cf2183c62385868d37093c28680bd18b9082603b82088a9315244ae467f94c21a6c58645498f5a20aa28dc51b0cfd042636481090a9118161d1872e888b0ec4222860481ff03fc4fe469b85a22c12320c3ed0fc5036e03b80da878b020c3f243af8c82194c13480eb0d36181218dc281075e0fc40858575078a305a151c2a306351f8e140825e8f9335540aa8125071e2f0238bca7d01862c3a273c71709cd1eb64b68c55110d1a6e34d811089af310c26b406380c62dba384c3e70e11085e10b86048e971d2c42a401b824a006c00e81348037049409a8017001e006c02f86a68f0f0ed430e46d3921623f430a8d5711fd0a8e15186d28ef31fc401588408eef2a6c52a80cb141d139e48584e71a76218a3b4c57517c11d3e2af891e8e9b0c8c5a2474b907e00ac3f747438a520c02397c3e518551c5603b831d14251c4e5658aa701a2285a388ca4116991c261f4891e8dff35f4438459f87ce167a36ac15517d61042368cd7b06151b3e4ad832912c506fe04f8b6d02663352045c1bf011504ae09383dc821b0434095430784ca099c1834017802e32a2362c6c5027913e626c84f88d8b04ec09281568d8701dc50646bf8b1e33aa359cc450b510e5621e826709820e52313c3350c4d1206234844b090233d401846b187f23302353cbf716bd1a5e5fb8152897b334c09980e0817f02fc25e8ba48c4b02bc1a445f7874e0f9403b8c2a897b019405f449781a22aba227c14902ad00165c88004872b09941ca43fd825e0f720edc49707f9027604085f70139000622784bd0d861b145cf8b851a5e00045234183889611a40ed86bd0d7e2e7c312818300022cda336cd1d177918e6196869687fb34e431c83fc84db0a6416783a8824700cc336826c80ff01fc091468788be315a236c6870fd10176236805d030514c629889468d2b2a24186468b824a0ba2343c6ff1069020e041881c8a0f223c283889c8cfb224c450826b111919be3f587ed04d61fa231bc88b04d6227a318c875129a092c48245f78bee34d2316c87d10fd18a6480868b120d09361268b528c2b2f6447f44f18b1a2542108c1730422069a235c46b030618e4278439189d60e42303c5750ded0c960c4832486370c6c6cd460196462c6c2068ab68bfb09245d784f3820a1b421fec46b09e50aae18083fc852b099414a41018ba60402022c045055517e61b18a568be70a3c68c4587866a161a12fc3b304bd0c461888bf881ff030c502404781fe011a2f4c5c5177636522e2c2c10b890a56215843d0529173613282670729115612384548b8b) (ReplayFast.packedGroup 6 0x87e00583688417002c5fb41ef8016338a0f6c00b1bd907a6005846283c7002c28c41d980162d520eac00b0a1507460058c68839f002c15e41cb801632520dec00b0a0906de0058bd081ef002c07b419f801628b20ccc00b171506160058b6c82a7002c255415180161102013c00b004d053e5fa861f0ed104a61f38b4e824704a4091831706422662094c323065e0cdc4c8412393460cb44c941178dfa1f8a079c4d30025029e66b8012814b0e2461d40818446004a02bc2db002500ce0e5801280631dcc19b877a804b04a4009402382aa0e540a8801d82aa33b200ac00b02ca329a005c0250f02008c00580150f8e35ac3638735076e1f5c31c8b3b0f72028c35683850d4a19e43078b3f169900560188295004635ac1db86c700161b6400a878d0e46185c3ac401580461b1c3c0800b0db22f8c35a860302ae005400e8d6b076e01ec01880090e1a1cf41688dd48063008c363842b00161e0401184330bc200c46b583b70066189c24a83550f7237243ee40338046098c00a8433085600741cf83b700f6189c24a8355165a2c9c52483010f5e0a7427487a90f62081c04e40318bc210ac005843909be008c3d187990f221e6c59786d706a9002e011800b0d8e00c40ab80bd0046002c363803102ae337c0928d6b071e0fd41328153043e13ba018c0230cae1fa2012c02304c615ac56b4023801600940118015003a1aec03d842b0866015c24a80310066061405280a700ee020452581bd0fc1029e011800b004a1aec01886e90f69020601980a500ae061419a807701010296018870f0e610206019800b004a008c00a801d0d7601ec02b8031087210ac5248a310676166c26f8a4c8067002c0128023002a007435d807b085610cc02b8495006610f4018856f04c62ccc5278b2b053a1ec4103801304162c3a011c0250016008c04083430e850206011842b006210e404084de804700941308057014a008c6ee40a5804a0984215800b08861d94012826100ae00c43b38263014a1f843e887dd08fe09ac193814f164902963be87810e921dba019c03100661e8a02bc057004900ce012800b01e600cc3c88081804a00c421c842b04c21cb436e4033859a00cc0408023885600c421c84df004a002c131801504ce008c2e5833f16ba110c18081e303de073c0cf8da881031e7c3cb878d0e921e6a019c025001610241a1830109d200cc3cf87970f4e1e3461281d50bd500ce15980258062002c1338117006600943d1879f0f2e1e442af85bb0f1a362401880250f461e7c3cb855f00661e4421e842b0ade10e426f85e10c961e6a012c117004a029c14a80a50f02188404040a5822e00cc01280a7052a02943e186210e7d029600582671b120292053c0250066045c0e88031087a10ac2b7800b04c610e426f85e1014e1f6c3e581850f7e0eac3108b2b166a0b3c1ff87450d5a1a6c352860d0fbd029e01885e1085610f42b780d9014e081c58740a781b200c42f0842b006610e426f8025014e12e41038b0c814f1d3c3e14025806600c421e842b0ade098c21c87d10f8e009426f85e10fba081c05380d98416004a053c3750cfe04cc5544025806200cc3e3870b0fa21f8408b800b04c6096c00a8267004a008c00e82951b12140c3a387b9060235942dd826b0ab62b14561853b0a7e2b045d38abe814b045c3b285bb0edd027633684be8103157c3a040338caa10e421580310332138425982cd002a099c05287ad014e00cc04080d90fb5020621e842b006215bc21984950bc22ccc537877d04c62cac224847f0f1a048c1d4820701022b9458781b715e500ce187842b0866125401885e1022e0744131818501b20eac0de86e916222ca4536803307fe0c0c3578ba10a3e13a404e85cd15e207ac59182530d9a1e8a0e8c03107be0f8c3e840d9822e1f3c3cf87b501b21cc208bc1d1022e06663198012822f00c43cc81d90fa6081c3ea8117087a10ac2b785e1161e074421c843309c207140dd87ad03321ebc59941d98caa074636c82950f761f5401881170fae10f4215856f08721f4c26f85e10c9506f6018847f0dd1061601886ed0fb5053e55f840d1651015e079800a8063002c018805701e70d0c0e8405786ba1e2c3b080f30f021df41038d910e4100c6018835d0016015c36c814f066e0c3c18084e90a061e6c3a287df090a1f2a0a7c05700621b641ae80f30f161d843b78403090a1aa427487f706fd03ce018873a80af1fd4009403180261fd4018815500ae002c1338265017a1a5202bc0310026002c0aa812519be099c13280bd061a053c5af81ed071e105c2d08173039500c6018801319be162c1ae85990016099c1328295017a177c18680f30ec21df4103820b155204cc274843d004a08741318b0515ea2a0c28987811a0a1e2a018c0130a3a337c0098ddf06ba0e5421f81850b46134c005826304ce099421584a7037a02f4186830701fe07a41aa82b10ec207643be8207160a298456f8a7915ce2c2c228803100ae11a467941d98e2e29ba0c2c5ad045606140ec81d2887f0a542ef4395824a055409c435d8b1e002c1fa835d04ce0f7408e8d5909c6004c1ca87f50db10e5639d800b087e14341ca830101520c3c37386a916f605043ab810b0eb11d5e5a587568dcf086464e87ce8dcb379400946d98dce1f52271c58f00160fd4133843906ba)) (q (ReplayFast.packedGroup 6 0x2fcc38180f50d1e04b42e28842812300741ca809701d605546698417082a0e3c1878b5f015202440868817026b01dc23b410d82aa334c04880bb003a0e540218a1d04ee2b140b9826f151502460868135024a055420b838f029a00740758a1d017605e4048890c82f309142578b64812304940aa8417071e05341228b5f073e00741ca804301d6287404881790f6e13120bcc0f3087e16b42c585591ba2303a048ca1d017605e441b8091107105e605d8a1d02aa32ec0bc83e5082e0e3c5af80a9073e00740758647131e03cc2d68559199a06b434983830afd05e64c28091130d04d60aa80bb003a0e540218a1d0036334c13b8cdd02aa105c1c78b5f003a0e5402180bb1baa1ca4262410d817600741ca8155082e0e3c5af80a9143a006c65d8cd3012e03ac047810d143a245a086c0d51baa20f206ac10f0d26046c2e28845017301dc2f9408f909a262448f85e9133d02161ca809702aa2874042895b0172023c4bb40b98176258c2eb8d1519a620a44b585f712e1023e0aa8085024a023c6c28970811f055405d808512c60fa450e895b0f3a1b3c00e83950086025c075812506c6043c13582770d321a145b3809f12d60a441a180b9105204d403b8a3c810b0074075808f010a330c00e80eb011e02145ef869306b2287405d80d512ce255420489611046190447c40d5943a00741ca8043011e02140aa80d5021a09ac04f81790f4a25bc105829101ea04b20bcca1d017600741ca8043011e02141b1827702aa17542048179003628fa086c95f0812255a06ac085072a025c50e831111f502160aa8125010a3614092815512ea175431a4085803a0e540218a1d02aa02ec07c891f0f2a25640f1824517ea1c0c34780d512d20d0c36a80850172005206ac0d50b8a02a408640f9824a05546c240d5813e0b6a047c12502aa023c0c1857301aa36144b940d5872a025c50e812502aa02ec2eb84131a2a334c1c7839f01f2209c48f896912b22d7c0a6807705020b04054824505ee03cc21f868d0d221a3c2c586790c061c0c15380d50b7211e4297418382aa02ec0c185d70122334c4ba418392f225cc2ea8cd2811f0e5404b8a1d01760e940478183037e25e44b2840907ca09ac4b68209105506fe1ca809702aa02ec68a8091105a25bc2fb896683072574048895e811f287447d857303060e5404b801d01d6287405d85d7011e25943d083e5021e09ac0f1824504e9060e0928155082e0e3c0a68245072a2d7c0428415061e007404b80eb017606fc3c78182837f15cc1f2810f04d609d20c1c0b7002905e64ab8077104905de279825682b710c4212820f064902ee0b980ba81f312644ac40cf8cae0e2417840bb8cae0e2410681d2811f2594194895c80b705dc54f8a75018a284a020c0a102f2074a000c0010686140c185828d06120f64368820f059212c4145839902ca0054020813a80b332342cb404189961214013821b037d005607c80f5004d00060d9817303ae079c05d808f0a060d0c0b2800109961094145848b09f614843ba83d9036a35240f74001881202f4273817303ae079c0f580bb0a060d0c179850f0a96133c000848501420f640e98305071609fc2078537034e010400a805914c6033c589405984ba076c3008a65163e27cc4fa8aeb15c2060c6b8844b05361204232815b0c46108c5cf86a1093a016469784f5181e15e402d8c8683b7076c0678a5c83b7033c5348a5314ce119414b83bc802b297c57f8afd15ba2bec6918b02800302ec28181eb03ce02f40eb817302ca0bb426783430812139c179850f002a066410d81b50026151421e8d01034a00045808a2715fa2b741368afa8003134c0008003163e2bac0ed8b1c8003034451c8a3b14360b3c0008a1e89a72ba458c8b1703b628ca267c0f501f200520f7c1a703de1214221807a899708ac0a8848f0a89019e0428067004d018e14782c50676165403184d700f5018e02f8062899300a40028622898f0cb41978940852b252448b8d83126103ee07d835b01ee0a440348294878700b403e414b8416052a0eec1dd0785131607a87e28987049423444bf8cae0c9c1cd44ab8bbe2aaa13cc57307561972009c279002506fe0df8012894f1afc00942118422004a24ac54f002509961328012883b1074009426384c6004a17ac2f500251216686801288d328ac0094225844a004a115c22b0025118e29280128893319c00942ed85da004a220cbc3002510fe2618012887b2e3c00944399b1a004a0eac1d5002507460e880128867347c009442b99b2004a201c4cb00250ffe2648012838f071c00941c38386004a0bcc179002507060e08012838b071400940a18142004a0ddc1bb002506e60dc8012836706cc00941b18362004a04fc09f002505ce0b9801287531314009420d841a004a1c4c4d50025074e0e9801286ff136c009436989b2004a1aec4cf002507260e48012866b312c009432789ba004a183c2bf07ae2f1416c400b8016004a181cc850e3d0c0607a82db8fc60a42168c4690e0d0af600e84e6800b2e7c00240e78b1a2512005c00b01cd02d600580b48567002c26340b3801602ca0dfc00b037d0a5600586b08523002c353426780161a5a132c00b0a21098e00584f8825b002c096426180160a420efc00b03bd073600581cc84b7002c637422b8016148a111c00b1795) (q (ReplayFast.packedGroup 6 0x129a026c04d1022081c076c40b11cd013615d8913122a246440882a70ae60eac07685850ab203cc2d5804d11cd0aee48982a718110ace2da811882e302840b842ab8496181a150c2a110d506362af818c854f0924473418d87560f8c0c642a18542239c4898125121e0f8c5f180ad0d5615642af8681122203f456b813b04d20c8404b865716ce2432150c2a110d60a96473801d01d6336c48842a181f221aa0d8c09f03620722058c12504cd025604f80b10362025214fc825186e209a14cc29911dd0a6e08183ad0b6a1922112c4b303a5012632b8469044a0c9c09e8429092a31dc02485de85331b8c430416782ce08b214bc13d16ea10ca03ec96110fe255462a8822800b00b4002862300f9087610e82bd045a169455d42958fe6228a140c1b70b5509de1c78d4284eb0d5c566426d885a10ec26f81ea84c3094c51a8b13053a2c6a129c25314660a8458a425385321f22126c189067908de1d6865a84470eb4651421b833e173a10bc20b04b5083e0fe8b9303f108261a88123159907be5768a23053a2bba0f5c16102ca00ca0f1c22d0aa60872013c0b51b66009a0f0c5d31a2d076e0ab8a1883af175c2d641cf816a0aaa026c58b009906fe0f08906835b12b42508032829b05341ca41918cae0e520c1c0fd086505e6174824f0b1e0fdc2d584b31a1613a423085ef072615ec2be80b107ba0acc67e417586c20ff20b8c09f004d02ce67780b3039d056e187812316a2189a0a6c1e30039033621780cc8287092412b865f0cce158c31e8cd10a6504d61d688cb1859033621b80cc8127024c67e8032825b2ecc12b410f9b5e244a086c3730955042e18e831a821310d40ad406782c6019a07fc1670aa2054206dc18507b903561d883ae81230c5c13580b90196031428d8b66811f085c14f40858d321a14349811b04d60f945b080c10b89003e042808f144202444358085011e024400787e4819b088c0db85a8801f023c0488085001e218403b83b1020a0464305852d087d003e04780850122003c43c40b98692030c3024085801e023c510809101760fec042874b017226344cd8077065231fc4d28343041e151c0d28002817300ac4934085817202140478a21017603cc2d685590b0624c44928c7f122d02e60478001068610fc10682f5014e0584130408d922e00ac486408587f602ec042817510150216125800f011e288405d810b010a0e7c1bc840f0686023405c883f02e2211a05cc237130235fc4c2408d811e02141cf840f0686288405d8aab06f2042c125808d01720e8c48f8171108502e641781711061023611b83a7122102160858085144a1a940478a21012202ec1fd808d08da0a0440e802b0df62f1c41d820508f2151a046c2370576245a042c08507920f1c126408587de15e41c38a24801f023c0428c290686288405d84bd076a35e46b480fd1be62e5c066813b001e023410680fe810b03540478a210172245c05d8709010a0e141bd83811276036c03b880c81b7092c492826b06520a9433a867716f61a042448143021e04741e680eb0c5e0b52042c0d50496023c51080b9122e2fcc38187050d1e023c51080bb041a021441e884d0d720ca413580db108902160c8824b011e0fbc1d8810318e22f5405483c9010a17c4140893081b70d0c0848b2681ab023c0488877017302ec1fd80b90056306438087050c1e064420f88128173023c04885990b5e02ec43687e509ce02e2047c01b011d02e61fd802b10f202e45b486fe811f175c047850f01aa253c43b881d0b1a23cc11b8c01015202bc14a40d587f600ac43c85af09ce2da45fa87010fca21843c38870801708ac106800a817315cc3888bf4811f006c05d808f123e175c05c888f1122351c5b440b98176023c48f85d70172249c65e8812817302ec492408f8176249407c85d701760fec04788910e9635f42c1408f81f202ec43680bb0a2e204a042c3430a06328200dc395003a02140aa8a1d00361ecc02180f5011e0b6a00dc0b9010a03e404885d5003a0e540218a1d02aa03543d5801a81ab00740758cc3123502e604280910bae00741ca804302aa28743db801b81ea006c3f180da810b021407c80910bae055450e80bb0036035442a899b017226a206ac01d01ea17542eb8395012e03ac05d80db0152035448f810d109d036e00e83950086055436a853f0a82027c06d40d5812e03ac05480d50f8a1ccc086c329026903560548043012e03ac0f180b3048a03541f28329021e09ac09a8dd910b1035641f8997063a04d2042c0910baa00741ca804301d6055405d8085074603542af8bdf0d3a12242fa86e1011e03d4096810d052104b664b8719140e1cda086c0a90086025c07581e301660914257892906520c4409a884881ab02140488a1d02aa006c06a801d01ea0e54021809702aa02ec1a186d5016617e43e040d5811e007407a8395008603ac0aa80bb021a1b5405480d5132a1c5441e410d8a7e150406d80a901aa1f043f140db80960a42047c09f072902161ca809f010a00741ca8043012e055450e80bb01f21f34105829101ea02a4096808e810b02442ea8085072a025c00e80eb02aa287409280bb003604343618d8500ee044430885ff0c16158c48f80db04a6283c5fa8b62821b00741ca8155024a02ec6c28043123e1cac42881e304160a442b982450152) (ReplayFast.packedGroup 6 0x403b801700c2011444b889d0a0e02e4032c20d1539011600d8c4f009a0114007801700c202ec00080771b16019444d88a10cfa02e42f981a11539019600d8c4f009a005c03080bb000201dc6c585d500ca01341d881050aea302c30585f50dd6019c44c86370889019e0d789d1145e2252032ccdd10cd018605d8077111e224448f855f182a219200bc04501760004627804d002e31544cb80091329005e02280bb0002006c627804d00ee362c03085f304d6005c11a8a73015e004449840618002013c4cf80091341013e6278c550099011605d80010036313c02683b100ee362c03e8045009e31544b4404f989e006c00080bb00fa013403b85f304d6005c11a8a73015e00444b54045809a2204441862d0632023a01dcc4f0176013c6c584150bae1754026801b00020fec01d800f12520a541948abd0cfa09ac00489aa8077362c026807d06522af4316826b005625c201ac20d01e605cc2458181043d00ce32b8296803300cc25184a5035a10dc21d842f03920ffc11582650032018401d817106c20f741fc83f307ee0b946a08d2502b609440324019839210ec21784370066099411583ff084e01140988069006a0d8400c83f9173500d601a81c9008a04cc21d842f086e00cc1328131014206c411584a3094a06b4013812306a2272a01ac0690066129425181c9008a04c409980a1035a0fcc6e5863b06c200d427e80671392273c4de84c9137d01a602281c9087600cc25184a5035a07f40ff8d3d1b960d840c38170800b076c5458a9715aa00145484045839210dc01983ff09461294022812f00d20fcc1fe863b179e36d41164069808a072421d842f086e00cc132822b07fe128c25281ad00d20efc0ad815707f213441fe85dd13f101a601984a50946072402280a1036210ec034401980320d8469483f5173501a6097844f02ae0fe4105817504b501160e480a1036210ec21784370066099411583ff094a06b409b81271ba6061402285e1031501160e4843b085e10dc019826504560ffc213818f00d2370c1168dc50ade0ee403580451ad9063e0d6818703f900ee01d80610309062e0508027041106060d9803282bb0f7c5fd405980b205720bfc37301fa1b120b5c2b9009904e61a3804c81c306f4186407983f21434128406d8b1e16aa035c6f9009e05fa032c5dd164100f60328015027a03846c5813707b610fc09383d5003a094415e804d07e601e401e8261069e04e420381731746069c0b8806b00da062c1ce835303c504e609e813707b610fc1ec8d5d082e0ffc1b481c707160c345d181a708ea073201ec13707b610fc00a8195007a260c100407980ca005409e80e11b1601340d1813d038206e400e8251057a094c0f7818f00f2280450d816b143d019606c806480f32acc14e860080cb005415e801d04a204f409b83db087e028461f812700ce05cc1ea83f3034e2e8c0b88065007a15a42b2847300f216a420380b512f62ad203cc137024e0074128821c807b31ac00984570862374a00ac015077226d400e82bd0b3200f40b98251150a283c5568181078500f609e80a1026e049c6598173034201e40ec81d1006616940b34015877210444da8015072a04e412884e701b2015c3bb803d055a0ac41448184802b3604659802507e604c400a837302e6036401980930b4a16641e98bff022b2714014c2410cb22e144de80290d9627da049c033012604520a4c8ff120e241447e8315121504562d083dc802b04540dc81b502ca04c401280150292164c2c880790396370a0a4cc490b55042607985de81ff0494242802503bd03ee606804c81f3195c19381d281ef03ac2ac844081e3049421940e982aa0e5400e8043004a0c0205ec2870099022e2b58d630fd22b5c173861a810f05840b280a680f70ee4026405f803a05541ca83f306b60ed466985bf0b82021c07d404b9aa6013201fc31f07221aa45f74001800205cc01f820d006500fe1a1803f0a6e149c6508415009605242048250809700fc2938539000206540fd403f80be14f401f8173056d00fe1a1803f05be102429e81c700961a1c02681a7017a07c4273826080970d0c01f85290a7a0c2c184828d05160f5c1ec804b072e0e641ae83a9045605c40b4822901fe03a201fc343007e00ec07b852900f600fc07b852906ba02ec1a1808b0a7a1024221804f01f204cc2a68109054a0944078410984a20422152c567045503de152803f807e017e1068546807f0d741a180bb0a7a14a402b82e9007e01ec5c384431822017c16480f7033101ee03d8c3f051a0c2a174c53d056f00040e442a5838a151a150c2b7009907a637c804c81db33fc026408d8ba2364a026c04d01da07a40468bab123102360f48125011a03b417482a1122d07a6046886a809b013448a408d809a24543b180ed011a07a448c408d811a244c47d8621122d023605d83fb01190136176886b01da0134489801d18e6245c48c80fd05490136408850f05e6239c08282ed10d604943b1804d044603ac5b283118276090e04b809f0142090c05480b085ef06c404942f594522fba176c811122e23ec1038bfd11cd03b648d804d922e013428788fb05e603b4408404d809a244c17688fa809b23ec1fd804c85e723ec103891485db003c48a404d809a245a167c5ab0a8a162c62c42bb87ce157c1b542a78ba6)))) (q (q (ReplayFast.packedGroup 6 0x87c60a81890cc90216106802e810315cc37b82570ab2197c2b18c0f0b1616ac08485a680fb240c477853102ed01461a68544806f01d4490802f065e0034439812507f2081c20589470d160d4406c89ed161205cc2f082f71a050036103824704ae13cc4a18247040e095c32f8b7b18e202ac054864f02be198c30786610d021d3427980510242047c1e683c1023a155409f8037176e04b41d38073018e030400689250cae0084532807d04a1003616c82d5089a0974006403781d604dc09d80970866249419782c305b20b5422684b504ba00dc2f385ed0c7e19643158b39166e090457b81b903822b6a03ec9310a1a02f4185407980ae187203ac105005e0eb41038143066e0bd411180eb167a01d435a8603048a0fec03c8157027a036404b8657153e035c1a880a90a1a08040ff8aa5032a06d41b74079805e0cdc10382f5167a1ad4301824500f2025c12180d7015203642ab4079805e041411180eb024a04ea03ac245005e081c273878900870494188402f805e2534478802f00ea206c0218941120a038c086893880eb252c0218941120a206c61686a90ac600bc4788833129901b616083e3024a025c050809f05b2099c25b80a9022e1bc41898213070211ac11c402f80862504017881b11e2041405183ad024a2524345892f06422fbc11b86ab0d5a03ac34086a50c1e10cc09d8bc70232248c1a8809708f201bc1f08b6104d20a8202fcbc703ea1dc2021c02f02aa00741ca804301ea1dec01282da809f017c0a64031858e0252017c905005e252c0278941006221d2027c905005e013c4a5406b8a1a306c18280a9080a02f2034c3a50575019e1d0815c809b0ad4026406586720132030c3410099016e138804c80b3124c0264057876e0132029c72f1215013e43a88f1048e206c4a484f318c6013c60a8bed018a0c0a027c5590abe35e449c4045985a0eb42f1403d9066041460e40318c422522017c905006200bc4a6403b82e603e2017c02f07f621d44a4881b055600ec07b8582805f00c42ef802e806300bc43a85d31282206c01880291246131c1f088f1048e0a6c17a4031805e16942ac85d302ae00c44a089231292131c3f7857511e100c62ac89410cae10a4362826906da077449c402f805e16b419388750062252401dc02b124500c601785a70b1e206c318887507f6055c6b080eb0a1100be017881b00620eb41fd88750206055c01e803b026e18c46ae8c7b038a0acc554403b806200bc40d803b10e900f601883fb005e055c40d8875027a00ee07586310a1100c643a802f103625044a485590b0600ac494865716b60c9c04086b302fe121463a402f8ab221d425385650ad200c44a0803b005e00ac3de402f83da00ba01dc7d903a900c62c78a03094e00c43ec84c1005d00c61d587eb08021ab4352877111e100be1318d16805b0d2c0264029864e01b2010c3450099005e1fd89290ef221ec0088950802b05143f24005867e0132001c1a3033a03e42cc8195034a00140018017002a0754026803d0452139c1288619150a283c5568ab9005a114c03b80288007068c0d2819d032a001421c80f90116116c4e38599003200840178003051e124424681cb036e07341af85ab0d82067c322816904422dc40b881b5041e0cc405a82af02461c4c55e8a8700b229fa017c48b091e03cc1404003809a0d54313871300062abc55e8a9f150e01dc03a8451005300ec40d4021834606940ce8195000a022c21c89c701f206c400c8c49006a087c1ea8127091a11bc23883550776073c05f805a800b03e40b281eb014e2e8c00a80210b4a00140ed8aa91712034413a402182ce015c32b81eb02ca008413685370a4e0012010c0570cae07ac07e84fd0262271c0b28599010e00a408a802f008a00845498a97141203442d080311529011602b81eb138e283454c8ab1092e1684018c2ff1b9500be0b280790b8d008602b865702ca00842d3800503b62aa42c7835703ee03442738ab4804307ac02b80fd09fa166408a81310cae021c0148ba3138e008436085a10b7a16bc6e582ff0e2600bc0188a12805f00c45468ac9157a2a7c5438053093e11ac01784510077081c11f402984da16644e3816500420d440918209012600a44f840198366006200bc01b000202ec627804d0076005c20985d7076a346c030804500ce003c02788a10cfa019444d404f80ce003c022803b002e018405d8c4f08260ed42eb8d1b009a000449a8069009e2142033c045002e02ec6278413076a175c68d804d00360004033806b00fa1e4c26680cd039a122c126407d98aa01a4413406b809a220c31680651101019e022801708260ed42eb803b189e013400d800109d214d429581d71aba156409b80eb053e019c44184bb1101019e03b810302261fb44b440458076005c0308c4f0036000405d804480c307842958100808b01f40078928802f313c1718017189e02ec6c5804d003600040308067001e0114035808500d220fc004883c810b211c004884480d72134004884e80d309ac032c3e501220192033c04d104615244138825105202142f54061802e313c026801b000202ec0308823104e209431287e680c3005c62780bb1b16013400d8001001e01140308009107a2114312884c80c3213c41f8625108d011605d866f0fe217545624017989e02ec6c5804d0036) (ReplayFast.packedGroup 6 0xdc40a80291042203c32b8014806700d4014850f00f600842ec840e805301143f28029103e195c024881d006609a4023839b102a015440b818300a231da02ac0af101e0f9c2af83a506ce1a4c5bd871f100d011e019880f009201143f28029103e081c40e86570a1e1c74201837f05ba0b840cf8055102a011c40b80690d3a19a433d404787ee0d6c0c18d79076a011c0c2856706620a34070405580660b842598269101e012402287e50052207c103881d0cae02bc1918055102e35e402d8559054501561f3855f00d21a4c10183cb191500ce02480450fca00a440f881d0cae35a440b8033096601441758069158e0b1434980eb102a19ac0578323079501464078049008a1f9440e802106fa201a019c657073600cc17782f1102a03ac15f830f004202bc5ef8de3180d012601b880e808b01140c88008808b203c1fd80378016201a014c657064e00d40048045104200a4371813d085203ac1b68037102d011609f80350b5e055c0244035901e00d44108045102612fc32b8815002b0e5400a4045903a00d4410803107f61c7401587e5072a0554050809f052202a418a80ff102900d61fd8c73054e0f12018c71d101e0914125814d0fc9002e0048031006a002c40e8621015a2f8c3f285590abe166c3558125102e1a040c180fd06ee204c09d8269065a0b5a009c12507ae121404a80b1042e02a405b80f509ee025c0cc400b801200d408283ad0146011403a850f026a03ac61686a90c9e1ab435286b50cd201442b188330d561a0408d807100de25443bf820d0a0201640b982111b8605f40c4800b0ae2004c1198245037e173c092868b1bbe24c4219832100da2492009c5770012037c118821504ae19345d485b50d46188c43b84870786093c571400b8a0208ec11c8245037e084c00986fd044e05c400540518aea02b45e385590aba004c10982d1047100d60288035103d00f602d813905e100d600480750a1e0414051894f006a24f407e805706e2190c02d8559007900d62ba810501460eb41f58359169200d435486ad0c9e1a7c3528771178e158423384830d7a2e7c5d4805d183e08e2028c00900a200bc03a8055104209241c6881c80ab002403a871d005e081c19b881d0756086422a86ad0fca1a940928a8102f1014607986e5001200c4120865900a2208440e857904920eac13c80810ab208142d5858b02e616cc07c87050836204a028c6e5001204141d680a301f601445a480e317d200d435486ad12a2193c352857500bd014600483ad127e0bf449d403783e6019c2ac8269089100d61d083d08063002401b8031005e20741d580a48063002401b8031006a207c046881d1042092438d4035806e20740048035006e049401883ab17c602b435486ad0ab208342b186a501fa35dc4198bc70276015c410847908661534345850100a100de004825500ea0eb40828035006204940518057006e03f46bb813b06e2156404b826900b600f44a7892507c630b40d4832d1b5500f600481050146015c30e80ad0d5a1adc493403780ae002404689510c3a1ab435b8bef12520c3c02d80ce806b002401b87e500ea095443d86e5001200dc3f28075075a21dc0188879006a2f8c02285590d521ab4037864f0d4a2f1c23c88770aea1f9408280fd0026084c11c817d042100de0048c7d0dde207201ac877015a21e2018c009006e00f401a83a1195e21e401884e70c2500c600483df0dca00c201ec03d006e002402a8817127a01d412a86e5127d015600483a10c263534052824504920814017805502e601f202ac00916921ab430786a50d561a0435483a106b204941f589530f06207c345810517d2028c6628933129e032c0758d6f0aea097c3b88433088e0a0c2ad836500aa249a03ec009014e1b94079842b0112208402080b1020a2fa4051805903ce199201ec037001205840b287850eda0f7c6558d4d005e0814053403780120f8c01b876d1956184c6a6802f048a092410286c90f1100de00483e3006e0494655803d102e041412a8c2d026a0114051893f0d521aac35a80eb00e2193c08d86810cd210cc12c891f16c60344065868b125601b45b0826f02e6296a01ec00907c632ac3098d4d007a116440e403d840a00240828135008a327c075807101a2032c092843300122d2435586810d52046c3278249048a2544492868b02e624c40368225199500de00480370742184c65787e5193e06fa01bc009006b205c63e8870806332ac0174009928623bc01a877312060024092824f103200f40188036807b00d4004868b125a0fb44778819049e250c2ba86e5041a251401e80f112420fa418b82c100fa0d640d78515193603bc36f86e104d205cc037805904be1a04108827f08c605ac0f3827680fb00d437289450ee6250c4778009049e206401e80f112420fa4106850107661a2c4968125126e04ec04b807d0ab2089c2b68c1500de01dc02c8173042200640c4815080fb24dc087837700ee170a01ecde9128500264778903128600d4439881902ae0034004802f0dca2512018c433090a03d40188216806b251c3b989031032250c1d988ef0a6201f41028207005e17f401a894501ce00f40a7876b00de05f423c8210806b05cc00c859901e6090432c808b0b1616ac01a8086811704141d98573181e1dac38086a50c1e19442db40878ab2)) (q (ReplayFast.packedGroup 6 0x35c2728256802f004c002877f11e6002c00b802310ed005e00988f3002e004c00a88f300160014000893118aa003a00bc02f00160fec00680148027005448388e50aea0ecc0028017005e009436d80131212163c013890100ae18743568c3a804f00542ba86db0026242408283b30eb62d241ef8be90d521aac356819b0d021a946b78bed08fa11ec2ac855b06ca0cd42d588fd09660cac169402591ca005c4838025001201ec00a8907000a009c43483f1005623f41538021121200cc02280ed1201009e2ba875d18e60074027890901d632e44804025805e005468388e4802f241c00b80470011005e0028907002e1b944848015020a0f8c14240178dca242400780130011003e2ea800e802700541d98727193e1ab403c8900800b004c0048025005200144848017005e241c47280f3041a010400a875d020a185c02c802712020f7c5f48c93033601bc0b982110ab203ac21580a7045a370c0b881e503ce03940a94027802a185c01c805711fa187435686b6804b004c00480051216241c0128014802f004c00480051216241c00a8017004b21a42738420802f004c28785df00520014484890701b2005c01d88fc802f00544858009167a1aa406c8337024a0fe428782cd002e23fc30a83510da600fc4fc8b311612162c05480c30952041c064401787c20054092801702762394075819a802f1d7400a8337167a1aac34083e1012e028404f83070416005c1228d4e802f005459e86a90ac60cdc1fc857307661d746678c0f09d2162c0958026802700a40028909120e1d74009801710d205541ca814d098600940508245052202a407f8148802f004c01783fb1216005401588fd097e23fc30a82f918aa0c8c5ab80370d1e0f3c3818c348027005400d80010bae003c4348c5511fd003e016804a800b004c0048017001e00bc10380050efe00d40928155072a05342618025012e0284122892502960cbc05480d70bf6065c07f8930806b002400a800f005e21dc00688f2800b004c0048017002a003c01782071b22102c43080130012005400b800f005e15cc00f807b040e102c0928155072a009420880a1000a1d4c475814d029603642758146802f005400980090f1200d443d8017017600bc00688f6806b049400d8155072a053401784c3004a025c0508245040e24a40a58c4d065e02a424d401387f6002c47b83fb001623cc1fd800b002a30c443080150ae60fec00583ad005200d428780a5040e2cf41c685df0d5a09143528d8f08fa11ec2b98015075a2cf435686a5192e156400f8051066e090432c8b85173a05b4304801302c6058456c4013802a0eb447a88ed0b4e0f7c0094035805e04942b9801518620fec00583ad0052083401a80f303d612143a88755007a03ec476835916921aa435685630d4a325c6c785590ab6158423c85ab059e162c1eb80610272303c2d8809511d623a41228465174e085c27682fb1996037403f8672807b00541d68b77066601dc0c986ad0d4a19e43078c97167e04441b288ec8073195c01e403587f6002c47a8029806a00e40268009001600a40298085002a049461686ad0d4a1aa42b183ad0b32176c01788f7031a15cc6128c9711da363c274855901fa060c640854280a700e4026800b11e500a601a8039009a0024014802f0b32176c029801507c60eb40bd405380123024122820d02ae09f2026c039006a00bc00d80bb001e005a01cc035005e241c01c83fb008f006c05d8869005623f201cc9070012239400a83b30e4e1ab435283e30de6185c6498053120100d62cc850f0bb200d401c890b120e0054026800902aa21a46b288fd00aa09cc023404d802a241c1d9859907c62cf435486ab0d5a158c11786a519221564314858700a100e601a85990a1e1764026803900b6055400588f680b700540ab887b002e13fc02ac021009500e602680350b32143c2ec803880a715640284039802a15cc2c68207003e36440b7803902aa00241f18337031a1c942ac88ed00a3015c6bb403982ae01ec2078021000a21b420c886e806b00d401c890710d2242c26188fd083212e447f81250eba10e46c280b3120209140944039806a166428785d9009a00e443d81250986361449482cb127d00e600a83b3040e102c2b9803911d2195c2618049027900e655484b9065e2b4c20e8bb9038606ec04c809b08fa2a2c01c8a96809b081c278895102de23ca01ac5990a1e176402680150b32143c2ec8907121600d447e8051001209ec0f4827311fd014600a89070766242c2cc850f0bb20f8c19b8b3d159a179435486ab0d5a18542b1822f0d4a19e4307806519222cfc3144035805600542c68b3d0d5608bc24483e30b320b3425c8ad30b3a15640268907006a373c314404d840e03645544049802a03ac52180fd10e1011e03188fe808b03ac07e80150206241c3ad875f0b32240431483e717be06ac349820300ee01cc0388b7b0dea00dc1e7811f024208f42cf4037802a040c6dd814111fe02a405e8b6e806b03ac5ef80fd120100ce2af83590aea2fb460a85150dbe01bc149826904be09fc026403189d2086a014c05310f500560248015005e0fec00d80bb0789005638e8049002a03a43f2401580920fec041880f006e00cc00a80291042143c01a80310676207c40e85d908fe30a42c08816806700cc0244015901e) (q (ReplayFast.packedGroup 4 0xbc0048207066e2cf41c686ad048a1a94307804301d633842ac85ab09660da41ff80311a15006e00a8013002e002c2ba801d003600bc103801f00f6008a00ec01300160064002873903aa21e200cc0150026005c0028019003a002c2ba801b01760004007886d10de03bc03b8871182a156406a401d8032005c00a8861004a005400b83b30036002439386b50c061ab435286ab0d021aa408d83e3024a1d4c002843311d20cb4345824f11d60b0409d80970142027c5b380b104d202a4690868901a6016413f838100de05ac0d7805711d9006600b80130b3200541d98005005e00643a98861024a081c013801d001217841c682450866090c4748ddf0ce20272013c015002e00960758a431b6d006601780170026005400582071a0e01ec0118049002a004c00b800b005e081c683807b0046001400c8025065e0c8c436886f058a02f46304025802e004c00a800b040e341c03d8023004a21c430e80ed0c860dc434186f502b221b2012c03301b227ba00cc02f002a004c00b8d070016081c03d8023004a1664010840d10da12e406c8b0d02e6006426f8df308ba117c1ba8870804b004c005807b002e15d400a81e9082221b418782a9009221c43298d6d0c3a1564134858880470e540aa801d012e1044075830f0b92184430785ff0cc6) (ReplayFast.packedGroup 3 0x1500260064001800b07f60004006802e8003005400980030016006400b8011000a02ec000800f02162472001c019002e004c00280030dca23d4310802b017623a2001c019002a005c1d98005005e000c00888e9054e23d427f8021000e03b447683e70abe195c219836b023a0f64349806b16f636ec47540078006005c00c8005002a004447482a7004a23d2001c0050026005c00c80090c4223d42c7813f053200bc3a9801502060fdc1038223167a03ac35680d9026e04f430789c307b2028400381730006036c0378dc2803300540098017000a006400d88f50ea62184372858f18e6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20133 : (runProg 6 (evenMask 217) (s20133,get4 s20133 0) p20133).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1854 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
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
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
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
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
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
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6605 := (m.poolC false [30, 39] [40] 0 0 (by decide))
  have Z6607 := (m.poolC false [30, 39] [46] 0 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h29 h64 h78 h84 h87 h90 h92 h93 h94 h110
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u28 := (R u92 Z1413 92)
  have u91 := (R u92 (R u90 (R u84 Z1441 84) 90) 92)
  have u96 := (R u92 (R u90 (R u84 Z1450 84) 90) 92)
  have u76 := (R u92 (R u90 (R u84 Z1453 84) 90) 92)
  have u124 := (R u92 (R u90 (R u84 Z1454 84) 90) 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s20133 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4963 u22 22) u76 76) u124 124),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u87 Z1199 87),Z6740,(R u87 Z1199 87),(R u87 Z1199 87)⟩,(R (R Z2458 u16 16) u64 64),Z3397⟩,⟨⟨(R u1 Z200 1),(R Z5270 u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u43 Z1789 43),(R (R Z7187 u16 16) u64 64),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R Z2650 u20 20),Z3672⟩,⟨⟨Z512,(R (R (R Z5711 u29 29) u93 93) u96 96),Z512,Z512⟩,⟨Z2032,Z7663,Z2032,Z2032⟩,(R u87 Z2822 87),Z3883⟩,⟨⟨(R (R Z958 u20 20) u23 23),Z5794,(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,(R u43 Z2222 43),(R Z3073 u64 64),(R (R (R Z4544 u29 29) u93 93) u124 124)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z5011 u29 29) u76 76) u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u92 (R u90 Z1336 90) 92),Z6800,(R u92 (R u90 Z1336 90) 92),(R u92 (R u90 Z1336 90) 92)⟩,(R u49 Z2499 49),Z3467⟩,⟨⟨(R u78 Z290 78),Z5302,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1856,(R Z7338 u16 16),Z1856,Z1856⟩,(R u113 Z2708 113),Z3719⟩,⟨⟨(R u45 Z633 45),(R (R Z5727 u29 29) u93 93),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u8 Z2058 8),(R Z7807 u64 64),(R u8 Z2058 8),(R u8 Z2058 8)⟩,(R Z2864 u64 64),(R (R (R Z4080 u29 29) u76 76) u93 93)⟩,⟨⟨(R u92 (R u84 Z1032 84) 92),Z5841,(R u92 (R u84 Z1032 84) 92),(R u92 (R u84 Z1032 84) 92)⟩,(R u43 Z2243 43),Z3186,(R Z4582 u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5035 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R (R Z1544 u14 14) u22 22) u26 26) u29 29),Z6869,(R (R (R (R Z1544 u14 14) u22 22) u26 26) u29 29),(R (R (R (R Z1544 u14 14) u22 22) u26 26) u29 29)⟩,(R u113 Z2521 113),Z3522⟩,⟨⟨(R u8 Z354 8),(R (R (R Z5462 u22 22) u29 29) u93 93),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u45 Z1892 45),(R Z7379 u16 16),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R Z2760 u22 22),Z3800⟩,⟨⟨(R Z746 u16 16),(R (R Z5743 u29 29) u93 93),(R Z746 u16 16),(R Z746 u16 16)⟩,Z2081,Z2886,Z4232⟩,⟨⟨Z1133,(R Z6242 u16 16),Z1133,Z1133⟩,(R u45 Z2301 45),Z3244,(R Z4638 u124 124)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z5247 u29 29) u91 91) u93 93),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z6981 u64 64),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,(R u113 Z2556 113),Z3615⟩,⟨⟨(R u1 Z420 1),(R Z5505 u22 22),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1981,Z7462,Z1981,Z1981⟩,Z2782,Z3859⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5761 u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u109 (R u107 Z2141 107) 109),Z2960,(R (R (R Z4516 u29 29) u93 93) u96 96)⟩,⟨⟨(R u87 Z1183 87),Z6426,(R u87 Z1183 87),(R u87 Z1183 87)⟩,(R u45 Z2331 45),(R (R Z3316 u96 96) u124 124),(R Z4724 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4994 u76 76) u91 91),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R (R Z1223 u20 20) u22 22) u23 23),(R Z6766 u16 16),(R (R (R Z1223 u20 20) u22 22) u23 23),(R (R (R Z1223 u20 20) u22 22) u23 23)⟩,Z2479,Z3418⟩,⟨⟨(R u65 Z226 65),(R Z5282 u124 124),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u107 Z1819 107),(R Z7303 u16 16),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R Z2654 u20 20),Z3680⟩,⟨⟨(R u43 Z530 43),(R (R (R Z5715 u29 29) u93 93) u96 96),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z2046,(R Z7677 u64 64),Z2046,Z2046⟩,Z2830,(R (R Z3930 u29 29) u93 93)⟩,⟨⟨(R u87 (R u84 Z969 84) 87),(R Z5804 u124 124),(R u87 (R u84 Z969 84) 87),(R u87 (R u84 Z969 84) 87)⟩,(R u107 Z2226 107),(R (R Z3078 u28 28) u64 64),(R (R Z4550 u29 29) u93 93)⟩⟩,⟨⟨⟨Z35,(R (R (R Z5018 u76 76) u96 96) u124 124),Z35,Z35⟩,⟨(R u92 (R u90 Z1349 90) 92),Z6823,(R u92 (R u90 Z1349 90) 92),(R u92 (R u90 Z1349 90) 92)⟩,(R u113 Z2508 113),Z3493⟩,⟨⟨Z300,(R (R Z5446 u22 22) u91 91),Z300,Z300⟩,⟨Z1863,(R (R Z7342 u16 16) u64 64),Z1863,Z1863⟩,(R u113 Z2718 113),Z3758⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z5731 u29 29) u93 93),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u8 Z2062 8),(R Z7826 u64 64),(R u8 Z2062 8),(R u8 Z2062 8)⟩,Z2868,(R Z4090 u76 76)⟩,⟨⟨(R (R (R Z1063 u22 22) u23 23) u29 29),(R Z5860 u124 124),(R (R (R Z1063 u22 22) u23 23) u29 29),(R (R (R Z1063 u22 22) u23 23) u29 29)⟩,(R u43 Z2247 43),(R (R Z3208 u94 94) u110 110),Z4592⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5041 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1579,(R Z6873 u64 64),Z1579,Z1579⟩,(R u49 Z2525 49),Z3557⟩,⟨⟨(R u8 Z363 8),(R (R Z5478 u22 22) u124 124),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u109 Z1931 109),(R Z7385 u16 16),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2769,Z3818⟩,⟨⟨Z758,(R (R (R Z5747 u29 29) u93 93) u124 124),Z758,Z758⟩,Z2089,Z2892,Z4248⟩,⟨⟨(R Z1142 u94 94),(R Z6266 u16 16),(R Z1142 u94 94),(R Z1142 u94 94)⟩,(R u45 Z2308 45),Z3260,Z4676⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z5258 u29 29) u93 93) u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1731,Z7013,Z1731,Z1731⟩,(R u49 Z2579 49),Z3619⟩,⟨⟨Z455,(R (R (R Z5655 u29 29) u91 91) u93 93),Z455,Z455⟩,⟨(R Z1990 u110 110),Z7539,(R Z1990 u110 110),(R Z1990 u110 110)⟩,Z2787,Z3863⟩,⟨⟨Z883,(R Z5768 u96 96),Z883,Z883⟩,Z2177,(R u90 Z2990 90),(R (R Z4528 u29 29) u93 93)⟩,⟨⟨(R u87 Z1187 87),Z6442,(R u87 Z1187 87),(R u87 Z1187 87)⟩,(R u45 Z2337 45),Z3322,(R Z4928 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5003 u29 29) u76 76) u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1240 84),(R Z6772 u16 16),(R u84 Z1240 84),(R u84 Z1240 84)⟩,(R Z2483 u110 110),Z3436⟩,⟨⟨(R u65 Z233 65),Z5290,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1840,(R (R Z7319 u16 16) u64 64),Z1840,Z1840⟩,(R u84 Z2670 84),Z3688⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (R Z5719 u29 29) u93 93),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z2050,(R (R Z7790 u64 64) u94 94),Z2050,Z2050⟩,Z2841,(R (R Z4062 u22 22) u76 76)⟩,⟨⟨(R u84 Z1022 84),Z5818,(R u84 Z1022 84),(R u84 Z1022 84)⟩,(R u107 Z2232 107),(R u109 Z3137 109),(R Z4560 u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5022 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1373,(R (R Z6855 u64 64) u94 94),Z1373,Z1373⟩,(R u113 Z2512 113),Z3500⟩,⟨⟨(R u87 Z340 87),(R (R (R (R Z5454 u22 22) u29 29) u93 93) u96 96),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1882,(R (R (R Z7369 u16 16) u64 64) u94 94),Z1882,Z1882⟩,(R u113 Z2726 113),Z3762⟩,⟨⟨(R u78 Z702 78),(R (R (R Z5735 u29 29) u93 93) u124 124),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z2066,(R Z7841 u64 64),Z2066,Z2066⟩,Z2874,(R (R Z4112 u76 76) u124 124)⟩,⟨⟨(R u87 Z1071 87),Z5978,(R u87 Z1071 87),(R u87 Z1071 87)⟩,(R u43 Z2251 43),(R Z3232 u64 64),Z4608⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5046 u76 76),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R (R Z1621 u91 91) u93 93) u96 96),(R Z6900 u64 64),(R (R (R Z1621 u91 91) u93 93) u96 96),(R (R (R Z1621 u91 91) u93 93) u96 96)⟩,(R u49 Z2530 49),Z3575⟩,⟨⟨(R u8 Z372 8),(R (R Z5485 u22 22) u124 124),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1962,(R (R Z7391 u16 16) u64 64),Z1962,Z1962⟩,Z2774,Z3826⟩,⟨⟨Z775,(R (R (R Z5751 u29 29) u93 93) u124 124),Z775,Z775⟩,(R Z2099 u72 72),(R u113 Z2928 113),(R (R (R Z4469 u29 29) u91 91) u93 93)⟩,⟨⟨(R Z1146 u94 94),(R (R Z6289 u16 16) u64 64),(R Z1146 u94 94),(R Z1146 u94 94)⟩,(R u45 Z2312 45),Z3292,Z4688⟩⟩,⟨⟨⟨(R u8 Z146 8),(R (R Z5262 u29 29) u93 93),(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1768,(R Z7056 u16 16),Z1768,Z1768⟩,(R u113 Z2603 113),Z3641⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R (R (R Z5659 u29 29) u91 91) u93 93),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R Z1995 u110 110),(R Z7626 u64 64),(R Z1995 u110 110),(R Z1995 u110 110)⟩,(R Z2809 u23 23),Z3874⟩,⟨⟨(R (R Z908 u22 22) u26 26),(R (R Z5776 u96 96) u124 124),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,(R Z2203 u110 110),Z2999,(R (R Z4533 u29 29) u93 93)⟩,⟨⟨(R u87 Z1191 87),(R Z6578 u94 94),(R u87 Z1191 87),(R u87 Z1191 87)⟩,(R u45 (R u43 Z2395 43) 45),Z3327,(R Z4936 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5007 u29 29) u76 76) u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1279 u26 26) u29 29),(R (R Z6778 u16 16) u64 64),(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,(R u49 Z2491 49),Z3460⟩,⟨⟨(R u8 Z251 8),Z5296,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1850,(R (R Z7334 u16 16) u94 94),Z1850,Z1850⟩,(R u49 Z2686 49),Z3712⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R Z5723 u29 29) u93 93),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z2054,Z7800,Z2054,Z2054⟩,Z2852,(R (R Z4076 u76 76) u91 91)⟩,⟨⟨(R u84 Z1028 84),Z5828,(R u84 Z1028 84),(R u84 Z1028 84)⟩,(R u107 Z2239 107),Z3158,(R Z4572 u96 96)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5028 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1384 u28 28),Z6859,(R Z1384 u28 28),(R Z1384 u28 28)⟩,(R u113 Z2516 113),Z3506⟩,⟨⟨Z344,(R (R (R Z5458 u22 22) u29 29) u93 93),Z344,Z344⟩,⟨Z1887,(R Z7375 u16 16),Z1887,Z1887⟩,Z2748,Z3767⟩,⟨⟨(R (R (R u78 Z721 78) u94 94) u110 110),(R (R Z5739 u29 29) u93 93),(R (R (R u78 Z721 78) u94 94) u110 110),(R (R (R u78 Z721 78) u94 94) u110 110)⟩,Z2076,Z2879,(R (R Z4210 u29 29) u93 93)⟩,⟨⟨Z1124,Z6118,Z1124,Z1124⟩,(R u107 Z2273 107),Z3237,Z4616⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5056 u76 76),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R Z6931 u16 16) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,(R u113 Z2550 113),Z3601⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R Z5498 u22 22),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1967,(R Z7410 u64 64),Z1967,Z1967⟩,Z2778,Z3847⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5755 u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u45 (R u43 Z2103 43) 45),Z2946,(R (R Z4476 u91 91) u96 96)⟩,⟨⟨(R u87 Z1178 87),Z6406,(R u87 Z1178 87),(R u87 Z1178 87)⟩,(R u109 Z2326 109),(R (R Z3312 u96 96) u124 124),(R Z4710 u124 124)⟩⟩,⟨⟨⟨(R u84 Z177 84),(R (R Z5266 u29 29) u93 93),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1780,(R Z7117 u64 64),Z1780,Z1780⟩,Z2628,Z3654⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R (R Z5664 u91 91) u96 96),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z2020,(R (R Z7659 u64 64) u94 94),Z2020,Z2020⟩,(R u87 Z2817 87),Z3878⟩,⟨⟨(R u90 Z926 90),(R Z5788 u96 96),(R u90 Z926 90),(R u90 Z926 90)⟩,(R u43 Z2212 43),(R u43 Z3018 43),(R (R Z4537 u29 29) u93 93)⟩,⟨⟨(R u87 Z1195 87),(R Z6670 u64 64),(R u87 Z1195 87),(R u87 Z1195 87)⟩,(R u109 (R u107 Z2421 107) 109),Z3375,(R (R Z4958 u22 22) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4964 u22 22) u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u87 Z1200 87),Z6742,(R u87 Z1200 87),(R u87 Z1200 87)⟩,(R (R Z2459 u16 16) u64 64),Z3399⟩,⟨⟨(R u1 Z206 1),(R Z5271 u96 96),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u43 Z1801 43),(R Z7237 u64 64),(R u43 Z1801 43),(R u43 Z1801 43)⟩,(R Z2651 u20 20),Z3674⟩,⟨⟨(R u43 Z519 43),(R (R (R Z5712 u29 29) u93 93) u96 96),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z2038,Z7664,Z2038,Z2038⟩,(R u87 Z2823 87),Z3884⟩,⟨⟨(R (R Z959 u20 20) u23 23),Z5798,(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,(R u43 Z2223 43),(R (R Z3074 u28 28) u64 64),(R (R Z4545 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5013 u76 76) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u92 (R u90 Z1337 90) 92),Z6810,(R u92 (R u90 Z1337 90) 92),(R u92 (R u90 Z1337 90) 92)⟩,(R u49 Z2505 49),Z3488⟩,⟨⟨(R u78 Z291 78),Z5312,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1858,(R Z7339 u16 16),Z1858,Z1858⟩,(R u113 Z2712 113),Z3722⟩,⟨⟨(R (R Z639 u14 14) u29 29),(R (R Z5728 u29 29) u93 93),(R (R Z639 u14 14) u29 29),(R (R Z639 u14 14) u29 29)⟩,⟨(R u8 Z2059 8),(R Z7811 u64 64),(R u8 Z2059 8),(R u8 Z2059 8)⟩,(R Z2865 u64 64),(R (R Z4084 u76 76) u96 96)⟩,⟨⟨(R u92 (R u84 Z1033 84) 92),Z5843,(R u92 (R u84 Z1033 84) 92),(R u92 (R u84 Z1033 84) 92)⟩,(R u43 Z2244 43),Z3189,(R Z4584 u96 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5036 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),Z6870,(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,Z2522,Z3546⟩,⟨⟨(R u8 Z356 8),(R (R (R Z5463 u22 22) u29 29) u93 93),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u45 Z1898 45),(R Z7380 u16 16),(R u45 Z1898 45),(R u45 Z1898 45)⟩,Z2762,Z3810⟩,⟨⟨(R Z747 u16 16),(R (R (R Z5744 u29 29) u93 93) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,Z2083,Z2888,Z4236⟩,⟨⟨Z1134,(R Z6246 u16 16),Z1134,Z1134⟩,(R u45 Z2303 45),Z3246,(R Z4640 u124 124)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5248 u91 91) u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z7009,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2558 113),Z3616⟩,⟨⟨(R u65 Z434 65),(R (R Z5507 u22 22) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1982,Z7463,Z1982,Z1982⟩,Z2783,Z3860⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5765 u96 96) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z2155,(R Z2971 u26 26),(R (R Z4518 u29 29) u93 93)⟩,⟨⟨(R u87 Z1184 87),Z6430,(R u87 Z1184 87),(R u87 Z1184 87)⟩,(R u45 Z2332 45),Z3317,(R (R Z4922 u22 22) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4999 u76 76) u91 91) u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u87 (R u84 Z1228 84) 87),(R Z6767 u16 16),(R u87 (R u84 Z1228 84) 87),(R u87 (R u84 Z1228 84) 87)⟩,Z2480,Z3432⟩,⟨⟨(R u65 Z227 65),Z5283,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u107 Z1827 107),(R (R Z7306 u16 16) u64 64),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u84 Z2661 84),Z3682⟩,⟨⟨(R u43 Z531 43),(R (R (R Z5716 u29 29) u93 93) u96 96),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z2047,(R Z7681 u64 64),Z2047,Z2047⟩,(R u87 Z2831 87),Z3966⟩,⟨⟨(R u84 Z972 84),Z5807,(R u84 Z972 84),(R u84 Z972 84)⟩,(R u107 Z2228 107),Z3105,(R (R Z4552 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5019 u76 76) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u90 Z1353 90),(R Z6828 u64 64),(R u90 Z1353 90),(R u90 Z1353 90)⟩,(R u113 Z2509 113),Z3495⟩,⟨⟨(R u8 Z305 8),(R (R Z5450 u22 22) u91 91),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1875,(R (R Z7352 u16 16) u64 64),Z1875,Z1875⟩,(R u113 Z2719 113),Z3759⟩,⟨⟨(R u109 Z657 109),(R (R Z5732 u29 29) u93 93),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z2063,(R Z7832 u64 64),Z2063,Z2063⟩,Z2869,(R Z4098 u76 76)⟩,⟨⟨(R (R (R Z1064 u22 22) u23 23) u29 29),(R Z5861 u124 124),(R (R (R Z1064 u22 22) u23 23) u29 29),(R (R (R Z1064 u22 22) u23 23) u29 29)⟩,(R u43 Z2248 43),(R (R Z3209 u94 94) u110 110),Z4598⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5042 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1582,(R Z6877 u64 64),Z1582,Z1582⟩,(R u49 Z2526 49),Z3559⟩,⟨⟨(R u8 Z365 8),(R Z5480 u22 22),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1939,(R Z7386 u16 16),Z1939,Z1939⟩,Z2770,Z3820⟩,⟨⟨Z772,(R (R Z5748 u29 29) u93 93),Z772,Z772⟩,Z2092,Z2893,(R (R (R Z4328 u22 22) u29 29) u93 93)⟩,⟨⟨(R Z1143 u94 94),(R Z6270 u16 16),(R Z1143 u94 94),(R Z1143 u94 94)⟩,(R u45 Z2309 45),Z3261,Z4680⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5259 u29 29) u93 93),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1742,(R Z7026 u64 64),Z1742,Z1742⟩,(R u49 Z2588 49),Z3620⟩,⟨⟨Z459,(R (R (R Z5656 u29 29) u91 91) u93 93),Z459,Z459⟩,⟨(R Z1991 u110 110),Z7540,(R Z1991 u110 110),(R Z1991 u110 110)⟩,Z2795,Z3864⟩,⟨⟨(R (R (R Z904 u20 20) u22 22) u26 26),(R (R Z5771 u96 96) u124 124),(R (R (R Z904 u20 20) u22 22) u26 26),(R (R (R Z904 u20 20) u22 22) u26 26)⟩,Z2178,(R u90 Z2991 90),(R (R Z4529 u29 29) u93 93)⟩,⟨⟨(R u87 Z1188 87),(R Z6446 u64 64),(R u87 Z1188 87),(R u87 Z1188 87)⟩,(R u45 (R u43 Z2383 43) 45),Z3323,(R Z4929 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5004 u29 29) u76 76) u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1254,(R Z6773 u16 16),Z1254,Z1254⟩,(R Z2484 u110 110),Z3437⟩,⟨⟨(R u65 Z239 65),Z5291,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1841,(R Z7320 u16 16),Z1841,Z1841⟩,(R u84 Z2673 84),Z3707⟩,⟨⟨(R Z587 u16 16),(R (R Z5720 u29 29) u93 93),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z2051,Z7797,Z2051,Z2051⟩,Z2843,(R (R Z4063 u22 22) u76 76)⟩,⟨⟨(R u92 (R u84 Z1023 84) 92),Z5819,(R u92 (R u84 Z1023 84) 92),(R u92 (R u84 Z1023 84) 92)⟩,(R u107 Z2233 107),(R u109 Z3139 109),(R Z4562 u96 96)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5023 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1381 u28 28),Z6856,(R Z1381 u28 28),(R Z1381 u28 28)⟩,(R u113 Z2513 113),Z3501⟩,⟨⟨Z341,(R (R (R Z5455 u22 22) u29 29) u93 93),Z341,Z341⟩,⟨Z1884,(R Z7370 u16 16),Z1884,Z1884⟩,Z2734,Z3763⟩,⟨⟨(R u78 Z708 78),(R (R Z5736 u29 29) u93 93),(R u78 Z708 78),(R u78 Z708 78)⟩,⟨(R u8 Z2067 8),(R Z7848 u64 64),(R u8 Z2067 8),(R u8 Z2067 8)⟩,Z2875,(R Z4114 u76 76)⟩,⟨⟨(R u87 Z1072 87),Z6006,(R u87 Z1072 87),(R u87 Z1072 87)⟩,(R u43 Z2252 43),(R Z3234 u64 64),(R Z4610 u124 124)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5048 u76 76) u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1627,Z6909,Z1627,Z1627⟩,(R u49 Z2531 49),Z3578⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R Z5490 u22 22),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1964,(R (R Z7394 u16 16) u64 64),Z1964,Z1964⟩,Z2775,Z3828⟩,⟨⟨Z776,(R (R Z5752 u29 29) u93 93),Z776,Z776⟩,(R Z2100 u72 72),(R u113 Z2934 113),(R (R (R Z4470 u29 29) u91 91) u93 93)⟩,⟨⟨(R Z1147 u94 94),Z6298,(R Z1147 u94 94),(R Z1147 u94 94)⟩,(R u109 Z2323 109),Z3293,Z4696⟩⟩,⟨⟨⟨(R u8 Z152 8),(R (R Z5263 u29 29) u93 93),(R u8 Z152 8),(R u8 Z152 8)⟩,⟨Z1775,(R Z7061 u16 16),Z1775,Z1775⟩,(R u113 Z2604 113),Z3649⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (R (R (R Z5660 u29 29) u91 91) u93 93) u124 124),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1996,(R Z7632 u64 64),Z1996,Z1996⟩,(R Z2810 u23 23),Z3875⟩,⟨⟨(R u90 (R u84 Z920 84) 90),(R Z5777 u96 96),(R u90 (R u84 Z920 84) 90),(R u90 (R u84 Z920 84) 90)⟩,(R Z2204 u110 110),(R u43 Z3005 43),(R (R Z4534 u29 29) u93 93)⟩,⟨⟨(R u87 Z1192 87),Z6605,(R u87 Z1192 87),(R u87 Z1192 87)⟩,(R u109 (R u107 Z2409 107) 109),Z3328,(R (R (R Z4954 u22 22) u76 76) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z5008 u29 29) u76 76) u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u90 Z1290 90),Z6785,(R u90 Z1290 90),(R u90 Z1290 90)⟩,(R u49 Z2492 49),Z3463⟩,⟨⟨(R u8 Z260 8),Z5297,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨Z1851,(R Z7335 u16 16),Z1851,Z1851⟩,(R u49 Z2688 49),Z3713⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (R Z5724 u29 29) u93 93),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z2055,Z7803,Z2055,Z2055⟩,Z2853,(R (R (R Z4077 u29 29) u76 76) u93 93)⟩,⟨⟨(R u92 (R u84 Z1029 84) 92),(R Z5835 u124 124),(R u92 (R u84 Z1029 84) 92),(R u92 (R u84 Z1029 84) 92)⟩,(R u107 Z2240 107),Z3176,(R Z4576 u96 96)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5029 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1385 u28 28),Z6860,(R Z1385 u28 28),(R Z1385 u28 28)⟩,(R u113 Z2517 113),Z3517⟩,⟨⟨(R u87 Z345 87),(R (R (R Z5459 u22 22) u29 29) u93 93),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1888,(R (R Z7376 u16 16) u64 64),Z1888,Z1888⟩,(R Z2756 u22 22),Z3773⟩,⟨⟨(R (R (R u78 Z722 78) u94 94) u110 110),(R (R (R Z5740 u29 29) u93 93) u124 124),(R (R (R u78 Z722 78) u94 94) u110 110),(R (R (R u78 Z722 78) u94 94) u110 110)⟩,Z2077,Z2880,(R (R Z4212 u29 29) u93 93)⟩,⟨⟨Z1125,Z6182,Z1125,Z1125⟩,(R (R Z2294 u76 76) u124 124),Z3238,Z4632⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z5211 u22 22) u29 29) u93 93),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1678,(R Z6937 u94 94),Z1678,Z1678⟩,(R u113 Z2551 113),Z3602⟩,⟨⟨(R (R u8 Z379 8) u16 16),(R Z5499 u22 22),(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1969,(R Z7414 u94 94),Z1969,Z1969⟩,Z2779,Z3848⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5758 u96 96) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u109 (R u107 Z2129 107) 109),Z2949,(R (R (R Z4513 u29 29) u93 93) u96 96)⟩,⟨⟨(R u87 Z1180 87),(R Z6414 u94 94),(R u87 Z1180 87),(R u87 Z1180 87)⟩,(R u109 Z2327 109),(R (R Z3313 u96 96) u124 124),(R Z4712 u124 124)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R (R Z5267 u29 29) u93 93),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1781,Z7159,Z1781,Z1781⟩,Z2633,Z3656⟩,⟨⟨(R u78 Z503 78),(R (R (R Z5708 u29 29) u93 93) u96 96),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z2021,Z7660,Z2021,Z2021⟩,Z2819,Z3880⟩,⟨⟨(R u90 Z927 90),Z5789,(R u90 Z927 90),(R u90 Z927 90)⟩,(R u43 Z2213 43),(R u107 Z3037 107),(R (R Z4538 u29 29) u93 93)⟩,⟨⟨(R u87 Z1196 87),Z6725,(R u87 Z1196 87),(R u87 Z1196 87)⟩,Z2435,Z3392,(R (R Z4959 u22 22) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4965 u22 22) u76 76),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1201,(R Z6747 u64 64),Z1201,Z1201⟩,(R (R Z2460 u16 16) u64 64),Z3412⟩,⟨⟨(R u65 Z221 65),(R (R Z5274 u96 96) u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1807,(R Z7299 u16 16),Z1807,Z1807⟩,(R Z2652 u20 20),Z3675⟩,⟨⟨(R u43 Z522 43),(R (R (R Z5713 u29 29) u93 93) u96 96),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z2043,(R Z7672 u64 64),Z2043,Z2043⟩,Z2827,Z3885⟩,⟨⟨(R Z962 u23 23),Z5800,(R Z962 u23 23),(R Z962 u23 23)⟩,(R u43 Z2224 43),(R (R Z3075 u28 28) u64 64),(R (R Z4546 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5014 u76 76) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u92 (R u90 Z1347 90) 92),Z6812,(R u92 (R u90 Z1347 90) 92),(R u92 (R u90 Z1347 90) 92)⟩,(R u113 Z2506 113),Z3489⟩,⟨⟨(R u78 Z293 78),(R (R (R (R Z5443 u22 22) u29 29) u91 91) u93 93),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1859,(R Z7340 u16 16),Z1859,Z1859⟩,(R u113 Z2713 113),Z3733⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R (R Z5729 u29 29) u93 93) u124 124),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z2060,Z7818,Z2060,Z2060⟩,(R Z2866 u64 64),(R Z4086 u76 76)⟩,⟨⟨(R u92 (R u84 Z1035 84) 92),(R Z5850 u124 124),(R u92 (R u84 Z1035 84) 92),(R u92 (R u84 Z1035 84) 92)⟩,(R u43 Z2245 43),Z3195,(R Z4586 u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5039 u76 76) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1572,Z6871,Z1572,Z1572⟩,(R u49 Z2523 49),Z3553⟩,⟨⟨(R u8 Z359 8),(R Z5473 u22 22),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u109 Z1918 109),(R (R Z7382 u16 16) u64 64),(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2764,Z3813⟩,⟨⟨(R Z748 u16 16),(R (R Z5745 u29 29) u93 93),(R Z748 u16 16),(R Z748 u16 16)⟩,Z2086,Z2889,Z4240⟩,⟨⟨Z1137,(R (R Z6258 u16 16) u94 94),Z1137,Z1137⟩,(R u45 Z2306 45),Z3252,Z4642⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5250 u91 91),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z7010,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u49 Z2576 49),Z3617⟩,⟨⟨(R u65 Z446 65),(R (R (R (R Z5653 u29 29) u91 91) u93 93) u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1985,(R Z7488 u64 64),Z1985,Z1985⟩,Z2784,Z3861⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5766 u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z2175,(R u90 Z2979 90),(R (R Z4520 u29 29) u93 93)⟩,⟨⟨(R u87 Z1185 87),Z6434,(R u87 Z1185 87),(R u87 Z1185 87)⟩,(R u45 Z2334 45),Z3320,(R (R (R Z4926 u29 29) u76 76) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5001 u76 76) u91 91),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u87 Z1231 87),(R (R Z6770 u16 16) u94 94),(R u87 Z1231 87),(R u87 Z1231 87)⟩,Z2481,Z3433⟩,⟨⟨(R u65 Z231 65),Z5284,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u107 Z1828 107),(R Z7314 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u84 Z2664 84),Z3683⟩,⟨⟨(R u107 Z551 107),(R (R Z5717 u29 29) u93 93),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z2048,(R Z7684 u64 64),Z2048,Z2048⟩,(R u87 Z2833 87),(R Z4056 u76 76)⟩,⟨⟨(R u92 (R u84 Z1017 84) 92),(R Z5814 u124 124),(R u92 (R u84 Z1017 84) 92),(R u92 (R u84 Z1017 84) 92)⟩,(R u107 Z2229 107),(R u45 Z3108 45),(R Z4556 u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5020 u76 76) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R u90 Z1358 90) u94 94),Z6833,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,(R u113 Z2510 113),Z3496⟩,⟨⟨(R u8 Z307 8),(R (R (R Z5451 u22 22) u91 91) u124 124),(R u8 Z307 8),(R u8 Z307 8)⟩,⟨Z1876,(R (R Z7362 u16 16) u94 94),Z1876,Z1876⟩,(R u113 Z2720 113),Z3760⟩,⟨⟨(R u109 Z659 109),(R (R Z5733 u29 29) u93 93),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u8 Z2064 8),(R Z7836 u64 64),(R u8 Z2064 8),(R u8 Z2064 8)⟩,Z2871,(R Z4100 u76 76)⟩,⟨⟨(R (R Z1065 u22 22) u23 23),(R Z5872 u124 124),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,(R u43 Z2249 43),(R (R Z3210 u94 94) u110 110),Z4600⟩⟩,⟨⟨⟨Z87,(R (R Z5044 u76 76) u124 124),Z87,Z87⟩,⟨Z1591,(R Z6880 u64 64),Z1591,Z1591⟩,(R u49 Z2528 49),Z3561⟩,⟨⟨(R u8 Z366 8),(R Z5481 u22 22),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1943,(R (R Z7387 u16 16) u64 64),Z1943,Z1943⟩,Z2771,Z3823⟩,⟨⟨Z773,(R (R Z5749 u29 29) u93 93),Z773,Z773⟩,(R Z2097 u72 72),(R u49 Z2902 49),(R Z4366 u22 22)⟩,⟨⟨Z1144,(R Z6272 u16 16),Z1144,Z1144⟩,(R u45 Z2310 45),Z3262,(R Z4682 u124 124)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5260 u29 29) u93 93),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1754,(R Z7030 u64 64),Z1754,Z1754⟩,(R u49 Z2591 49),Z3635⟩,⟨⟨Z463,(R (R (R Z5657 u29 29) u91 91) u93 93),Z463,Z463⟩,⟨(R Z1993 u110 110),Z7605,(R Z1993 u110 110),(R Z1993 u110 110)⟩,Z2801,Z3866⟩,⟨⟨(R (R (R Z905 u20 20) u22 22) u26 26),(R Z5772 u96 96),(R (R (R Z905 u20 20) u22 22) u26 26),(R (R (R Z905 u20 20) u22 22) u26 26)⟩,Z2201,(R u90 Z2992 90),(R (R Z4530 u29 29) u93 93)⟩,⟨⟨(R u87 Z1189 87),Z6470,(R u87 Z1189 87),(R u87 Z1189 87)⟩,(R u45 (R u43 Z2393 43) 45),Z3325,(R Z4931 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5005 u29 29) u76 76) u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1275 u26 26) u29 29),(R Z6775 u16 16),(R (R Z1275 u26 26) u29 29),(R (R Z1275 u26 26) u29 29)⟩,(R Z2485 u110 110),Z3439⟩,⟨⟨Z244,Z5292,Z244,Z244⟩,⟨Z1847,(R Z7326 u16 16),Z1847,Z1847⟩,(R Z2675 u124 124),Z3708⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R Z5721 u29 29) u93 93),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z2052,Z7798,Z2052,Z2052⟩,Z2844,(R (R Z4064 u22 22) u76 76)⟩,⟨⟨(R u92 (R u84 Z1024 84) 92),(R Z5820 u124 124),(R u92 (R u84 Z1024 84) 92),(R u92 (R u84 Z1024 84) 92)⟩,(R u107 Z2234 107),(R u109 Z3143 109),(R Z4566 u96 96)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5026 u76 76) u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1382 u28 28),Z6857,(R Z1382 u28 28),(R Z1382 u28 28)⟩,(R u113 Z2514 113),Z3503⟩,⟨⟨(R u87 Z342 87),(R (R (R Z5456 u22 22) u29 29) u93 93),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1885,(R Z7371 u16 16),Z1885,Z1885⟩,Z2737,Z3764⟩,⟨⟨(R (R u78 Z719 78) u110 110),(R (R Z5737 u29 29) u93 93),(R (R u78 Z719 78) u110 110),(R (R u78 Z719 78) u110 110)⟩,⟨(R u8 Z2068 8),(R Z7851 u64 64),(R u8 Z2068 8),(R u8 Z2068 8)⟩,Z2876,(R Z4116 u76 76)⟩,⟨⟨(R Z1093 u93 93),Z6008,(R Z1093 u93 93),(R Z1093 u93 93)⟩,(R u107 Z2269 107),(R Z3235 u64 64),(R Z4612 u124 124)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5054 u76 76) u124 124),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),(R Z6924 u16 16),(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,(R u49 Z2532 49),Z3579⟩,⟨⟨(R u8 Z376 8),(R Z5495 u22 22),(R u8 Z376 8),(R u8 Z376 8)⟩,⟨Z1965,(R (R Z7396 u16 16) u64 64),Z1965,Z1965⟩,Z2776,Z3829⟩,⟨⟨(R u78 Z807 78),(R Z5753 u96 96),(R u78 Z807 78),(R u78 Z807 78)⟩,(R Z2101 u72 72),(R u113 Z2937 113),(R (R (R Z4471 u29 29) u91 91) u93 93)⟩,⟨⟨(R u87 Z1175 87),Z6350,(R u87 Z1175 87),(R u87 Z1175 87)⟩,(R u109 Z2324 109),Z3298,(R Z4700 u124 124)⟩⟩,⟨⟨⟨(R u8 Z154 8),(R (R Z5264 u29 29) u93 93),(R u8 Z154 8),(R u8 Z154 8)⟩,⟨Z1778,(R Z7062 u16 16),Z1778,Z1778⟩,(R u113 Z2614 113),Z3652⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R (R (R Z5661 u29 29) u91 91) u93 93),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z2017,(R Z7642 u64 64),Z2017,Z2017⟩,(R Z2811 u23 23),Z3876⟩,⟨⟨(R u90 (R u84 Z923 84) 90),(R Z5778 u96 96),(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,Z2205,(R u43 Z3009 43),(R (R Z4535 u29 29) u93 93)⟩,⟨⟨(R u87 Z1193 87),Z6607,(R u87 Z1193 87),(R u87 Z1193 87)⟩,(R u109 (R u107 Z2419 107) 109),Z3339,(R (R (R (R Z4955 u22 22) u29 29) u76 76) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R (R Z5009 u29 29) u76 76) u93 93) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1306 u91 91) u93 93),Z6787,(R (R Z1306 u91 91) u93 93),(R (R Z1306 u91 91) u93 93)⟩,(R u49 Z2495 49),Z3464⟩,⟨⟨(R (R Z272 u14 14) u22 22),(R Z5300 u124 124),(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨Z1853,(R Z7336 u16 16),Z1853,Z1853⟩,(R u49 Z2692 49),Z3715⟩,⟨⟨Z618,(R (R Z5725 u29 29) u93 93),Z618,Z618⟩,⟨(R u8 Z2056 8),Z7804,(R u8 Z2056 8),(R u8 Z2056 8)⟩,Z2859,(R (R (R Z4078 u29 29) u76 76) u93 93)⟩,⟨⟨(R u92 (R u84 Z1030 84) 92),Z5837,(R u92 (R u84 Z1030 84) 92),(R u92 (R u84 Z1030 84) 92)⟩,(R u107 Z2241 107),(R Z3179 u64 64),(R (R Z4578 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5033 u76 76) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R (R Z1540 u14 14) u22 22) u26 26) u29 29),Z6863,(R (R (R (R Z1540 u14 14) u22 22) u26 26) u29 29),(R (R (R (R Z1540 u14 14) u22 22) u26 26) u29 29)⟩,(R u113 Z2518 113),Z3519⟩,⟨⟨(R u87 Z346 87),(R (R (R Z5460 u22 22) u29 29) u93 93),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1889,(R Z7377 u16 16),Z1889,Z1889⟩,(R Z2757 u22 22),Z3793⟩,⟨⟨(R (R (R u78 Z723 78) u94 94) u110 110),(R (R Z5741 u29 29) u93 93),(R (R (R u78 Z723 78) u94 94) u110 110),(R (R (R u78 Z723 78) u94 94) u110 110)⟩,Z2078,Z2881,Z4220⟩,⟨⟨Z1128,(R Z6234 u16 16),Z1128,Z1128⟩,(R u45 Z2299 45),Z3239,Z4634⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5218 u22 22),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6938,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2553 113),Z3613⟩,⟨⟨Z406,(R Z5502 u22 22),Z406,Z406⟩,⟨Z1975,Z7426,Z1975,Z1975⟩,Z2780,Z3854⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5759 u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R u109 (R u107 Z2139 107) 109),Z2957,(R (R (R Z4514 u29 29) u93 93) u96 96)⟩,⟨⟨(R u87 Z1181 87),Z6418,(R u87 Z1181 87),(R u87 Z1181 87)⟩,(R (R u109 Z2328 109) u110 110),(R Z3314 u96 96),Z4716⟩⟩,⟨⟨⟨Z194,(R Z5268 u96 96),Z194,Z194⟩,⟨Z1782,(R Z7172 u64 64),Z1782,Z1782⟩,Z2639,Z3660⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R (R (R Z5709 u29 29) u93 93) u96 96),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z2022,Z7661,Z2022,Z2022⟩,(R u87 Z2820 87),Z3881⟩,⟨⟨Z936,Z5791,Z936,Z936⟩,(R u43 Z2214 43),(R u107 Z3042 107),(R (R Z4540 u29 29) u93 93)⟩,⟨⟨(R u87 Z1197 87),(R Z6730 u64 64),(R u87 Z1197 87),(R u87 Z1197 87)⟩,(R Z2456 u64 64),Z3394,(R (R Z4960 u22 22) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R (R Z4991 u29 29) u76 76) u91 91) u93 93),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u8 Z1221 8),Z6758,(R u8 Z1221 8),(R u8 Z1221 8)⟩,Z2478,Z3417⟩,⟨⟨(R u65 Z225 65),(R Z5275 u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u107 Z1815 107),(R Z7301 u16 16),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R Z2653 u20 20),Z3677⟩,⟨⟨(R u43 Z525 43),(R (R (R (R Z5714 u29 29) u93 93) u96 96) u124 124),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z2044,Z7674,Z2044,Z2044⟩,(R u87 Z2828 87),Z3886⟩,⟨⟨(R u87 (R u84 Z968 84) 87),Z5801,(R u87 (R u84 Z968 84) 87),(R u87 (R u84 Z968 84) 87)⟩,(R u43 Z2225 43),(R (R Z3077 u28 28) u64 64),(R (R Z4548 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5015 u76 76) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u92 (R u90 Z1348 90) 92),Z6821,(R u92 (R u90 Z1348 90) 92),(R u92 (R u90 Z1348 90) 92)⟩,(R u113 Z2507 113),Z3491⟩,⟨⟨(R Z296 u72 72),(R (R Z5445 u22 22) u91 91),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1862,(R Z7341 u16 16),Z1862,Z1862⟩,(R u113 Z2714 113),Z3756⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z5730 u29 29) u93 93),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z2061,(R Z7822 u64 64),Z2061,Z2061⟩,Z2867,(R Z4088 u76 76)⟩,⟨⟨(R u84 Z1038 84),(R Z5854 u124 124),(R u84 Z1038 84),(R u84 Z1038 84)⟩,(R u43 Z2246 43),(R (R Z3207 u94 94) u110 110),(R Z4588 u96 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5040 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1578,Z6872,Z1578,Z1578⟩,(R u49 Z2524 49),Z3555⟩,⟨⟨(R u8 Z360 8),(R Z5477 u22 22),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u109 Z1925 109),(R Z7383 u16 16),(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2768,Z3817⟩,⟨⟨(R Z749 u16 16),(R (R Z5746 u29 29) u93 93),(R Z749 u16 16),(R Z749 u16 16)⟩,Z2087,Z2891,Z4246⟩,⟨⟨Z1140,(R Z6264 u16 16),Z1140,Z1140⟩,(R u45 Z2307 45),Z3258,Z4644⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5252 u91 91),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z7011,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u49 Z2578 49),Z3618⟩,⟨⟨(R u65 Z449 65),(R (R (R Z5654 u29 29) u91 91) u93 93),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1988,(R Z7511 u64 64),Z1988,Z1988⟩,Z2786,Z3862⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5767 u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z2176,(R u90 Z2982 90),(R (R Z4524 u29 29) u93 93)⟩,⟨⟨(R u87 Z1186 87),Z6438,(R u87 Z1186 87),(R u87 Z1186 87)⟩,(R u45 Z2335 45),Z3321,(R (R Z4927 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R (R Z5002 u29 29) u76 76) u93 93) u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u87 (R u84 Z1234 84) 87),(R Z6771 u16 16),(R u87 (R u84 Z1234 84) 87),(R u87 (R u84 Z1234 84) 87)⟩,(R Z2482 u110 110),Z3434⟩,⟨⟨(R u65 Z232 65),(R Z5289 u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1837,(R Z7316 u16 16),Z1837,Z1837⟩,(R u84 Z2667 84),Z3684⟩,⟨⟨(R u107 Z556 107),(R (R Z5718 u29 29) u93 93),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z2049,(R Z7687 u64 64),Z2049,Z2049⟩,Z2840,(R (R Z4061 u22 22) u76 76)⟩,⟨⟨(R u92 (R u84 Z1020 84) 92),Z5816,(R u92 (R u84 Z1020 84) 92),(R u92 (R u84 Z1020 84) 92)⟩,(R u107 Z2230 107),(R u109 Z3134 109),(R Z4558 u96 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5021 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1371,(R Z6850 u94 94),Z1371,Z1371⟩,(R u113 Z2511 113),Z3498⟩,⟨⟨(R u8 Z309 8),(R (R Z5453 u22 22) u91 91),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1880,(R (R Z7364 u16 16) u94 94),Z1880,Z1880⟩,(R u113 Z2725 113),Z3761⟩,⟨⟨(R u78 Z699 78),(R (R Z5734 u29 29) u93 93),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u8 Z2065 8),(R Z7839 u64 64),(R u8 Z2065 8),(R u8 Z2065 8)⟩,Z2872,(R Z4108 u76 76)⟩,⟨⟨(R (R Z1068 u23 23) u29 29),Z5903,(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,(R u43 Z2250 43),Z3211,Z4604⟩⟩,⟨⟨⟨Z88,(R Z5045 u76 76),Z88,Z88⟩,⟨(R u87 Z1618 87),(R Z6883 u64 64),(R u87 Z1618 87),(R u87 Z1618 87)⟩,(R u49 Z2529 49),Z3572⟩,⟨⟨(R u8 Z369 8),(R Z5484 u22 22),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1955,(R Z7388 u16 16),Z1955,Z1955⟩,Z2773,Z3825⟩,⟨⟨Z774,(R (R (R Z5750 u29 29) u93 93) u124 124),Z774,Z774⟩,(R Z2098 u72 72),(R u113 Z2921 113),(R Z4368 u22 22)⟩,⟨⟨(R Z1145 u94 94),(R Z6282 u16 16),(R Z1145 u94 94),(R Z1145 u94 94)⟩,(R u45 Z2311 45),Z3263,(R Z4684 u124 124)⟩⟩,⟨⟨⟨Z141,(R (R Z5261 u29 29) u93 93),Z141,Z141⟩,⟨Z1755,(R Z7036 u64 64),Z1755,Z1755⟩,(R u113 Z2602 113),Z3639⟩,⟨⟨Z474,(R (R (R Z5658 u29 29) u91 91) u93 93),Z474,Z474⟩,⟨(R Z1994 u110 110),Z7607,(R Z1994 u110 110),(R Z1994 u110 110)⟩,Z2804,Z3868⟩,⟨⟨(R (R Z906 u20 20) u22 22),(R Z5773 u96 96),(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,(R Z2202 u110 110),(R Z2993 u124 124),(R (R Z4532 u29 29) u93 93)⟩,⟨⟨(R u87 Z1190 87),Z6471,(R u87 Z1190 87),(R u87 Z1190 87)⟩,(R u45 (R u43 Z2394 43) 45),Z3326,(R Z4935 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z5006 u29 29) u76 76) u93 93),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1276 u26 26) u29 29),(R Z6777 u16 16),(R (R Z1276 u26 26) u29 29),(R (R Z1276 u26 26) u29 29)⟩,(R u49 Z2490 49),Z3447⟩,⟨⟨Z247,(R Z5295 u124 124),Z247,Z247⟩,⟨Z1849,(R (R Z7331 u16 16) u64 64),Z1849,Z1849⟩,(R u49 Z2682 49),Z3710⟩,⟨⟨(R Z589 u28 28),(R (R (R Z5722 u29 29) u93 93) u124 124),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u8 Z2053 8),Z7799,(R u8 Z2053 8),(R u8 Z2053 8)⟩,Z2847,(R (R Z4074 u76 76) u91 91)⟩,⟨⟨(R u92 (R u84 Z1026 84) 92),Z5821,(R u92 (R u84 Z1026 84) 92),(R u92 (R u84 Z1026 84) 92)⟩,(R u107 Z2238 107),(R Z3153 u93 93),(R Z4568 u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5027 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1383 u28 28),Z6858,(R Z1383 u28 28),(R Z1383 u28 28)⟩,(R u113 Z2515 113),Z3505⟩,⟨⟨(R u87 Z343 87),(R (R (R Z5457 u22 22) u29 29) u93 93),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1886,(R Z7372 u16 16),Z1886,Z1886⟩,Z2742,Z3765⟩,⟨⟨(R (R (R u78 Z720 78) u94 94) u110 110),(R (R Z5738 u29 29) u93 93),(R (R (R u78 Z720 78) u94 94) u110 110),(R (R (R u78 Z720 78) u94 94) u110 110)⟩,(R u8 Z2069 8),Z2877,(R Z4118 u76 76)⟩,⟨⟨Z1122,Z6050,Z1122,Z1122⟩,(R u107 Z2270 107),(R Z3236 u64 64),Z4614⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5055 u76 76) u124 124),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R Z6926 u16 16),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,(R u113 Z2549 113),Z3599⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R (R Z5496 u22 22) u124 124),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1966,(R (R Z7397 u16 16) u64 64),Z1966,Z1966⟩,Z2777,Z3830⟩,⟨⟨(R (R (R Z828 u72 72) u76 76) u96 96),(R Z5754 u96 96),(R (R (R Z828 u72 72) u76 76) u96 96),(R (R (R Z828 u72 72) u76 76) u96 96)⟩,Z2102,Z2942,(R (R (R Z4472 u29 29) u91 91) u93 93)⟩,⟨⟨(R u87 Z1177 87),Z6402,(R u87 Z1177 87),(R u87 Z1177 87)⟩,(R u109 Z2325 109),Z3304,Z4704⟩⟩,⟨⟨⟨(R u8 Z159 8),(R (R (R Z5265 u29 29) u93 93) u124 124),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1779,(R (R Z7067 u16 16) u64 64),Z1779,Z1779⟩,Z2626,Z3653⟩,⟨⟨(R u78 Z492 78),(R (R (R Z5662 u29 29) u91 91) u93 93),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z2018,(R Z7654 u94 94),Z2018,Z2018⟩,(R Z2812 u23 23),Z3877⟩,⟨⟨(R u90 (R u84 Z924 84) 90),(R (R Z5786 u96 96) u124 124),(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,(R Z2206 u110 110),(R u43 Z3015 43),(R (R Z4536 u29 29) u93 93)⟩,⟨⟨(R u87 Z1194 87),Z6646,(R u87 Z1194 87),(R u87 Z1194 87)⟩,(R u109 (R u107 Z2420 107) 109),Z3372,(R (R Z4957 u22 22) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5010 u29 29) u76 76) u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u92 (R u90 Z1335 90) 92),Z6798,(R u92 (R u90 Z1335 90) 92),(R u92 (R u90 Z1335 90) 92)⟩,(R u49 Z2496 49),Z3465⟩,⟨⟨(R u78 Z281 78),Z5301,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1854,(R Z7337 u16 16),Z1854,Z1854⟩,(R u49 Z2694 49),Z3716⟩,⟨⟨(R u45 Z631 45),(R (R Z5726 u29 29) u93 93),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z2057,Z7805,Z2057,Z2057⟩,(R Z2861 u64 64),(R (R (R Z4079 u29 29) u76 76) u93 93)⟩,⟨⟨(R u84 Z1031 84),(R Z5840 u124 124),(R u84 Z1031 84),(R u84 Z1031 84)⟩,Z2242,(R Z3181 u64 64),(R (R Z4580 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5034 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R Z1541 u22 22) u26 26) u29 29),(R Z6868 u64 64),(R (R (R Z1541 u22 22) u26 26) u29 29),(R (R (R Z1541 u22 22) u26 26) u29 29)⟩,(R u113 Z2520 113),Z3521⟩,⟨⟨(R Z348 u72 72),(R (R (R (R Z5461 u22 22) u29 29) u93 93) u124 124),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1890,(R Z7378 u16 16),Z1890,Z1890⟩,(R Z2759 u22 22),Z3794⟩,⟨⟨Z724,(R (R Z5742 u29 29) u93 93),Z724,Z724⟩,Z2080,Z2883,Z4224⟩,⟨⟨Z1131,(R Z6238 u16 16),Z1131,Z1131⟩,(R u45 Z2300 45),Z3241,Z4636⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5221 u22 22),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6974,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,(R u113 Z2554 113),Z3614⟩,⟨⟨(R u1 Z414 1),(R (R Z5503 u22 22) u124 124),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1976,(R Z7433 u64 64),Z1976,Z1976⟩,Z2781,Z3858⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5760 u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R u109 (R u107 Z2140 107) 109),Z2958,(R (R (R Z4515 u29 29) u93 93) u96 96)⟩,⟨⟨(R u87 Z1182 87),Z6422,(R u87 Z1182 87),(R u87 Z1182 87)⟩,(R u45 Z2330 45),(R (R Z3315 u96 96) u124 124),Z4720⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z5269 u96 96),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1784,(R Z7182 u16 16),Z1784,Z1784⟩,Z2645,Z3671⟩,⟨⟨(R u90 Z505 90),(R (R (R Z5710 u29 29) u93 93) u96 96),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z2026,Z7662,Z2026,Z2026⟩,Z2821,Z3882⟩,⟨⟨(R (R Z957 u20 20) u23 23),Z5792,(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,(R u43 Z2221 43),(R (R Z3047 u91 91) u124 124),(R (R (R Z4542 u29 29) u93 93) u124 124)⟩,⟨⟨(R u87 Z1198 87),(R Z6732 u16 16),(R u87 Z1198 87),(R u87 Z1198 87)⟩,(R Z2457 u16 16),Z3395,(R (R Z4962 u22 22) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20133 ok20133)
