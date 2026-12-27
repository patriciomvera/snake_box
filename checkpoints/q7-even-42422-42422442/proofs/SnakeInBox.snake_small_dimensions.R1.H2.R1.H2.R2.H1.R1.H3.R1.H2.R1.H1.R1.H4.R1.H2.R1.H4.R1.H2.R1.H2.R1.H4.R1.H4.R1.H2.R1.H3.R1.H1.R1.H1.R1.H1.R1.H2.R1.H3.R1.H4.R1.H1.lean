import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s28784 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195235) (lf 57349) (lf 57349)) (node (lf 10847144904496058220550) (lf 1117015863091724384) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1695947) (lf 78074452492296) (lf 1695947) (lf 1695947)) (lf 16846282987)) (node (node (lf 110511187370117) (lf 107213658325020) (lf 110511187370117) (lf 110511187370117)) (node (lf 95119232770189) (lf 9371702681051725103134) (lf 95119232770189) (lf 95119232770189)) (node (lf 132506252353681) (lf 107761669537806) (lf 132506252353681) (lf 132506252353681)) (lf 132507057660081)) (node (node (lf 44531361882121) (lf 1117015865977405536) (lf 44531361882121) (lf 44531361882121)) (node (lf 1548437) (lf 7822257251347178405932) (lf 1548437) (lf 1548437)) (node (lf 1810643) (lf 846773498377797674) (lf 1810643) (lf 1810643)) (lf 17114833147)) (node (node (lf 2080612379) (lf 136349643374620) (lf 2080612379) (lf 2080612379)) (node (lf 140200551866527) (lf 9372062984415078187066) (lf 140200551866527) (lf 140200551866527)) (lf 1876069) (lf 3473695))) (node (node (node (lf 1597587) (lf 3342703) (lf 1597587) (lf 1597587)) (node (lf 57727649128457) (lf 1080956277062172700) (lf 57727649128457) (lf 57727649128457)) (node (lf 15906414733) (lf 936852085713534984) (lf 15906414733) (lf 15906414733)) (lf 15906726061)) (node (node (lf 11476770955) (lf 13087604776) (lf 11476770955) (lf 11476770955)) (node (lf 1450033) (lf 7084387480700872769566) (lf 1450033) (lf 1450033)) (node (lf 9003002018649834406036) (lf 103365502828586) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 68727329415253)) (node (node (lf 97316510998665) (lf 774698303697944592) (lf 97316510998665) (lf 97316510998665)) (node (lf 2039977) (lf 9150666019036560490540) (lf 2039977) (lf 2039977)) (node (lf 6510321693) (lf 107763951239216) (lf 6510321693) (lf 6510321693)) (lf 1139548161054703836)) (node (node (lf 10551960982613777399830) (lf 109962438311976) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953559217) (lf 9150593972437638709312) (lf 12953559217) (lf 12953559217)) (lf 15906676901) (lf 3244331))) (node (node (node (lf 11074117765) (lf 3416479) (lf 11074117765) (lf 11074117765)) (node (lf 15637749925) (lf 16912449564) (lf 15637749925) (lf 15637749925)) (node (lf 113813078204559) (lf 7231862344203410636812) (lf 113813078204559) (lf 113813078204559)) (lf 140203907735787)) (node (node (lf 9887652997286160605188) (lf 14228676692) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 91882494649641645356941328) (lf 113260972589096) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 1728711) (lf 882809991307231294) (lf 1728711) (lf 1728711)) (lf 16980549861)) (node (node (lf 10403094675) (lf 8855211853688846254096) (lf 10403094675) (lf 10403094675)) (node (lf 138001260109995) (lf 138551351017536) (lf 138001260109995) (lf 138001260109995)) (node (lf 2089183) (lf 1044949475376562256) (lf 2089183) (lf 2089183)) (lf 1148555359906676926)) (node (node (lf 106113677910161) (lf 14228324436) (lf 106113677910161) (lf 106113677910161)) (node (lf 117111478853765) (lf 1004407180440879124) (lf 117111478853765) (lf 117111478853765)) (lf 15503777959) (lf 3375425))) (node (node (node (lf 11208417415) (lf 878307490117713936) (lf 11208417415) (lf 11208417415)) (node (lf 1417261) (lf 131954818023452) (lf 1417261) (lf 1417261)) (node (lf 14027448465) (lf 130851279847436) (lf 14027448465) (lf 14027448465)) (lf 62129856716849)) (node (node (lf 113810124972175) (lf 954870336271843392) (lf 113810124972175) (lf 113810124972175)) (node (lf 8855301943827363070096) (lf 9371810772940340330536) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 16711885013) (lf 936852087592583204) (lf 16711885013) (lf 16711885013)) (lf 13872496543863466164312)) (node (node (lf 10268893319) (lf 9371810759746200797200) (lf 10268893319) (lf 10268893319)) (node (lf 16980091053) (lf 138553498501216) (lf 16980091053) (lf 16980091053)) (node (lf 106994141370981130044981282) (lf 129756331606096) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3326221)) (node (node (lf 417827) (lf 1080969473886650432) (lf 417827) (lf 417827)) (node (lf 128107132035269) (lf 14966734898) (lf 128107132035269) (lf 128107132035269)) (lf 132506789159081) (lf 3457359)))) (node (node (node (node (lf 1106053) (lf 3211625) (lf 1106053) (lf 1106053)) (node (lf 1035920284480454790) (lf 1135039057694261360) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13893197963) (lf 6493992579054663139336) (lf 13893197963) (lf 13893197963)) (lf 15772246187)) (node (node (lf 110512261243017) (lf 116561319460892) (lf 110512261243017) (lf 110512261243017)) (node (lf 97318390243469) (lf 8855211861385427648542) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728707) (lf 855771900063236116) (lf 1728707) (lf 1728707)) (lf 8892402629997261095088)) (node (node (lf 10035389090457605750792) (lf 1135043456478969976) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 2007189) (lf 9371783753541599313964) (lf 2007189) (lf 2007189)) (node (lf 2056415) (lf 1062952877561839658) (lf 2056415) (lf 2056415)) (lf 17114816755)) (node (node (lf 10671579283) (lf 774706007527227422) (lf 10671579283) (lf 10671579283)) (node (lf 139650863194270) (lf 1080973874617516096) (lf 139650863194270) (lf 139650863194270)) (lf 7852630117) (lf 3195173))) (node (node (node (lf 4630585349) (lf 3277173) (lf 4630585349) (lf 4630585349)) (node (lf 92919941079177) (lf 954857684640038940) (lf 92919941079177) (lf 92919941079177)) (node (lf 1062963874826322060) (lf 114358336749576) (lf 1062963874826322060) (lf 1062963874826322060)) (lf 16980517101)) (node (node (lf 11476885643) (lf 1008913530189774888) (lf 11476885643) (lf 11476885643)) (node (lf 35737416605713) (lf 8855301933377975222302) (lf 35737416605713) (lf 35737416605713)) (node (lf 974937) (lf 936845490254381104) (lf 974937) (lf 974937)) (lf 13724918087124272316500)) (node (node (lf 114910844559501) (lf 1143993478645252112) (lf 114910844559501) (lf 114910844559501)) (node (lf 16711688345) (lf 116560715481146) (lf 16711688345) (lf 16711688345)) (node (lf 15101305045) (lf 114361021104176) (lf 15101305045) (lf 15101305045)) (lf 9335178535360133824700)) (node (node (lf 88521357615247) (lf 1144006674530418728) (lf 88521357615247) (lf 88521357615247)) (node (lf 565315) (lf 9298239982621621616704) (lf 565315) (lf 565315)) (lf 9003074085041038983332) (lf 3211569))) (node (node (node (lf 7231862348606289805445) (lf 3359103) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 128104984289417) (lf 954865381221548060) (lf 128104984289417) (lf 128104984289417)) (node (lf 8781650092566125297806) (lf 846773496364531724) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 140203907735759)) (node (node (lf 95117487743109) (lf 16644333688) (lf 95117487743109) (lf 95117487743109)) (node (lf 106114751766673) (lf 136350717116456) (lf 106114751766673) (lf 106114751766673)) (node (lf 2023647) (lf 15570567272) (lf 2023647) (lf 2023647)) (lf 2023543)) (node (node (lf 10268876947) (lf 105562780467216) (lf 10268876947) (lf 10268876947)) (node (lf 9224227824150619963546) (lf 16644636792) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1585320401457348696) (lf 1062977068025610344) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3227907)) (node (node (lf 123705863905425) (lf 16912679036) (lf 123705863905425) (lf 123705863905425)) (node (lf 8412670170696942895236) (lf 116011228725310) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 108807751488355205487820840) (lf 3506497))) (node (node (node (lf 9740061023700435124228) (lf 13087473692) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 24741897609229) (lf 1080977167783411740) (lf 24741897609229) (lf 24741897609229)) (node (lf 132506252353743) (lf 846767998940528654) (lf 132506252353743) (lf 132506252353743)) (lf 62129454063665)) (node (node (lf 927820697673220230) (lf 1116998268757762112) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 16308986035) (lf 8855364989270316662824) (lf 16308986035) (lf 16308986035)) (node (lf 15101272217) (lf 114360215797796) (lf 15101272217) (lf 15101272217)) (lf 1693419988130267224)) (node (node (lf 84122774184073) (lf 1144024266179592208) (lf 84122774184073) (lf 84122774184073)) (node (lf 35738356244511) (lf 139654083887216) (lf 35738356244511) (lf 35738356244511)) (lf 1876163) (lf 3326223)) (node (node (lf 1466531) (lf 113263120678990) (lf 1466531) (lf 1466531)) (node (lf 128106595131529) (lf 1099000917376532542) (lf 128106595131529) (lf 128106595131529)) (lf 8855486620552901755048) (lf 3408215)))) (node (node (node (node (lf 1597573) (lf 3178861) (lf 1597573) (lf 1597573)) (node (lf 22542605918217) (lf 10603446300) (lf 22542605918217) (lf 22542605918217)) (node (lf 15906463885) (lf 6494001586253917896712) (lf 15906463885) (lf 15906463885)) (lf 13429788193594314408036)) (node (node (lf 7379454317793767399558) (lf 138551552344092) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 130303739076749) (lf 105563719991326) (lf 130303739076749) (lf 130303739076749)) (node (lf 64327403610133) (lf 96766955749396) (lf 64327403610133) (lf 64327403610133)) (lf 7852679219)) (node (node (lf 114908697059469) (lf 837753103238774800) (lf 114908697059469) (lf 114908697059469)) (node (lf 1098981675118133396) (lf 1144024268058640428) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 1728667) (lf 855787295105073200) (lf 1728667) (lf 1728667)) (lf 16846250171)) (node (node (lf 12550627467) (lf 109961767223326) (lf 12550627467) (lf 12550627467)) (node (lf 21475369022) (lf 7822347334334842257472) (lf 21475369022) (lf 21475369022)) (lf 7852564517) (lf 3162407))) (node (node (node (lf 2483200005) (lf 3424633) (lf 2483200005) (lf 2483200005)) (node (lf 128104984289447) (lf 12482723868) (lf 128104984289447) (lf 128104984289447)) (node (lf 1695823) (lf 7674485122781442850828) (lf 1695823) (lf 1695823)) (lf 15906676909)) (node (node (lf 15944059559947) (lf 1008913530458210348) (lf 15944059559947) (lf 15944059559947)) (node (lf 62126769446953) (lf 1080973872335814686) (lf 62126769446953) (lf 62126769446953)) (node (lf 581655) (lf 103366039699506) (lf 581655) (lf 581655)) (lf 139104664576213)) (node (node (lf 114910844690577) (lf 9150296708473952649232) (lf 114910844690577) (lf 114910844690577)) (node (lf 11585104751532957909018) (lf 138550948364346) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16980353237) (lf 8781713125362212110384) (lf 16980353237) (lf 16980353237)) (lf 14093884496544902398014)) (node (node (lf 8191075032088930599054) (lf 954857689203769388) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1663171) (lf 1135039060915486832) (lf 1663171) (lf 1663171)) (lf 16040927463) (lf 3162419))) (node (node (node (lf 2617368583) (lf 3506559) (lf 2617368583) (lf 2617368583)) (node (lf 10994736873683535806474) (lf 927847081589604380) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 62128917192783) (lf 936852085981970444) (lf 62128917192783) (lf 62128917192783)) (lf 1144046262788341966)) (node (node (lf 774698310208405636) (lf 17047249022) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 132504104607913) (lf 9371783751342576058408) (lf 132504104607913) (lf 132504104607913)) (node (lf 2023575) (lf 6494001601647080685604) (lf 2023575) (lf 2023575)) (lf 1040503)) (node (node (lf 117108257235077) (lf 136349106503696) (lf 117108257235077) (lf 117108257235077)) (node (lf 106115557187757) (lf 136353267253326) (lf 106115557187757) (lf 106115557187757)) (node (lf 1013431976714764496) (lf 15839232108) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3211529)) (node (node (lf 1008894837821472912) (lf 1008908581313708090) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 15503794375) (lf 122608164306980) (lf 15503794375) (lf 15503794375)) (lf 132506789404841) (lf 3195205))) (node (node (node (lf 1188972292932182022) (lf 1597592) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 59926672416805) (lf 1144037459110920220) (lf 59926672416805) (lf 59926672416805)) (node (lf 16174948553) (lf 7674638246268285353998) (lf 16174948553) (lf 16174948553)) (lf 132507192107241)) (node (node (lf 1187857) (lf 1144019869408149568) (lf 1187857) (lf 1187857)) (node (lf 1548467) (lf 13423181868) (lf 1548467) (lf 1548467)) (node (lf 761931) (lf 846773498109362214) (lf 761931) (lf 761931)) (lf 16712016089)) (node (node (lf 10805780629) (lf 92369177608220) (lf 10805780629) (lf 10805780629)) (node (lf 69823350956063) (lf 900825491073138746) (lf 69823350956063) (lf 69823350956063)) (lf 1892547) (lf 3227925)) (node (node (lf 10773348921001831055364) (lf 138551888117884) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 128107668906121) (lf 15839518828) (lf 128107668906121) (lf 128107668906121)) (lf 7449976939) (lf 3375457)))) (node (node (node (node (lf 1597575) (lf 3342701) (lf 1597575) (lf 1597575)) (node (lf 57727112241161) (lf 954849988058529820) (lf 57727112241161) (lf 57727112241161)) (node (lf 15906611409) (lf 846773496096096264) (lf 15906611409) (lf 15906611409)) (lf 139104396091627)) (node (node (lf 2885787659) (lf 109964250300446) (lf 2885787659) (lf 2885787659)) (node (lf 8707655931444491223180) (lf 131951999451166) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 134704738771141) (lf 1062939682751217700) (lf 134704738771141) (lf 134704738771141)) (lf 16846315699)) (node (node (lf 97317584773263) (lf 1116976280136253456) (lf 97317584773263) (lf 97317584773263)) (node (lf 1581225) (lf 9371900847131911159852) (lf 1581225) (lf 1581225)) (node (lf 9224371956932425629850) (lf 1062952877964492848) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 1711436586065756252)) (node (node (lf 1279072873654468620) (lf 1134993977717522462) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 12953575613) (lf 8265096213702441074752) (lf 12953575613) (lf 12953575613)) (lf 15638241477) (lf 3326247))) (node (node (node (lf 10000343173) (lf 3187075) (lf 10000343173) (lf 10000343173)) (node (lf 11879653541) (lf 14227767324) (lf 11879653541) (lf 11879653541)) (node (lf 100949364644900102929465358) (lf 855771899526365196) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 69826572574799)) (node (node (lf 9887580933094851559428) (lf 12886237248) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11216124835161333661736) (lf 9372062969021915398174) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1827033) (lf 127555966599272) (lf 1827033) (lf 1827033)) (lf 139104933028053)) (node (node (lf 7674638256168252850316) (lf 900812294114836496) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 138001394393259) (lf 116561118134336) (lf 138001394393259) (lf 138001394393259)) (node (lf 1040479) (lf 12617924658) (lf 1040479) (lf 1040479)) (lf 140204578824383)) (node (node (lf 8191210140077751713934) (lf 12483493946) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 14295834821) (lf 9372081028500401651824) (lf 14295834821) (lf 14295834821)) (lf 16577847527) (lf 3506487))) (node (node (node (lf 13355786375) (lf 107212585435152) (lf 13355786375) (lf 13355786375)) (node (lf 1053944578930204834) (lf 1135012667535654940) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1513271052884099088) (lf 1098981672567603212) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 62129856946257)) (node (node (lf 87420906365067) (lf 1116994973108994106) (lf 87420906365067) (lf 87420906365067)) (node (lf 1080969475564863656) (lf 8265006128515753967656) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 8120901717) (lf 846773497975144484) (lf 8120901717) (lf 8120901717)) (lf 17114783987)) (node (node (lf 1237015) (lf 8265006115321614434320) (lf 1237015) (lf 1237015)) (node (lf 139100906021037) (lf 138552693194836) (lf 139100906021037) (lf 139100906021037)) (node (lf 1013431976446263456) (lf 8707908152260916215888) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3178765)) (node (node (lf 1008911880453030032) (lf 1144016570135068730) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 15503777927) (lf 14966636582) (lf 15503777927) (lf 15503777927)) (lf 132506789388489) (lf 3342661))) (node (node (node (lf 110510650499207) (lf 123158389784672) (lf 110510650499207) (lf 110510650499207)) (node (lf 103915728511147) (lf 1144050653250650140) (lf 103915728511147) (lf 103915728511147)) (node (lf 16174948497) (lf 1062952875682791438) (lf 16174948497) (lf 16174948497)) (lf 132507192074417)) (node (node (lf 26939175854089) (lf 1080980471888609364) (lf 26939175854089) (lf 26939175854089)) (node (lf 16443220147) (lf 136350985551916) (lf 16443220147) (lf 16443220147)) (node (lf 614427) (lf 1044938478783889446) (lf 614427) (lf 614427)) (lf 8389615731)) (node (node (lf 14563942553) (lf 105563317338140) (lf 14563942553) (lf 14563942553)) (node (lf 8523341855) (lf 9371810782835944980538) (lf 8523341855) (lf 8523341855)) (lf 1925283) (lf 3490077)) (node (node (lf 15369314469) (lf 1008922874964869204) (lf 15369314469) (lf 15369314469)) (node (lf 8560262138234951729288) (lf 846753704886501384) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16040960235) (lf 3490145))))) (node (node (node (node (node (lf 90117) (lf 3309923) (lf 90117) (lf 90117)) (node (lf 92370185240710) (lf 1135030261601239136) (lf 92370185240710) (lf 92370185240710)) (node (lf 1925323) (lf 103364831543304) (lf 1925323) (lf 1925323)) (lf 16040943819)) (node (node (lf 92919001391241) (lf 1335324) (lf 92919001391241) (lf 92919001391241)) (node (lf 130303739125925) (lf 94568603549726) (lf 130303739125925) (lf 130303739125925)) (node (lf 8855446076609906933904) (lf 129751902421006) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 132506789224625)) (node (node (lf 44533509398541) (lf 1135030264486920288) (lf 44533509398541) (lf 44533509398541)) (node (lf 2007229) (lf 8264979109117012951084) (lf 2007229) (lf 2007229)) (node (lf 1810635) (lf 882808892466692138) (lf 1810635) (lf 1810635)) (lf 16980599027)) (node (node (lf 3959660571) (lf 138548666662940) (lf 3959660571) (lf 3959660571)) (node (lf 105565935583390) (lf 927851487286640704) (lf 105565935583390) (lf 105565935583390)) (lf 7315726437) (lf 3490079))) (node (node (node (lf 7158066364012550996100) (lf 3457393) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10920940892388331913224) (lf 1144006672784883740) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 15906611341) (lf 1044938476770623496) (lf 15906611341) (lf 15906611341)) (lf 139104396091621)) (node (node (lf 13624254603) (lf 837761900606865448) (lf 13624254603) (lf 13624254603)) (node (lf 35737416605737) (lf 900822190659158046) (lf 35737416605737) (lf 35737416605737)) (node (lf 9002984002601856041108) (lf 1062942981286101034) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 68727597867109)) (node (node (lf 114908697043081) (lf 9663905808) (lf 114908697043081) (lf 114908697043081)) (node (lf 2039961) (lf 9372026947921477763116) (lf 2039961) (lf 2039961)) (node (lf 8389369941) (lf 8560226095687728234544) (lf 8389369941) (lf 8389369941)) (lf 1139548161054703804)) (node (node (lf 10551960982613777399822) (lf 1008898685709058088) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953559201) (lf 9298167925027583557696) (lf 12953559201) (lf 12953559201)) (lf 16443547845) (lf 3309867))) (node (node (node (lf 13221601413) (lf 3441021) (lf 13221601413) (lf 13221601413)) (node (lf 128104447385737) (lf 17046683676) (lf 128104447385737) (lf 128104447385737)) (node (lf 131405532684431) (lf 846767998806310924) (lf 131405532684431) (lf 131405532684431)) (lf 132507192090831)) (node (node (lf 95117487743115) (lf 15033720928) (lf 95117487743115) (lf 95117487743115)) (node (lf 106114751766697) (lf 116559507521576) (lf 106114751766697) (lf 106114751766697)) (node (lf 2023635) (lf 12751994942) (lf 2023635) (lf 2023635)) (lf 16980549845)) (node (node (lf 7748434236364146507923) (lf 9150359758868735950864) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7010609527555859234970) (lf 139650862661696) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1826975) (lf 1062963873886077008) (lf 1826975) (lf 1826975)) (lf 1148553160883421374)) (node (node (lf 123705863954577) (lf 15033630816) (lf 123705863954577) (lf 123705863954577)) (node (lf 15369674949) (lf 14966489108) (lf 15369674949) (lf 15369674949)) (lf 9076870068535266164902) (lf 3408193))) (node (node (node (lf 13356032135) (lf 1008913528579162128) (lf 13356032135) (lf 13356032135)) (node (lf 26941055131685) (lf 138551887888412) (lf 26941055131685) (lf 26941055131685)) (node (lf 123709085573321) (lf 103364831592462) (lf 123709085573321) (lf 123709085573321)) (lf 62129722695761)) (node (node (lf 113810124955787) (lf 1080969471201927232) (lf 113810124955787) (lf 113810124955787)) (node (lf 1466419) (lf 1008916278968844328) (lf 1466419) (lf 1466419)) (node (lf 14564368537) (lf 1044938478649671716) (lf 14564368537) (lf 14564368537)) (lf 1693419988264583272)) (node (node (lf 10671546515) (lf 927851484065415184) (lf 10671546515) (lf 10671546515)) (node (lf 1135012671898730668) (lf 139653010145376) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 1892581) (lf 130855843250256) (lf 1892581) (lf 1892581)) (lf 3162383)) (node (node (lf 1351843) (lf 1116998270905679936) (lf 1351843) (lf 1351843)) (node (lf 114912455598217) (lf 116011228954686) (lf 114912455598217) (lf 114912455598217)) (lf 136904835670185) (lf 3293521)))) (node (node (node (node (lf 1138821) (lf 3228009) (lf 1138821) (lf 1138821)) (node (lf 126455045701766) (lf 1144046256949018736) (lf 126455045701766) (lf 126455045701766)) (node (lf 14027415749) (lf 846766899026231304) (lf 14027415749) (lf 14027415749)) (lf 9224444023324234301610)) (node (node (lf 6198790635083801870468) (lf 123158389325852) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 130304007577765) (lf 9150359766565317345310) (lf 130304007577765) (lf 130304007577765)) (node (lf 1990867) (lf 10738630676) (lf 1990867) (lf 1990867)) (lf 1085498367919390896)) (node (node (lf 79724190736521) (lf 1144052856904466556) (lf 79724190736521) (lf 79724190736521)) (node (lf 12684927125) (lf 1008916279237279788) (lf 12684927125) (lf 12684927125)) (node (lf 1826971) (lf 1098981674580869162) (lf 1826971) (lf 1826971)) (lf 17114816747)) (node (node (lf 10671579275) (lf 10604445726) (lf 10671579275) (lf 10671579275)) (node (lf 1581121) (lf 1117002671636545600) (lf 1581121) (lf 1581121)) (lf 7315693637) (lf 3227941))) (node (node (node (lf 1409392645) (lf 3252619) (lf 1409392645) (lf 1409392645)) (node (lf 128104447402149) (lf 1080958476085461020) (lf 128104447402149) (lf 128104447402149)) (node (lf 1062970472298791052) (lf 130851011411976) (lf 1062970472298791052) (lf 1062970472298791052)) (lf 139104396091565)) (node (node (lf 13624500363) (lf 1080956277062393896) (lf 13624500363) (lf 13624500363)) (node (lf 62126769446957) (lf 9150449838557864919070) (lf 62126769446957) (lf 62126769446957)) (node (lf 729111) (lf 1044931881311469616) (lf 729111) (lf 729111)) (lf 13724936103172250566740)) (node (node (lf 97317584773257) (lf 6346391609265000529936) (lf 97317584773257) (lf 97317584773257)) (node (lf 136352328122520) (lf 123157785346106) (lf 136352328122520) (lf 136352328122520)) (node (lf 1843421) (lf 8707908134668730171440) (lf 1843421) (lf 1843421)) (lf 1139544861982818492)) (node (node (lf 105014166282395) (lf 11543969836) (lf 105014166282395) (lf 105014166282395)) (node (lf 614467) (lf 9372026958916594040896) (lf 614467) (lf 614467)) (lf 7449944167) (lf 3244337))) (node (node (node (lf 1105927) (lf 3383707) (lf 1105927) (lf 1105927)) (node (lf 15637749897) (lf 1080966172666970140) (lf 15637749897) (lf 15637749897)) (node (lf 8781650092566125265038) (lf 7674638245168773726220) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1144046262788374758)) (node (node (lf 9731940485) (lf 16644595832) (lf 9731940485) (lf 9731940485)) (node (lf 132504104607917) (lf 138549740404776) (lf 132504104607917) (lf 132504104607917)) (node (lf 1826967) (lf 15839002732) (lf 1826967) (lf 1826967)) (lf 8523817079)) (node (node (lf 117108257235091) (lf 116557896908816) (lf 117108257235091) (lf 117108257235091)) (node (lf 9224218816401005428890) (lf 16913072252) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1585320401457348688) (lf 1071984267280367720) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3252619)) (node (node (lf 123708011454617) (lf 17046896766) (lf 123708011454617) (lf 123708011454617)) (node (lf 1630279) (lf 127558315409512) (lf 1630279) (lf 1630279)) (lf 13282160193960349040680) (lf 3522881))) (node (node (node (lf 1188959098322862084) (lf 89620802109470) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 59926403964965) (lf 1008922871206674460) (lf 59926403964965) (lf 59926403964965)) (node (lf 123709085573265) (lf 91268994875406) (lf 123709085573265) (lf 123709085573265)) (lf 111225344864161882050265136)) (node (node (lf 927828394321764490) (lf 1116999922857476160) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 16308920467) (lf 9298239969427482083368) (lf 16308920467) (lf 16308920467)) (node (lf 16711885001) (lf 130852890460196) (lf 16711885001) (lf 16711885001)) (lf 16712130793)) (node (node (lf 88520954929289) (lf 9150666003643397701648) (lf 88520954929289) (lf 88520954929289)) (node (lf 69823350956091) (lf 138555109113976) (lf 69823350956091) (lf 69823350956091)) (lf 1876131) (lf 3375377)) (node (node (lf 1351717) (lf 123158725328992) (lf 1351717) (lf 1351717)) (node (lf 128107668971721) (lf 14966833214) (lf 128107668971721) (lf 128107668971721)) (lf 9150634525732254580904) (lf 3359067)))) (node (node (node (node (lf 1138823) (lf 3195245) (lf 1138823) (lf 1138823)) (node (lf 57727112241189) (lf 837756396002066460) (lf 57727112241189) (lf 57727112241189)) (node (lf 14832771269) (lf 846767998537875464) (lf 14832771269) (lf 14832771269)) (lf 13429734148749317144620)) (node (node (lf 7379454317793767399556) (lf 139651063988252) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 130304812884109) (lf 13423067166) (lf 130304812884109) (lf 130304812884109)) (node (lf 64327135043605) (lf 12617678868) (lf 64327135043605) (lf 64327135043605)) (lf 16577896691)) (node (node (lf 88520417992841) (lf 109961364504592) (lf 88520417992841) (lf 88520417992841)) (node (lf 4228276263) (lf 9150512896649229615148) (lf 4228276263) (lf 4228276263)) (node (lf 2056395) (lf 882808892869345328) (lf 2056395) (lf 2056395)) (lf 9372081034555501134010)) (node (node (lf 1279038238836817932) (lf 1008893188150919198) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 175926223028272) (lf 8265069192104676802624) (lf 175926223028272) (lf 175926223028272)) (lf 6778560549) (lf 3211559))) (node (node (node (lf 4630683653) (lf 3449251) (lf 4630683653) (lf 4630683653)) (node (lf 11342766217) (lf 12885426204) (lf 11342766217) (lf 11342766217)) (node (lf 61028331806735) (lf 846758103201513484) (lf 61028331806735) (lf 61028331806735)) (lf 16980484269)) (node (node (lf 15944059559941) (lf 1116999921515298860) (lf 15944059559941) (lf 15944059559941)) (node (lf 62125695639569) (lf 1117002669354844190) (lf 62125695639569) (lf 62125695639569)) (node (lf 974871) (lf 855781796473192498) (lf 974871) (lf 974871)) (lf 16980549875)) (node (node (lf 6493974569610265067656) (lf 9297870661063897497616) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 11585104751532957843482) (lf 139650460008506) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 2072797) (lf 129754184122416) (lf 2072797) (lf 2072797)) (lf 14093884496544365527102)) (node (node (lf 8191210140627843104918) (lf 1008900884732313644) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1613893) (lf 1144046260170244208) (lf 1613893) (lf 1613893)) (lf 16577798375) (lf 3195187))) (node (node (node (lf 9597689991) (lf 3539327) (lf 9597689991) (lf 9597689991)) (node (lf 102815948431499) (lf 954868679756480540) (lf 102815948431499) (lf 102815948431499)) (node (lf 53331750412305) (lf 1044938477039058956) (lf 53331750412305) (lf 53331750412305)) (lf 1144045712696983758)) (node (node (lf 1171471) (lf 864793393975787578) (lf 1171471) (lf 1171471)) (node (lf 132503030800529) (lf 900825489865179176) (lf 132503030800529) (lf 132503030800529)) (node (lf 9076798002143725928598) (lf 846768000416923684) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 16712130803)) (node (node (lf 14295441557) (lf 138548129792016) (lf 14295441557) (lf 14295441557)) (node (lf 139101174472891) (lf 123159530176596) (lf 139101174472891) (lf 139101174472891)) (node (lf 8302034753247350751392) (lf 15973449838) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3227913)) (node (node (lf 1008911880453079192) (lf 1080966175351767098) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 13490512007) (lf 1004407181514620964) (lf 13490512007) (lf 13490512007)) (lf 136904835915977) (lf 3227973))) (node (node (node (lf 1188972292932182020) (lf 107214867202106) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 59926672416781) (lf 1117024657037197340) (lf 59926672416781) (lf 59926672416781)) (node (lf 14027399313) (lf 855787292823371790) (lf 14027399313) (lf 14027399313)) (lf 132507192107217)) (node (node (lf 9346855575561) (lf 1144021520621748288) (lf 9346855575561) (lf 9346855575561)) (node (lf 1466533) (lf 113261241024556) (lf 1466533) (lf 1466533)) (node (lf 1007709) (lf 8560081975002093977638) (lf 1007709) (lf 1007709)) (lf 1121531563521933528)) (node (node (lf 10268876937) (lf 94568200896540) (lf 10268876937) (lf 10268876937)) (node (lf 4228341791) (lf 7822284280641524072506) (lf 4228341791) (lf 4228341791)) (lf 1892515) (lf 3326229)) (node (node (lf 10773348923200854310916) (lf 139651399745662) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8560262142083443769540) (lf 16376389748) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 7315742795) (lf 3408225)))) (node (node (node (node (lf 1204363) (lf 3162479) (lf 1204363) (lf 1204363)) (node (lf 26940786647049) (lf 1144001175226662940) (lf 26940786647049) (lf 26940786647049)) (node (lf 15906513037) (lf 8560081958509419560968) (lf 15906513037) (lf 15906513037)) (lf 16175177963)) (node (node (lf 2885804043) (lf 954870333990141982) (lf 2885804043) (lf 2885804043)) (node (lf 8707709976289488486540) (lf 136350046027806) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 119311307415701) (lf 11007164452) (lf 119311307415701) (lf 119311307415701)) (lf 9224480056519836713138)) (node (node (lf 114909770817679) (lf 1134990678645768208) (lf 114909770817679) (lf 114909770817679)) (node (lf 1581209) (lf 8855446056262632734764) (lf 1581209) (lf 1581209)) (node (lf 1810525) (lf 1098981674983522352) (lf 1810525) (lf 1810525)) (lf 1711436586065690716)) (node (node (lf 1279072873654419468) (lf 1144001176972279838) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 12953575601) (lf 8855392024062220468288) (lf 12953575601) (lf 12953575601)) (lf 15638241445) (lf 3522857))) (node (node (node (lf 11074084997) (lf 3219847) (lf 11074084997) (lf 11074084997)) (node (lf 97318121808009) (lf 15033171996) (lf 97318121808009) (lf 97318121808009)) (node (lf 100949364644900102929432590) (lf 1062937482385784844) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 69826438291535)) (node (node (lf 9887652990688889487364) (lf 13087801408) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11216124826914660876304) (lf 94569274638376) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1777863) (lf 129754989854828) (lf 1777863) (lf 1777863)) (lf 16980582645)) (node (node (lf 7674638256168252850312) (lf 8855193839290336739344) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 105015911276715) (lf 123158187999296) (lf 105015911276715) (lf 105015911276715)) (node (lf 778271) (lf 12752224318) (lf 778271) (lf 778271)) (lf 140204310388927)) (node (node (lf 88521357598865) (lf 12886147136) (lf 88521357598865) (lf 88521357598865)) (node (lf 15369576645) (lf 14161084424) (lf 15369576645) (lf 15369576645)) (lf 16040911047) (lf 3359035))) (node (node (node (lf 10134610055) (lf 107212047613968) (lf 10134610055) (lf 10134610055)) (node (lf 1053936882281627786) (lf 1144019866924613660) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 14027448521) (lf 12617613324) (lf 14027448521) (lf 14027448521)) (lf 62129856946225)) (node (node (lf 113809185431691) (lf 109964049014848) (lf 113809185431691) (lf 113809185431691)) (node (lf 1080961228892078224) (lf 8855301938875533361192) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 8120967257) (lf 8560081973902582349860) (lf 8120967257) (lf 8120967257)) (lf 17114783975)) (node (node (lf 253975) (lf 8855301925681393827856) (lf 253975) (lf 253975)) (node (lf 12953559213) (lf 139652204838996) (lf 12953559213) (lf 12953559213)) (node (lf 843877) (lf 8781695128555888640080) (lf 843877) (lf 843877)) (lf 3195149)) (node (node (lf 303139) (lf 109964048924736) (lf 303139) (lf 303139)) (node (lf 128106595147973) (lf 14161412144) (lf 128106595147973) (lf 128106595147973)) (lf 132506789388457) (lf 3162443))) (node (node (node (lf 110511187370119) (lf 136352529318008) (lf 110511187370119) (lf 110511187370119)) (node (lf 97318390292621) (lf 92369580261406) (lf 97318390292621) (lf 97318390292621)) (node (lf 132506252353737) (lf 1098981672701820942) (lf 132506252353737) (lf 132506252353737)) (lf 132507191877809)) (node (node (lf 44531361898505) (lf 1117009268907638868) (lf 44531361898505) (lf 44531361898505)) (node (lf 12013838485) (lf 138550008840236) (lf 12013838485) (lf 12013838485)) (node (lf 1007643) (lf 12617826342) (lf 1007643) (lf 1007643)) (lf 8389615723)) (node (node (lf 14563877001) (lf 13423018012) (lf 14563877001) (lf 14563877001)) (node (lf 106115691405471) (lf 9150512904345811009594) (lf 106115691405471) (lf 106115691405471)) (lf 1990851) (lf 3522845)) (node (node (lf 11611185285) (lf 1080980469002928212) (lf 11611185285) (lf 11611185285)) (node (lf 8560262142083443769480) (lf 7231754255613330292744) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 16846266603) (lf 3514795))))) (node (node (node (node (node (lf 90119) (lf 3342691) (lf 90119) (lf 90119)) (node (lf 126455112851618) (lf 1144037460855996512) (lf 126455112851618) (lf 126455112851618)) (node (lf 1663115) (lf 10738532360) (lf 1663115) (lf 1663115)) (lf 16040943787)) (node (node (lf 110511187435657) (lf 1597468) (lf 110511187435657) (lf 110511187435657)) (node (lf 103915460059277) (lf 7084324430306089467934) (lf 103915460059277) (lf 103915460059277)) (node (lf 696403) (lf 130851414065166) (lf 696403) (lf 696403)) (lf 1085498367919587536)) (node (node (lf 44533509398537) (lf 1117024659922944112) (lf 44533509398537) (lf 44533509398537)) (node (lf 1351829) (lf 8855274919476792344620) (lf 1351829) (lf 1351829)) (node (lf 2056413) (lf 936852087995236394) (lf 2056413) (lf 2056413)) (lf 16980599019)) (node (node (lf 2080595987) (lf 139648178307100) (lf 2080595987) (lf 2080595987)) (node (lf 139650863194298) (lf 954873085050912832) (lf 139650863194298) (lf 139650863194298)) (lf 7047258181) (lf 3522847))) (node (node (node (lf 872488965) (lf 3482023) (lf 872488965) (lf 872488965)) (node (lf 97318121824421) (lf 11543085084) (lf 97318121824421) (lf 97318121824421)) (node (lf 1062970472298791108) (lf 12617580552) (lf 1062970472298791108) (lf 1062970472298791108)) (lf 16175177957)) (node (node (lf 11476787339) (lf 878307491728326696) (lf 11476787339) (lf 11476787339)) (node (lf 26941055115281) (lf 9150422816960100646942) (lf 26941055115281) (lf 26941055115281)) (node (lf 9003002017000365523092) (lf 11409817642) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 68727597867093)) (node (node (lf 97317584773261) (lf 864770297587531792) (lf 97317584773261) (lf 97317584773261)) (node (lf 12953395353) (lf 9372062976718496792620) (lf 12953395353) (lf 12953395353)) (node (lf 6241820701) (lf 8707800048277673082928) (lf 6241820701) (lf 6241820701)) (lf 1139548161054572732)) (node (node (lf 10551960982613777367054) (lf 1116985076766146600) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12953460897) (lf 9371954901322555981888) (lf 12953460897) (lf 12953460897)) (lf 16443547813) (lf 3326251))) (node (node (node (lf 11074183301) (lf 3506557) (lf 11074183301) (lf 11074183301)) (node (lf 11879653513) (lf 864793387331960860) (lf 11879653513) (lf 11879653513)) (node (lf 8781650092566125297862) (lf 91268860657676) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 140203907735783)) (node (node (lf 9731940491) (lf 15033983072) (lf 9731940491) (lf 9731940491)) (node (lf 97318390276241) (lf 123156577386536) (lf 97318390276241) (lf 97318390276241)) (node (lf 1728663) (lf 13959954512) (lf 1728663) (lf 1728663)) (lf 16443547861)) (node (node (lf 1220629) (lf 9371720687753653223440) (lf 1220629) (lf 1220629)) (node (lf 9224227824150620029098) (lf 14228717652) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1843297) (lf 1071971073140834384) (lf 1843297) (lf 1843297)) (lf 9408965512754617893054)) (node (node (lf 123708011454623) (lf 16107372656) (lf 123708011454623) (lf 123708011454623)) (node (lf 14295801989) (lf 122606553661476) (lf 14295801989) (lf 14295801989)) (lf 1908841) (lf 3440961))) (node (node (node (lf 7305658333200028598407) (lf 1116999919636250640) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 26941055131661) (lf 954876376337989660) (lf 26941055131661) (lf 26941055131661)) (node (lf 132505178595529) (lf 846766899428884494) (lf 132505178595529) (lf 132505178595529)) (lf 62129722695729)) (node (node (lf 113810124955783) (lf 1116998268757737507) (lf 113810124955783) (lf 113810124955783)) (node (lf 11289920815357025861650) (lf 1080973873006903336) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 15101272265) (lf 1062952877159186468) (lf 15101272265) (lf 15101272265)) (lf 1693419988264583256)) (node (node (lf 10671546503) (lf 1117002668415320080) (lf 10671546503) (lf 10671546503)) (node (lf 1564735) (lf 136355548954736) (lf 1564735) (lf 1564735)) (node (lf 1925349) (lf 8781713156148537688168) (lf 1925349) (lf 1925349)) (lf 3244303)) (node (node (lf 1368227) (lf 1135012669415194688) (lf 1368227) (lf 1368227)) (node (lf 128107668906181) (lf 1728700) (lf 128107668906181) (lf 128107668906181)) (lf 9150666052579048063176) (lf 3342673)))) (node (node (node (node (lf 1204357) (lf 3309929) (lf 1204357) (lf 1204357)) (node (lf 1384489) (lf 1135043455740772472) (lf 1384489) (lf 1384489)) (node (lf 15906463941) (lf 7231862342004387381256) (lf 15906463941) (lf 15906463941)) (lf 1941613)) (node (node (lf 7379454313395251101828) (lf 131954482479132) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 130304812916909) (lf 9371720695450234617886) (lf 130304812916909) (lf 130304812916909)) (node (lf 1728659) (lf 846770198366470164) (lf 1728659) (lf 1728659)) (lf 1085498367650955440)) (node (node (lf 88520417992845) (lf 711652313672171536) (lf 88520417992845) (lf 88520417992845)) (node (lf 16443220117) (lf 1080973873275338796) (lf 16443220117) (lf 16443220117)) (node (lf 1728715) (lf 12617859114) (lf 1728715) (lf 1728715)) (lf 17114816699)) (node (node (lf 12550660251) (lf 837756402310529054) (lf 12550660251) (lf 12550660251)) (node (lf 175926223028272) (lf 1135017070146060352) (lf 175926223028272) (lf 175926223028272)) (lf 7315693605) (lf 3309861))) (node (node (node (lf 2483134469) (lf 3375481) (lf 2483134469) (lf 2483134469)) (node (lf 11879653543) (lf 1116987273641295900) (lf 11879653543) (lf 11879653543)) (node (lf 1062970471896088716) (lf 6493893502061884063756) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 16175177901)) (node (node (lf 7453250302387237781643) (lf 109962706837548) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 62125695672337) (lf 9298023791147809767454) (lf 62125695672337) (lf 62125695672337)) (node (lf 778263) (lf 1071953479075741744) (lf 778263) (lf 778263)) (lf 139104933028083)) (node (node (lf 114909770817673) (lf 86871082516496) (lf 114909770817673) (lf 114909770817673)) (node (lf 1531963) (lf 131953878499386) (lf 1531963) (lf 1531963)) (node (lf 16980386013) (lf 8781695110963702595632) (lf 16980386013) (lf 16980386013)) (lf 2089087)) (node (node (lf 105014166282391) (lf 837764098891923500) (lf 105014166282391) (lf 105014166282391)) (node (lf 1614019) (lf 9298276011418640646208) (lf 1614019) (lf 1614019)) (lf 7047274535) (lf 3309873))) (node (node (node (lf 1006706695) (lf 3408255) (lf 1006706695) (lf 1006706695)) (node (lf 8560081976655523119240) (lf 1116994970222805020) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8781650092016033906830) (lf 96766418878476) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1080995317913796814)) (node (node (lf 11611021453) (lf 16912769148) (lf 11611021453) (lf 11611021453)) (node (lf 132503030833297) (lf 139649252048936) (lf 132503030833297) (lf 132503030833297)) (node (lf 2023623) (lf 15973220462) (lf 2023623) (lf 2023623)) (lf 991351)) (node (node (lf 14295408787) (lf 123154966773776) (lf 14295408787) (lf 14295408787)) (node (lf 9224227823600260169882) (lf 17047289982) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1585320401457315920) (lf 15570796648) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3350935)) (node (node (lf 123708011454609) (lf 864793393237590074) (lf 123708011454609) (lf 123708011454609)) (node (lf 6912860231) (lf 1826976) (lf 6912860231) (lf 6912860231)) (lf 136905372803303) (lf 3547567))) (node (node (node (lf 9740061023700435124228) (lf 107212988153886) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 59926403964941) (lf 1144030862041055260) (lf 59926403964941) (lf 59926403964941)) (node (lf 132505178595473) (lf 846770197963816974) (lf 132505178595473) (lf 132505178595473)) (lf 13577312605488510795824)) (node (node (lf 927828394321764486) (lf 1135012670153392192) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 133603213598867) (lf 102266124582956) (lf 133603213598867) (lf 133603213598867)) (node (lf 14564270233) (lf 846770199574429734) (lf 14564270233) (lf 14564270233)) (lf 16712114409)) (node (node (lf 10805780631) (lf 9298275985030361579536) (lf 10805780631) (lf 10805780631)) (node (lf 4362592287) (lf 139654620758136) (lf 4362592287) (lf 4362592287)) (lf 1925351) (lf 3408145)) (node (node (lf 10773096719422698307588) (lf 131954818351216) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 119311039013001) (lf 15570985064) (lf 119311039013001) (lf 119311039013001)) (lf 9150666052579047833768) (lf 3391835)))) (node (node (node (node (lf 1204359) (lf 3244397) (lf 1204359) (lf 1204359)) (node (lf 26940786663433) (lf 864777994168942620) (lf 26940786663433) (lf 26940786663433)) (node (lf 15906513093) (lf 8560036922513145774088) (lf 15906513093) (lf 15906513093)) (lf 13429788191944845590572)) (node (node (lf 1138699) (lf 10940039198) (lf 1138699) (lf 1138699)) (node (lf 6936768500368374268044) (lf 116558836432926) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 102762974726248130400632900) (lf 103365100175396) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16846348531)) (node (node (lf 97316511015049) (lf 1008889889079164944) (lf 97316511015049) (lf 97316511015049)) (node (lf 1396180759832051734) (lf 8855392013067104190508) (lf 1396180759832051734) (lf 1396180759832051734)) (node (lf 1663131) (lf 936852088397889584) (lf 1663131) (lf 1663131)) (lf 2072701)) (node (node (lf 10478164980977407000588) (lf 1080950782188978206) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 175926223028272) (lf 8855365002464456196160) (lf 175926223028272) (lf 175926223028272)) (lf 15906709733) (lf 3227943))) (node (node (node (lf 4630814725) (lf 3506553) (lf 4630814725) (lf 4630814725)) (node (lf 15637749927) (lf 1638428) (lf 15637749927) (lf 15637749927)) (node (lf 100949364644900102929465414) (lf 792721504743063564) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 9298240007368016167084)) (node (node (lf 24740957921293) (lf 12483584058) (lf 24740957921293) (lf 24740957921293)) (node (lf 62126769446929) (lf 9150666011339979096094) (lf 62126769446929) (lf 62126769446929)) (node (lf 103367511432038938879508502) (lf 104466222415934) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 16443662549)) (node (node (lf 7674566190327676371080) (lf 92368640737296) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 105016045559979) (lf 13423345728) (lf 105016045559979) (lf 105016045559979)) (node (lf 794719) (lf 130853695766576) (lf 794719) (lf 794719)) (lf 14093884494345342271550)) (node (node (lf 8191210140627843104910) (lf 1080958478770372652) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1459221259480481796) (lf 1135043458961997944) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 15638257863) (lf 3309875))) (node (node (node (lf 10134560903) (lf 139651063988259) (lf 10134560903) (lf 10134560903)) (node (lf 129205167038635) (lf 1080969471201902620) (lf 129205167038635) (lf 129205167038635)) (node (lf 62127843434513) (lf 1062952875548573708) (lf 62127843434513) (lf 62127843434513)) (lf 1974385)) (node (node (lf 43432789811215) (lf 1008913531397734458) (lf 43432789811215) (lf 43432789811215)) (node (lf 132504104607889) (lf 7600923341861002149928) (lf 132504104607889) (lf 132504104607889)) (node (lf 1777753) (lf 8560036937906308562980) (lf 1777753) (lf 1777753)) (lf 17114800375)) (node (node (lf 14295408773) (lf 139647641436176) (lf 14295408773) (lf 14295408773)) (node (lf 12685107373) (lf 131955623329876) (lf 12685107373) (lf 12685107373)) (node (lf 1013431976714764448) (lf 16376103028) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3293449)) (node (node (lf 1008911880453079184) (lf 1116994972370796602) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 15503843527) (lf 14161313828) (lf 15503843527) (lf 15503843527)) (lf 128108608430249) (lf 3260741))) (node (node (node (lf 84122371432583) (lf 107215269855296) (lf 84122371432583) (lf 84122371432583)) (node (lf 59926403915789) (lf 1144046255204073500) (lf 59926403915789) (lf 59926403915789)) (node (lf 16175079633) (lf 936852086116188174) (lf 16175079633) (lf 16175079633)) (lf 132507192107185)) (node (node (lf 26939175854093) (lf 131954818703472) (lf 26939175854093) (lf 26939175854093)) (node (lf 1466517) (lf 123156845821996) (lf 1466517) (lf 1466517)) (node (lf 761883) (lf 855787294433984550) (lf 761883) (lf 761883)) (lf 2056315)) (node (node (lf 10805780617) (lf 1245212) (lf 10805780617) (lf 10805780617)) (node (lf 8523341883) (lf 9150449853951027707962) (lf 8523341883) (lf 8523341883)) (lf 1990891) (lf 3375389)) (node (node (lf 11611218085) (lf 1117005967487074382) (lf 11611218085) (lf 11611218085)) (node (lf 7969930299079227113608) (lf 5239505895649074839560) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 7315742763) (lf 3440993)))) (node (node (node (node (lf 1335435) (lf 3244399) (lf 1335435) (lf 1335435)) (node (lf 57727649128485) (lf 11274616860) (lf 57727649128485) (lf 57727649128485)) (node (lf 15906611397) (lf 96766150443016) (lf 15906611397) (lf 15906611397)) (lf 132507057873069)) (node (node (lf 9597722763) (lf 1116982328389730334) (lf 9597722763) (lf 9597722763)) (node (lf 8707709974640019669132) (lf 138549069316126) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 9003002018649834406084) (lf 103365234393126) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 2007157)) (node (node (lf 114910844559503) (lf 1143997877900525584) (lf 114910844559503) (lf 114910844559503)) (node (lf 2040001) (lf 9150593961442522431532) (lf 2040001) (lf 2040001)) (node (lf 6510321749) (lf 12617908272) (lf 6510321749) (lf 6510321749)) (lf 1711436585663037532)) (node (node (lf 1302559) (lf 11275534376) (lf 1302559) (lf 1302559)) (node (lf 12953575585) (lf 9150539929242110165056) (lf 12953575585) (lf 12953575585)) (lf 16443613413) (lf 3162411))) (node (node (node (lf 13221568645) (lf 3375485) (lf 13221568645) (lf 13221568645)) (node (lf 128104984289445) (lf 16107044892) (lf 128104984289445) (lf 128104984289445)) (node (lf 100949364644899552838074382) (lf 10738565132) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 13503584177088541573222)) (node (node (lf 9887652997286160605194) (lf 1638595) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 11216124835161333661712) (lf 102265856147496) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 2023641) (lf 134153036365940) (lf 2023641) (lf 2023641)) (lf 16712114405)) (node (node (lf 7674638256168252833928) (lf 94567664025616) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 105015911211163) (lf 131954281152576) (lf 105015911211163) (lf 105015911211163)) (node (lf 1843423) (lf 1044942878306795588) (lf 1843423) (lf 1843423)) (lf 1148555360443678942)) (node (node (lf 106113677910169) (lf 1638552) (lf 106113677910169) (lf 106113677910169)) (node (lf 13490495621) (lf 14966390792) (lf 13490495621) (lf 13490495621)) (lf 16040911015) (lf 3391803))) (node (node (node (lf 11208351879) (lf 10939924496) (lf 11208351879) (lf 11208351879)) (node (lf 8633913990596238000266) (lf 113263120072732) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 15101206735) (lf 104463000387596) (lf 15101206735) (lf 15101206735)) (lf 62129856913489)) (node (node (lf 87420906365063) (lf 109964250579008) (lf 87420906365063) (lf 87420906365063)) (node (lf 1080969475564863632) (lf 9150449844055423057960) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 15101272277) (lf 96768029491236) (lf 15101272277) (lf 15101272277)) (lf 1144050661371822310)) (node (node (lf 10268893331) (lf 9150449830861283524624) (lf 10268893331) (lf 10268893331)) (node (lf 16980123837) (lf 131956428636256) (lf 16980123837) (lf 16980123837)) (node (lf 876645) (lf 127557308317776) (lf 876645) (lf 876645)) (lf 3244301)) (node (node (lf 319523) (lf 954868684320047168) (lf 319523) (lf 319523)) (node (lf 110514274869385) (lf 14966718512) (lf 110514274869385) (lf 110514274869385)) (lf 128108474212521) (lf 3244363))) (node (node (node (lf 84122371432581) (lf 138551552573564) (lf 84122371432581) (lf 84122371432581)) (node (lf 130304007577771) (lf 7084306415907579953182) (lf 130304007577771) (lf 130304007577771)) (node (lf 123709085524113) (lf 12617629710) (lf 123709085524113) (lf 123709085524113)) (lf 132507057856721)) (node (node (lf 44533509398543) (lf 1144030866671910996) (lf 44533509398543) (lf 44533509398543)) (node (lf 16443138213) (lf 139649520484396) (lf 16443138213) (lf 16443138213)) (node (lf 104576584825608356753915930) (lf 127554489745446) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 8389615675)) (node (node (lf 7969714099905612644488) (lf 123155503644700) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 140200686117051) (lf 8855446063959214129210) (lf 140200686117051) (lf 140200686117051)) (lf 1990819) (lf 3359007)) (node (node (lf 15369347237) (lf 1117009266021957716) (lf 15369347237) (lf 15369347237)) (node (lf 8560262142083443753096) (lf 6493893499862860808200) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 15906726091) (lf 3539297))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3178857) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035920284480454790) (lf 1117024659184746608) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15772278987) (lf 6125057697579801018376) (lf 15772278987) (lf 15772278987)) (lf 16846250155)) (node (node (lf 110512261177481) (lf 116559171977244) (lf 110512261177481) (lf 110512261177481)) (node (lf 130303739125901) (lf 900814494077648926) (lf 130303739125901) (lf 130303739125901)) (node (lf 1745107) (lf 103364831641620) (lf 1745107) (lf 1745107)) (lf 1085498367919587504)) (node (node (lf 10035389090457605750796) (lf 1117024662070427760) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 2007205) (lf 9150422824656682041388) (lf 2007205) (lf 2007205)) (node (lf 1810587) (lf 1044938479052324906) (lf 1810587) (lf 1810587)) (lf 16980598971)) (node (node (lf 3959676955) (lf 756691609017712670) (lf 3959676955) (lf 3959676955)) (node (lf 1144019871287689374) (lf 1008916280579457088) (lf 1144019871287689374) (lf 1144019871287689374)) (lf 7047258149) (lf 3178789))) (node (node (node (lf 2483101701) (lf 3539313) (lf 2483101701) (lf 2483101701)) (node (lf 11342766245) (lf 109962705862684) (lf 11342766245) (lf 11342766245)) (node (lf 990906280788394124) (lf 104462731952136) (lf 990906280788394124) (lf 990906280788394124)) (lf 132507057823917)) (node (node (lf 13624270987) (lf 109964250382376) (lf 13624270987) (lf 13624270987)) (node (lf 62125695672361) (lf 7822284265248361283614) (lf 62125695672361) (lf 62125695672361)) (node (lf 729171) (lf 103365905481776) (lf 729171) (lf 729171)) (lf 68727329300565)) (node (node (lf 114909770817677) (lf 1080943082922541072) (lf 114909770817677) (lf 114909770817677)) (node (lf 16711688361) (lf 105565599039546) (lf 16711688361) (lf 16711688361)) (node (lf 8389369885) (lf 8781587024572645507120) (lf 8389369885) (lf 8389369885)) (lf 1139548160517701820)) (node (node (lf 88521357615255) (lf 1134999475275661352) (lf 88521357615255) (lf 88521357615255)) (node (lf 869299194305052832) (lf 9150666030031676768320) (lf 869299194305052832) (lf 869299194305052832)) (lf 15369543845) (lf 3178801))) (node (node (node (lf 13221798021) (lf 3539325) (lf 13221798021) (lf 13221798021)) (node (lf 15637815465) (lf 927843783054671900) (lf 15637815465) (lf 15637815465)) (node (lf 8191291231262545068174) (lf 846770197829599244) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 132507192058063)) (node (node (lf 11610988683) (lf 16107724912) (lf 11610988683) (lf 11610988683)) (node (lf 132503030833321) (lf 131952670539816) (lf 132503030833321) (lf 132503030833321)) (node (lf 1827015) (lf 1071984265401319528) (lf 1827015) (lf 1827015)) (lf 9298276040563618513108)) (node (node (lf 1243039678052057092) (lf 102264245534736) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 9224227824150620029082) (lf 15034024032) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12986944728738600517712) (lf 13960183888) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3187075)) (node (node (lf 106113677861009) (lf 16644243576) (lf 106113677861009) (lf 106113677861009)) (node (lf 15369543813) (lf 122606687879206) (lf 15369543813) (lf 15369543813)) (lf 66528037642281) (lf 3473729))) (node (node (node (lf 1122313) (lf 1144021517400522768) (lf 1122313) (lf 1122313)) (node (lf 59926672416811) (lf 1008919572671741980) (lf 59926672416811) (lf 59926672416811)) (node (lf 114912858284177) (lf 90169483231246) (lf 114912858284177) (lf 114912858284177)) (lf 62129722499121)) (node (node (lf 711647915559436422) (lf 1116998271643877440) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 12550824083) (lf 1117002670025932840) (lf 12550824083) (lf 12550824083)) (node (lf 16711950553) (lf 12617809956) (lf 16711950553) (lf 16711950553)) (lf 1693419988264484952)) (node (node (lf 711652314142883974) (lf 1135017066924834832) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 4362592315) (lf 138554572243056) (lf 4362592315) (lf 4362592315)) (node (lf 1990885) (lf 130857453863016) (lf 1990885) (lf 1990885)) (lf 3293455)) (node (node (lf 1400995) (lf 1144019868669952064) (lf 1400995) (lf 1400995)) (node (lf 119310502109321) (lf 1827004) (lf 119310502109321) (lf 119310502109321)) (lf 9150666052579048063144) (lf 3391829)))) (node (node (node (node (lf 1335429) (lf 3342697) (lf 1335429) (lf 1335429)) (node (lf 26940786663461) (lf 1144050654995529848) (lf 26940786663461) (lf 26940786663461)) (node (lf 13624713357) (lf 8560027915313891016712) (lf 13624713357) (lf 13624713357)) (lf 68727060930605)) (node (node (lf 7379454317793297612932) (lf 136352529055772) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 130304007577741) (lf 102265185058846) (lf 130304007577741) (lf 130304007577741)) (node (lf 1744981) (lf 846773496901402644) (lf 1744981) (lf 1744981)) (lf 1085497268139327664)) (node (node (lf 97316511015053) (lf 10201726992) (lf 97316511015053) (lf 97316511015053)) (node (lf 16443023509) (lf 1117002670294368300) (lf 16443023509) (lf 16443023509)) (node (lf 2056403) (lf 130853293113386) (lf 2056403) (lf 2056403)) (lf 16846315707)) (node (node (lf 12550627475) (lf 864778000074801182) (lf 12550627475) (lf 12550627475)) (node (lf 175926223028272) (lf 1144024269400817728) (lf 175926223028272) (lf 175926223028272)) (lf 7852564549) (lf 3326245))) (node (node (node (lf 4630618117) (lf 3408249) (lf 4630618117) (lf 4630618117)) (node (lf 97318121824393) (lf 1144008871808172060) (lf 97318121824393) (lf 97318121824393)) (node (lf 1062970472298741900) (lf 846754804666581004) (lf 1062970472298741900) (lf 1062970472298741900)) (lf 16980484325)) (node (node (lf 1155085) (lf 109964250415148) (lf 1155085) (lf 1155085)) (node (lf 35737416572945) (lf 9371810767442782191646) (lf 35737416572945) (lf 35737416572945)) (node (lf 974919) (lf 11812470832) (lf 974919) (lf 974919)) (lf 16712114419)) (node (node (lf 114910844559497) (lf 7084261372214724771856) (lf 114910844559497) (lf 114910844559497)) (node (lf 34638576115755) (lf 136351925076026) (lf 34638576115755) (lf 34638576115755)) (node (lf 1810645) (lf 127555160834096) (lf 1810645) (lf 1810645)) (lf 14093884496544902529118)) (node (node (lf 105014166282383) (lf 109962706747436) (lf 105014166282383) (lf 105014166282383)) (node (lf 1630403) (lf 9372062987713613070400) (lf 1630403) (lf 1630403)) (lf 7449927719) (lf 3326257))) (node (node (node (lf 2617319431) (lf 3473791) (lf 2617319431) (lf 2617319431)) (node (lf 1400875) (lf 109964048203804) (lf 1400875) (lf 1400875)) (node (lf 1712209) (lf 882808890453426188) (lf 1712209) (lf 1712209)) (lf 1144046262788374734)) (node (node (lf 11610988677) (lf 16913031292) (lf 11610988677) (lf 11610988677)) (node (lf 106114751733905) (lf 8264979106917989695528) (lf 106114751733905) (lf 106114751733905)) (node (lf 1630359) (lf 16375873652) (lf 1630359) (lf 1630359)) (lf 8523800679)) (node (node (lf 10268876933) (lf 131951059927056) (lf 10268876933) (lf 10268876933)) (node (lf 12953559227) (lf 131955220676686) (lf 12953559227) (lf 12953559227)) (node (lf 123709622460577) (lf 1071986466303623276) (lf 123709622460577) (lf 123709622460577)) (lf 3178761)) (node (node (lf 864779649745617040) (lf 109963646271546) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 13893181639) (lf 116011094540324) (lf 13893181639) (lf 13893181639)) (lf 132506789404873) (lf 3178821))) (node (node (node (lf 1188972292462395396) (lf 1335448) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 26941055082509) (lf 1080987063388209180) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101206729) (lf 846773496498749454) (lf 15101206729) (lf 15101206729)) (lf 13577312605488242360368)) (node (node (lf 927828394254614662) (lf 1135014321366990912) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1089973376418857106) (lf 105564659515436) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 16711884953) (lf 93469628776486) (lf 16711884953) (lf 16711884953)) (lf 16712114393)) (node (node (lf 10268893321) (lf 86871619387420) (lf 10268893321) (lf 10268893321)) (node (lf 8523358271) (lf 139654889193596) (lf 8523358271) (lf 8523358271)) (lf 1990887) (lf 3522833)) (node (node (lf 88255274378863047984037892) (lf 136352864862328) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 128107132035209) (lf 15571083368) (lf 128107132035209) (lf 128107132035209)) (lf 9150666052578913616040) (lf 3318163)))) (node (node (node (node (lf 1335431) (lf 3309933) (lf 1335431) (lf 1335431)) (node (lf 57727649128487) (lf 109961766223900) (lf 57727649128487) (lf 57727649128487)) (node (lf 14027366541) (lf 846770197561163784) (lf 14027366541) (lf 14027366541)) (lf 13429788193594314358828)) (node (node (lf 1006739467) (lf 13087522846) (lf 1006739467) (lf 1006739467)) (node (lf 8707709976289488486564) (lf 123155906297886) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 102762974726248130400632852) (lf 855774099891798052) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16577880243)) (node (node (lf 114908697059465) (lf 1080947483117223952) (lf 114908697059465) (lf 114908697059465)) (node (lf 1396180759831953430) (lf 9150539918246993887276) (lf 1396180759831953430) (lf 1396180759831953430)) (node (lf 2056347) (lf 1044938479454978096) (lf 2056347) (lf 2056347)) (lf 1711436586065756268)) (node (node (lf 1279072873654468628) (lf 1116979579208007710) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 21475369008) (lf 9298086860234290741312) (lf 21475369008) (lf 21475369008)) (lf 16443580645) (lf 3309863))) (node (node (node (lf 9463472261) (lf 3539321) (lf 9463472261) (lf 9463472261)) (node (lf 128104447402121) (lf 13825064988) (lf 128104447402121) (lf 128104447402121)) (node (lf 100948774286038799349235726) (lf 103364831576076) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 1957999)) (node (node (lf 80999653353768227677749252) (lf 13087752250) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11215908654132547092496) (lf 9372026940224896368670) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1777875) (lf 107764757299268) (lf 1777875) (lf 1777875)) (lf 139104933028069)) (node (node (lf 7674638247921714299016) (lf 7084306408210998558736) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 103916399648939) (lf 113262583201856) (lf 103916399648939) (lf 103916399648939)) (node (lf 778319) (lf 134152230699056) (lf 778319) (lf 778319)) (lf 115457101795695841518534718)) (node (node (lf 8191210140627843072142) (lf 1116987275789402156) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 11953940565910645915652) (lf 9298276037806919712880) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 15638257831) (lf 3359031))) (node (node (node (lf 11208302727) (lf 89620399390736) (lf 11208302727) (lf 11208302727)) (node (lf 837764100167843978) (lf 1116998268757737500) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 62128917192721) (lf 1071960074803331084) (lf 62128917192721) (lf 62128917192721)) (lf 62129856946281)) (node (node (lf 9961593089371192508422) (lf 1080966176089964602) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 864788446778294416) (lf 7822284270745919422504) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 6510288981) (lf 846770199440212004) (lf 6510288981) (lf 6510288981)) (lf 16712130791)) (node (node (lf 954846693886673028) (lf 900825488254566416) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 16980091067) (lf 136353669906516) (lf 16980091067) (lf 16980091067)) (node (lf 1013431976714698912) (lf 130854635290686) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3326217)) (node (node (lf 8265006124671624741008) (lf 1135009370880311354) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 13893165191) (lf 14966620196) (lf 13893165191) (lf 13893165191)) (lf 136905372803301) (lf 3293509))) (node (node (node (lf 92918464454791) (lf 116561320018004) (lf 92918464454791) (lf 92918464454791)) (node (lf 97318390292645) (lf 1135043453861691420) (lf 97318390292645) (lf 97318390292645)) (node (lf 15101206673) (lf 1044938477173276686) (lf 15101206673) (lf 15101206673)) (lf 132507192074449)) (node (node (lf 44531361898509) (lf 1008922877850550356) (lf 44531361898509) (lf 44531361898509)) (node (lf 2007219) (lf 131952938975276) (lf 2007219) (lf 2007219)) (node (lf 1007691) (lf 882808892198256678) (lf 1007691) (lf 1007691)) (lf 8523849851)) (node (node (lf 119307817394313) (lf 102264782405660) (lf 119307817394313) (lf 119307817394313)) (node (lf 69823216705567) (lf 9298023806540972556346) (lf 69823216705567) (lf 69823216705567)) (lf 1925315) (lf 3391773)) (node (node (lf 11342749829) (lf 1135020365996589134) (lf 11342749829) (lf 11342749829)) (node (lf 8560226109437932765320) (lf 6493884492663606050824) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 7449960491) (lf 3473761)))) (node (node (node (node (lf 1597579) (lf 3285391) (lf 1597579) (lf 1597579)) (node (lf 57727112224777) (lf 864783491727163420) (lf 57727112224777) (lf 57727112224777)) (node (lf 14832672909) (lf 855787292420718600) (lf 14832672909) (lf 14832672909)) (lf 16980484331)) (node (node (lf 10403029131) (lf 1116999920575774750) (lf 10403029131) (lf 10403029131)) (node (lf 8707709976289488437388) (lf 139648580960286) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8117540287063797563540) (lf 11141382182) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 68727597867123)) (node (node (lf 88520417976457) (lf 711647907975233552) (lf 88520417976457) (lf 88520417976457)) (node (lf 1384601) (lf 9371954890327439704108) (lf 1384601) (lf 1384601)) (node (lf 8389402717) (lf 104465416306736) (lf 8389402717) (lf 8389402717)) (lf 139105067245805)) (node (node (lf 10551960965571011592206) (lf 837761899868667944) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 106115691323553) (lf 8855446067257749012544) (lf 106115691323553) (lf 106115691323553)) (lf 15906676933) (lf 3195179))) (node (node (node (lf 10000375941) (lf 3391869) (lf 10000375941) (lf 10000375941)) (node (lf 11342749833) (lf 16643981340) (lf 11342749833) (lf 11342749833)) (node (lf 131405666967695) (lf 846766899294666764) (lf 131405666967695) (lf 131405666967695)) (lf 13503521126143666995278)) (node (node (lf 9887652997285959254020) (lf 13826023502) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11216124835161333628944) (lf 105564391079976) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 1777815) (lf 1540256) (lf 1777815) (lf 1777815)) (lf 16712114389)) (node (node (lf 3422724115) (lf 7600833256674315042832) (lf 3422724115) (lf 3422724115)) (node (lf 138001528610987) (lf 136352327729216) (lf 138001528610987) (lf 138001528610987)) (node (lf 1827023) (lf 13154877508) (lf 1827023) (lf 1827023)) (lf 1148555360443547838)) (node (node (lf 123705863954585) (lf 13825671246) (lf 123705863954585) (lf 123705863954585)) (node (lf 125908377215173) (lf 14966423564) (lf 125908377215173) (lf 125908377215173)) (lf 16577781927) (lf 3350935))) (node (node (node (lf 13355835527) (lf 13087408144) (lf 13355835527) (lf 13355835527)) (node (lf 1053944578863022218) (lf 116561655005212) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 16174948559) (lf 114358605185036) (lf 16174948559) (lf 16174948559)) (lf 62129856913457)) (node (node (lf 113809185431687) (lf 954868685058244672) (lf 113809185431687) (lf 113809185431687)) (node (lf 1080969475564830864) (lf 9298023796645367906344) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 14564368585) (lf 882808892064038948) (lf 14564368585) (lf 14564368585)) (lf 2039929)) (node (node (lf 10671562903) (lf 9298023783451228373008) (lf 10671562903) (lf 10671562903)) (node (lf 139101174472877) (lf 136354475212896) (lf 139101174472877) (lf 139101174472877)) (node (lf 876647) (lf 8781713142954398154832) (lf 876647) (lf 876647)) (lf 3293453)) (node (node (lf 352291) (lf 1008911879848591424) (lf 352291) (lf 352291)) (node (lf 128106595147913) (lf 1004407182454145074) (lf 128106595147913) (lf 128106595147913)) (lf 136905372803273) (lf 3359055))) (node (node (node (lf 92918464454789) (lf 139651064201342) (lf 92918464454789) (lf 92918464454789)) (node (lf 103915460059301) (lf 900812295054360606) (lf 103915460059301) (lf 103915460059301)) (node (lf 132505178546321) (lf 104463134605326) (lf 132505178546321) (lf 132505178546321)) (lf 132507057856689)) (node (node (lf 26939175837705) (lf 1080987068958376032) (lf 26939175837705) (lf 26939175837705)) (node (lf 1548453) (lf 900822191598682156) (lf 1548453) (lf 1548453)) (node (lf 1827037) (lf 130853024677926) (lf 1827037) (lf 1827037)) (lf 8523833403)) (node (node (lf 1269787) (lf 131951596797980) (lf 1269787) (lf 1269787)) (node (lf 140200686117023) (lf 9372026955618059157562) (lf 140200686117023) (lf 140200686117023)) (lf 8929278100447367282850) (lf 3408159)) (node (node (lf 8412490009117514285188) (lf 1080987066072694880) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12175328513094792527882) (lf 846754804398145544) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 15906726059) (lf 3162467))))))
set_option maxRecDepth 524288 in
private def p28784 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13942a847cb8f9a1f2a771c84f0fc320943f04ee18c5211e42154edf8e021cfa705c6c31c153aee29d83791d753b7626d85210a913b6e29a86cd0dfe0dd476cc7311cde152276bc4810aad3b561b383909da7150c1c08d6e8943054c2504e3b9c760e4a768c0e11b093b3e24585189d9b16dc2f44ecb8146008a764c52b1d8f11d42a84eb186a63ac2762c5431d893aee37b8ebb18813b161bd8d6e9d8714c42504ec1909621247334e858f821f2442587fb0efa1fe474281a09c1f121c70747858f9a1e1275fc52b08ee154a75ec6d70da615fa75dcd771cc93ae671e81a09d6f210441f871a9d6b1bdc7304eb38dfe3982758c7070e493abe3e087c910961fec3be87f9034213d42a44e6186de39847334ead9c762122755c7c1071d3aa61b18cbe9d4f19242224ea58a820dfc0d985170e7d39f673e877c9d4710fc3264ea18e161c242bf4e7389161c2434d47838f0639cc1c94e9f8a821c341c087449d3b03842234e9b890e14bc2504e99890e128224ec3b909393a5e2308401084d3a560ad8e589d27147c29a87c10fe220f41c9854b0cce1c6a748c5950c693a3e05781989d1b121c24e4e8b8ff61fe2744ce770a91024e0c181968123024400480929d0f14b43924e498bae39226fbc5b10b2a37da742c4ab0a913a0e35786bd0afd3a0637e87189cff1904322857e9cab14e472a4e7d90961fc272ac5490fe2212c3be88491ca939ee0c580d9036139e66b48e77872239d63fc8e738ff61f22738c6f71ad23994737c7f11cdb212c4244e6b8e0e39a629986290e4d399e29c86d106de1cc2732c5390da20de43984e638e623986424884b0f820e4272fc3710a76147c71c8e57107e12a442087f30a91393e29e8e4e9cbb361c38c4e5b908220fa72cc53b06d2061c0d04e578a721bdc71c8731107e21044264e55834212cc3984e538e1a1b54728c54106fa1cfa727c4e71c8539362d8873c9c971c642a48d879b0e20fa724c6d50a8217342bf870b0c821cf235bc6ad0d6e15fa723c7fb0f05391642087769c8714b42aa4e418ff21fec41a4e3f86da35c471ec3910efa38ee42587c09c731bdc38c4e378efa212c3ba4e3582be35ba6d4c53d1b5107be01a81ee9c6714bc1dc849e8f2302846d645c180da1e4441c874e8b7f17042df84d29c631814325420983ca17041044e2f8af215b402b82069c5b02840684e2b8f621e1a714c5950bcd389e2cb85e69c4b16641f285ea850b079c050828504b9388e08780d09c4317fc050828704b9206640c87889c3f02a428c442f8b7a1814217820a9c3b17fc12c4e1b86d22a0a70cc5f71c21385e2db82311ba9385602d84d28a9f12ec25e854e9c2716c43254e1181360942707c52909413836052825a9c1714c439247d78fde1f5a704cdd30f0d381e1e883fa9c0b09ec05082569c07107c28c46158bea1852700c39b05bd37fe1e980229bfb026405f43b787520eda6fdc78910320ae26fcc09701ea02da6fbc6710bd108260318208901720ac4054df58bf218d26f9c191031e008a3adc83b0eb537c629987249bdf1e843a58da69bdb017412d856d041537ae07a82b69bd3063c1a34de78f2220e46f2c7a7056d378e2d086349bc320ac40a4ddf9b9e0afa6eec3a90b1e0ede24983b69bb7137c2504dd9883a103428c47b190721ec2395c51308551c8e39185050e5520a62d885e8903f16c42f347d58faa207c4144dd79032204a3a3c5f503be1d1a6eac05d040d36de3ad881990761ea23a3c0990c2620443a38db68e9b1d3440c4dd390721e423cac8110c251d2e3a58794900b15843a688048bfb17ec2fe85189ba30ae46e7c79110721e9a6e6c7930f3f20ec3cf4dc5844a078c6e681ff0ac615946e24dcd8012002c103856d04b5372e2ff825a9b931e743ac4dc7875a011c2d383c88f3b20e43ce47b38f2620ec3d94dc5840e10be009825a885310bc28184289b8710142154dc189da0fea6dfc0bf1b7b205c3afc7ef0ebd36ee3ae8db990561f4a6dbc79d04a136d60f180470b4e07fa6d9c8150f1720ac3c54db18b1a00c40f94daf8c1202ac12e4dad8c0a096a6d5c79d107220426d4c52909ba154a6d3c1df00a20802076c84b0ef903ae075801301d9369602785ad0401368e05285ff04bd368636586e71b3f0e546cec83110661f122a7c53d0a9e1cf42898444956329fc55985c7156117be29e84e508fa154a2f6c5ef0ac617b26cdc2b51389366629e848709ba134a607c217041e303a6cbc53d09ce1552225c53f08953656050827b01a10f961f283db09a5364e302864c9b23181c12d47118e221c3c2bf4d8f9ae606e41fec18b00450fde1fe84bb07ed180e30186010a3136363f987e790821f9a6c5c18b015936263bb8d8790821fca6c1c4e50a7a118c6c185030aa112b625984ad0e61361629f83cf0802116c223444b879e112a6c1c3cf0a7a118c2234d818e1a1d026bfc53d08de14ac2a84d7d8e0e1ca26bdc40108491946302825e8c9f19442b6864e9af31cc46bbc7830ff621421a2c18306610d0e1a28517068535d62d585f70c7d35ce0b18189037118be2cb85e48c3f187c317857e9ae314ec0c08d6c9adf06340d943f981120fe26b6c36d188135ae32e86591a9135a629a84d70a3a1522620c15b0341028e04f80a30a3130360ed81ee97f73034016802717f5303662080251819) (ReplayFast.packedGroup 6 0x1aec37987210b8a183433547f989de1ddc4d9477d89de0caa3bbc4ef08c61c042eb8aef150a2aec3be8f1906ca1ddc26a84eb0a4214d458682b1071a39d42a447778e021df478c83650a4226b478b838d0f861f2442087fb0eee1fe404981451d8635a44d8477d90920ac445689b689df175c5778abb0efa135427784e9115e2c7458d89418b8e0ac41cb87c5125720cc4188f4c915f2aec29a852110920ac4789854890932c8478b88ac8efb0c8c577894103062a142eb84631092150455d88af05622bd42968e43037e24ac1b4838d0f82212c3be8e5909562be42e38f42915f2bbc54285d708c621242a08b21115e2c6a4a0ca8515de175c23188490a822c1c58188af9c860724170894090932aec290853510923c5c4568b17072e250c3e087c30f92212c42087fb0efa1ddc3fc80930a92051458784ab1ece396454548ad8a6a3c52424c535160e2c1476e82b11e25118e23189aa89430d9c1c64463915a118c27484ed1615118e1918aef0942060c45685d715763d942318b2516462c7c15885c71eb606fc54683691d7212ac7a144638a721bfc1b58ef9115e2c8429e852d05620e5c73187c10966212c75c884915161ccc0df86390aa6118c58948af8a722c7458d86cb05623bcc39844a18bae2bbc5428abb160e2c1458482b10b8e128458084d906de3682456c5d715de2a1455d88af09de138c2768aff162a22b45924b158a6a1bfc1b58e890952135c3988b1510920ac471d4b198e0a1c0c2bf4b1188c21092457c52115de15142eb8a85157622b47b08aed1ebe2c8c15883970f861f2442087fb0eee1fe40498d69028a2c62456c53509b63b743fc87fb0f9220d44568f5f072e0ac459148ad960a2c242e386cb0dcd175e70d85d709de26aa2ebce1b16221b542eb85df1159175e70d8b110daa175c456c6bb0de5175e70d8b110e021b542a0873d0bae19c435d87230e420bc4280869b115e22b473f4b1195de2a145888f6915da3d7c57e4b199d862c62588caef150a3dac5888b0b1e8e14b42a18ec696232bfc7af8b109ed70c8c70d477b8f9a1dea7b2cb111df22c3a7a3c52d1e8d386e1958aef150a2bc47b28e1b1ed33d8c57a4e1b95f214d476e87f90ff61f245768e1b07213d967948af5150a2bbc7b28af89ecf057c0dd808502f93d9629a8edd0ff21fec3e48ed515d93d8e2968ee49ec32c745838b251ebf1bfc1b58e890952398a77cc5390dfe3be27aec6e7105a212c29c88490e613d6e29e8e429d13148429a836b1d113d663658f579c821b9a7aac84b10923d4e37f853906ea1b443984f518a421bfc7a7c18306ee395672a84ab095235e276bc53d03863b5a74ec543079e119c74e4f4d8d9a1b9a7a5c4e309413cee0658022950b2a142968f2f1e753d260c08ef69e773cec1954f478a7a15542a88481039d3cee5428f3b1e8b14b47974ef78a763bda7a1c53b072a1f043e2884b10661df441881a109661b9a7a0ce450f853cee57c8a8509d214f429685550392154479d82e115de25066bf8abb128217b479e8b0c9e7f05d460d4f3d8b8e34ba79dc47515093ce60e485ee9e6f051479ac4e11d852a165428f338a663cba798c2b107292a1657a8a8515f1128636184a09b5b079c6d64f2d8322101428c4a8595de2a1429d8edd0fe2212c3be8d709d4f1c1c1ab8e68988314ec1bc8c4095e70acc6574a89879e3a9a543c4cf02f92a165798f2d150524ae5458a850a7a2aec2748555039224ac1578a8715120b842e38d2f1afe17b2543cee5150d1dbe3e6876e9e5b14b47978f2c8fbf212c3ef4f2f8e0e0d5c35d872492830ac415789409e5b3ca41954f2b806e0342794c52d1e4f14f40df84e90aa9372e0f38dca95e70d5c5794f2589f613cc0cb4ec3890e3b0a24ec487093938ce2438e329e471f2c1cb4f2186de0e42788c5351e213c7e41288229e3b14cc31487208b9b1b5c2e686f29e3714cc3904af395e63c6c5414f0d8a6a3c3278dc707070206341a38f1b06910f1e1e380489e3726ac0f48541031a0e040af81b9014a096c3028d809e33150436a873e9bb7121c29886c31bb52bce57e8aef15e62a0a761c6b91d853c5e1588af6962f0abc1cb87c90ff61fe42a58d69089e115c2298b17161e2c845898531077218a46bd4af395e626ac2a18e3503762aec16b836f127a0abc6884af395ea06343838af28943121c29884a095e726ac290836515763c6478d81af0a7224f436882af072a1f043e48f1710961fec57988490ff21cd42a58637089e112c5784f1b85ae2aec49e82af194d3c660af8543037606c407086d115e60e4478bc5390f82212c42487350c7239a457b4f159dba3c4e3fc87fb0f920e5a788ce771db93c3e232844a9e1b3b9c76e4eb98a763ae2785c48709413bfe372883f9dfe20fa784ce5b0f853c1e1bb8d798a7235e2731c5391cc53c160aa814d00453c0e29887289e03100428c4ed98a6a147c37b8ed89dff210441747798ef21fec4224d799af2068276fc5411dbd3bf62828507068d3bee24286a5092d3be6365836b1cc53bde3c181a09deb10fc0754ef39d5a0e4a778c4e31d353bbe29e8ed69ddb1f9c4174eeb80fa01d40114e578d96395a725c53509b6147c72547bd90821ef23dbc84b0f6d3ba6736882c9d2b1b6436d857e9c7b0db471e8e949dcf39d41ca4e6589f63992772c53d08f6)) (q (ReplayFast.packedGroup 6 0x1b043914feb8e9a184a7f4c5f50b123f9e3098dab04a13dc67b1852d08ea18a47b88e689fcb14cc31484249fc71a943724fe189d6177c1f94fdf9c22396c3bf4fdd8dfa1a747edce5b0e313f6602080d09faf02940114803814a200a7eac5950e4515862b087ce9fa71fd43f787fa9bc717fc6f14fd18142096a7e7c83b0fe12c1602b8b049f9b0ec428c4fcb8a3a151a7e4c64908893f1e73e8d689aef35dc39a4fc5873a35ca7e1c373030e1fc40768e209f831824055825a9f7f061c1bb86ff1ca93ef636586e49f77159412d45dd8baa17742bf4fb98bf215fa3f4c7e90fae0ed27dbc70d068d3ed66dd83b49f0703547c184389f6707fc00482069a431f643c74c919a42124c6484c418302310271ac15b1c693e1e7c3819e9f631e1441b4faf9d1615227d6c09d01a13eae3f786e49f531c343a24fa7879e1112742ce451cb63a127d2c181032d3e8e745854a8c33188c30c46d38da61a6a7d0c62908f21a3a7cfc51508553e760218f9b8b460f227ccc0df00453e5e1e4859f08553e5602e820a9f271c1c1ab87289af7117c6bd47958ac21e522f9c5f309f93e463808f8f8daa1cf27c6c543099a13043a281ab0a313e2e3688eae9f1305640cf4f87896210da7c2c373030e38827c1c4f9033d3db626f85310c5211c471983b91ed93e062d8864c9eff13440d94f7d8a2610b27bac6f70d963dd27bdc3811ef31c3439f4f77963214627bac6390e5d3dce01e803708513dc6289842b1edf109402183c89edb10942148405007e03427b5c61f080610927b4c4f70e5d399627d8538907703b47368e651881190e26e883a880f101c32184449ecf17c42c18f658b96184c3ff88089ec31bdc25ac6cb0e5d0f2e24283fb07ee0f2c1d984b50fce12527afc18d03713d1e0528dac9e8718343364f178d9614e278acb190e493c1e20284269dff1b2c76c4eed8b3a18d276ec4030a313b6e27385509b1b14743528d691b1a1252764c5210a9206043f880ed033d3b1e73785489cf739ec3a24ec382c6008a75fc6cb1d5f1bdc29c4e89836206341c24e859e4a1c6273dc637087539ce77684949cb310042224819981a20641604e4d89f210da24bc5471b1a125a721c163028538ee301864c9c3b1c043a04e118a4e3a026f6c11300fe20c26d8c60504b93696380873c9b1f10042234c0f8f1a1d7c060405980a601642234a89828a3a6a425c039007a127a420c05909a520ee2948550907314d475748338a6a3a12418c5431b1d20ae26d8eda8e8f09b43a3482188ca2a220f7c59303dd206e2938e38902714d476e480f83ca3872401c1e71bd920060f38e1c8f9b0774708442f83ce10ba398c215181d153610c8da48a6f076c6d841a38a76068a172c5350a9907860f082e484030774100425183be09421dac3a9076907ce0ed81f2886f14dc21b4497890a125a24ac4850929152e29a854a8a7314e4398419f8a76067a0d2c53b03491cce29c87328e5f14e439747378a721cda21ec537087910ee29b843a886b14dc21a44398a6e10e20f8c1db03e107b60ed81ec8f371f343cd40079056001a3b8c82b0ee11d4e41587528fbb20ec3ee47d190761f423c4c83b0f111ffe41d88128fdf20cc41847db90821f6a27ec84b09f91eee42587ba8f7f1efc41047ed8f7e203a3f2c7bf0fc91f663df87d88fc71fbc3f147678fde1d9a3aac7ef0ea9158641c856087ff20e41ff47eb9072206a3b1c8390ec515863ff85608fd3200c2b047dd9002158227ec7eb09f91f6e3f684fc896b1fa425a43ff8fb60ffa3a4c7dd07fd001e3a480069c6b1bfc0c38f069c43056c0d0c53b0341151e29a8546893b137c297849c9c37057c0d947358a721cd26b6c53b1ad92c0e2a08b029c3314f475f4e1789da3d9a706c1cd1ddd37862a18e349bbb15047214dd5806637726e2c1df1c3136be0f38e0c9b4707946ea479183ce1e426d0c1e71b4536462de8d929b03079c6c84d7f8a823602328c1e70ca10f261d683c88d37122c34d4143891a050a0ffc1e303fd082e0f2820a84af079c12b45578a7a155a2aac53d0aa9154e29e85528aa314f42a8420783ca081a102c1e50409080e0f28202894b121c252449f890e127a251c4870945111e29f84468ab314f42ac425f83ce097a12cc1e704b109760f3825c84b7079c12d44498a7e1122222c53f0889113629f844c8e8b15043a2473d8a821cf23a0c5410e810bbe0f482ee836f150c0db41b18a8606c26b7c5431add06ce2a181b2836b150c0da473f8a821cfa3a1c5410e852a162728a849ae71c0478c4b258db239ca591c1e71c412c860f28e16963f079c6d74b1d84ee371258dc4e51afd2c5e2a18d72962b05740be41b98a8606e2589c3d109a52c3e1e7846707f52c36200842a9617177c3794b099dd21b92582c0370115175e28f86f70d96175a581c6db1c99186630c8e949603150c73d4aff876618342144a858a7a14ac2378552936b184c3e9cde10fa526c629380929287060475d48af8a7a3b22424c59b0bd1209606c80dd0045208e0af8ed28a9314d42a445d789b6175a3fdc6cd0dc91fe637e8e4a8efb20fc38c47778a7a06fc71a45d79dfe1c62277c82f0dc1118e3bb877d08c6139c2758b0a88c7175c23187010efa3c6436a85410e7a18dc1b284ef15de2aec4da82b1071a1f1c41288230ff214b42a8844f0cd7) (ReplayFast.packedGroup 6 0x1a2848c7550f193ace3b180d697d30c1c3924bcb84ca42425e3c2490d060b82231c31f08c52f161068bc5041e08745e390e717952f7e1f7808c97a743640f94bc197ba1d1e5e68bd702ea086c5de44ff8b161d1a25cc5f504a112462a1854117ce0d6c1aa838706c2098417f830105e20c0c87984ff09723a642a0854317a62fa45e08bdf0b2200c4348813f03e61e1c3d881e109223acc54f8e3f148512462a0853d0a862ce45a08b3b16862a4429184911f9d43fe2de8204a1fb18e451b50fb85e60d1a87cc05d040543ce87885410a8643cc5a150f795222cdc06a8948a1eb17c430950f386f20dbc54850f18a82150c8788b3306e22a3a878c5410a860da41b58a9ea1df10cc6ba50ed80ae081a875c057040543a63cf82bca1cf015c872c5b7040d2b0631c8ac083db1e2c0f650e39ba642ea71ac6d11c69438607881d0a1bf382485d50dd863e074a86dcd910499436680a80b6a1af15042a18388a1ab074c5e64a81840e00642bf4a7d8a82150c5408a7d06ee2b82540c5410a860da41b58a80a1a72c9c548837716853d3e29386fd1e9d434602790b6a19f08bc866c057219716f410350c981360942863c0f101d5431629f85410c9d430e2fb8250a183197c85fc5ab0b9542f608282baa177014485b50b980a2080285bc5af040142d629f85410ce2193a859c5f7211d42c6310857ea15f01442d68200a15b02943284195830214840ca4fcb89ae3f2a855c7530f5542a63f68798a11f026c84782b6a14f16f46d141ed805a07b2852c4e90aa9428e01783b51b7602e2850c263213f009c606509d80c60174223509b8bfe09f46d750998b1a424c84bcdb30c2542562d59094a123026484850958b0e40ec8494ea38bf216f43398ea2a12700b460650918bee0aec847c79f04a1423602885ad1b9f0aec6e78200a117156c2af8612a11301b4843c7d90ead418e04c82509c3313a40e48e1882d301540b490628d73138429886b91d19191e32383d50889038e0718d8a9eef14cc7bb507f87d2166401e83c8a0f716542ce86f2a0ef0174827407d89c601f40a8817ca0eb312466c82751a3141a612c825f01420a7a571c5c715c50b8e29982e298233c7c3fb42e38e020d7439282f705c60d7469c401d8e0239a2007c00f003a0342604c59f0b461c8a603cc09043a085c1108c069813302410f8213182133468348d1c98133344604506999ce09bc62d50638072023a825d06919cd33f6670826918a133b60988cbe91b30bdc69c48d791ae2364623826b187d2366136906291af315467282691a11228e2d0872285c73b7c18c908711460d74380874105c641fc83d85f92095228e171835d068633b445b835d0e0237c4171835d068635cc38087411dbe1b6c83d8319210617e467690750d823a5445188d91cd233f446b4ced8e021d0483d85f920ea41fc1ae8edf065a422400b9077209e33b2844c32d0e021d0483d85f920ea0d74705907f05c63b7c36d86c10b420c4418c831b2112081c676825d0016006c0ab5089801200540ab507b8e020d74299872699fb171c67e4ceda0f633b2843c6db040941d61899074a10b084c10b8cd8a10719c4714507783ce181483b825ca097412c82f4017802e006474a50818b4207fa83fc35d20fb1c04815507b865e33d283cc3070e4541de00f8e94892f135c24b507586ba34ea839c32f1a1941c63b787fca0df06f40d9506d8a424172835c45d0aa141a662d82691a19419e0e58f5aa0cb3f542f3506384ea335a6d8c0a11b6141866c481989c833904373505f8c0a0962668c21919a1417626d85c71eae15227cac0a3104a03420cdc5bd1f29064e0c984f50335416e2d986dca0b3051471950578e821d0c36d8ea087330e6465f5055808a011c24f50538ae215dc32650518aca1932827c20b0db616f43a2504d86ca18dc6bf4ffb82b61b3426d83791ff63f3e7e78548a0970d0c1a3819104b5412626e85290aa910d627b8434a08f0e8c2aa4d7786f235dc6204e3389be38ca822c39d195d410e2e286e6904b00fc021849e87fb40bc412902f036e06d40b283fca0833a543a1503f80fe01dc011503d813a03a2728c70d1ca140ee2e590398fda1e3a81bc1c106f60e9a81ac513084940ce1bd818d068d40c60c681b49f8f3f1c71043d787ae037c2235013810e404a76cc6d11db140be0c481630365348669083b49c870624721502d86f606d2815c5330c661c9a814c6330859409e2e5806d204b1d54406502383121462810c62b0e4d3b0e0b28ec2a03714ac80d501f9efe1554752c4bd097e3a927bfc5070a0a0dfc7bf901d86fe1cfa7fbc52b1fed406e23b8556a033139423d8558a02f019c1fa50158f161d726d0c2951b420a7a809c5e108fe0fda808c62b053d402e805901320223402809c26304de311a808c2691891402e66c900b19ad403e13182711a1140361358d18a017099461f49f989b627e2804c62b052d3ba677486e6a00f13cc2a450058e6a39bc2a349f989b227e22dac5b50b66134a801c4d713d53f562cb8fd496131bdc58485389c8339042a350018016096a7ffc4690aad3ff61438dca9f7702847dd4ffb89ea13cc6bc4ff984aa15fa7fbc4750aad3fd627285548f3f1e7c3d44ff38306149c0cc4ff188ae152a7d2c5211f493fbe1b6815b10720e4230cc73f0e821b6430c8e7f1fdb))) (q (q (ReplayFast.packedGroup 6 0x1b341b6815b062a465c6b683170dce0e540d2869f030a01442d6821703c21ecc10051a1a34228ea8dac6c50786129257fcaff0e2d46ce66791b1860632fa8d7c58703e546b61558f129fc713647f151ab89d246228d4c52b08ea154a8d3c3b31ce546961aa8cbea34702d40cc51a19c7e2a1451a505581aa44a2425c0d5056a44a21b4c2b501aa0da2412c2ab072d0f06043813c80930f04425882520aa01222a7c54f0c9211a42818505088a133439e519f89b6464a8cec2af072d466e2608518a333033421451958772137c6ff807907e9102e2058518a25f1bf489787188f730f0c88643158d9a056c18a87b91d16391c8ca51978ff620b441a80ed1d1646566b684f50a91464e28f85489e473c8c41b51918a5642928c7c779033146366578c050436326a8c5cd9b121d46262408558a30f1bdc7315185855e0e528c1c36507293fbe26d8feea303171c569517f856a2d728bec2af158945ee36086b30afd26fe06a89bea2f31d2c3ae51778b8e1b8a6cfcd9f0dc945d615a8396a2e7093c1994e0f89ba383a6ffc3af1bfd45c61548afca2df183438b516d8eb61d427ffc2b516cd153e32484691ffe153c2a8516b8bc21a228b4c26319cd459e1c3804f0b8145965ae82b11589458e1518396a2c31a9438c4eb78f8613ec75b515f87120d223a2c6db0e8945763809020a2b7093c14a51598b7e081a36ec5690ae2179a064c5710af61b7406451578ad215c42f250dd8ae20ebc2bb83b121b915ce2b585730bcd454e04e9152a2ab08ec8a2515380a6039a832cb0320c945461f785ec9dd31b2c78b85c71dd1453e101820500c216fa055c0ab04bd45362ff825ca297078c0f38294a2670df48998554a293014c04551478aca15d436349fb89b227ea8a2c5a505122a028a1c541163e028428c870b04b93bee3f38efa9f33036c7cc514184a60d2289fc60d053544f61ce8cbea2770a5c3829068a2730df46bf51379b0e3a0289ac3d10b85187630e857ea26712f47bc5131907e1b8a49cc5c7127144be78483928f071e0c0d2512d85520e5a895c36b1de64472894c18706d30da488c51278ba2176c75040c9875e122426940c3818603240114b1589c6052c58a4e7389b239ca689c2e7028705740a14c8f82c20192543cd131a36124c647488789762a1a374c053006e0232039c8871112008a038c071000201ca371c6e309521ba2739ce730dd144960b0807b02f9448e155838ea24311ac2a984bb097e111c28a81b09343171c4d0509984ea4262846c21721193f3e2908fcea23f1b3482e4bc7825e2f1a850c26520c5125e28e8496a01b086c8504d8d84c640324fec9f913f90ffe26b8d8c87570eac1ff474987561d22841c6f71ccd41be2d89082a0d714ac835440982be41ba071c40901c52086052825683df150441041db83b607ba407c27d101d38160f38e04a22f057c88b4dcf89ba373a833c4e920cd407e0e2901e9db714b476d511d8dfe0dac78b511b8e0e0d5c7054b2585d22c927e2cfc51c9d10d631c84350e65395637b83711ca944663c181a2a22f06f476251158db61b647508e7f0e81444e0c685430e0e14cc28c5111831a06c2887c6bb0e45443626e85291d19442e1d683af0ae215a4272847d07e60fd404385e6a213139c879c52b0aa943c62398ffc9ab70eb42718153093d35666ac8d230cb6356a86ec64b0899335611d81fe9837145c3934c15918e18e44684c0788fe3ff2398cc0718361cc466a821b182933f667e8d048a730ddc29c90d78966068219ec33d0a314356834829687f313b41d683af0bc20fe2840c7070a313f9622f83ad07623f927fec3ad075e021427683f49fc311b4679c3b1075e3f2266dc62b06c21c8a60dcc071836336c1088cf29f670eb41d78fe09c5714748308fca9bbb08f45df4dcf8a52127a38ec5b10c0215fa38bc71709e61c72336c60f0cd92fc62748ddc97d70f242124adf85ea0d1a56bcadd15ae1a9456f4bdd919a233c2bf4bd98b6e08942cd8fb2979b095c12c800b17e12f160f481e706952f0e0508ffc97831a6c2bf454d8c1615fa0ebc38b0a7a075c18f854321a912460288dce870f07742a641d7870e075c1c5849105ae04945e6459180ae022a1c3c59117ba2f041918bc3070e075c5eb821b177a00dc02b808b023e2f125e0c3870b220e2c5e0832a870f0e1c0eb84910a16142417f804105e607fc7dd834a8b230e1c196859097870e1c1968bd90b232f9c2c882ff06022f5c0188bc297b312445ec8bdd041e085410b8bd7177a44145f74387871615042a1838721e22faa5f9c04121012fc62b281fe97c3028412b4bbf8b362a0602081fe94fb046407547b18b6e08123a3c389068d075e5e6838b0a7a150c86e8bcd07161d1c5ee90d7177e0e2c0eb8bbd004a2fac3d88a7d17ce164617f830105e20c0c5eb8bc317c22fcc348813f0b22078471581f08f630e2c5f590f317ce0e2c0eb8bbd177e142c28484c905fe0bc41818bd70d360d343d88a8104ea2fc20ebc53d0a8605d409581d6950317fc0f3821f04222fbc5ec85b70b2a2a023d8cbbf005a2fac5f3830105e20c0c5e18be117e604fc348859103e61e1c3d8836703c11d1e5df8bcd07162f9c248853d0a860bfc5eb826f15761d1c0e951078ee21e82882c59b0486440e01d81fea20308dc87340838106074a86cc78d0eaa) (ReplayFast.packedGroup 6 0x47f62728550a14b072485251fb89da37fc011807b07e947e6029903ca3ef06240d851f5839642920d2c46b03493c1e0b081bb01ba06c2024c08509da14bc1dc8e3308e601241fa814b1bfe0314783461584d618528f9c015003603a212fc2970e5235f4382825e9c83136c72051f19c8a1fcc2a54c8fa29e323a764c4db1d9117be0e185eea0e341c408351ef958a0a8c57a51ed870206347bc8d7f09a23d1c0dc5087a10e0ed28f5cd89136135766ae8d2f0cba34a26aec6610cbe35728f4c04d004a03cc03651e78b0616b433185caa3cb16141c391e3876a47863e88792a21f091483bc175011539ae052825e987f39ac61f4adf86022b7a827d04f20ee05940dc4f0b89c63c2a83ac60704b90b9626d82e49ed31f7c736843897331dd441e89b11c2205145cc4ee38026081a744c21d21253a1e04b80ba9cd739ac83a826f18a939ae13a8271189130fe6728c3f20e91cde3808e8689f3181c12c44b186c2443a0f7c7df01da07ba21ec5310e021c8221dc1bf02be3a248f04439887610e42578f68834b038473581c30a06141c22384cf0361068e0d281a3096212cc27c84fb087a3b8c39b51e182be06fc0db433b867619428efc0f11f0e2e1a779c36f1de6420a7a4c36d02b63d228eec2b51e263fc28ecc5ff1b5d466e18d89aa9cfb3e1473e919ea26f148441551218a42152286bc6a51c951b863ef80ed0dc1401e28f8f009cd7070c89046e986a639aa304c10b0dd102ae30480aa9f2b121c7ca4e558a3e3952749c68d082a1a1a305c4030c1514e628f91372325061e0c38e6d01da1bfc29c445f8c92117a39ac5d307a20fca399c0ed1cda1ccc39a84fb21ad20e67368e92895b0dc43e087c9107239b47459007095930fe1398c3e98e31bdc38d4c31986203fc63844358e6a12bc21a4d798da235e27d1c4e11d3539667d188508b47168c2124e4d8fbe03b406a81a5034612c4726445f8a7e100422f919b1cb139d673a82e4905b136c41651cf8bb2473a613c0f3184d473e2e7857e872b0db41ca516f880a02b2892c2b516593f362448fcc9f93115c1724fab8f16424a7c3c95708ae2e227c1c62908e210927b5c4611e8710042244d879b0e1c6a780c6fd1dc3183c38d4ecf8802117c2154ecb8bc20fca6bdc53f1e010f161e2849e92f302442f68730910f36142f248058fa22022370c0d50dc11ede31b8f428dc33e0c258843a8d631a7c40244078802116c7d343bb88be1004323853f079e101c2b98625077635ea2b9c57f0e223b3a0f7c0d51f0d067e200845f1f91065620081ee82b314cc770415782ae25e437086b082af45bc0c086b11ed6021423981570dbe136c29085490fe21fcc0768e4502b205140ca80af026a034c0ad819e82b3021427691cf08e643c418f912502fa221c0ac83fb07ea067c2b983bd01a61edc01141578d62055c3148e1912f245bc1e58b3b12f21b340ab853309b614848ec85491f261fd434e8faa87971c041e544c5898a058476551db8b6a179a8ecc4db0a4215243f880ed1f9e3e145bc51d18b8e3d328e7c15d029205f28e5c63914a13dae4bc8b348d6325e44dd45dd8d3a3ef22eac53308e6021c24e83b90d620fdc2ea8f6b0bb9445688a873ea3930f1425251c784d632828b7c97914653c0e299916e905b20b47818834a34f1efc3cc4f5d8d963d728b7c6291f2525e68b78e1912f1344e0a48d12a32f085c7a6516f9c7e3fbc51d4fdb89b63f6a024c4ed02a20122821cd6914713f6e3e087c91e0739b474591969df70e443658e630f8639147924eef90660e424bcc15712f214b42f789bc973714b47774b998d3a383a4bcc97913852e463198728961f0d8465f4a53842a43424bcc36d1e2225d229dc1e903ce0d0a1ffc6c31e050f2e78e83031cd10c563808f1c82af473c18a853b02ae25e470c83ff02b61b341e58473170d0f2e70c8b8709b21a94291808509da0f2a1ffd1c70302055c3528523062a35a41ff87f30766391472d8e8f0e2e18348e884288dc3386459d43cb8796171437091a7105e051477d49df8dfa148c7ed4979a0360c544bc89e102ae136435289df23261fe43f989cd1cb632fc38b83550c1e2bba4bcc157062a25e47fb818108f21364352852313be464c1ff87f30766391472d8e8f22de10a20abc315239638648ec8b9914a6136c28f818123261fc43f987f501da39143f78e8f02ae2e6c5c28e191732136c239808509da331409a845101a62e440cf8b0f0966410a0abc315239638648ec8a531732136c8c98b850fe6391427691c902ad476618a8b3523af054c71951d58c5a0b3414f51a7910e469c1fa4b15962a008a8e4c1451f493e2618f8abe82af1fcc72287f101da149c0c08085239205f40698f88807f00fc0ab51d39c660c2424e4d8f88c2363a8e8c4731669473e18a8b40a39b11fc1fd51cb862a26ea8e4c47f1d1e04d28e3c315146547162b68634a3873a5426951c1908a3a2c8cf51bf8af218d28dec6a50ff146ee23983b9084d385602f8e14a37313b423983fa907f136429186a50ff620fc74051b788f204f28d0c6a50ff53d061c98f410331465e8038f169a27063c6894f979f2e109a7ffcfff12a50c5671f83149adb11dc6d447b7818a04d218ac31514811ece29186a51d010c5e23c8428862b38fc8d08e3d09b6464c3fe87cb0fea1fbc3f887b701da)) (q (ReplayFast.packedGroup 6 0x4ae2250c209117622fc28e8369111a216c22882b50a961ff43e584a086d31e144094209917a22ec95288bf257623ec1b489010a3a223c104890708a21e142a5420983064aec47d83ad10f621942298e2b015e02d44598471041121ee603887a86d34a9445f88bb117a21ec4238369120d211e60392ac86d3223c0c186552216219454281bf06d2227a3bdc52713621dec4238e80a577356c43d52b98a621b0c74652b78d4a23026e7c3ad1a97352c6e752b58386406a959cd0d1a3a099c6a852b188f203341044d5b8a5e356a957c08b07e913be38c8e5b09dd3b2e1d683af09ca11ec76552ad875a00441d8801f0a5622bc58d847509ba3e5c212862d01a14a7607481b8a0c302d48304e599cb23d4a35cd29d1116149c29286b8a53b147c94e5191837e4642955c6fd0a4e3fcc4d8871b00560264954c0bb254f372425c52a5864621c294ec5210a3a4a72951cd690f0b1e143fe52a189ce22ba35cc3ad0d714a7e72287c307211ae648186b911ed4a761d680110042007c00c80730d72224294dc7071f994a6627086bf0945277e7f186a513be20ba7e6c543031a3f3294bc5291ab5471e8e38c94836b07040da4c1b8a0e306a30ec6270c394a5629685508f7f17c43df52938bfa3a42948c4e70de54a3e13b8cd4a51b17d4850528b86b632fa3c0c4570f014a2626d84d916a54a1e18f8934a50b210c3f78fe29d5f0c1c3794399873a0e62254d19309523aba917c1c1197d228e18388a303fd06d60c6870706f60d4c0da8347069248bc81b4e6588a218e473252838362145474e4eaba4ae12fc7624435856a0dbc21a8eaaa5030fec1fb83bd1bfd49fe28a8424a4fb054c7d141a388aa068a21ace6d0fbe18e422a84349d73060475c502390460d8a0d1c371034510e691e894a834718e421c80d503453826704909e9c6f14ac8fa41a183023e9471b81a0891b12348114df18e0637c2924c029249110f6361843ca4f711cc21552798a8243fc8a7850f1f1d48be17b922e840b081487f86db1b4940760db81b509a2145c80e5277873a0b8a93ac4750c8549ce39383030e4149c63c581daa4df11ec321526d8b2a19c431a50a98b5a42a2935c5ab0b96201c6e98386a153172c8548da68f7f19642d7843301ae18fc3df8768a4cf32fc17f92671935479601491e4a4d301540b7808aa48716b402892429d9b08c47664e23813a388a933c26b1949471e8e38cbaa4cb16b49214cd580763352658cca504d2326a650cca104d23252197c32f1961498e657826519491f860e481568f0b1f2c76a47818a42060c05a90610a9510e63c288530f021f8406a86390871498602e80e8a4bf07640ea815f1ebd497676184d29e7f3cfc655525b86e2061c7554e659cca3f2a584c6a50d962c2292cc521016a0aa483851bb8a6646ea7d1c6bf1f45495e0e28f5aa4ab1b547bd52538a621462928c7791035493e0c6815f037606ca926c15f037644428ddc633243d46562da85e8a0e341c42a5518381a603d48c181b88283493428a850708e638cc8dd8141018a4654782524d8a2a141c23983bd0196109a814c5332051492e21f864ea3b7166c8ed52498b0a0ed2923c18d0e1a0e041a452038b5e17dc90152459ba61e746d3855f0f99131e26384bb099e13042da824907be17a2921c201215217225fdc02917f51d1610290ff0e894906315921ea47f14bc1dc8424a47b148c3528e56a477402c14a8aeea4730d743618643221a105439152378bea026405f92359b920942919c1e903ce0d32918c2b512a1029e05380e8a38b0db41b38a8ea28f36ec05f500f82c221025e9c2750b1a2f4a776c563238936368a38eec9ad72c9c1b98a90898b057426244b386e2060437b8e6309663ae257acaf115e9353e29585509a970c248864d458a5a1c1c1ab872495e32c6c57845b38b6616d41f283c909c217b2672cce51ad6350432b8d4299cb35146a586631a9d3366092810f0361335e66b900f1b1a340266bccd919ca099c66b4ebb9d762d826bcc15b030235e2832c70120c948be84d8722a2830df41714fed804637cc8a046238c463fb2370c4550dc148b60dd88228da706fc2ac46af8afe179c38886af05d21b4a53ec1af14f948ae0bc816d09a500e60b98039048a04548a452298b1a09d4849502d838a40b2770c5271dc1456e0c18ff3066602bc8ad43458dfa0d1277fc4db1dfd3ebe2548faea2bb0d848ae52279dba15fa912c45d1e85018e0318206a447093c14c4e659ed21fc2419c4db1d8e4472256c7c1095a20cc73684a91cc93ab67568f52a4431b2c7314f719aa2339c1358d0c8b4711d4314852d0e4e1c8c7b885130b45487e38383590e4d1cce1b887331d554876312857ea437031c06780228fd30ea43f4521985721eac3a590ba9bdf37bc3e652178daa1d0a864c5b71b451536244848b0a1a143c2a643b78b1e0eda3eac59907911aae2fa90c88ab313a42ac43b789260edc3ea86aa8d53124c1db87d50d5132d632c843308b10cbe65a832f194148563df863e841318b421440618412081c03084d29b6736cc0f950df87d248020f8d0df03e1484e2d7820f09214846009800b0119483e1419104a41b004c005808aa417196c87a52098cb243d2903c17b07e202420a3c13f028d0fae37883eb0bd948163cc87a5240708040028250a40316642f551ff88fa) (ReplayFast.packedGroup 6 0x3e5a35cc0f70d712216297842a90e316bc85d91a70c7d1fde3cb876701ad1efe68c8c4904da340239dc5630aca192a29fc019003e039a234c53f035e0e7c53e811903aa073c234885e8a7f1fdc0d7811914fa14fc1cf81cf03aa1efc27485510a06141439d873d088648aa39dc4cd0e76111242fc31f05bd110629f84c1088214623fbc1af073e0e22153c2a703a91efe28784c30a020e7c08c81af039e0754274873d1dea154219fc5f721a23734128433d867e0cf23dbc025020201b235cc051012e1efa2a5d17f12990b9614682dc841306347db41078042041c104846511790826083889711a200841d783b1088a18dc10488c5117a3ecc46584db1122233c8c98e6f1ec1041e0838209963622f2083c107117a00842338ffd10e104261568208820f22f444288c710be041c15983191141041e462885f118e115c01083ad075e041c46584eb1176034c35c854b0ffa1dbc084845b202d041e46288c710be115c01083ad05ca1ff43fb876f1e3e22ec0698107015e116c20387b7085122ee6c28020910b231c462885f1176221429091dc8a97152c46248f9813a044421f9260895b0dc425643b780660eda47bd1c51ad523d60168bd290c700d443148f386fe4072477c58b07692386095910e8c2b163430a426f84de3a2246ec2670d5523561418de29183071475548bf8daa4a4245bc5f924d922ce0338bfa9163042c8a948a98496481a453d0dd0041227e1448ddc91370a445f9489799e60082449cfe1004122467f28020911f368c2b68dae911703348ea48898a663e0a43fc52d204121f60ba824c90f73f7c7c24879846e43b243bc181234521d60af807d07f921ce0ad81a090d300dc7d64867806e028409180d090c7164c69081da90b70e641c248558b1a3032423c847202a48a2423c02d01ee02ea1e2c52f07891dee6488d36890743cc24146a98b1e1aa238cc58d213d1be6276808102f91b4e62f8d6104ea33a22bdcc0d0ab642e22b8caad154e1a9455545699ada14ac5428bea8a373b4c2688e9e894307248d54497854622b2010c021092e22ea010c0211c7e221224bc31b10e110de2969240854f14b42ab929509d2073a104c0b5020d01ce2e382a70cdd008603980210a3621ca039c073112e063400f8019041215ec24b851b10e908262508497117e10dc44b851b0ad215c426886df2216414c74f8c1511ba1b7c8ab83190412331a250c437112e146c2b48571097e462444b851b031a125c00f8019094223742bdc0e92059125e44b851b0af6063424b887f1d6a233a2bdc8970ad215de2688f7a8ae313440c68497035a15c47bc887d10fe1b341b791868ae3071443a4569912e007c00c856907023b4c7af81c301d115a644b818d092e150c21b86df0192135427284dd0ad215c47628d6f11de23844798365161115c60e288dc8ad3146c1c58897031a125c2b8451b912e150c21b86df02be146c03984e9019101ce03988c48a37225c38c889700e600848c888d480e7225c039802110e2445c45b449f9d1a0c3c24f43cd85ea3bf2039c8970da622ec3bd88d100e60f343bd84370a861b7c45e84df0a36057c064451b8a361fc48cf88131121146e736908310f90f36298929a80e701cc7e686f52536233c46090d7086d01ce28d877b031a10dc45f86f900e6233c37b92b71c9501ce2bd86df0ad21b1c479885511fa242c039889310fe057c66783cd0376219a2b8c87f0aee15ec2b8856917ba3ad445d4785a4be40c23bdc77b11821c342978fcc8ef71c347e6851b086e136c2a487f50fde1be438c91a110f91c661c0818d003e00640af922d25391be61d88489222513de35286cb250a206a24bc53d076212242969080886f4a9446543cd89ae114c2a587fd0f961fcc72d87e70fe21f7c24a84970e321c5c01984fb09ee1bec37c858b1c56460c21b83cd0fd11b4e01088b689df1fc4736908280430084438447b828a1a743bd43f9873206da010c31b00410a4e0e6901a841323d42e388a680e723f4352890a8043082445e88bb254a22fc149802106d2136c1b3886907f2301c440885b08a639d48c240218f0a0eb40088021075e007c00c86d3111621a423d8f63252e1b341f9889100e6171429184ee8da70eb40c186d30a4a211c43c836707f2301c4548863055e0e343e18e45033202bc05a8471085218b44584847908e21da277c4d90dfa1a9427748779d960caa369c8890da649bc43b46d388f64a5c369887a911321e46ad88f690f738fc44d478589da139426f88790022008400f801906d24a8c03944a1875a00441d7801909ca3b2c23d92ae8527082445e88bb052612841b490f110d1128695288bd0526442c4624293841222f445d92a5117e12843c282931636218a149c8890a4a060c26c83ad07620a4c47f82b50d9a0d9c6cf8f410d4a02bc05a8903205222c2149c29310f522361b38f409113222c42d829311191e1625087851112373c4454785894222f445d92a5117e1e144a588f911ee0a4e15a845509ca0eb400883b1075e007c295846f084e0fcc1fa842501a21b7412482931a291e1625088bd0f0a373c481886590ca41643bd487b963623fa3c2c8bd09be1e12250c209117a128443d852110261fcc7228093028a38cc460487b89b62224446885b09be3f243f98e5b0f0a224428f8e8110cb1a7424e4785875a)))) (q (q (q (ReplayFast.packedGroup 6 0x487491552538aea193278dc6331e3548ae4e1922b1389490676a89b8a457135c29285490ffa1f2c1cb82b124470c844ce4f6b81c23daa6c7c0e11b1d4876273920788ee353a8f8c70d07021cfc25e88ae85330bfc14c51ab86ae1862446c0dd00c90d160c1888c816745d43e18e451cb646ac3e087bb0a4e060c1b386fd13623fcc1a280b30665441e1c0878481671c6c05980990972441c0a34cc7998e3fd28eec18d0a5a14f41c08edf1afe12f426186db20d638ea8eac69d06c21cda8d5c52721e9463e0e185769e133c24412518d84423d327dbcfb7109946261798296a30f0d4465f5183839a4a2a8b3c5130a2a0d1a88ac1d1197d1f56829868b0faa10048b34b45a3062c6c5a247d58d1e10943ea842a9adb35b488a51858dfa149c77087792345460e5a984a9147135863068d60a2ff0b7468e5153837632fa6c4cd8916b5330e1c28cc29fe314847f84773816a0aa47a044a9895227043b9836906462d5a3b9d15316710cc619983310bea1dcc0a34ee79dce3fc28b5c5050a26109a8b4c3610039459e20186529fcb11e431692b11f2741fc3474f33963239a25adc18323452d660dc811b03b12d5635d8314895328e459489c122a6459c2544a958c364872416c69d1e6512a629084a916b22ce44168b55152920b65ad85330e0e0d5c416872496b312a459c8f9316b62a545ac8b57245a467c4a587fd0f960e5c157831f15852d6e5ad8b5916ae0dbc77f4f938a660d5c314801d1f2620b634e8b5b16ae0dbc4168fe496ab48b45aa894a9e670d647fe44a99e662ce48b48b5b06de12a28b4d255152912a61c887c10f9239b474584a916b12d568ee8b54a2cf454c71f8b38a2b7075465f515799a22f0c86e51538636270289fce451cb6066438d80af227d443e238916a9e77031479d510b849a43ee17f90faa1eb468c27d8ee0a1e7105c14f4ed3a3da491a2bbc5771da5439e37e915a9dcf0ad477344c189d206fc0af817c888314ac6bd40a780be130428c8441014d42be6128ce7043e353281ecc5b1aa209b46865027824e0b4c81f813a9d631c1c75881598a0e0d2a008c31b05aa00441af8159201218ac83c401186ba00427d0c3191135311e6ef90ae8023004416a8fa08c8f013c2d6902688db1c1c1a54127876211b2008c15905aa3f54093903d03c6441487381c11356435c12081370f7e07fc338831d060e0024005801101de311c39285030c8e3e9c2f550f19a3a315662a8d0ca1cf441486b813c8ecf035c3b387aca1bb34348b48d1ca07b18a481e5077875e0ec42228020a07b056416a8cd71355049e0ac82d50cfa41dc093812321ae0c6466b903ca1af09045df507785aa19f40ac87bf135537a61738de89b63028459190750e4d1ba638384f882b341dc16a86e908f218a458f868b1b62056212ec0a104b9400680081fea10317442bf507786be18ac3918307111541ce18390d4a0b3200427c8726a0a71a2c2d8868e88db0ebc23680209a3730fc5f08cd69a17346c62c82651a153426856868a98ab099462d4c478a26191c58c47bf8f7e311c684826518a934266848c4784e6099c6235041890e494a81ed18d157511b623684469043095c41080a9036114c629884a49c2717e43388e12a05b006c00680d08fab010c3ea50298542041407c8c30a0430df41d3501d9ca60df42f3881f0db63ea280bc05301d603a40c5840924193ff63838b918a662e427f2c4db0ff53f861d08cbe9fbf0c6c18c80909d1b14bc2708e8c8f2b16243ca4fb986ea3b627dbc7bd06891dce309874d0ee5119e233864c910b18b495880cd08f2222c14d8dc7015622127d9c2d5236d2c462008b109f5f0c7c55e4f838386393a2f9c6fb0be61c6a742c49d1c661a740a28e84896318cc258477d8a461bdc36586a50efa3f8a7b7c3930f821f247b3ce6d1d1612a273dc25b1f8209640c88518908f09d442344af8d9212bc73d4b0b89d61b545854e858a4e3a127b0c3a3195d08261c082089d97014c21f81171d013b1632b90f49d57162c01783b49d13195c7b34e81814a03a273fc587043e3032651c219194539d604c821104d20cfa737c5330855328e01291669933043c81e4bc189c20f2219dc1e706762f0261dd2671876328c1348c989c9314bc6bd4b0d8a5e2c326f1c59b047a17a26eec59b047a179a6e7c22b214d1e7e13380f911ba1e7c15d4dcd8a4247c40c949fd8d8a3a624fcc9fd13f2135c5004db78306149c8c78e109adf0e9465f4c91992234ea6b6c7090e1639fc8204d6b9f5a002481e4d61815e488a6adc035103134de4378e4898bf18b4066842a8a7f317c609444d875e0084449853f0c921132690c5050aa9165e2cc85971d19346626687429a03074c65f4cf3835a0e0a62fcc5f19f133a6775817c999f057c0df81b2998f47fc0e74c91a0e634e262fc21f19a5305622e84011ede2c32603c6ff06d60e447318faf0f912fee2c690970a6d2fce566837914f52fae1b78b6897bb03fc0604bd39b6e0aea584c0f509212ab610b90ae94fb089c87f490b842e45e48574907835e074a481c03b047e41da480c7d7102e203484585ca91ff20142e548fd8eaa1eb415b48fb82264522468c587042616b42e548cf8b2a19f42f444898b62122c24485951f71231e33a88c58bf2193245ec04d01f201b245dc22f21cd228628684870a02) (ReplayFast.packedGroup 6 0x351a360c1b306462702221c05f08863a022a9c711244d130636b8ebd0e223b72259ce9b060a222a240c44700410efe1df84a2868b1afc24e89bc853311cc39a41b3853203c45f58cc7068a14940d98481225e154c5b584b306c246ac81881f50981154e36085250366331c14c8beb225e10dc1a28d7716ca18dc6638345091e068c2a98b508d83120439744b397d60dc40c08299198e0d1492d8733223218dc06980d5244a2dea240cbeb096606ce1a28a9b1c9e1b045f583450902331c0d981bf0716330a482caf105523f9a360c6c1068a2a6c1aa8cc71c9e06fc65f46c1853203c45f58cc7068a14948018fe68aa70d5c7fe8633080e1b0460a44c18c5621fc163913a89030dac59742999c7e393c1a28951068a130454d8cc7039213a40d9838b053212042a98507070a333a14cccc703922fac0d9838b06de0e1421d902f053113061a28a9b1a26331c0e48beb068a49346f080dd06ca0a645cd81a51d6a24220d2c1c902be2c040d280211aad0a6666381c9063e057c58081a500422fac1a281b30c9e0a641c987c31c8a398479281450982385c03381171dd604542f68f3f1952241432e8cac9c9f0d144e34d579dd6008c0a784c081274a7c049472f868a2daa31dc63b0e5d331e6638f0917d52c3e0dd8b0e8187306c78380c2998f0d145af4beb868a06cc5b6438da3de0e325a6c2af15992b260c187bd22e644fa1a2c32306892b061b78f411f220e4a258c107004511ae8b88954868b11ac950846b03660d144e589c31ad21fc473686bb1e3a1bd4733434583660d12235c3231592488c2358e4f09ce4662235c1b31592488c2358b691f063ca4292838b0d763d141c28beb1d82245a235cac9244606cc25883231db6393c1c581cf08d6193c7278edb0716073c098846b0a5a331c7a28389238a2d3468f8d5705620c8456044b1a4462b247c18f29036612c44875223a4460c8c4e25231863e29ea6bbc6d11aed488e19181b313960dbc4e18d690ffa1f2c7989222a3330e2c90381ce9d8334ec1b08af105523b02897c18106e242c27b4c455021218e47b4876a89630ad429284b10d763b062968fe706de0d841c987250f821bd476044b19e8a27641b38183096242c274bc5331d2d30562958c14a1631dcc578406389a616fc0314ac986462b244e44fe786de2bc41c987731f231f0427d8ec095933ad45644f1386ce2cca756cead1e613c3e23b91989e130dbc73c4f018b3217a2564c1b3139525ae2ca8ecc92cb3c247704345868a272437b89ca868b270c6b487f11cda399c4e5429985322d92127c6491e1d06ce7808f91049e2fc40df81b30a4a0d14380866b15e2387454d466b86c240aa1a2cf011f22093c5f881b303922542127cf01049e0d140d9866b2062494a335c31f1f210d167c881b309420c7c1a28e3f15690d16929829985622b22127cf1304c23e4478081b30a4a06fc8d891950cd6093c14c8b2f030625941a280b112d63fdc5db496b87261f0c72d87c10f761bf489783330e361a9c2fa8fe692cb3e440d99108853306fc4b5901912c9093e33581b31f223c048d89195037e3c4c2928b6b24620e4c3e18e5b0f821eec32a838b165e060c37e834506661c6c057824f0c1a0c7c16f8299194d19ae7c88f01236206cc2508b651f2203c40d990b116d606cc8ca85250cd62cba858c2b1063e2b227a4c63121613c4e7808f9103660e2c78984a120063d2454d81bf23623aa2789cf010366149492a919515f22cbc5b58f1316c949567c881b3236248aa929cf49153548ae71f8a9aa36306fc4114f1383061dcc155866a9e0306cc789852516be135c2a487f101da35c454d4e1d86da06043b940c3859a0d8417b83070612390c804901103ce030a189cf01062638728d5d23116c93c4e78981b3232a39e45af519586ce2cba789cf9103661494916910916be135c7898548a2130c7c818c951055e2b22801c95105522be27c8c1b3138d34de7bd8d3716a93c0638691aa9aff04ac08a90309ae7038469bc6db1b2532f62bb81d902321c22643cc87196e124c65e4bdb80ca030a5acc355248d2d561c08d7e8e133dec1c084d11ebd0d361c0818d069906ce19181b28ddf0abc49643e582ea32fa0d9c3e5254206cc1f2838b01e207648d88b0b137906ce0d9819d0e12471437747098daa3de41b286ef9cf2270a0d9c1b30ddd11361d8844c8ddf35cc8e28bda8627192401041b387ca2d5419081b305ee0c0c3779279138639e469c831319f506ce4e48b0b20063c0436a838b0a4a270c8c98e790fe61ff41b28e5b0f961cfc1cb86f50a2e1c24150871b0c1a34dc379868f097e2d640d94e5d9cba464a780c89310b135ce36a8f7b1ef20d945edce79152d15be2b79252904f3a847c747c78a2206c23bcc50703610f9619183e48cdf1de438b466b8dfa060c1c987c10f861eec7228e5b06663c0495543e5a4be48ac4e2838b07ca073c88443e5a3160f9476d844f1f2218dc6b983650a5a1c0427386d507261f1c78f866a87cb462c92a866f06ca0e4c3e18e450716149494289b9012605141f2869d225e27221f2c4e70daa150419082df17b632bc3bd81ad0b320f948ca466fa316139c36a838b0e861cfc31b85050aa2113c94285c50cde209c3e5926ca50b22fc190830305be3472937cd71121949b61c983671371498619082dea4bf)) (q (ReplayFast.packedGroup 6 0x10ec0c18b450a4a06941728f2907160e0c8e2843688770a9c05381a505ca3ca454742e585ca243a21bc1a5151242c2172c2e5086e366c00b8b450306149404984d9034a0d9c21a91d521610b9621b9125002e2d140d287010a5a0e2c21d869d0e6e1c841b082e515e202d4626830108421dea21dcca9012510de4dc8183034a005c5a285250a5a45741b390b0854f272c0d28f29153d029e0d280a708d610dc21d82a723621b14496446b95e211ac15482ab125a21744a784a187020c4a21dc0a7034a10dc8c542a7962e2da2053c1a50716128421d81a50e0e14b41c5843706b2029c1b287770a762a7c5f887371dbe1d04153921f0db63bd42fc917b0c9a360c44c44f78d9a367a053c0a7034a0d6404984d90e0e1b341578d9e887706941c5843b09430d5c753917e8877069421b89cb23ba262a157c69d1721069671f82af0e5a0e2c25084f7107e072454e88cd087603740d287e1205d20fe27b84a1071620fc7ff8a9d037e217c657483f89ee128454e84e9037e46a23f0cd13070913de4e484a1855e005c27b8b44855f024c5f587e1107e2fac15784a117d6254c41f8093014e13645988b67063e2b2c1b391d11b3a3cc2250c4a1126606fc80c896692a7024c5f58bb30fc30e2c3f0895297d720fc4e44953855e20fc4a94bb3907e0abc5b78953231e2a7241fce3f107d2e6e1588c9e907f029c1578b9b107e386404986cd13be251a5cdcb9b055e2ecc70c8bb3236224b25d9c90f231e262a4aac39112aa2a7c1b2924e8cdf183c3378876969713a445742af9c7e0aba558c4051f2d0abe1578a9d139206fc5428b4a855f029c5d98c5f15622fac15792309953136421a4ab181261a945584c5f98be262a64fcf2322ed317e62f883e952b2a54212483f812620fc4dc4c5fa3e2366c5f5c09309b21a9421ac6cd08692ece5b78b9b9396029c04986a5153e2ac60df91b2886b3c8c37240a7968a005e00b8f4b014d0ffe2f68ab11a99029e053843507fd2db68c58ab3137110d64b489b8814f0ffc21a898b014e005a1ffc01707fe272a5b5cff9069121d60dd887496af16bc31f46a980661aa222fc0c508bd2d462c18ec487430e847b044f789ee024a423c097108d2be632e90ee915b22b40494ab3a256024a54dc21923cd29fe7868092869b1c341a6436986d2024a4fec0271cfd21a6085886892d33be404948ef805223ba137c58704dd2596788809282a3138c0a849639026024a1a2c6df0689254632286410c9200842bf4945823a3bd22d9c5630b65186638086188ad311dc2b448a385fe228a265c21924d5131626584c4920b16ac74448778a4e21da438c3031e15005e00b90488d8b0ad454c430d9c660c3424e46c186de024c365890509e6398a2eec43310e112ae0c884050ae5005e93a8016886b0dc40498efb072212ac75c4017886a38fc00b81bf153112ae0a287c50956383c3f785dc886b005c21a81530a523c2c34e81bf1c660ad404983970f8a1fbc8bb8e3f063e29fa21ac017037e072471f892c802f272400b89b910ca26f200bc6c1002e272421a8b1b1d6a2eca21ac4dd20d62c6c4f4843513e51b0600b843d1636259c4a784dd012641ac58d86430d8a0e5c15086c1082a352a362c7c11cda25a47ba89628d83190c36286c1082e352a362c6c50dee259449e46c588d625143078d328d830d5414f8305060e383a21ec4dd240d005e1c5843d002e073a21ec1c31c7e262a1ffc6430d8610f420a910c814f063438384870a7a1b0c1ab83ff1bb2443200bc18d0a52121c38683811af61b0429e8529090e06343868519080610141c092331f9a13740538ec300463d7c02f8d99002e1b143dc41b385ce390a053c1550789024e049834516362d22049cb9b036612a40538beb068a024c7198b4881270d1405391950a42024a464c629019311c4064923e81270514049445f88f2370a0a5c049156503262028e33077211c40a591fa814f32b465480a716ae0d143968f4b03ae03248848b6a8193138c0c6815f1a2606ec5808f0700fa032446440a797360d14053845f16d9232e0af81bb160233a222fc38108be0d5469d445f995248b41c0845e814f2e6c1a28b6d1952057c1b28f5f249e06340eb83450e1a48cc5ab84e302a625445ac8255119614bc24380a713fa470a4a8cca906ca493c22fc15f1ebe034c5ab8a9b031a1c3457c834512a249642298b510a5e117a57cc34515f12d5e1a281b316ad176e1c0870d031a48cc449835516b20824129825505ce0ba481f92332216176c8404ae78306149c37e8ff30666358438d4a9b995a2a6c5738ca8919323240114ae783660d145a28c5f1e96054c57391ab068a2dae7798b6a95cf385c5a448399072420a54dc34516ca32b41a28a9b195246542a081b3168a138c2438153173614847738cc31c2e06ec18f85ed197e33248a782ff193e326c1098ae699870d144a84cad868a48aa54dcca9173632b42908a9b03020db47774cad868a48b40d98b452356054c271838b195a48b41aa885f1a3932b638691ed248e0d3417c8e9a95370d1454d4ca9868a271a62fc34516d9305637f88391ea52fae1a28b2e97370d145af4b7b86de3ab258bc2b512a92a261b08d3a93831a74544473588f2317a256c371095a0e420a8c15107891cce7728b4a8d8347cc58b43458d820c8c1a2472f8cf6) (ReplayFast.packedGroup 6 0x3aea235d13d1a75118e59e8639166d10ee3888b6a886b0b241a890368797005c59c438d802e2d021b4c01716790d1600b8b3e866341245a24313802e2cea157c5271cad0a9e00b8b42833b071465f40b3802e26ea049c69d0d4a3c2c5a2407f9b6a0c5a00bc01712c61fc40768d71002e0da419880b3151e01fc21d801680ff005c4b187fd0f961fd43f7809309b602cc03f8a9f0e1a0e441cb83650e8a29ec24b8f4d231a1bbc5418a93042e0d540428c12824f02148e640179c7e005c54b80b3816610ec059807f033a0984049801706de049c595911d10a60c7c3e5838c824f005c396815f031a344c15381bb1602049c78388c30046053c37c8b46854f024c00b836f054e0e3c3e08e6d1e2e13ec2798773129906760ce80b2824f00840708127114d067600b8969165606748dd8af4833b0dbc1c88093002e0dbc3e08e6d1d7e2d82059c07f01660abc049819d092e0c7c1b48abc833b258c3fe87cb033a0c4c078922d12a90c4e18f809312c61ff43e58497072e0aa449a42f18b5e08048d3863c80fb01f458a42af816601fc27b82af063e005c0dd922d04c20e2c8f782f105b232ba178c26107960e2c75442af89ee02cc03f82f1063e005c03f8093055e253405a83131e962d1426c85250126005c4a6846b0f861f1472287ef16b62df48e88ace855f0abc1e58313802e11ac3e18e4516563fcc5b042f1816613dc1308ed305e247b41a642af802e02d44a642a78552253213cc52f1f29030e1788e42816702cc13c82af00fe0da415389630ffa1f2c3fa87ef01261484083894715da1b341a280c306250d1645a810701262cc41c88fe306ca21d459442a786d2258c3fa87ef0126136c57687fb0d3a0a9c1a28cdb22490d160498361116a041c2908a7f06ca1864189cb2d223e3eba153c09312c61fd43f784db0d9a1fec34e87fd0f962cc48ce8fe3063e0a9a157c27901663c4c4b24279816601fc13c922d06260abc0498521129e447c94342af831a1c341c0904f1046258c3fe87cb0fea1fbc04984db0d9a46743739175072e2b1c2e28af705420aba189c18d0e1a0e049198313068a1c341c0818d209e208c91689630ffa1f2c3fa87ef0126136c49e83550d9a1b9c1cb85c5086a24d48c6821702ea304a21ac2c7055d0d164b187fd0f961fd43f7809309b61b343fd919d0d3a0c7c5658fe3054d0abe0fa887c854f2b0c146c4e302a63a6a13cc07f0166258c3fe87cb033a22b44aa831f169906960058ab0816701fc05981a504f20e2c587846281870d8431580c319b509e6049807f0376005c1a2838b055e0a9c65f831f06c60c0417f91651c2e322c64d8caf0bda09e41468cc9194a332c57185f517f50a9e76a87c31cb639143e087bb06ce005c04986cd0caa0a9c1668b610a4e1bf457382ff15910a9e3dd82a715f50abe00b8b2a8167069427b80170a36152c03f809301661c047a58b4509b22bd41b082af086902ce04986cd002e2d744a68b611656277c059451b95ea45a404986cd0caa005c5b08b2b1daa0d9c3e087c30f76391472d82a78306024c29386fd13be0a9a0d2c07f002e06949168b6289ef005c5b141a5834a01fc18f8093002e2d74562894117362d1c26c869d093a2d120d2c07f034a005c18f846b872e45f44a64331863e01fa0d2caf5034a005c198835916c614ec18943318f8a1fbc3e1801701261b345b08fe316a63a145a341a5802e0e045b1407f8716005c03f81d3034a11ac04942e58dee3b8203fc09300fe0dbc1988fdb1e4101fe28d807f09ee0cc203fc2e5002e146c4e189cb138a258c3fa87ef0126125c26d81a511260e2c00b8cbd070206343869233209e024c36687fb0dce1a744ce85c50626063491981a50126272456f910b1fc601fc03b8b4507fa3a6c25f8dec834b069419889630ffa1f2c412851a89ef46b44b141a589ee10ec00b81a51366245405a82a91cc213cc560451b834a26aa27bc4f70662258c3f880ed24de0cc429081a5135638744c544f78662258c3fe87cb2482005c1c581d9034a272c4e2890f1356441c28d8cbd0c920aa405a8d6b186911ae0ab898a88770dbc4b241a58662258c3fe87cb1e420b9400b838b034a19544e583551a0215dc3848f7b16aa2d646b981d8834b38fc0d24437859a03348db41a5834a0b961728331802e270a172c09310261ff43e5924082ab055429791c8854f26c47f98e110e3600ac3518330834b06944e582a7132a1c247bd8b5516b2038436d82550c990a9e4c582cd0e1a0d141c5818d0702413c2ed832a834b005c1c581d92349005e71f8016814f106c62d4017814e0a9c2358017034a14b41728f39086d0b9605382a7125a029c15382e509ee005e053809305ca11ac00b8b4509b20a9c365843b15e220943e287ef0dce171c918443b88d6344c0d28357014e024c3838017168a1494153810715262254296846f087513de15a8ab3151d11ae05382a7131510ee26c8b910c661a747de882f0fce12541d984250852101406791fa85cb0b945a580a7054e2a6221bc96915450b9605382a71532029c15381a51ec62642153c1a51e52069429682a70bde26f2153c2e5054e462c0d28093002e2d1426c890f06de1b0441684f685cb2db4153c969034a3d8c75389ce814f069429680a7214a262c95a80a7834a029c15382e51e5224b400b80a7054e))) (q (q (ReplayFast.packedGroup 6 0x309468e81ed00d21f8c13085c11a8e240462d802518aa041449f8cfb009e08544a98d531e8e31f404b80b9157b1d743a987b692a7240462d8025020a294c3c9875b017202546e5493f8bfe1684115900092030414210889b1a7e083401490d71a9a19a42c28647044e33ea2e0c261082a106c69f8c5b18aa00a407f85ff0b82354c3398f4718fa013404b80b90eba1d646dc8763249235342d880d7100710c432645c18836316c07f84151a7e00a420c89531a9a19f44018cfb009e08542e08a52900717fc74885b7045638a47718f2f22991f8e03481ed184a34743f18d47020a200c62d802501821d743ac87530f3a24fc4808d4d04421edc55e804f18fa33ec11390a6920307b40348d1d184a1f8c4018c5b004a351c08280c10eba1d2c3ac879d127e240468690630abe2b7c67d804f042a080256fc6710b6217e46e7822b1bee25a66c2864c920301a40f68d1d184a1f8c4018c5b004a351c08280c10eb21e7449f867105063d1c63e890119f6085455e493f98b6354c4b48d531a3a30946a381050506476463e81371e8610cc49f4803984a1f8c6a3810508420a4444d8d3f10060fdc5134803805208341158cfb009e01b43a787511ba61f441da855b04011f8e20a841b1a7e316c01480ff01821d743ac874b1b721d4c3ce92491a9a1f8c67d804f042a294c6a98adf1a1a418c2af82008fc719f420d8c5b082a34fc0f185b70456233c714845b076a00842ae858f20c6355468685ff1d0501a60f68c251a3a35443f18c5b004a09cc07f80c10eba1d643b0875f10161d2c3a9879d0e9a1eb49468d0d1006351c333908b00d235342c182210b9501a662d8273004a03fc060875d0ea62d6467d804f00d12d6611587b0900709cc4018d5301fe2b7c6a6866504420aea56fc0ff004a19dc2d8882f18fa01344808cfb00d3085403449018b62166c6c8822b1b0a17a2401d20b14a62d442c5858919f6353469f8d550b6e08ac02383e124021afc7cd47e39aa207b468e890104c24acc3c88c2515be351c0828d5316b236d410690d71a9a160c5608807101a374c3f18a53196a33ec4018c7c95bf105c56f8b599a7e162c61290d71a9a08844dad249100a2b02480ca251a3a30944808d47020a033449149019aa207b46128d1d082e34fc2c589b521ae35343328221120249224dac4171a7e162c0f68c251a3a0a0468685f516b2353433289b524912d660f680cd1a3a30945678d53082e34fc49181ed184a00a42c58d1d01f231f46e78cfb009e0854037c3b50fb21d5c0374acf882e34fc2c5920b102220546e9879d1b72294c9248cfb1a9a16dc1158bbf0502343446e8a8283db309468e8ce7004e086c5ac8acf18b6334407f80c103da1d72567cd1d19ce086c01384211a7e164c43183b504c243743ec8757117a2b3a5accc251a3a339c10d80271aa209c442a878d0ebe2d645ee8c5a96b334746a88ce704e23094013821b10aa1e243d48b591a8e199c85e4b599a3a3544673858d04e23094013821b10aa1e343eb8417076a34fa5aac6550cee184c2f88d5296a708fc0ff4b4d8eba1e2c4b34b4b82ea07621dbc715047a37740ff8db50dbe1aec0228d3f1aaa0edc6494b47a3b231524a9c65f12a52ca608c8cbe87cb0f940484b1f84ea425258bc4310c7d212633b8848962b046c65f481d8b0e351c63e8d530cba10cc6ba881d101642fc10683e524192c3e3348c4695ef161c2d688d1100e20246e98789040200046064ae7a186000c6064ae3984a34fc0148585117a40948604adf8f22354a567d1d918f9240e4818cbe80670ed40198c9287db49a404683ed22b12b2e01b812317bd2b263318d46958716b42e587ed24092b0632b90be92ab25543094abd804a02dc8b688bc954702642fa8c930c2600ac6df4a8f820600bc55180c10aba16143ac8d4d0f3a483c8318d0c94ff162c755827314fe1f5c5518a9301ea205c6a3809918fa2a3c6864ab38b420a2c66a4a9f812e2a7a558c2771e8d2a8e01781031f6a030254fc0f712812a4e017914707692a3e1f78ecb1a9a2a265a88d529507368c63e4a7f805e09cc7558dbb018129ee08090a28fef025c55680510fed26f608b808c92d3343404c90c292cf339c2c9802f03e525960968cbe92c708a486648498b62090c42449558bea34324a9c22101fe2f2c68685ff0b0a4304404880d0f121d5413791e919ce31f41418dae928f03046de920892831614851483f8132025c41f8d0c927b043465f4933825632fa496c11f197d23362198a68916b0f8c69f48ad851642ba453c78b235d226673a8cfa912b309467390af042216547668cfa90fb1a5c82d48758dd6018242fcd531d9631f205bc09701e602da42ecbc31136437241fd09b18f920be21f8d9288d311a465f482da11a33ea412c2111575208e8e58a5a86cf28cc1b38a308fc328cc3bdca3106d6290a3bbd0fd1485181e3038e6a8ee7248c3b6c0d5146d1dae1b9846a8e4309a462d46f9a19e33ea377ca570d4a2d12362c6a522611b061188cfa8d4737248614285963e109421580430792159414245758ace15d431a463d9ea60dd47db461996e62dd43528b768bdf09846be872920ea335a2edd2671975152e13082dc8a3714a426e904689e3494443b40c982a203220f7c18101aa04243b5876d03de391427891a289ef35bc68e44978302) (ReplayFast.packedGroup 6 0xeb41308cd121ba22dc7a3841108462c8c0f387070c9a1c946c284470c5e0ebc35b43ad9a3a01a422187f70f5e33ec10787e31a8e0eb4686857b18b600b408180c10eba1d643c5879d181a1574850457b9a3a1ebc67d820f128d0eb63fb87e31a8e110c0348d1d1786316c016810301821d743c5874b075a31f43d78cfb041e15ea3d7c5b110f10eb60f38be517ce014c85687af1c2633ec386820f03b634fc1d6803d1be637623fbc7e31a8e110c0348d1d1aa6198442f826122ae00ec2d081ff041a08a467d87f71a1a43c42fb8b568fef168401d81ff045233ec8828d4d1786316c08191d918fa10cc3fb485f8fc6351c68e8d530cc2110c034885f127e35344b18d0d0bee2204210889b1a7e08341148585158633ea4b1c7e31aa6217c49f868d0886351c68e8661050628aa49fc7e31a8e110c0348d1d241e44146868291110317dc62d90630206026449f87a290bf1f8c6a384431a3a339c42f8d4d043a09be137896290bf339c3f18d471a3a354c330885f18fa03f456f921319f5217e3f18d471a3a354c330844310be33ec107888112c7316c4a3c4211217218c69f4881805a040c5e980c090bf1ebc03447e3888601a468e8415083634fc62d802f0fc600ec2d0885f04c2315488281ff1a9a08a467d88811aa63d1c63e809701ea242c556488180d21f8c22185a10076217c13081ff045233ec106841b18b6105469f802f1a3a220463e809701ea42ec485d17901712206221885f04c2106c5a38d1c90bf110c3f180690836316c20a8d3f10be354c4248d4d0b0a220468680991525220603487e310be354c4248d4d0886168401d841b18b6105469f802f1a3a0a0c76581ff18fa08a46fc890b19f5217e22187e30b4201a401d841b18b6105469f802f0d4634341418b528d47026435180be8fc7110c20d8c5b082a34fc6688b4d0fc6354c221841b19a2316c20a8d3f005e01a468e8df9017e31f404c8ecb1a191f8e221841b19a2339c20a8d3f1a3a1f8c221841b19a2339c62d84151a7e00bc0348d1d12ce1e1c3c68dd30ebe37e405f8c7d000a1ebc67d820f216d1ebe11b90c8888701a468e8d510886217c6a686650f5e351c347888118b609cc08189471aa6258c67d908d18fa249c4dec113197d251e2c18b51128e205c001893f8ebe02f2440c7af1a8e354442f8d4d0b063474332844300d224fc4b18cfb042e16b45b58491110231f468682811e8d24fe42f87af0d1e351c68e8d511a9a199422180691aa617c44de8261256624fc67d821716af17745aac86918f924fe6a98d470452223c49f49bd9aa2354c3d7907710be1a3c68e8d4d0cca01a4221803b03c62da404e810b00a6008c5aa89bd19f52d56029803b17ca2f9c114808d229213b40ae91588f5f354442f8d4d0b063474332844300d200cc62d82730f5e354c4b18cfb042e16b44408d0d1d9631f453fc0f521191ebe6a880690886217c0198c5b14fe34741398d4d0cca17c42d58b511022205c3a68dd30f3a1fac3af87af16aa33ec10b8aad24062d5c15d820118fa343421880f100963a025aac03b00ae08a4481808d18fa03c404b80bc94ff01a468e8a7f116900ce6a88d4d082e00cc5aa8b6b84c21e449594b558b063474332896319f6085c2d688811a1a219e1408790806734fc6a88d4d1a3a354c0198cfb10ce26f610b89048067048c01d8d5100ae08a4045803310cf098443392b28067160c5a888151b7205cc019485f888601a4121885f137a16c4424842920fe437c510c3051f4526f642f844300d2090c2cd803b17ca2f9c6a989bd0d1610a483f83e90bd217b42d981691f4526f66a88d1d10be316c0348443220a0984121803b07de240c63e809701ea02f43b0874d0b130c1c90585891aa9240e02989bc90bf01a4221910504c2354468e80cd050234342fa885f1092351c3338307060a22a46aa8e9b1926162483f86131a7e20546dc8dd490930fbc424485f9a3a110c03491050502090c06682611aa2354c32d885f0d162da4029890290bf34746a9865b1a1a01a41f784170c1234fc63e8a3d0b1637146d58b5484df040c0168c0f04dd110e68e844310be1a3c6a88d470cce28f2440c5f51fd64812105c5bd0415110e6a88d1d10be351c3338ce704e21634034844318b60a7c2148103005a41fc06089470a5e1d846a9842b0e9a101430985f51b5a3432221cd511a3a217c6a3866700d23dcc67382710b1a2b7c67d820f16d6354c2488c7d088634342fa8613102220543ce878b0972000c42a444388863d1a248c66701fa124415d8dd72115110e06686050142079c68e820f00d22f945f38053088622c412592691152220451086092292134c01191cf02e61a5c7214b6b841e09c42c69209102220546e9878b216e000442a4b699aa6351c49fcc7d1e86233242fcd511a3a339c138893f18b60a7c016885f19f62b7c6a68665043a09bc84c878d0be217d43af8d531a1a02fc04a8dac90bf00b468e82710b1a01a410788550f0e1e343c7879d0ebe1d34946885e95bf4404034485f9bf2482c42f8d0c927f354468e8ce704e201a420b8d3f0b821f8e6a6821d10c517066738d511a3a09c40f68cfb041e218a0f6c057046e2b2a034cd1d184a07b403487e304c217046a381051202316c62a85ff127e353411089531b5e31f24a9c025012e47a48b680b8927f)) (q (ReplayFast.packedGroup 6 0x33ec1098587000e354c85d87930fa2184462d802d03e118462c384211a7e00d41da41739aa601446a685ab19ce161c0348007000205cc686826918b6106c2108d471a7e197401a83b50f9e1f5c3f5880d15f2172c63e87af215d05ce0288d4d19ce05cc0038d530002426c63e8bc31b96316c04a802d0b4a08bc3088d4701ee197421980b90ec211663f284588c231a0409782da8b4b3094857848381e6254a028c06919ce05cc0038d53000219fc3178cfb00a234341348c5b084234fc1f58c25049212aa1f5c593006a084402791e3216d0146000800719ce05cc3178cfb0cfe354c84d8c7d00a2169462d883f005a184405c875d0eb21d2c3b190bb01ae08341088431086630946a3812f07de2f1c1f583a50905184607980f7184a351c65f83a5178d16965e1800683e74404612413f809a03ec06b406999ce001c0348d4d0b0e07cc686813f19f6084c4a38c5b0fa64054849413f800e16946128d530bee05cc000813f08361ebc01b8121103a03422d2c9fd0f1a1d7c3eb87d3249216920f9cce700d205cc0f980068b4b34fc203c42118b507ce6738d4d1786372c62d8095005a02fc453875c80d3339c0b980071aa6000433f80691a1a17dc0f9820d080e33ec1088c25095604fe62d883f027d12ae09082da880f001c0008d53164231f46e287a10f4636e43af87d318b6108469f80350b260ed20f9cd0d1aa62aec1248231184a33ec73a90d118b61e4c210878903b634fa034c001000e339c6a9909b18fa01a445d8cfb00a20aec62d883f005a02fc3ae87590ec602dc69f84151a8e10cc07b80d6816f1e2c2c981f280d3001c6738173000219fc2ff8e910a66426c63e81e70b2a354c5f38c25004e01a462d80b70eba1d2c2d28211112a33ec203880f0b6e00842558dca8b4b2aec85d86c082e7001c6a9800104c20a3c13e8c5b1a1a20fc2fb813fa46a1f4a003cd53000235442f8817304c2001c09f8d0d03be09b41358c5b19ce227c8aa823b19aa35346aa8db50b0216ac3088d3e827f09846a885f1027e08ec8828cd5163a36d46a685810b4a33ec69f85ab1aaa0774308c3a90ac30c1417985611925132e0ee86570b5617c485b92650f261ffc3ee869f0c2104fe6a88ce704ea0aec62d400782e609846a98d510be2000461287e3000e34340ef826d18b6227c6a685830b56195c09f8d3f102e00a43f4820d228a355417986911a7104fe44f8d4d1b6a08942658cfa800f30946a88001163a33ec0038d4d0b06086440b8db504720002003c001163a33ec02781dd113e166c11e8c5b03fe36d401280451a7e10a464983a90d0620b463e80f3012e02e43ae8db9000e375409f88d91aa920b608e82da8fc730940b982611aa635442f8800119ce163413a8c5b0fc633ec108885f1a9a195c2eec817082e20b46a385dd18f9217e1088001048e2872416c0431c451f8e6a8817319ce09ac686827518b616341308d53000218fc6a690af0cae1f8c63e8817082e351c7a186851199205e61289b51a7d1f8e62d80a104b615b41168da28c7f0004317c2310f6105ce6a98d510be200040b98d4d0b56195c5a88811102a1e743f58db90c5e1f8c61287f71a1a3714861863f18fa026421880531932316a3fbd28f0b4a169c6aa8d3f1baa0c1464947e38c5e354c5a888170ebe20546dc88111ba6492469f87e3070e33ea3f1c001044a2c746da8d0d0512316c04c8025017d18be6a98b51102e1d7c40a878b10221e746e9800119ce27f4612862f1a1a371463e87d318b61ebc67d821324051f4e0168dfc8f5f08bc0298c99080e1822317cb51102a1e2c67389fd184a20446e980010c5e33ec10992292176316c63e827b10d118be67389fd184a00041178e2f0af6316c01691ae8af709ec7e841739aa2354c0008173113e166c11e8c5b0af630949478d0d0132430c3d1875f017e02f4015802f01e2324c69f830f20fe0fa42978f0b012115ee000889f18b6354c012857b047a166c2f88b1d04ee33ec0ff8db503ba16bc0228d3f19260ea42c5830705e635542b0cd3904df3754348856082e735446a9800119ce09bc612844318b600b40b9857ba46e343229bd2a7017d05ce67380011aa635441378c250886316c0168249117633ec2bd8c7d012e1ae405f8d470eba04bc1f7878b012205cc29b8c928af7092408a80531d02101c04680911ee61a0c8a8832905bd110e1248ce70b1a17c45f28be702420aec686844318fa37143d2874d115248243098d470caa0fbc565915101221bac80744438b1a014c3048acb07d2351c69f83ada41200d43e983b48577048401b8d9484df339c2c68d5304de316c15d8cfb19ce00045908c7d012e03cc47a426f8b1a354c00080691a1a09bc67d82bb809e08442d78e09040109be013858d164231f46e287a10f1607ca034c00104f62892000c069088609bc01d85a1000209845a940019a3a1f8c6a383ad1a9a19a413787f7088601a40008c5b020615ec6868099017a1d7c3d682bb041a085c8668cfa8af7168401d82831e8e07fc63e82291059000668e86690842226c69f820d0452161467d85ad0b96201c4048dd30fa2080400083b4875b09bc3fb87e31a8e110c0348d1d220a090c13082911bee316c1f48a8f1a7d09be221915719ce34741d68d4d043a1f8c6a3826f08850eb667384430fee17e43f185b10ce2) (ReplayFast.packedGroup 6 0x33ec0278207082a351c08080b922da01b2103c001000e00bc00f828b1566309433a85a10bf218d405f8d4d04de102467d40bf8b620eda04ac2391135007e0038001005e19d45f28be719ce007c10680b7184a433c67d82131a9a16542638df720de0fc41f783e90dd6351c69f84d3012a00d42c983b51a1a1f643b080bf18b609a43e940bf806e048493440b799ce17e433a8067042242bc44a8cfb0b622c844b4401f99ce00bc0038001003e309405f8d47012a343405b8c5b005a09a43e9875d0f1630340ed85871a7e353412483e91bed02de8678cfb19ce0a3c09080b718fa081c6a685ad0c2247846d342078cea092416d40b7851e21a204ac02f000e00045f28be704fa426c5e18dcb016e31f462d80950a66107407b88b71a7e25046a640bf805e001c0008be517ce105420d84191a7e316c05b8d0d04d21f4c80a81da816f17e433a827d100239ec383870d0e7618d200fcce7000e00040178067016e33ec02780bf1a8e007c686820718b609a455e87d2840f013c013867508420a3c69f8593076a1f643ab806d01e232fc1d282dc803f00bc003800117ca2f9c0f3827d21362f0c6e58fc118fa316c00f80a90b4a16542d88f77116d02fe0338ce7005e105420d8d3f18b6164c05f8d0d04d21f4c80a909e817f00bc20d8c5b0832001c2fc80010cea2f945f3827d2136372c4008e7b18fa02a438392930b4902de0338007005e00042de88c7080202dc84e822d040d02de000802f000e16f4463867508363a8c22d8c5b18fa25ac2d2402f800e00046a880b71a9a160c01c8c5b017e0ea410686ab184a00bc6a384290cc6169c6da928f060a09845518d0c805f001c00086ab184a02fc1d4820d1aa202dc6a6803918b604bc33d85610c7e31f4686809704da12e43d1875f0b0a00bc45a83e48d570ea410680bf0002001c6a880b71a9a00e462d8025043233ec8538b1d18fa343413685851b921aaa1d4c0bf0002001c6a880b71a9a00e462d858307523094867823b19f616b43608d470852198c2d38db5251e098468685f51ec9172e40585ca8d83433c67d823b025e19ec2b08c7d0c7e34342fa826d1bdd18fe13b82da8ac319ec097843f128a492c16f837f202d0ea605b8d4d075233ec00080071aa200e462d80250c7e31f404b80f30ac202e231fc001000e354405b8d4d0072316c01280bf156234342c285618eba120e3a58386875300040038d51016e353401c8c5b017e0894853848318f902fe05b8d4d000e000467380bf215e084c37c40bf8002001c6a880b71a9a00e462d802d04ea48a43c6875f0fa602fc0608d0d012a025c3288c7d03be351c0808c25197e014c7b988e083bf19ec4a2882f249616e47bd40398b06014468681df0bea00e467382890c7e08348a28db51aaa34fc1d4869f184a433c67d85ad0ac11a7e10c8a7d19f518fe01c8ce70512014468685830c7e309409090cf047633ec16d865521522d5231fc03919ce0a241378cfb0a6e351c54d88090fa208e49248db51a7d14de20b8409a3ca34fa137c5bd044a429c1038db518fa012c69f924900521f643ab806d01e203ec39782da8073014468685f504d6039c61290cf19f6084c8678cfb0b5a0144686826b0bea160c6f78c7d00a6326421f8d470cc6184c40a878b10aa00c401c8c9281cf160c4fe878d0f1e1f5c3a692490c2634fc33184171a8d02de6a88007000219e42d8863f19f609bc62d8409016e378c3608001000e08342cd858f1a1a09b404c80250a6d02de204820d0002001c31f8cfb04de316c33c8d5119ce09d41088c25016e343414e85f50fa61d643ce87cd18fa045416d40b78c7e33ec2048ce704223094000800704de316c0168d5104ea08342d886791b26039c63e8d85012e17a405f85990eba02dc69f40e79b261004718811500a620bc05282df01ce10ac1d28f7e88130004003863f19f609bc62d85b10cf235442048ce70b3608f46f1858f1a1a1a7c360cc2510920fa4214469f809e00942bd875d0b09163e13b86052001161604c826d017d15ee6dc87531d561edc69f83e11a8d102600080070c7e33ec1378c5b0b6219e46a88275005a48a43c6875f0fa6030405f8d0d012e364c63e843f161a351c214810120fe3092137c5b10cf2354444f8ce700a234342fa826b04de08341088c25081231f43e687a1016e15ec69f40b7806a02da204c121006e19e402986091162452470082df159632641f484090802141c212426f913e339c0288d0d04d616c433c826f18fa49143c3871903b6309469f82490af70fa4780426f8cf2043c123817385be01a61d28fe080a318142bd40078002354c0038051156630940348d4d02e633ec10c81f118b620fc01291e521a234fc3c984150eb6351c08080b883e316ac612841b0842351c69f865d0b0a23fc924417380d23534000800700a22acc612828b044a226c6da8c5b1a7e20fc2c290a314f603c46a3868105b501a6000800700a216841458d53047a07fc6da80451a7e324c1d480691a1a077c2fb817319f616bc18382f31aaa34e42c7826e82e7014400380010516168411e81ff00124392034c051000e000414585a1047a07fc005867f11aa4534299870717d101460038d530002339c03480511a9a05cc67d81f118fa426c686826918b6106c3088d470fae197440688d083e3339c0288d4d02e6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x84c234803318b609cc55d829b1d962c2463e44699a3a085c6a88001002e339c1388abb052e3b2c63e83df9ba22ab2109c6550192353468e8217184a35442c182130493316c07f80250c8d084e34785371a9905ae6128d510b0634746738271207627f2064cd1d1aa2000400b8213088611a461283ef0cee351c2488c7d137a354468e84430b62437c69f84a3049200ec0f1800122920c6c1ef86771a8e16c45f38be5002e2b64452893708a6159c0648cbf15aa2b5c0b586491aaa1a4c82d44a390c6339a1f7cd511a3a110c55d86550002005c3458d5307de486463e89030c1200ec14f446988862aec32a804f0246354c33b8d47020a0b043d587a70f161d4c3ce871919ce09242bd806d18b6000c14084b91a19110e130827304e2316c5df8ce684273474107821519ce3094182803b0b360c1c6498d550426414c86f85eb07e334fc1f8849309462d12109cbe717ca0fbc2f58965115249a42da412f9ba20e1a068c26101a101fe283927e805b110c6a88cfb18b6084c03f802d19ce1bec1648db519da10a2016c02d24521e343aa8251184a04540978c7d108e351a128c0f1009e01b203fc1730002005c2218c5b1aa2094416682d515de09d403f8ce684a3195423486df0426000400b844318b633ec6a8856119ce185c1288d4d0b5a160c2e488090ffe1f4439d831d126d1cee2c18001016a1fdc4aa45618caa1b7c000801704ea158455d8d4d0596177c56944698426000400b844318b633ec6a884690e7605cc6b78adb0ebe30943c9812f159235323afc02501e21d643a8875b0fa23aac69f8db504c209dc686809901751cee109844318b633ec6a88ce724521e343aa873b01e21e843acc04f04591cee0b984698426110c62d8d5108d2339c3af8d510886316c109846919ce1cec30bc65518b633ec6a88001184a009430b8d4d0b061bec1658abb016a191a37dc001002e2afa30bcc5b0d06185c02384288c2f000400b86830b36351c0ff8101059624da234c6550002005c13a92290b1a2aec3c782cd05961d3456c8add2132185c65f86fb0e2a392c0ec869d051a2b5a109cd5119f6110c62d82130f46084410c802519ce35342cd8cbf0ec203c409881191a8e31f404b86b91aa6163c686826d25510f961d282de8427084c2218cfb07ca3094499831d0d810f9662d8d510432353434186791a8e354c35c8c7d197e0e9408c832303b1084e2218c5b19f635443ac83e519f6084c23487a3984a24cc39d446983c608646a686830cf2166c6a388971aa6415c35c846918f91d662218c5b19f635443ac83e58ec20f943d0c93318490f96108821919ce35341f28d53197e04c408c8d470d7231f23c9c59b22a20f942f6928f1a8e354c1f48d0d0cb213fc69f47619ade0b7a3acc44318b6354410987590ebf0b3403f475999f61d6439d8c2484a31954000801719f61a0c33c859b220a351c6a9928f04c20b2c2d785f11a1a0264128894916761e9422992148eb3000400b82191a9a1a0c6a38101197e0e944ae896112b2136c7ac8812842733ec6738211042630946a686830cf2351c6a986b918fa045439dccbf074a2d2a395c5050e551a7e2828f7c8957141c7cf4443888612ac028827b1aa2354c34f810f025231f46a38fc1086619642248b4e8d3f09ec16d44ab88861a7c08781290242354467d8d0d18fa351c61284ab05921cec673889f1a9a160c10c866321511cee1358824895733ec00080170242309439d8ce7051212aa39dc211157d1cbe5cf801714dd1a7e2218d511a1a01a434f44ab99f6227c6da8d4d1a7e47942558c248d3f33ec00080af05420b84130828919ce1a7c10886f9984a1b065a58cbe8d3f005c56d8ad9126e148422b90711b9a4914018878710a9110e221805104f6000467d8d53002e1a7c087812905aa31f46a38fc10866112459b469f80a2354c050827b1fb203446738043006e34fc1f58c248887110c44f800119f6353400b86c10252048416a8685184a1a7c55f46c1851236d469f889f1a9a35447ec803923ca1a1461284712421110e22186791aa200e46a646ab881e380a2b3cf331cd214cc2b38c090a262a52221cd6f0002354467d8d0d19ce354c00b826b157e08441098c250886353234dcb3b0ca7005c51d463f8b3620a2308c051227238122c8c5911a91131e2638d428ac316b42c385c92072424a29fc5610a7d169663c8c2f04ea31922c8cce304d6341a2b0c56104260864605458598ca09ac636456199c6308c1088cf888cb182423291f8898f34141358ce088b71c0c7ea871c82ef03ec637416b82ee05ac269441983c63af4741826f85e61a6a103c26f040d0fb63778a5884b3098412c43e58b36207a1dbc54324b906e676181b8875316e4329433b8c92008432286411d2a0cec6b6426f820a03fc62842498b62166c2f540098012308407e8bfe817f02fc63140c18076164205ec0bd00060302116c02500d9081e5fc81031851048e6e88a52817f03e460140b98b6e1bc443a409584e2352201ac057006e048c1f6402f8b2600d41da880511a1007e2c690970e31002608280f918e9001e0f3871120e900060008007005e19d42fc801f15660a2c2d08c250c6a02fc6a68095041a08640ff8cfb0012432a04ac001000e00bc33a801f051616842fc8635017e35345598c25012a316c41f802504de) (ReplayFast.packedGroup 6 0x7c61240039a1a000400b8d51005a00cc0018d1d256600d414d80c1214e31f446e80e70f3a35343d382b9057a08840788c2502ee32fa060c003005a354468680331a3a4acc01a829b0002005c6a980e71a9a160c2d580c10572172c3d540c19a3a2f9c5f2802d04423094060805702de05ec8ac40c1805a24b406040e78f6200b201acdb5157634fc01a8bbf150235342b1822121da309201ac4ff18b500ce6a88d0d005a339c13580031a3a0a5c55d80058436087461291011a99000e6b78001002e00b4001820d000a089411582291a3a4acc6128aef03b60a6c63e803311f21a3c6a38105127a256a019c68700e100160018d511a1a17d40008017005a339c1358aef053a0a5c118822f1a9a039c61240039a1a000400b8d51005a077c0ee8d1d25662bbc14d8003214e31f446e879d0f4e0af407c80fd184a351c424803280070774000801725662bbc14d8d1d1a1a35446a9803501e20af43d587a70ea61e7486188dd0006001463e810b00d6309201ac001002e00b40ef81dd25662bbc01a8d1d17ce2f944ad8cbf03b22d2c0b68179184a16fc07c8a82806b354c14d92b31a3a35445f38be50d1600d45678c2483bb00b487f81df1a1a00b487c8c7d00e2000400b8d510426316c1368aef059a077437c4213913e0a24342812905ad077e01690ff0002005c6868d5119ce09ac5778297053a16342fa802d0c26354c6a8826b102220543ce878b1b8a31f40878b2105be3534342846513fa30920bbc17516090026004817718310776079808c825f098412d402d825e0c64016416b8b061e446ca8d53008600dc40b412f8002005c67d8d51005a08340b58d4d03be3474332812f18b609cc577829f047e000400b8c2501fe0b0424187aa825f05ac6a68d5103be34743328001002e33ec016820d025e084c0ee828106d221a40788c4718f907766a88d1d0cca160c68692b303b9084e097816b1a9a35440ef8d1d0cca000400b8cfb005a0834673827107be31f408586c0825f05ac6a68d5103be347433285830002005c67d802d041a3094126804f025e0a041b4907901e2311c63e8f470d0e354c471872f175217c417884cb0bae4992097cd511a3a19940008017256604ba0efc02d048a00b461282390426316c0b58d4d0002005c67d8d51005a0834673827524522bbc3c7829d0e9a1fb42488a9b18fa351c0ef8a88842705ac6a68001002e35440168213024208ec01b8d9519ce34341358aef058e00e46a9865700e1084e6a68cfb0426195c01c8d52842701c42c1820d058e00e46a985f10bb9076e68e8001002e354468692b30bea0fba0b5c001002e128c68e8d5102d6316c139802d15de090414f416b894634746a8802d02d6195432d86671aa6351c12084171a7e16c468e8001002e3544016820d19ce09c40ed8aef0f120a5c3d4882f18fa0adc07c85c1184905ae1208d5119f6347425c8c7d0002005c1068ce704e22bbc14b816b049630920b5c58d04e2000400b8027042620646a981051a8e19dc0b544b98002005c10684b919ce090c612879f01f2343415f87ab0e96294c4338d528973000400b827105721eac3d4874b0ffe422c85c44a3848e00b2248d2290f1a1d548f4446998f2099c63644439bbe294a1f8d2451bc90da605082811fb102a628c833d01521942124c73d0c163a520bbc1771a2902fe05f8ca683bf077c856416b8b6220ba064c02721b21c62046c949002e248a038c369147901be493801712b500b60168d5119f63474046806f1a9a199410b807102d62aec0648c5b0536092453f8c7d1d9624146a942499a3a085c62d8d510cca351c081908d127626f463e40c99a3a353410b8abb1aa219940648583050234340eec5f5158505ae0168cfb011a01bc6a680711a3a3544064803b04c24acc13981ff1f76316a064cd1d042e35443328ce704e22bda038cd1d042e354433285830b5a309403880c90492085c55d804f1aa2199445585830b5a077414083071a1a1c8c6aa85f5240a2bac3589264819334746a88261256609cc047cc5b1f762a02038cd511a3a19940b5406f805a33ec0468d1d1aa2023c0378c2500e22b1c333865b1a8e21246a9407180de30946a88d1d088602340478abb19ce0a7c0388d47082e170469f4071888601c41f4890a80e3199c572406f811a000468e8d51019201c46a380170886023c1098d530c7e0f8469f80290b16013c03743ef81f2423a038c08f0886005c333810505821eac3a980708193354468e8443011e032455d42138cb6048a064c04f1a3a35446738297004e1c643c3878d1ba61d54529806d117a354c0828c7d0b6220bc6a3408f841e08546738c25060e0c141798d55192634e4348808f0dbe084c1f486a91a7d023e6498d550bda0fa41f8408d9a3a354432a80c90dbe02346a6868f0d0e16b42c182172486172463e88071ba61e7404784691d9600cc686928d18b5023e1c38c24811b34746a88001002e177c22182131576128c61283ef0cee351c25c914b053e0a6c01d849118fa014c05290ad011e02346898329114a3baa25ccd471a3a3544304849118f9128e2ef8213088619540918d530cee351c08282c10f561e2c6dc871911de339c69f8a211b8d084e5f38be5041e08546738c25064600ec37886eb011e015442040c98caa34746a880c91a9a1a3c34385ad042e)) (q (ReplayFast.packedGroup 6 0x12c0538c7d00c2343462a85f721d2418a053c655009a025c21980d708b21da2019c111014e00cc08880190caa34746128001002e000c07c81f11aa6048c15f87ab0ea6092c6a68ae305820ae61418db484970134001867d049a351a0f8c0f9009a19540008017000619cc6a382bd0499044668e8c250006044407f81050337316c20d8d468223066c6a980a703e2017410680190caa34746128001002e000c1258d4d0d1a16ac15c8001002e17dc5e582bf18b61e9c04e81110fd62c5c074419b83e2066c05341f1841a006432a8d1d014e3094000801718fa03e40f842c199ce009c45e42bd8eaa1eb415f41f1857e1eac3a988bd004e089c6734019814e0c6487c83191a3a309400c8d4d0442029c0018c7d01f243fc6a9865f15c624ec0f88415026d048e68e80031a1a048c5e5889b18b50ae6686826ba3b20184130817719cd07b662d82610193025c3b38dea8173347400080170006343404d80d70ec61e9c15b841b18a900660538be717ca000c2db85950032083405c85e68033029c2db8c25003203240f68da3049708d405341ed9a3a354c6a38661000616542db8c7d086608d4574844b0bd103262db80c918fa08d46d140c9800616542db8d1d0002005c07c82350bd207b43aa87ad01920ada091cd1d0002005c68690dd2165006600182350031029e612800319f6029c13582d50cea1a04168867f1aa6351c6a68219057231f484d8d0d0496048c62d42b981f624d2135c0a70caa33ec6128001002e000c68e8215057235341358d5314a6374c3d382bf01fe07c462d426b99f630940538d1d057235342d682150caa013c0008017000619cc6a38105188e31f41358200857308540008017000619c433e8d530466351a125c219000620fc73a833f19ce09846da84088427000c20d8c5b184a03cc65140a79ade029a091c00311360a3c7118ce700860fac69f40a7863233ec6128001002e347410a82131aa616bc52982330f32351c3f680a71a9a197c091824b0b024302053cd1d042a013c000801700061654053824b8006032620d80c90005084e67d83190496309468e8215009e000400b8003042635342d6826b0572351c0828669058242ac12642b9842a013c00080170006029e10080ff014d08066f3820084d709847a390dd1f423152109cd1d042a013c00080170006084c6a38105045223f4126c0030f6e01b462d80271136339a125cc251a3a08540008017000631f407c824b1a9a16541208d5314a608cc6e98d470f4e0adc20d80c9a1e20324668424b9a3a309407c82150002005c0018aad0f2e374c3aa87a7056e217461291e918b5090600185f91bee16c44b44029842a0f840f68d3f0e9e1d440148dd30fa242e42ad83b4846f013c001838723ca1e5c69f875508421edc62d4233820a07ca114cd1d000609847a390dd12023152109c5f9087e3e02105c5950b62221c4634207882a10220f9c661088507b61f088bd005234fa0f2c001002e343462a83f080c30a0c8ec4019a1ca00642db8e290b2a17a427581e50bf2122485a8ebd00c1077e2ff82830b4240020eecc6d04d23192085c5a1021615fa0edc5f90b62119c6fb417b974e005c5394169a1124922054c5410e7202a2085d17b1be1030608580c102d105de2c38027103105be0b191f682d70ebc1d884808217042c617416998de03dc68a408f8bfe023c400410b989203f462840c9850617fc800403d87d200f42f488a102d216ca060c10301ea31d2047c7071cf5015e6198c4f09263162025c207183231240808d1480731ab46f8402d994230da002c6b71e29000e0168005044e00b487f802d000600ce87c8c7c800735440168003000a2c7468e8d530cb6000400b803304c20a0462d80f5057a1ea43ff858880672c7468e8001002e223c6da8c7d1a7e023c2c5865b04e603d49058dd7057900160028319000a08346738d5100663474138802d0072082c0cd804b00ae31f461280f9019100e60198001002e354468e8d530cb62cf46a880331a3a354c32d8005041a339c1388001002e00b43438237184a37ec38c400599ce35440198d1d04e200b40028abb053e00e468e90ff1aa6196c56340399aa234742c6827121fe354c32d8001002e00e2002cce7000a347201cc6870d16432420b81ed18fa34fc61280f91ab500ce67380391aa2000c019805118b600b41178c25041a0302019c02d0462353410680031aa2354c2f8865702d600cc16182cf021505ae01682311a9a35446a98657041a000c0b7816b163e316a0b5cd530cae000400b827b02d63f04087812918fa351c2248433172905be1068001002e0b4c163816b01ce2bba01ccd6f0071042e0b580e784ea316a01cc001002e2afc01687b121d642ba001cd51005a000c01c80e71a3a19945ac8d4c81cf00e400186551aa200b411287b11a9a198c6a38d6f044a33b416f4039800634346a8802d19ce09ac01c8d1d052e19946a682351576086c0f9403999ce000c6a8802d01ce0834118822f1a9a309432b8d530072316c060c4910181039e6b78d0d1aa2339c13580030caa000400b8aef053a033416f4003805a000c1138003041a354468685f50002005c0168ce704d616340198d1d0216039c6a9410b85721eac3d3878b0f3a2b9a073c233041a30940ed80c1833631f201ac7ab0f164032019c20d045e) (ReplayFast.packedGroup 6 0x6dc27488af1c6e2c6c5c440d780de005c0db852b1e4e38dc548406f80de06dc71b8a3281ab393482686e080df14ac0db84e920d622bc7938e37214a035c1b0835715e2284403780ef12460354523876d2251035606a9129146101be0378a4b14d20aa482a40d7836e14ac06b8a410dbe3c9c09140d786aa14ac0db90a51e4e13a44578b1b01ae03bc0818a62849b06dc2958f27142106de0db901b039a02cc4ba424194ee005c5d641b78a5606dc2739047040309044dd41b7836e09ac295845d0746155a0dbcb1b13de243c135851b04d606dc80f824d168a2c6c1ae834f06b627c4352827d135e02d46db898d0cde274a0dbc24d04d62d141ae835b036e2c6c4f886a5163608044d541b78a562c6c0e28ff70aaa12fc1cc89e9038a06dc06989f313da3da4578427d87463fda135c24d002e2c6c59a424d963628d2125c51324e5090658d8004846f208c52a42358dfe0cca0a1c149028508ce00b8a3084631a945cd422d802e28e2114ce351429089e5538017143108864978017123d086e79d842882af263c0ab89e2819f033c1e342139f0a21ec07686a517322d12103c1832309080648981f393e613c44c841f18d8a00ca0f6c463168507961bb8a9083b70dd4774419b86ae2c9a0bbc30d13b505a64a1898e8223005c1558a248207005c36683970f8a1fbc7f1810306da0442081c01702d20c345138103142d05a600b8a291432040e0ad81028247013c00b8a311daa1f0c72d87b3002e38f4088ca19061a285a085ca39061a28d2081c60f0556448c77b84f51d6d03be00b82ab056a248206bc0171479032622080ee8177005c50840b9802e290a05bc0fd02062fd2053c1011859026e21c895e80c3279c4f2923d13b9013e00b8a3e806b005c52040338a464582014c01712e9009e00b8a1c800b005c51a4003970a2e3c5c5877d171900060028001004e006459482de8003009c002801905b230940008d47005235340028c7d00660134013800304c20a2c67390af13fa424412640298052354c6128005004e006416c8003051e00d462d4029804e0902000cc25000a31f401980270032000400b80030052013c17088ad126d00a661280050006106c62d802518fa00cc01380190052354c02782e104c209f46868dc51b923a1a027cced000900d6001827d051634343d8889919cd00a601380050032309400080170006076c1708937051602da013c019184a000400b8003004e00a401a8d4723be040420383f6806b00a46a680050006309401380190002005c20d8c5b016a2bbc1458ce713fa1e343eb9249082a34fa019c0610005009e00280190006009c84d8d0d006a08946738033011900d667d8c25009e009c10680050032000c59482dd04c20a3c62d883f004a02ec8b6822c8067000400b82c5021e1c845774027800a0064000801718fa00d467d82311a9a026c6a980271a8e19742198b8908962e52013c005006a33ec1188d4d044a339c6128027041a00ca04dc005006a33ec1128ce7184a009c63e804d041a000c2fc85bd0c9a10c40538d0d013601b4759874e814f09f42174035841a00a46a68c25006a08dc6a34035842631f2014c247000b001468e8019184a000400b80291a9a088455f4029800a1ec46128d1d19f6085400c8001002e2afc002c019000a03c465f831f03b10016002820d1a3a30940008017000600a46a380a71a9a19a413580350052351c68e80a71a9a19a41068c250002005c1138ce721ba05da053c235006b00a46a38005041a347400c8c250002005c67d804f0466354c1148aef006a048c6864035809e000400b8003056e08043d587a70ab6157c3c5879d201a4284673829118b500a60028019162a0232002cd1d003230940008017000631f407c80051a9a00a46a3866912b62e2409b842107ed00a60028d4d1a3a31f410680030052354c20a8ae2805300a468e8c2518fa03e4026820d0002005c00180351b222f0c217843103d900d62de80030bf2347407c804d041a200c05c4029800a353468e8c2518fa03e41068001002e000c67d8b0f040e351a002cc7d041a347400c8c250002005c0028d53005208ac01a8d470cc22cf201ac0030836339c0138d1d01f2000400b8c5b19a2025c6f587a90eb602ea014cd1d18fa354c0018c2501f20134000801717ce2f9467d81f30b5e351c100826101ae17fc0538e90800b34746128c7d01f2013410680190002005c001800519f608ac0148d47006a36445e1813712b236147c3403599ce347407c8001002e343486e908f056e157401a4029800634740008017005236445e1843118b63344064402999ce347400080172476437420b82b71a7e49c43d540058b62000c2fc85951a3a309463e80f9009a08345f38be5000a05ac01481e7024615fc45b87030a6639ea014c5b1000617e468e8001002e3434014826121ba22dc0f1810a805308042af908e800b34742d880030bf2165461280f9009a083400c8001002e00a42f2811103ce048c45b85330836105400280211d2e2182091c001002e000c13082870506080415b8c5b19ce156c7d587aa8223347410680d78006106c0f240199ade0062053c533011d018607d80f3033500ce6128c7d009a000c20a81691a7d00666128001002e000c68e80190caa0444019821b0442339c6a6889b0ce219f462d8d531a8e))) (q (q (ReplayFast.packedGroup 6 0x2912085ca5715560de46bc4093975e296c5d58b7909b60d544f3912115de1fcc3078e5b0e2e1a94049852f0951018600180350a3e01841ad810b105605dc7a9884d10a2396c723900714e6310455a417795163d44516410b821605dc73e8ab682ef0d6c37e851f056e39f4546410b94f22ae40d08a0e80c30cb401a800321a601847c588511c8e3bfc52b8c41155501865d78e7d155d000e01a800300c2042c1a78b2c82170d6c1a7851f02161bdc59782b7063626b2085c31b13b1018601a810b02f62eac4f084db0dee0182085c0350a3e2d0c37b810b15de183c1478b3e821700d40018b430dee0d54061c9cd16ea136c178869d051a186204dc2b715dd018615e82f0800700d428f800306b60c64030809b10562d9204dc31b141501860308f53109a396c803919a80c3018426d919b200e210c3f791d11599018618d8a0e8007147c01a82c5021600d428f833306ea3d4c42688511cb63a2c71c80c30d3a026c03082c1051a000a030c03513c605dc03043338a3e2ebc88f8ae0858b05ec4158baa821700d408583750589030e28f85471f96136c5ce8a570186278a04dc4571f0e2574186809a858b3b6426d831f13c5042e18f89e6806b00d4191810a857f005c4bf410b8052042a01ac10b002e00d451f410b858a0afc194810a8607135c5c242c582160c8c16242f983d2079c1a688d2818701bc5d0851f11d6239c2718153018625747f887f31fba3a6a085c9bb063a042a178c51f1cb90b861808fa285bf3f2c608866c85bb24942288ed114a10b1601a8b3e828b041c7504035828a01bc01a865283271e6c41b414580de1b7c15f8b3b006b064c0a2803485830c0470b41938dbe0afc5a08145a33e1ff43e581450dbe0afc0c9832d044f005c1b383908327005c36f8193044328941aa8a30828b1b7c15f8a33028a1b7c15f819315de0d5459340c389c6054c06188ca828b1b7c15f8221233e1fcc3fc869d237a2ce472289b1028a3bc2110c6df057e26ea0c9c221032600d2110c193057e2d020c9c221032628fa110c261057e089c1109023058908861608227057e467c3fe87cb058a06ec110912d01190b161608193057e28cc7f78a108587392c34e828d0ddd0b060c9826a844f064c4ba422183260afc5194193802e0afc59f82bf04c20d8c161870d0a820b740c9922d031a0b0411382210951089e8cf87f31cb61f9c7228527002e458427d8195033202bc16f847112ad0886243815309c614bc74d851905f23f041a6419385ba0afc16182c103260b1423c822702a60882113d19f0fe6396c3f38e450a4e005c2b882271c960b7c27d8e8e858b064c16084db05ba0b0c293818122421fcc72287e71cb63e940cc8145015e11e416f84a90443138c1818e9a83270b041618017057e467c3f98e45058a088405a8195032613ec0a28e4b0d3a3bc42b842c5a33e1fcc72282bf002e0b1216fc4d90d4a2bfc24a42dd857e0b0c1608527002e2cf488f8f88858b21dc4a442c3857e02ca0abc1d302ad0b0600b82bf00de2cea15ec69d0d4a0af215fc31b021506860c1815b06e621ec0d08fc70d3a05147788b44857b0a345a241958a4e41848cf41558d3a1a940aa8b44821706545208195147e065415e834f1462467c3f98e5b0dfa00cc08542bd832a09ae0378a3a832b0d6c4d589c9032a0d3c15e89b9069e084c15f82c1138e0c0c18086cd13be09ac4c542c1912607044cb898d10d607ba15fc34f1372084c73e89c6857b0d3c03789c31372271c37e8527051e183c4e242b78c1e0a3e6c3919e850f499c665427d897a3a6a135cb451efe3a9474c424d918635b20dbc06f069e2caa0cac35b069e01bc0ca81b715f5068e26f83be832b068c1a7806f032a246c48a891910b2244442b81ef8dfa060c29391bd233e1fe45a287f10fe61a7429787bb1c8a396c7f989b10e36051413684a506660f0c1b28d6c832b068c1a7806f016a07bc4ea8a01030627bc1868195095227d42298e2a83df0d6c1a782130a42136c1d181ef13ae2d6c72287f30a8e114c4f8819513ed07be29080b5233e30f43f98e4516b621dc4c6837f11e607bc6b5421380de270a103c52f236907be3248d19033d068e1ad81a315f60d6c1a7806f036f26cc4db89ad237a2d1418689ae83470d3c03781a313fe281c48b89d3102614846c441a3869e01bc0db81a3123506de1a7806f03de06dc50141ef8a4e07bc7f887f31c8a396c87a41ef80de0d3c10389d0836f1e044eb41a3922a246448891c1200d048e15580708207190c5a240d78dfa060c27e40d59a6a31841328d0e80df06dc19180d5002e01bc0db8e37167d03560db8e37146606dc29590a5124606dc274906b146e06dc12680d700de0354191884b1499035e0db84e9115e2c6c53040d58a5606dc71b90a5011a09340db84e920d622bc06a8a69056a056c1b6876d0f05035606b824d0a5606dc2748551089e22bc58d8a6101aa1f0415a839481af06dc71b80d7146503be191817a81af06dc29590a5124609340db84e920d622bc71b8a3700e2068c521406f81de01bc06b80170a5606dc2748551089e41ac4578e37214a2c6c1b08aef1712023400b81ef166d03be29581b71c6e429404680ef01ae01bc00b852b036e13a42a8844f20d638dc58d810315de0d5400b8b8d04262dc2081c01703de2e0a077c06f002e) (ReplayFast.packedGroup 6 0x14844e384db0a9213dc3fa87ef232e26720d0c2171339066e4ea911f133d066632a81ec832f09943514111912204420cac5831581049e2768126830b13ac14c41838006188a0bfc06f0b4505ee037887e82ef000c705416980060c420abc06f0e6d05560018be682a3130c2604147800612ca091c00322bd04460a888c882170b3444240d7859a3f92061c3531d6102ee0378d1c8173283488f89a6815f000c319913b0cd50266159899c806b48bc001c06f006a000c1ae869a806b000c1ae8357006a026405c82270f923a2c05786c3062902e601a80d7017239dc26d8035002e15242799221148502e605c804f006902e601a801700060d5c1ae87e1017225dc73c8f4b149102e6001803506420d841918017017202ec15189728177005c4b840b9802e02ec05c80c281af000c01a801706ae1dea061c7c10f9239b47458d691ea629b205dc01707260dac5179163144502e61808f34815f35a4116409980060d741b08035015e0c0404c8ddb0009026600b8099072d02be00b8123022228aa04cc7c91d16410a01ac003006a0d745194035815e000c01a8f4b095235a43f880ed1f0a0264001835d15210266001835706ba026459340af80060d740cd40998172000c1ae80351e960b0418181bb0132060c290836115de0d5c2a487f31c8a0664057831f0a6618a423c8317050a36d461d4099813202e601a80031e9614841ae836115de12a46b487f31c8a2d6c001835d12910266001835d006a3d2c1608303030614842a487f31c8a066418f800306ba06ec0af836115de0d5c16c882124c500d6001835d1375000e001806f16c200d404c800316dd026605c8003018602ec001809914b22ddc89b824081330c6c04c40c3869e2d0205dc323013102e600b8003148102c67638f5281332724001c09900060c6c109409b8306149c1ba86f71ea6213472287bd1cb63fcc11a881b0e3602c47f440998006051a049d0451a3d000e01a8093000602e2049c03500062d0c18d8003006a02e4085402b9436005c55740038056000c28f84ac8007000c1a780930dee026404d82c314ad026e4a1802a8133024c0158e7124fa2d12015c02b01760264001c02b0006147c04d8017095a284a04dc09300060c6c59340938056000c049801701360884037838b03a6075c28f80bb06e2395472f8f6f01de05fc0c28c7104e209cc933833506720cdc5e48c39192e32cc185869103c232243da87d70d563754660409b800608cc049c093069e28cc049834f005605a204cc34f00562a42049c003012602645934093800600ac0498b2714620c74488898d13aa06040ca4093805601bc04980d7069e055a04cc35b15d9024e04d8098805700d404980b901860d3c049802a8187024c00180351665024e75a80930216054c27186f7018606dc725410b8136042a061c10b069e030c59f410b80062c9c18d80d7800626e2061c2e10125026e1a789ba8133000c18e8b268127024c04c8b45069e1bdc26b82f10d4a2cfa04cc0930dee000c06186f70006147c1ad8b4509ae02640af81bd1ad20bc43f986a51cb6026c583409989ae1bdc17886a513a9024e191831d1375000e0018035017200d40aa8b43000705ec00180170a3e0262001c15500060cb401a817b032d000e0aa8f4f000605ec55581e51dfd000e049815502ee000c32a817b0216035c254830d0341035e0c186fd0a3e14d424284d71ad246f429c87f10fe623a4472895d0d421a9c73680d71c8a396c0cc8c710be6184c3ca80b110221b3c31d83aa8343068411484db171508a60a984e30a7206de34e8e9a834312a48de8b8a821700d40aa8177065a06ec160810b06063ee20bdc32302ef05ec0bb80350171065e52b87e11dfd05ee28f8c0702ef26ec0aac31b012605541ad803515f90556049831d06b6147c41589b681270cb413083630636024a04dc09b18e1024e01a89cb04c20cb4049836281df20f47b388448127055407781830a3e0dd47a9884d1c8a1ef472d8235012631c20aac15512e9026e130809a82ab0c741cc818306ea21bc08389c702ee0abc0e0815507f905de4e38195121d03be28f8fbf12dd000e037800316c203bc01a806f00062d8a0a3c06f0d35042e43883850a0e386a077c00304d601bc0018313000601bc5ae8003036e0d6c0018af500de000c51d82e51eaa20f2001c00301de0e3452040ef8636000c4e4409b9042499a04cc833147d00ae01a8b428007000c015809901361bdc73388530f960dbc00b8a4b06aa28ac1c58123071d026e1b786f71071026601a80b9000500ae01a8003017200ac1c582bf01de147c419402b800600d405c836b1829000e001802b01320d3c19489b88133000c19189ba8057000c18e802a812709b47f94061a3d6464a015c003006a024c030802b14aa3d44554402b805608a2049c0350006024c19189e081270184196802b0fc23e2c4288e8b149e0c345a28fcb08ae0b72015c51f1ea6213472d8c7106ea060c3de82350bea21447458e450c7a1bf429a8ed91cb206640cb8d69094e114404c802b028e1f6c3b8874880c30c8c4f34003800601840498035069e026c0858ffb06362632085ca4d12862a9204dc34f0a3e2e045bf89d9223e0c94568409380c2000c01a80930dee042c26d809b14aa3f3c554409b89b61bdc28f817706aa026a0bbcaa11f9e)) (q (ReplayFast.packedGroup 6 0xe747bc86db097a0d443868741019e0e948358d930c9a0d0c2fc918881cb0a0c140842c819f033c0729117138503960679117004225d2067c0cf0346039451d81a3863a0c6c06781a316de2a747fd8a0c834705ac18d81a1131505ae18d897481cb2a5c24b8b62819f033c0eb80e4819f0df47bc86d90db612f438680cf06a214ec72983190e8a03940e882c9074e071c0fe81a3042605ac39889a482d7044c08f812d053e05ac7a44213860a0c1c1798efd1d31074618d81d1230d03960678e5316be02e451f40cf86a20df429d870d045209b488b8209248e09ac12982f705e61d04067833b0c5a0a7c07285c5050a270a072c68f082e16a2067c26d031a0df47bc870d0e8208a438485770db61b2426684bd086a0d441048319222e0bcc17a819f209e09ac9238b451a6e20bc072828f019e084c39889a284273f7c14688fa819f394c386837d06a21b7480e80cf04250a3e0108d690fea1fbc7f18982851b0ef41f94285968a13646b4892b0fe909e62e38b5c84db08a45a2837d06320c6c0fe826d1ef21b2413c8b5d017225fa13cc9c30a3a4172136cac5017225c2114c1d7045109ae1d2857684530c6c114426399920e946974229863207f418c822884b7264c4b7899520da261a0d1ce5306fa068c2f642299ca6270c114852112e9068618d800301620c6418e818306fa1c343a28f790d92271c26d919f0fea1fbc37384f7034233ea0fec2cb00060df4386844d0e8a3de489c853b033e0e9c26884cd0db61b644a881d10c3a07f414f810d023e2f6a114c99d138e447c4e242138a763fb20d1c4df063a0c64001901d0ac6165c1e6901d1c4e068a0f7c2fb1d35060e4a189ca829f1ad4592414b884a2f0c21340b18636151401080b1028f03c40c1410b88f2000c445862d2562051c0fa868f20a60ee490040b1863626e44e4814b1cfa053c0a584db01720084290886d10d6243400180b1133607bc0858988829f26e40a7814b09b63f0c890414f80422664001814b0dbe02e4010886506320ffa0a5c31d029e2cbc05c814b12da24240248bb4829702e4297814b1e161a7443d414b8172008444e814b1261053e18e8b2f063a283405c88651691018629c89c100c1044618d89ca81730c6c00180b90a8a00840789114817302e4084c31b121d02e605c831d029e00445a28d690fea1fbc0848e5106361b244e38fe31391042618d8109168a04444e540b98636053c18e8213168a35a43fa87ef09ae0c644e380b9141645043fd86a5141102e629086cd223e3f8c4d491410171084e08481111689067e0018de882130c6c084418383a206da0a7c31b13720c6c0848b451f8635a2088c4d71f9d04264c5802183060424010814f044e005c01982f909420902084c2410532042401086491d3e13340cf4109844e005c59c8227048215140598299245a441c00192471d02089c120854501660a64916910700a6042414288130fea1fbc3f887df09b6000c92380a51a26034c3868381002e044425788130fea1fbc26d814f002e089c14c82f9004202cc7f18b8d1e9a13b41464109850a204c3fa87ef09b60424113801708a612a4088d1a1172d0426113824101660a64916826d002e25744a5895f09b6204c3528fd2806700cc14740cf8c623dcc0674033816609040c6826b0212084c11480f100661c1c0888f6d06b22f12109c0b304d60424019824109da057c113818d0a861c1c820872d002e38cc24e8213080610148dd830f0c9e118c577825b19d6343c134826318c234d466c8278821308a41358241095200cc1518d850a664a6c26b818d044e005c45c83bb167a115c08442a3848208a42548d6900661fd43f784d701e2089c2908017166e09b459f86cb05462cf41578f02821314842a487fd0ede089c06991bb002e2bbc0848b3c8547135c2a28e650c721144069900506ca1e1214cc227054e00ce0c18032851b17142389280806709b411380171682089c37b828d233e1fcc72d803307950a3e11382a68483005c1138b27029f053c0c1c26b23ae02ca0a7c2850042089c00b814f11be46f44768003226e0074478414f850a136c01082270a42005c14c824110261fcc3fa8e450fde2d6c577814f19b6060c34e86b3051d053e0a7828484830a6414282410042089c290801705450abe34e87fa8547000c00e882b12c10a661428227095246f41c6428f92a2369436486e48453005c11382411291053e1138017226e2d0a0a4c0851c2e13b40af81bb16020c7c0a7814904510a36113834484fb000c6a3426b802e089c59a4021844e005c59e8285016600841138521002e0c7c13e826b1fe21fd43f784db1e9909f688f893684d7171c55f402181660a3411380171c2e0c7c0a78149004108a6114827c8043057c0dd826b0042021458084ed045222e413e428d8166089c1428003063e1b7c00b85ed1a9a46045c44285844e005c1368b3e84fb008c6ff888c84db0c8c059426b81c24a0a120c0b30006454a11ac5ed09da476a116c6571a4d08a62a190f90f8e453a113c31b0165088636b8b12842f301465780ff1879084e2438e48828f138435f814683db07640dbc003197d042e95883b9021502ce0db80b283cb041c78241e1800615940fe862721a9075e00182091ca20bdc17a827c836f000c18c831d036d06f610f8cdc836f151400c90eb19f6) (ReplayFast.packedGroup 6 0xde44fd809a830f0a4c4a7809303c22cb40ce8e3716362ec491c8b450a4a2d6c3ba81871415067671b806f033a2652083cb5d0636282c08389431531041e0e280be8187024c0f0914d21e1015e04988a301260c1c001800b0e46372c02b82f3060e030a02bc093060a36d4183853100060784083800b00821c8c8a68b4500ae0e9464340579a162a1c02b8265191a124c68141078126228a07ac60504d900d6149803501ea0c6c4c940f5820e0bdc4a180f485ef0a4c18d897c820f0a4c5b04023820e008a04cc10701310bd6083921a8293041c0a442f1820e116a124c10704910bb6083841885cb041c82b4007820e001a171c107076d06e608381b885c3041c413407d820e01f216ec1070aa50b2e0838f4882a3041c0a842c9820e3cea162c1071d790b0e0838d6c8583041c7cc4141820e050215fc1071d850af608384c4856f041c35742af820e15ca153c1070ba90a8e0839126853b041c38e429b820e37ca14cc1071d050a5e0838eea851f041c74a428d820e1c42142c107106109e6083861e84db041c2bf40f585260c6c07a426b9476290c51e8e65146d098e2b591be812b338c04a8d168437041c10d425b8126346c0f0424d820e3bb431a85790bf2209a120c017110508b60c6846c8453079c0f1914b20160782113c29719ae0782110c1070bf216e458c857f0d261c92109c56320a10816282903483fb041c0f38fd683f71efc14d81e083df0a7446b81e1944a005c8cd8aee83070a840c1819a83b703142028e6e83af2f5c5f7821f177907466ae8d351ace19a46b14027804e2afa0e5c0210d35068e0d18d231a56196469641a38346198c32e8d30834708b4692419b9ab219843338d648307197c3348d5e82ff30fc7168cd682f70bf40f741779b6a127a073cd5101ce339a0b5cc9b199609d461e4111a4ea05fa07aca05044e2612072c6631a2d008e3888df300460d1c176843a819f13ac11040b1947e284451d8ffb1485026e3fd8fb11c4102662878b190b760eda049c09323060264049835f059218cc06680e481330c6c067816b0162270a049c3190132024c04d80f5063601bc0c189a881eb026480f809b00de024c18d876b130d026e06780930636267a04cc09301320c6418d80b31345026618c831b12e1024e067809906be026c0bd8099013603d4088852d063a0c6c049819b02ee265a0cdc0cf06360c7471a89d4812714b418d819b0dfe0dd40498e35132a07147fa89ec81270acc2e38f5d09aa3d6c1d2809283370c6c06789b882ef07147fa89ee8223033c04c809b02ee03d418d831d122e244448c85c70dfe0dd47a98f5d10a2135472392571882243207ac099013603d408841778132026c1af80cf02ee05ee165862b02f6336c382907282ef026404d831d0636033c07a8177130225dc4bf83750dfe171c7ae84d524ae075a0bbc099013603d418d898481eb14b418e831b041a0b8c93b820502ae0e6c7fa830712f1026e04c80f50136336c361810981720c6c4e1409b81ea033c04d831d0636083436881090dfe05dc4ff8a0106ea171c7ae89f923a627aa0bbc2411ea2096c4cb410993a2274c290819a813702641af80f502120c7418d8a0f1416281404d891c82130c7410682e30e0249dc832839b02ee02e40d181ca81eb0c7418d809906be033c07a82cb0c56336c18386c3202240245a280a10ca21a2c343844f0b8a25f44c086cd0a3a390207ac31d063603d44bb81090dfe25f44c0897f09b6076a084ca71125229e404d8a7481eb0b8c93b839b03a1026e36684db0b8e3d5c7e44099813602641d280bf80de32fa04cc31d017e02640b5809b019e0c6c48d8b31141a0c6c5b781091ea621447238c4113e203d44cc41098dfe28241ba82b30b8e347c7ae839d09b20cc207ac1c5203102fe04c816b0136033c18d81091372216c03783a7038a0c6c037820d13160dcc7c28d110efe39143de8ff321ce03fc07a81fb183e23ec63940998636272418d809b203e01bc06780990a9e11340f080eb03fa35b41ce90191fbe02fc48741fd83c6079c316829681330c6c4dc831b04260e7404c901f1315026637e831b00de08341b98d1104522d1404c81fc845301bc5f1853d041a13743218d4b229e33d410a8c1f07c63f7a109c6fd00de41245a2820d03fa026465341fd922e24642e381f083af25bc71a8984813701a404d418386ea11aa04dc003227a033c0eb8a3b030609840f0865503fa2cac5b0894d01362d8a0fec1070499075e06780b102d5071e51883751485060e06781c70306068c1d041838162060c1d041d1830632ba0e5ccab04f22d7a0e3c0cf038e068c27b41c78162060c27b41bd888e11241ea8e30819f46ec06741a3929a0acc5ae4183947a0acc49140e58e460c1c14f40cf81ca033c0e2835106f63f841d340e581ca0c6c4c540e581ca0c6c4e440e5819e03941a882c9039a40840b5831b0305039618e80e5019e068c93a8b44834703940d180cf230e0e942478b1b08ea18b429587d481cb068c067918703960c640e38b4501ca2fcc4d289a9247a269a072d187019e072c48780cf03960c640e3809903960e941ce831906a22c6c29580910bda039460e81bd04c5026604c89c4838f0e941ce80cf06a213743218d4b0426105487940e585e6371c8b380e50685068e0679187073a3de425e88af230e)))) (q (q (q (ReplayFast.packedGroup 6 0x33413f833b0e460d74055869f24f61b0c6e340b38a660ccc0599113008b000c5f2403b812600ec06a8045036a02ce0018356808b035c0068035063602cc32781c1008a026a06ac00d01ae193c0e0831b0a66026c01a80b3008b1ddc666403b801a035c149831b0076034c02285330a5e00d45a280b304d5011601d80dd03c6011413082c8808b011403fc31900ad0116006803b008a035c18d8093006a02cc327809b0eee0352022c093059e043c08e82fb00ae10a421385a10806067201dc0d703c6070418d800d02de096407784bf02ca0afc1648045007604cc1e2813505420b3c2278057006a02cc049809b168a1ddc03f40ef83820fe206bc1c1001a118407084011b1e0f5c0de816f04b20ca4267877880ff0b7c520405588a2297200ec45114c90056083837a8023068c0c186650335003600882cd068a00340858dc6801b004406682cd068a003423c81370772035a008c01500aa078c23c862903b600340f280110006007403f85170e0e0e140dc407f802a000c3148533060e1ca203bc0030e510156299862908f20b4c17d8429040a451417f8728802b11e400a82d305f6015403b8cd9113601fa03bc01505aa003416982fb08f20c5c559867f026a0fdc0e18077002e0e5a03bc00318fa351c6a68d3f153e316a02ac01505a60bec16a847903c6133c268816502c6057c10d82030b42186c1d0867f0cea0de42e1826d05da0caa00ac00d08f2078c00a81c102de04e409d805500ed005695a81cb002901de23c800d03ca078c03b81b105f60e8403f4015948211e40f1800d000604340f28015029a1f841878a4304b20afc11581c301de28ea12cc0c5031645ba115c13900ee06c444d82fb00fd03be28f80ef18e21834959414d801a49344ba405580aa0b22086c479001a07940a68387001a078c23c81e5029a01dc0e0810d031a1a2c30d85a10a86108c20882af0ba21a3203bc4790272031403b410d88f2078c00681e5029a043411580c500ee06ec4ba422b88f2003409b83150d190796020803b026d043623c800d021a10140628d8b026e0c54344861b04b105361d081ff0b361a22086c47903c6003403b81c3039501de0b79026802b11e408680150d16043400a80c50c8204bc032c0032565005606580c5001a11e40f185430b42108c1d0841100ca19144a882c3028a122c1c58519002a06ac813406583c60e8415f8479029a0194151868c80cb003423c81e30716005403b80651f1a409a0a6c47904561a32086c00d08f204dc2a1810d029a079418b82fb010e371a0f2c3370661053619984870a5e10ac30d83310e1a0d4a086c479001a000c09b803b03f608fc1d0400d81b2043414f8363001a05340018119084643c20a6c0d9021a0a7c1b1800d08460e44006810d083a108c14f85a10a5611e41b7813d1f6619fc1cc410d801a14bc0a6800303ca043408c831703f60bec6e3830d221d07960a6800d0a5e11e40f2841f05f6371c16983c083cb11e40a680030852043c345830d0bb506ce00b80211745053606c80dd03c60d1402381e4801b0e4c1ca800d07420e8c1668375019a144c201800303f639ac0cf81b3035e053406b836687470e4c1ca800d074211e417d81ff0852166c087868e874316840ff829e872b036406e847903c612c41648047007610a41ca82d50cfe3b5c1ccc3f7000a0fdc519839780422e1a1cac47903c6037416480d90962011c1a28429000603641b190f08727036406e81e303ee07921c8c00305a643c21c7c00321e10e2e2a1848d0653078c25882c906510e1e11f813686f3144c28280410653011c21341e584c212c20bdc1e303ca05ec7214261860a0bcc72140838272020c09b41a180be12c204dca3d00e2026c05c82610342282c1bc89431ff621cc5048f37140d06861308071013602e47a581a106522ee47fd8bb684c301c404d803315310976130825c86ff0984374426384c237d2126c26104990786130826282ef09840bb417f84c205fa011c02303c10dee78781e086ef36840f042f585ea07821bac73503c1042e08581e08127024c0f040af815e07821b9c2611dd90dc61308f2a801f0984007408f84c2023a1b7c26122050db683e81e086d709842ba400784c2001a1b3c43703c10b2e16581e086c709846e5436184c240021afcf1b03c10d7681581e086b7098486b40d781ae07821acc2611b610d5e130905886ab09847ec435384c239ea1a8c26120590d3e1308e90869b09845f0434784c247621a2d2b103c10cfe1308cd4867746ec0f0433984c2363219bc26123d90cd613084f884bf097c0f0433384c23f02198c26110010cb61309142864b09845ec431584c24412189c261177d0c461308bcc861f098482f430d84c23d1a185c2611b590c0e1308fac860309843c842fb84c236d217cc2611b010bde31081e085230a440f0428b85160782140c28103c10a2614481e085070a0c0f0427f84fe078213bc27703c109ee13d81e084ab09540f040c7818e07820fac1f503c107fe13081fe85af098416b42d984c20b6216dc26105b5095e1308256859b0b340f042c7858e078214fc62d03c10a5614f81e084cb18c40f04253852a07820cec2610c69061e12981e0820f18cc0f040cd819a078204dca3d16ba041c04d906716cd026e0c38b671e8a48e44608d450d3a282c4ca8a070302) (ReplayFast.packedGroup 6 0x66e15f9110831f04c4143401d83a600740ec416382c60a2a00dc01b0666043417c818f0a31062e2ff819c82970ccc0a5415782ae34720c4c2e7096103960c4866701c906266a086651a2906165428dc683070484825417b824a0a1a0bbcb3b004228ca0abc15702df000c62d415784e605460018d508267390c0dc81a105c5043e2918e7281fb0a3c39e409589d61bcc89a829880ff0c24379406f99d6343c1348c60807f20243e89248805b00b403e807f007e024404a807f007e0244016809300de0e9430891c6812b2c6c0078e37012601bc18c85ed13de02544d089c4812301040a8407f963614ac016806f00fe02640fd810f1b8e03d4216407f8a5600b4049806f07360e94099855522660c3c18c84bd03de1cfc17d869e807f14ac016809300de00fc1cd83a50c2244cc8e38e37163601bc179832f139d00fe01f802d00fe024c23b806f06d24aca03fc565005a024c037822704ba02841859138807f14ac016809300de353c2ab84b7097a0e941ce8e510e7e145c102872b0b4e0cb4113402d812601bc71b800f0a5601fc0ab836b005a07341d2839d01fa167c2d087b90122353c25e8e510e7e144c213835105de00fc0b440918126106c668402d801e024c03f81570a5601bc2aa91330aae12dc25e841b012216840b78743061e00b20b7c0930a820e6c08880a680ff14ac007809300fa167407e90490aae106c19c852b0aaa12f418c91332036003c049806f1dbe0d5c700807e81fb024c93b839d03c2098c1724091833a098c385873c80fb003c90e807d0122024c19382da8123487403e800f24c101f619184e701fa05dc58d816f243a0c8404886ed24f201f20bbc30701f905be00786d509ce024c7e2816f20f609320b7ce5301fa01bc183825a81fb48741908b1b117e003c27380fd1f1e2c0c414856520d6193207ec177163622fc007806f0e1a1c2c0bd84e70a0a15446cb870b0e1a143c0bb8b1b117e05bc0378739073a060c07e838283070e742a088cf19e616d207ec541035a03f42da859b05c105ee90b8df70c7e03f20bbc8bf001e091c0bb850507ca365a0bbce011e3105be58d831d0482236a0b2d0f7002e1dca0b1c23d05b1056651e82b114650546049831903fd01fe03f80a6829b3e8486e4149800643720a0c58518f104ee0ee8c2e82671d0c3a084bd1a41045e073834d1ee10446199833d0219043e04984dd0a520c640bb410d86660cd470f8256821703c40684103843e2f5207ed069044d03de04291b881eb0ccc04940d783ce035a075c5ef04bd031633a820a818713240a840b78eee026a053d0f104a5026661f8294805314140ac400f801e00a404c400f801e14ac14991f51dca244a04cc00f13763864046400f801e02648c88200813307147fb400f8222003c2958732801f14ac95084750aa213a44e380f1013214ac23a855109d22c6c00781030d4a07cc4bd40998a5611d42a884e91fee024c0e7400f805222bc27492a1138e026445784e9121e22bc27480c5014e22bc27489bb115e13a480f898b115e13a42a78111137e27242a78099203e03ac05a84750c862d142958ee500de1a946178c7b1f3a003a053c8af09d225d2007c8af0a563b9404c84bd1ca211d47fb809300de029c00780b70126109410284050e7e0d541cf825a816f18941ce82c2814f190c295806f034a10a421385130e7e0e7c06140998a5622bc2748e0d137600a645784e9005101260248c29016e029c5fe404980920262077c29b069502de05b90291851038e8f28c44816f40a405b40d78b6203d206ac347026d00f62cc803c81971c041af40c5812626ea059cb431522250c5a040ab8d321c4a053c0fd01ee2fda024c0fb009102666188105014d01f6398802680e7005c4c24049a05230c40798c4a807716840ce403380020cfc68e401d801a000c00e803308c203842008d8f07ae3a7426783d5037a192c12c85f90c020e2c283852f0362371c21480cd024a4aca019c01d001a193a00ec03b256a003404d801d002e00cc5d2804900ab000c6a940498c6e18e47b58b92803b003404d801d0c6e3dac3bb40398b42098a00eca43007628cc01c800d03c6012400e815f12e9012695a8a3b256a000c0c4818b009202640a0897a80930a5c000401d813602ac4ba81bb1e0e06c458080d301c2193c039801d00aa297c6b1811700f900762398049003a358a055d2b51475026651c84ef1ad101ce732814914b900e695a8039007606cc5204039a56a01cc006809b00720aac0018d1d01560264001800d1566000204cc0030a66078c393872318364acc0598cd9018a032c15f40738006026201cc03900761a6a01cc03b0042296c0558533000601cc01c8099820e03341ae80b30e4501ce00186f50dfe1c9452282fd045900e601d80210072295c0558533001a078c03981f703f2035c23080e11e8610046c783d70976133406a80e3013103566c784bb08023a7423083d70006078c06280d5059205ec6e340d794b6026c11b8a51096a11444288e8b1f962d141538a4e81ab14cc0f1846101c23d0c2008d8f07ae2c4411084bb013302641c540738a660bec50f80731d2e226c588407394b6026c11b8a51096a11444278f1f00e500e6001803b03c61aec01c872304f20c8417d8185149d02ce28985330e3e1b0c216927b1b8d02ae29980b3020e)) (q (ReplayFast.packedGroup 6 0x2cea048c0191375021600c8a9081070064195401b80320e22006c0191685001e006861b0842002c00385170a1614442838353071d003600581a100160034113841706021a2a006c417001607cc345400b800e006c021809f001a002c17d400d8036010c00680350361006e0068007001e12ac23c850b0a22141c0d1810d031a0282006c0070842186c0ef850b0a22145c28383530435002e16980d0800f006c003804502aa3762003c01b000e080c00582d30109001e00d859f082a002c0bf800f01220b4c00680831d26090c2e8838f026e0294003408380320b4c041838e8123002c042c00f063e024200dc00b02fe006c11c81a080ff1ce4161401b82fe039a005c01902fe0bec0058479082a0b5c04c400b80160bec0bf815501ce01146ec400b85f605fc10d801902fe1cac0d682d70cfe167c28785090a0a17f417d81e706c60cc4088801b0026002c146834100fe021407b849b093205a207bc0190976167c1e480f70655021600c872b0b3e0a3416b867f019e0f2470380850655033e1dc800480ff0b140d9807f1f4606cc2e68f9b1c0e033c0428d7f02cd06ce2758bc0835b0bec084417f883e10840ec817f08be06cc17d81f7024a0be40d641b382fe108420b82d303d2169c2cc81b3044d07de17c822683d310840bf841f08be076420b82d30d1e1744003806482ff05fc1b4842103d201920f6c019166d07a60bf81df84720bea0bfc421008605fc2108043036336540d841d9808a103c20f81550a310736191804e8397021400241c587ee00120dec56b03c615f436381e882ef140c12540b3803202ca044c0890009013e0278176833b193c6b1417b88023e9c002417780322cfa0acc01904662c9a0a5c01902b1023600c808c800b00140bb401588ee14b40a5801482ef006459a41178032152a07fc01903b1009e00c802681eb00640bb40b983c2096410e82da8163006407881d9042d028600c81ca8127079407f816e812300640f6407180320cda034cb0b0c8a190414c405780320b6201ac125036d00ce00c869a80630064519402d80e200660de806905e6006401685130a2a03d40fc402d837a01a40188057012600b42d0803511aa07340194035816211e418c802d037a0064034803105e6024c17d81df0052109a016c03101260684048802d037a01a4018805701620c6c04982a1059e0b5417d809b006a10a4216844f08c214bc5a280b9016e0b7c4c14091837a0064034803105e60c440ce82e500ae024c05088d5012210b2050c1bd003201a401882f306220b94058809308f2109c048c31905f500c60348093006202840978565012100d601a80b0806302c4049811702f600c408bcfa100d301a408b41bd852602c208bc1ff01ca024a084c20301c902c60db83a50162024c0e281b7074a02c404980e5178602c40498069029103960f2811704e102c618c81bd01260c6407285a101610396049806900ca0da40d040b186de07da016c02d06fa006202bc05700320bcc38383272282446c19081090161000e00180e4866f000c680413b800604ea19ac0030a7d0cce00185a48013000c004432f80061642196c003098d00a6001802881df000c0774033800600ca194c00306b108a6001822882ff000c0bf40238006008a193c00320650c7600183768097000c02540c180060302178c00305e10c5e001836c8623000c8b3430f800642ba185c003192107ee00181fa8413000c10443098006491a17fc00319c903ae00180ea8133000c04c42fd80061d1a177c0030a750506001814085db000c67e40a78006029a172c0031df90b8e0018c4285b7000c66942d180062f42164c00318a50aae0018cf8854f000c62742a3800634fa14bc0031a050a560018cb6850f000c69e427f800633da13cc00318ad09ce0018bce84e3000c673426b8006337a0f7c00303dd097e0018c94844f000c113425d80060d2212dc0031a2d09660018cf084af000c5fc4253800630da126c00318d109060018c9c846f000c60c422d800631da115c00318c908860018c2e83f3000c1a5419d80060d0a0c1c003182d055e0018d4c829b000c67d4121800631f208bc27102a100c600192b301250066001803101260064959834d02ad00660188117029a000c04981a30032048411d831b03390536001811701260a8418881f905a200ca08bc0030062045c049403180d2024c1988003012605348784001800632fc00083a503050006001803121ba000c110821f0062000480d812520950886001821f0062152c86e421f800600c43148f708307052401840018006060c000421b8006412a0f4c1e902d100c6001810704363434001871519260544673858d0c2a00c46d9421b8006041c1848722841f000c000420b87d241fc7d185ec8407000c8ab42018006455c14f41ff8006455c04941f7800600620f9c00302ae219c95941e5800634720f0c003210a345c1078ce283bb1c3430341b9870206e209fc433027d076e84391e8839b000c62a41cb8006456a041c30d010507160018cd08383000c2348c6e837b00b4007809b03820c740de41c180062c6c00780930dbe17b46a68939055a0b6c68e41bd9c6e2c6c4f741b5800632e20d9c3010d1106c60018f70835b000c8e341a580063092073c00301cd068e001903c8343000c0ab419da41a0dc20acc1591439) (ReplayFast.packedGroup 6 0x44c0464115822a0232012c025011902ce0c681b8815f04dc0574021804202ca09dc00b031500e600580388077002c01d413780160cea098c00b06e5041e0058106800b0fec002412987e60012093c3f5000904961f1800482430ef4002411d88e6001208bc3dd000904261ed8004810f021c00240f98b9e0012079c5d9000903b62e9800481cf0fa400240e387ce001203cc079000901ee03d80048103020400240d587a60012069c3d100090296275800480e701cc05240af801602ba068d0c51c7502ce00b80b300da3d2c04840b3802e02140c0815b02ce1c54059814f01a2054c06a804f09b6467c76487f10fea03b43f78e2106ca038c0698fa9040e2542069c0d3099a3d3400285c5049e049c0b240e3809e1484016911f063e009a06ac32301a31514038405580a2193c02a40cb800a11f404640438642010a05ec69d0d4a01b400580ca813b002c18b409b88de0012049cc5d184e31fa047c00302a10046344801080930124032c13701190146049809a8017002c028853324e61c1c047832900c9023e04e805182aa023c5e18051001102760058533013a07ea05bc0470536376205ac1a7016d0146028800b0291023e0058533008a023c1c7406f9b8e10546e0400b816a0094088806f016a002c299821f06fe49cc340827c816f06a40d58284816b00241228056813b0dfc939400b800a002c0128057010e0022005c44f022e0444314800b0bc2222421483f7080a0dc204bc68f005901be11d800880db0754520406b83920232015c01714262dec015406989da0012028c23f1135013617981f8808701a4002402385de008a020ccaf198a19a46644011802200b201ac00722d5009616681b70256002200ac025017a1d743a9801519de065c67f4015842a1d62004c009002a010401a81c50252085c08b4035801200d41238110806b005401a8008807f28dc00b81ec802b01040d2803f11660144021806d01aa0054115809d016a07141768595016e01bc04b804d01e604fc3b2875300d502d600a803f013a01b40d280d5045603cc04680e30011027603681a501aa00fc00a822b01e60234028800901a2010c2ff803f002a09cc168804100a2071405a834e802b027402880410012005406881c4802b039c021809d0bfe0144020834f002a083a073c051001203e403681a501aa00fc09d826900820a5c2c988b303b5038e0988cb081ab010c004909b00da014401f8117023232c2036c00900da088402881170232094a036c051001201b4062c0f1022d02de000826280db002404680e3034a00fc020804300a222cc00481c5000a013406980570c5e08342f182e300da03143a790e304f1010e02881a5008200fc459800902a2035405b81c50da623bc3ec875701ce04240218333009a03e403641099642015c08b82e3041a0942073c15111de1f643ab82750202039c1998b2100ae0b6c106875881cf162c07c81da816f00fc0288009016e045a04ec0510139038e098825281ab0a9c13a826a80a300fc073804101aa002201fc041001200fc02880d58d0219fc0e2405182de00240d280d5007e01440b180410012071408b80f1023a08b4651824c80a3069406a8041001203cc0468051038a04c412080f3194606d2028c03f02c6002201fc1a501aa0104028800902a2071401f80e3054e09fc143811701e2328a071c11701e204740718eab0fb21d5c084822d049a08643ac41099d561f643ab91e901f3083402b40e381c60b2201fc04100a20714004867b02a203540d281ff0546055c02a803f032901460d1815101aa00242cd823d0222163c028868302de053402a827d0d7207dc090405180a2002206ac009044a2c7408880d5031e002402083250389035600482250082015c19286810389034609880d0816b02d404740d1a036083a028c23d00ad010e07d81010441010602080090016045a020c00900160104004802d01a2010c0948125041e06140288599081e15a2028c15105fe01441968663065d034602080e7041e2c6c21e8dc6816f04c40b54093816e005c0cc4041800a1054020841d0125027608b8008812747f4107404180160026049804108420274004820e8143034400b8a66801300240208093084647fc002409d8012024c002847f01aa0422004c041012602340508009013a0d5410140e596360012050c0410836024a020c09301ca01040508369060605440c180a1011a070407c81e4814300140508b1b041d02860508093000e042406a8004830708dc133818281ab07148098312814311e405040938126068205ac52d041d024e1c7809301aa02d40508092816b02d404981f3026e0c3434640b581260d1c09b867d014311dc1074093811a024c025823704ae0aa415680b50142085e238800483ff055c0d28219029907de08c81b683c30b0404640b983c202e415541f388fe00120c2cda9030907a66e0800483cf0a2c21441df89ca001204ad1fd000901a62ef8b0b0daa13ac93c80690d7a02542b682e0803b0f3c0024019803200720b1c01902c5076600c88f683ab00641c64165803205920e9c01907d900ae00c802a833300640cc41cf8032241a0d8c019070506b600c82fc82470064091417f803207520b3c0191171044600c82d6821b00640e940f78032073a068c0191725029600c89e68143006452a409f8032))) (q (q (ReplayFast.packedGroup 6 0x5840fa85a700d20034013801b005a0acc02d805904aa005c162804f046a3cf202dcd13008201a40aa8045082e107c355818d0aa2056a02cc01b03ea004c0f180471a2601140aa803500a612c40b085a700d207ec17b84150102012470a805f013d014e0c880c7030e37640fd401b8026344c0fa80470742006c02080c7030e07ea020c04700d2078c258816101020086182817c8037003c009800d006a0554022815b031a1aac00d84130815006e0ba801b035e012200dc18d21f5004e00680bd0036004c006803503ea055402385a7008a078c01080850a5602fc0ef8f2d01ee063415f8d7b0a32100c207804901d2385402f82c523b60012010c417013602c200dc00d03ea006a009c00d03ea004c00dc0bd0279004e0fa800d024a011c045805301e2004c0f1801b005a009c15980210166014432781a71a4d008601080f7017d00868708af3004d006e0f1800f028e03fc0cd400d803601bc01080cd03ea011c00d800d074200940fd8187029e003c01a81e3011a010425881cf033d0106010801b001a003c06e818a804307d401a80cd00360034012814f008e0e840fd8255095605542d3804503c6054c0348d13004207f409b805f1c2a001414780f904da1a5c0d6401b823a006a01ec307060a3a6a00dc0cd03ea011c0f1801b0272019401e83a1001e07ec0a98187021a02cc00c401b819a00d40fa8155008e078c012828b04ee00f4255825d00ea04d400d852b01aa01040868381003101060228040803712ac0fc82e903c6011c03a81550b4e011416e83d9003601060348c8e803712ac09a801b003204fc091401b86120102006c03d019a00d40aa80470b4e01140f1801b00d2344c08e805b023205fc02c829b0956017470a819905ee0a3c1d4800c80b300d401e811d00b6046468985a7008e01a40668155008a078c6ec81fb04aa07f402c828f1c29016e066808d051609dc255804c8037006c08d81b6803700f4066801b0a0e0634255828b011a010604a810c803700f401a8155008e01140f18dd90082016402d825d01de0b9c0b3801a80b7033413b818703fa02340cf8019035e032202cc1f502aa011c2d3804503c6037402d80df024609dc12a809d0b660ada020c03d019a00d40aa85a7008a078c02080dd00b6017c02c827704aa0234147810d03be134a02cc155008a376402c404182aa011401a8dd9007a0334023804100b307ec08c81b68083033413b818703fa0234173819f041203240e7403d80de054c01a803d019a010402c80470b4e078c03c8075251e061c09c80b301ca043203ac0ef22de062202cc04703c601e414d403d807a010609681b6807b02dc02381e3007a0a6c0298075018500f60fa80cd02aa00f40f18045008e00d405b852f00b23764020809c81870334255828b0272190c00c4059829a35ec2008059053502de01a8155008e01140f1907f023a01e414d80b700820274078806f822606da020c0cd03c604ac08a8277024645bc0cd40358a0a060c01a811d019a1cac14581a10332169c0f1828d01a61c3c386851300820a742db80e7088a00360288d351856003463040418e1a00d40d0811d019a1cac145802d0b4e078c14680d3019e01040378140808304740a98019008100d62d381e3051a07d402381b901860e8407c803505121a3a061c5050306169c0ab80c301c6083a0abc02d0372169c0f1828d01a61c3c289829d088a09f4050c45708aa0282061c02d03ea030c013804f0b8e055a0dcc2170136049410740c38a2e14140f180c31d5d0686066814f006903d607a80cc802b00b407a885b0342347c11c813c801b003400a414b801a052a0d8c00d03a5068600681c6832f00345354165989a040460e40f5801a03d2000c00b0001050600c81408063003401840f5856a00c205ec00f010b03fc0db40818102021204fc005058a08d2000c27b0512000204ec64f00210036072800c810b01ec25840618caa04f2010c1530281005e0b08164801b005c04f80f5010a024405e8b450042138c0ac8f51001a018404e806c80c300840ac806109b6013c0678e8d08f64a6205ec01701ea027c6b487f10122021405e883b001902f60e68d690fea1fbc26b80bd0ff505ce0ad81b6828304740b9401f8282007c6414141834209ea00fc1a7190a227c0a082c7028217c40d38655032e3004633801f04221ec4635419781ce319c0cb8c80834f00b42278f4308aa00fa049c1d90362024a0d1c0d30009031632a80c483430aec00441998b4204ec14141978b1a0eb20cac2270842029a01ec03d0415063e18a800883170334012814f021a0232076c0ed025100d63958035053d060e04d809481e310040784181801e00b208bc11709a505fe0a681e100c905ce066808c80d701ac065855882d70a7c016416781b212c20b2c0d509a5058e163802c8253034c09440f1803a111a045c0f1011503a607880e882b703c40bf413d81e205ca07fc0f101fd03de07880f6822303c4088408d827a023209ac135011904e609c808c823b04740464087810e023203cc0790119054e0e5808c819b0334046414f88f202320a6c4610119046e08d808c82330464046412b82560232096c12d011904fe0e1808c81bb037404640df81be0232070c0e10119036606c808c823f047c046407580ea023209bc1bb0119036e06d808c8227) (ReplayFast.packedGroup 6 0x10840e28037084600ac0aa80450bf6028c08540178002003c047800f000a005c01c80a7061a030200bc001001e0742000c001002300140728084801b00140c0808480030004005c175036d00062e280010646013c0d280310022002c34e86e3106a3a2c0c0802900d9002e002802d00d200c401e8019030200342a183230002003c13e810101f604140db816f02e23a6c0de81e50042002c088827b02f6153400f8169035e3264011887d002d00460168027001e00140b5801100760a94694835b02c900c60db8031037e05d40124031801e00140ad81791a9d00b60028247005a060401882b50175006e002845701ca00ca006c1730009002e0078005113e08f408880348003003c2998107001600040bb842a8017002c18380ae8017002c00781070036031c29980eb00ee0034102402d800a0c7c0424009801200b201ec0f30059001e003802c8077080401640398caa00e2015c6550075009632a820e80470b0c01640218cf200b200ac6850059004633f802c801f06dc10b8005013603fc0ba820e800b04740024009853e006a002c0210022003c0068195000a002400d826505ee08a4011828f004a07740a28065002a034c07390eb0b85009601180090022008400d800504ca0bdc11480fc80470044002817b0012008400d829f00a9003e002817b00220024010801b053e00b413282f7045245ac07280fd00a200f40ce400580220024010801b053e008c29581df000a01042138515080203440128128800b008c0ef80110012008400d829f0766033c00288c50c9e009403e81a3010e003a002c0090022008400d840d0242003401181df017e14ac14f90c504ca0bdc11480f1003a037c089831d000a0a6c2d882ae80470044004802100360a7c1328229005603c4200801d01be038406d807100d2054c0218005001a0654090841d0b621224709831d0152008a015c02100220024012802b010e071400690db032900ae0048011004a00b4010814b004e00fc0068429118a00ac79e804e807f002400880250042029c6c880b8807b00cc228803e8043008409581b6804303940104035801a079a012c2130ade16c406b88c5006a10a2008c011004a011c02b40118012004400384290402004400480070852186c312838f068e00541b04011801200b401e81d1001200f40088131118a00e42fc80f1014e036c0974011801210a404c81fb00220bec1868014807b00b4005806d0c1e05442ca813b031e029a004c0cd007a0022023c0870011010e0348153024d0106280850d084d006e00d8428807b047c0db4035801a07ba015c0a501d9006e0068098803303e40164015810e0192009c20d03ae453c5f68103177500360fa83b30032077c01e809b001a003e01a8026801b00640fa800f0026003403e8015001e00b40ac801b004e0244158802b24b601ca01ac00f005a013c2e3929500da00d41188b44806b013c0368b450362043a00dc0cb027e061200cc013036e006400d81e30082010c01a81e3008a011c009801b036e169c0fa830505e601040d980190daa01240868043005a098408e80cf019a019483f8079016a12c420280ad0572023a024c10d039e06a406c81328083004c0fa8082806b04ac1074021804a083a00dc0850027078c00d807b01ce054c09280cf004207d4009829105120bd4191806902aa01140ae81170d92009c03381eb009e4a24347802d05660102009c01b01ce049400985a7008e01a40fa8155008a078c01a83a1085612ac20184050102050c0ae82eb022e09b42dc8684806b006c0a980cf0042019c03481f502aa01140f5803502be045c19186c9004e00b4159804f251201062e3822303261b9a01ac01b02a600840b94029a33e00ca010c0130305006e00985a700d207d400d800f00d600b401382b3004200a404d81a3000a0c8c26681f5004e00b402785c703c60104165826d080610ac144825a8053003c0aa8045017e0c8c0b682348043006c00980690042105c2a84021803601ac04d872b0516012a00dc20f03ea011c1d081e30036085c395828900521a3c17880208053085c34540218a2e07d402383a10b4e01a40068155008a078c300807f01561c4c0a18695042e005c17a872a803707d402383a1002601a4006815902aa01140f1801b042e1a2c01481fb019a0af4355802102b606ac179830a80530a048568048803707d402383a10026169c034800d02aa078c012828904ee3b3c00d860b04920134191815f0052085c342402982b2169c02281e30b6a3894029826c8037004c0fa804707420a242d3806902aa011433d86790956180c0f1800503461334020826c802701a400681f502aa011428185050826107c20e8027002600a400d8277006a016433c8005099e133403181fe80b3169c034815902aa01140f1860b0d0a092408480f9088a09b4026815f09a6014e34b885b06150136863809280830c1c13740358036011c03d88e1036d006e0068413083e107429780131f26006a014c153004a006e0fd8d090091004e299852f03ea14ac209800d005a056403686fd004e0c8c02785c704fa004c22b81f1032d004e0a9820e801b006c13b800d05e600a2006c01b04ee004c689800d006a05540228f2d0082014c007815b031a0132029c1f5003604f4006401b8026078c0238d13008a055401a80530962)) (q (ReplayFast.packedGroup 3 0x348678012801b003c0028003000e002401a800102ea0cd2005c003000e05ac00780010029001e007801b04f900160078001000a000c003816b012d001e002800f000e006c6944007800603d2002c0e5000a02140018007051200040018163004e002c1874007800a018400380a1003a0214000800f011207a2003c00f198a001403080ff01120092001c00500060444000800f018a001c00681c5047608bc0c08001000a03fc120829504be00bc0da400d8006001406280070222000400780890389000e000800f0006001c0e2800b001a000e0078001002e001415680031a65005e00b8bc30292005c00780050002) (ReplayFast.packedGroup 0 0x1e001400180070012002c0b18035000200440348027036e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28784 : (runProg 6 (evenMask 217) (s28784,get4 s28784 0) p28784).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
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
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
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
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h12 h16 h23 h27 h30 h36 h64 h78 h87 h90 h92 h102 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u26 := (R u90 Z1307 90)
  have u91 := (R u27 Z1360 27)
  have u28 := (R u92 Z1413 92)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s28784 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3767,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z959 u23 23),(R Z5048 u12 12),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u109 (R u102 Z1918 102) 109),(R (R Z6747 u64 64) u128 128),(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,(R u113 Z2718 113)⟩,⟨⟨Z182,(R Z4128 u78 78),Z182,Z182⟩,⟨Z1127,Z5207,Z1127,Z1127⟩,⟨Z2095,(R (R Z7157 u64 64) u128 128),Z2095,Z2095⟩,Z2882⟩,⟨⟨Z366,Z4700,Z366,Z366⟩,⟨(R u92 (R u90 Z1345 90) 92),Z5458,(R u92 (R u90 Z1345 90) 92),(R u92 (R u90 Z1345 90) 92)⟩,⟨(R u109 Z2314 109),(R Z7569 u30 30),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u109 Z3134 109)⟩,⟨⟨(R u45 Z622 45),(R (R Z4918 u12 12) u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1614,Z5751,Z1614,Z1614⟩,Z2522,Z3464⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3825,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1008,(R Z5084 u78 78),Z1008,Z1008⟩,⟨(R u102 Z1988 102),(R Z6850 u30 30),(R u102 Z1988 102),(R u102 Z1988 102)⟩,(R u102 Z2770 102)⟩,⟨⟨(R u65 Z226 65),(R (R Z4260 u23 23) u87 87),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1201,Z5258,Z1201,Z1201⟩,⟨Z2204,(R (R Z7323 u16 16) u30 30),Z2204,Z2204⟩,Z2952⟩,⟨⟨Z391,(R Z4753 u78 78),Z391,Z391⟩,⟨(R u92 (R u90 Z1454 90) 92),Z5503,(R u92 (R u90 Z1454 90) 92),(R u92 (R u90 Z1454 90) 92)⟩,⟨(R u45 Z2333 45),(R (R Z7672 u64 64) u128 128),(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R Z3205 u128 128)⟩,⟨⟨(R Z747 u16 16),(R (R Z4943 u12 12) u36 36),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u92 Z1662 92),Z5780,(R u92 Z1662 92),(R u92 Z1662 92)⟩,(R u113 Z2555 113),Z3521⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3875,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u92 Z1030 92),(R (R (R Z5113 u23 23) u78 78) u87 87),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z2035,Z6939,Z2035,Z2035⟩,Z2815⟩,⟨⟨(R Z273 u38 38),(R (R Z4400 u23 23) u87 87),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1227,(R (R Z5333 u23 23) u87 87),Z1227,Z1227⟩,⟨(R u107 Z2232 107),(R Z7370 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u90 Z2990 90)⟩,⟨⟨(R u65 Z437 65),Z4809,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1510,(R (R Z5549 u23 23) u87 87),Z1510,Z1510⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7782 u30 30),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R Z3261 u128 128)⟩,⟨⟨Z811,(R (R (R Z4973 u12 12) u23 23) u87 87),Z811,Z811⟩,⟨Z1772,Z6204,Z1772,Z1772⟩,(R u113 Z2617 113),Z3614⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4012,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1095,(R (R Z5161 u36 36) u78 78),Z1095,Z1095⟩,⟨(R u102 Z2079 102),(R (R Z7035 u64 64) u128 128),(R u102 Z2079 102),(R u102 Z2079 102)⟩,Z2850⟩,⟨⟨Z335,Z4568,Z335,Z335⟩,⟨Z1253,Z5381,Z1253,Z1253⟩,⟨(R u107 Z2271 107),(R Z7455 u30 30),(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u107 Z547 107),Z4867,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u90 Z1563 90),(R (R Z5579 u23 23) u87 87),(R u90 Z1563 90),(R u90 Z1563 90)⟩,⟨(R u49 Z2505 49),(R (R Z7839 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3380⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5017 u12 12),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1875,(R (R Z6532 u64 64) u128 128),Z1875,Z1875⟩,Z2673,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3794,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z986 u91 91),(R Z5052 u12 12),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R u109 Z1931 109),Z6781,(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u113 Z2726 113)⟩,⟨⟨Z187,(R Z4168 u78 78),Z187,Z187⟩,⟨Z1133,Z5218,Z1133,Z1133⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7180 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2889⟩,⟨⟨(R Z378 u16 16),Z4722,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u92 (R u90 Z1349 90) 92),Z5463,(R u92 (R u90 Z1349 90) 92),(R u92 (R u90 Z1349 90) 92)⟩,⟨(R u109 Z2320 109),(R Z7601 u30 30),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u109 Z657 109),(R Z4922 u12 12),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R Z1623 u87 87) u91 91),(R Z5757 u36 36),(R (R Z1623 u87 87) u91 91),(R (R Z1623 u87 87) u91 91)⟩,(R u49 Z2527 49),Z3489⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3847,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1018,(R Z5096 u78 78),Z1018,Z1018⟩,⟨(R u102 Z1992 102),(R (R Z6873 u64 64) u128 128),(R u102 Z1992 102),(R u102 Z1992 102)⟩,(R u102 Z2774 102)⟩,⟨⟨(R u65 Z237 65),Z4296,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1215,Z5273,Z1215,Z1215⟩,⟨(R u43 Z2213 43),(R Z7337 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R Z2970 u26 26)⟩,⟨⟨Z395,(R Z4767 u78 78),Z395,Z395⟩,⟨(R u92 Z1458 92),(R (R Z5536 u23 23) u87 87),(R u92 Z1458 92),(R u92 Z1458 92)⟩,⟨(R u109 Z2356 109),(R (R Z7677 u64 64) u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3209⟩,⟨⟨Z752,(R Z4951 u12 12),Z752,Z752⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5784,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2574,Z3546⟩⟩,⟨⟨⟨Z87,Z3880,Z87,Z87⟩,⟨Z1034,(R Z5142 u78 78),Z1034,Z1034⟩,⟨Z2046,(R Z6973 u30 30),Z2046,Z2046⟩,Z2821⟩,⟨⟨Z285,(R (R Z4410 u23 23) u87 87),Z285,Z285⟩,⟨Z1241,(R (R Z5337 u23 23) u87 87),Z1241,Z1241⟩,⟨(R u107 Z2236 107),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z2999⟩,⟨⟨(R u90 Z488 90),(R (R Z4816 u23 23) u87 87),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1516,(R (R (R Z5556 u23 23) u36 36) u87 87),Z1516,Z1516⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7787 u30 30),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3321⟩,⟨⟨Z821,(R (R (R Z4977 u12 12) u23 23) u87 87),Z821,Z821⟩,⟨Z1781,(R Z6262 u16 16),Z1781,Z1781⟩,Z2650,Z3618⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4052 u12 12) u78 78),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1101,(R Z5174 u78 78),Z1101,Z1101⟩,⟨Z2083,(R Z7086 u30 30),Z2083,Z2083⟩,Z2859⟩,⟨⟨(R Z349 u87 87),Z4579,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u90 Z1287 90),Z5399,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u107 Z2275 107),(R (R Z7478 u64 64) u128 128),(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R (R Z3078 u28 28) u64 64)⟩,⟨⟨Z593,(R Z4875 u36 36),Z593,Z593⟩,⟨Z1575,(R (R Z5583 u23 23) u87 87),Z1575,Z1575⟩,(R u113 Z2509 113),Z3390⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5022 u12 12) u36 36),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1879,Z6624,Z1879,Z1879⟩,Z2677,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3810,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z992,(R (R (R Z5059 u23 23) u78 78) u87 87),Z992,Z992⟩,⟨(R u102 Z1979 102),Z6794,(R u102 Z1979 102),(R u102 Z1979 102)⟩,(R Z2755 u38 38)⟩,⟨⟨Z192,(R Z4184 u78 78),Z192,Z192⟩,⟨Z1140,(R (R Z5225 u23 23) u87 87),Z1140,Z1140⟩,⟨Z2171,(R (R Z7237 u64 64) u128 128),Z2171,Z2171⟩,(R u49 Z2902 49)⟩,⟨⟨Z383,(R Z4740 u12 12),Z383,Z383⟩,⟨(R u90 Z1358 90),(R Z5480 u36 36),(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨(R u109 Z2324 109),(R Z7652 u30 30),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u109 Z664 109),(R (R Z4928 u12 12) u36 36),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),Z5768,(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,(R u49 Z2531 49),Z3498⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3860,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1022,(R (R (R Z5104 u23 23) u78 78) u87 87),Z1022,Z1022⟩,⟨Z1996,Z6895,Z1996,Z1996⟩,(R u102 Z2779 102)⟩,⟨⟨Z249,Z4352,Z249,Z249⟩,⟨Z1219,(R Z5281 u36 36),Z1219,Z1219⟩,⟨(R u43 Z2223 43),(R (R Z7344 u16 16) u30 30),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z2978⟩,⟨⟨Z399,Z4781,Z399,Z399⟩,⟨(R Z1489 u30 30),(R (R Z5540 u23 23) u87 87),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u109 Z2361 109),Z7682,(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R Z3234 u64 64)⟩,⟨⟨Z772,(R Z4960 u12 12),Z772,Z772⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5812 u36 36),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2602 113),Z3553⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3885,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1065 u23 23),(R Z5150 u78 78),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2057,(R Z7003 u30 30),Z2057,Z2057⟩,(R Z2838 u87 87)⟩,⟨⟨(R Z294 u78 78),(R (R Z4420 u23 23) u87 87),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1245,Z5372,Z1245,Z1245⟩,⟨(R u107 Z2240 107),Z7399,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u43 (R u27 Z3018 27) 43)⟩,⟨⟨Z500,(R (R Z4823 u23 23) u87 87),Z500,Z500⟩,⟨Z1547,(R (R Z5569 u23 23) u87 87),Z1547,Z1547⟩,⟨(R Z2482 u128 128),(R (R (R Z7793 u30 30) u64 64) u128 128),(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3352⟩,⟨⟨(R Z825 u78 78),(R Z5007 u12 12),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u107 Z1818 107),(R Z6316 u30 30),(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2661,Z3633⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),(R (R (R Z4068 u12 12) u23 23) u87 87),(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z1108,(R Z5186 u78 78),Z1108,Z1108⟩,⟨(R u102 Z2087 102),Z7112,(R u102 Z2087 102),(R u102 Z2087 102)⟩,Z2867⟩,⟨⟨Z353,Z4586,Z353,Z353⟩,⟨(R u92 (R u90 Z1334 90) 92),(R (R (R Z5422 u23 23) u36 36) u87 87),(R u92 (R u90 Z1334 90) 92),(R u92 (R u90 Z1334 90) 92)⟩,⟨(R u45 Z2299 45),(R Z7503 u30 30),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u92 Z3098 92)⟩,⟨⟨(R u92 Z603 92),(R (R Z4905 u12 12) u78 78),(R u92 Z603 92),(R u92 Z603 92)⟩,⟨Z1582,(R Z5708 u36 36),Z1582,Z1582⟩,(R u113 Z2513 113),Z3415⟩,⟨⟨(R Z907 u26 26),(R (R Z5027 u12 12) u36 36),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1883,(R (R Z6700 u64 64) u128 128),Z1883,Z1883⟩,(R u49 Z2682 49),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3817,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z999,(R Z5067 u78 78),Z999,Z999⟩,⟨(R u102 Z1983 102),(R Z6820 u30 30),(R u102 Z1983 102),(R u102 Z1983 102)⟩,Z2762⟩,⟨⟨(R u1 Z200 1),(R Z4220 u36 36),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1144,(R (R Z5231 u23 23) u87 87),Z1144,Z1144⟩,⟨Z2195,(R Z7303 u16 16),Z2195,Z2195⟩,(R u113 Z2937 113)⟩,⟨⟨Z387,(R Z4748 u12 12),Z387,Z387⟩,⟨(R u92 (R u90 Z1450 90) 92),Z5498,(R u92 (R u90 Z1450 90) 92),(R u92 (R u90 Z1450 90) 92)⟩,⟨(R u109 Z2328 109),(R Z7656 u30 30),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z4935 u12 12),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u92 Z1652 92),Z5774,(R u92 Z1652 92),(R u92 Z1652 92)⟩,(R u113 Z2551 113),Z3506⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3866,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u92 Z1026 92),(R (R (R Z5109 u23 23) u78 78) u87 87),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z2020,(R Z6924 u16 16),Z2020,Z2020⟩,Z2795⟩,⟨⟨(R Z269 u38 38),(R (R Z4382 u23 23) u87 87),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1223 u23 23),Z5311,(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨(R u107 Z2227 107),(R (R Z7365 u16 16) u30 30),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z2984⟩,⟨⟨Z403,(R Z4790 u36 36),Z403,Z403⟩,⟨Z1501,(R (R Z5545 u23 23) u87 87),Z1501,Z1501⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R (R Z7704 u30 30) u64 64) u128 128),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3252⟩,⟨⟨Z776,(R (R (R Z4968 u12 12) u23 23) u87 87),Z776,Z776⟩,⟨(R u102 Z1768 102),Z5871,(R u102 Z1768 102),(R u102 Z1768 102)⟩,(R u113 Z2612 113),Z3578⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3976 u12 12),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1090 u87 87),(R Z5155 u78 78),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R (R Z2072 u36 36) u38 38),(R Z7007 u30 30),(R (R Z2072 u36 36) u38 38),(R (R Z2072 u36 36) u38 38)⟩,Z2843⟩,⟨⟨Z328,Z4542,Z328,Z328⟩,⟨(R Z1249 u87 87),Z5377,(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨(R u43 Z2245 43),(R Z7425 u30 30),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u107 Z3037 107)⟩,⟨⟨Z512,Z4863,Z512,Z512⟩,⟨Z1554,(R (R Z5575 u23 23) u87 87),Z1554,Z1554⟩,⟨(R Z2486 u128 128),Z7833,(R Z2486 u128 128),(R Z2486 u128 128)⟩,Z3372⟩,⟨⟨(R Z829 u78 78),(R Z5011 u12 12),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u107 Z1830 107),(R (R Z6400 u64 64) u128 128),(R u107 Z1830 107),(R u107 Z1830 107)⟩,Z2666,Z3641⟩⟩,⟨⟨⟨Z174,(R Z4104 u12 12),Z174,Z174⟩,⟨Z1123,(R Z5191 u78 78),Z1123,Z1123⟩,⟨(R u102 Z2091 102),(R Z7141 u30 30),(R u102 Z2091 102),(R u102 Z2091 102)⟩,Z2873⟩,⟨⟨Z359,Z4680,Z359,Z359⟩,⟨(R u90 Z1340 90),(R (R Z5428 u23 23) u87 87),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R u45 Z2310 45),(R Z7534 u30 30),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u45 Z3111 45)⟩,⟨⟨(R u92 Z610 92),(R (R Z4911 u12 12) u78 78),(R u92 Z610 92),(R u92 Z610 92)⟩,⟨(R u27 Z1591 27),Z5716,(R u27 Z1591 27),(R u27 Z1591 27)⟩,(R u113 Z2517 113),Z3456⟩,⟨⟨(R u90 Z924 90),(R Z5042 u12 12),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1887,(R Z6722 u30 30),Z1887,Z1887⟩,(R u113 Z2708 113),Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3773,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z983 u87 87) u91 91),(R Z5049 u12 12),(R (R Z983 u87 87) u91 91),(R (R Z983 u87 87) u91 91)⟩,⟨(R u109 (R u102 Z1924 102) 109),(R (R Z6770 u16 16) u30 30),(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,(R u113 Z2719 113)⟩,⟨⟨Z184,(R (R (R Z4134 u23 23) u78 78) u87 87),Z184,Z184⟩,⟨Z1128,(R (R Z5208 u23 23) u87 87),Z1128,Z1128⟩,⟨Z2100,(R (R Z7169 u64 64) u128 128),Z2100,Z2100⟩,Z2885⟩,⟨⟨Z369,Z4704,Z369,Z369⟩,⟨(R u92 (R u90 Z1346 90) 92),Z5459,(R u92 (R u90 Z1346 90) 92),(R u92 (R u90 Z1346 90) 92)⟩,⟨(R u109 Z2315 109),(R Z7598 u30 30),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u45 Z628 45),(R (R Z4919 u12 12) u78 78),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R (R Z1619 u87 87) u91 91),(R Z5754 u36 36),(R (R Z1619 u87 87) u91 91),(R (R Z1619 u87 87) u91 91)⟩,(R u49 Z2523 49),Z3465⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3829,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1015 u28 28),(R Z5087 u78 78),(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨(R u102 Z1989 102),(R Z6851 u30 30),(R u102 Z1989 102),(R u102 Z1989 102)⟩,Z2771⟩,⟨⟨(R u65 Z227 65),Z4270,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1212,(R Z5259 u36 36),Z1212,Z1212⟩,⟨Z2205,(R Z7328 u16 16),Z2205,Z2205⟩,Z2957⟩,⟨⟨Z392,(R (R (R Z4754 u23 23) u78 78) u87 87),Z392,Z392⟩,⟨(R u92 (R u90 Z1455 90) 92),Z5505,(R u92 (R u90 Z1455 90) 92),(R u92 (R u90 Z1455 90) 92)⟩,⟨(R u45 Z2335 45),Z7673,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R Z3206 u128 128)⟩,⟨⟨(R Z748 u16 16),(R Z4947 u12 12),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u92 Z1663 92),Z5781,(R u92 Z1663 92),(R u92 Z1663 92)⟩,(R u113 Z2556 113),Z3524⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3876,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1031,(R (R (R Z5114 u23 23) u78 78) u87 87),Z1031,Z1031⟩,⟨Z2041,(R Z6950 u30 30),Z2041,Z2041⟩,Z2816⟩,⟨⟨Z276,(R (R Z4402 u23 23) u87 87),Z276,Z276⟩,⟨Z1238,(R (R Z5334 u23 23) u87 87),Z1238,Z1238⟩,⟨(R u107 Z2233 107),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u90 Z2991 90)⟩,⟨⟨Z455,Z4810,Z455,Z455⟩,⟨Z1513,(R (R Z5550 u23 23) u87 87),Z1513,Z1513⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7783 u30 30),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R Z3262 u128 128)⟩,⟨⟨Z812,(R (R (R Z4974 u12 12) u23 23) u87 87),Z812,Z812⟩,⟨(R u102 Z1774 102),(R (R Z6232 u64 64) u128 128),(R u102 Z1774 102),(R u102 Z1774 102)⟩,Z2626,Z3615⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4032,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1096,(R (R Z5163 u36 36) u78 78),Z1096,Z1096⟩,⟨Z2080,(R (R Z7059 u16 16) u30 30),Z2080,Z2080⟩,Z2852⟩,⟨⟨Z341,Z4575,Z341,Z341⟩,⟨Z1254,(R Z5385 u36 36),Z1254,Z1254⟩,⟨(R u107 Z2272 107),(R Z7456 u30 30),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R (R Z3074 u28 28) u64 64)⟩,⟨⟨(R u107 Z551 107),(R Z4869 u36 36),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1569 u78 78),(R (R Z5580 u23 23) u87 87),(R Z1569 u78 78),(R Z1569 u78 78)⟩,⟨(R u113 Z2506 113),(R (R Z7841 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3382⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5018 u12 12),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1876,(R Z6570 u30 30),Z1876,Z1876⟩,Z2674,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3795,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z988 u87 87) u91 91),(R Z5053 u12 12),(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,⟨(R u102 Z1970 102),(R Z6784 u30 30),(R u102 Z1970 102),(R u102 Z1970 102)⟩,Z2731⟩,⟨⟨Z188,(R Z4172 u78 78),Z188,Z188⟩,⟨Z1134,Z5219,Z1134,Z1134⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R Z2890 u128 128)⟩,⟨⟨Z380,Z4732,Z380,Z380⟩,⟨(R u90 Z1350 90),(R Z5476 u36 36),(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨(R u109 Z2321 109),(R Z7603 u30 30),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u109 Z659 109),(R (R (R Z4923 u12 12) u23 23) u87 87),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1625,(R Z5758 u36 36),Z1625,Z1625⟩,(R u49 Z2528 49),Z3491⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3854,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1019,(R Z5098 u78 78),Z1019,Z1019⟩,⟨(R u102 Z1993 102),(R (R Z6882 u64 64) u128 128),(R u102 Z1993 102),(R u102 Z1993 102)⟩,Z2775⟩,⟨⟨(R u65 Z239 65),Z4299,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1216,Z5274,Z1216,Z1216⟩,⟨(R u43 Z2214 43),(R Z7338 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R Z2972 u26 26)⟩,⟨⟨Z396,Z4769,Z396,Z396⟩,⟨(R u92 (R Z1464 u91 91) 92),(R (R Z5537 u23 23) u87 87),(R u92 (R Z1464 u91 91) 92),(R u92 (R Z1464 u91 91) 92)⟩,⟨(R u109 (R u102 Z2357 102) 109),Z7678,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,(R Z3210 u128 128)⟩,⟨⟨Z753,(R (R (R Z4952 u12 12) u23 23) u87 87),Z753,Z753⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5785,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,(R u49 Z2576 49),Z3547⟩⟩,⟨⟨⟨Z88,Z3881,Z88,Z88⟩,⟨(R u92 Z1035 92),(R Z5144 u78 78),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z2047,Z6976,Z2047,Z2047⟩,(R Z2835 u87 87)⟩,⟨⟨(R u102 Z286 102),(R (R Z4412 u23 23) u87 87),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1242,(R (R Z5338 u23 23) u87 87),Z1242,Z1242⟩,⟨(R u107 Z2237 107),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u43 Z3005 43)⟩,⟨⟨Z489,(R (R Z4820 u23 23) u87 87),Z489,Z489⟩,⟨Z1517,(R (R (R Z5557 u23 23) u36 36) u87 87),Z1517,Z1517⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7788 u30 30),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3322⟩,⟨⟨Z822,(R (R (R Z4978 u12 12) u23 23) u87 87),Z822,Z822⟩,⟨Z1784,(R Z6276 u16 16),Z1784,Z1784⟩,(R Z2651 u36 36),Z3619⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z4054 u12 12),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1102,(R Z5178 u78 78),Z1102,Z1102⟩,⟨Z2084,(R (R Z7094 u64 64) u128 128),Z2084,Z2084⟩,Z2863⟩,⟨⟨(R Z350 u87 87),Z4580,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u90 Z1290 90),Z5413,(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨(R u107 Z2276 107),(R (R Z7487 u64 64) u128 128),(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R u92 Z3087 92)⟩,⟨⟨Z596,Z4898,Z596,Z596⟩,⟨Z1576,(R (R Z5584 u23 23) u87 87),Z1576,Z1576⟩,(R u113 Z2510 113),Z3392⟩,⟨⟨Z883,(R (R Z5024 u12 12) u36 36),Z883,Z883⟩,⟨Z1880,(R (R Z6628 u64 64) u128 128),Z1880,Z1880⟩,Z2678,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3811,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z993,(R Z5062 u78 78),Z993,Z993⟩,⟨(R u102 Z1980 102),(R Z6797 u30 30),(R u102 Z1980 102),(R u102 Z1980 102)⟩,(R Z2757 u38 38)⟩,⟨⟨Z193,(R Z4188 u78 78),Z193,Z193⟩,⟨Z1141,(R (R (R Z5226 u23 23) u36 36) u87 87),Z1141,Z1141⟩,⟨Z2175,(R (R (R Z7264 u30 30) u64 64) u128 128),Z2175,Z2175⟩,(R u113 Z2921 113)⟩,⟨⟨Z384,(R (R Z4742 u12 12) u36 36),Z384,Z384⟩,⟨(R u27 Z1371 27),Z5491,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u109 Z2325 109),(R Z7653 u30 30),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3153⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z4932 u12 12),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5769,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,(R u49 Z2532 49),Z3500⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3861,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u92 Z1023 92),(R (R (R Z5105 u23 23) u78 78) u87 87),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z2006,(R Z6908 u30 30),Z2006,Z2006⟩,(R u102 Z2780 102)⟩,⟨⟨Z258,Z4360,Z258,Z258⟩,⟨Z1220,(R Z5282 u36 36),Z1220,Z1220⟩,⟨(R u43 Z2224 43),(R Z7345 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u90 Z2979 90)⟩,⟨⟨Z400,Z4782,Z400,Z400⟩,⟨(R Z1490 u30 30),(R (R Z5541 u23 23) u87 87),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u109 (R u102 Z2363 102) 109),(R (R Z7684 u64 64) u128 128),(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,(R Z3235 u64 64)⟩,⟨⟨Z773,(R Z4961 u12 12),Z773,Z773⟩,⟨Z1731,(R Z5813 u36 36),Z1731,Z1731⟩,(R u113 Z2603 113),Z3555⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3886,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1076,(R Z5151 u78 78),Z1076,Z1076⟩,⟨Z2058,(R Z7004 u30 30),Z2058,Z2058⟩,(R Z2839 u87 87)⟩,⟨⟨Z300,Z4514,Z300,Z300⟩,⟨Z1246,(R Z5373 u36 36),Z1246,Z1246⟩,⟨(R u107 Z2241 107),(R Z7402 u30 30),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u107 Z3028 107)⟩,⟨⟨(R u90 Z501 90),(R (R Z4824 u23 23) u87 87),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1549,(R (R Z5572 u23 23) u87 87),Z1549,Z1549⟩,⟨Z2483,(R (R (R Z7795 u30 30) u64 64) u128 128),Z2483,Z2483⟩,Z3353⟩,⟨⟨(R Z826 u78 78),(R Z5008 u12 12),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u107 Z1819 107),Z6320,(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2662,Z3635⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),(R Z4080 u12 12),(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨Z1111,(R Z5187 u78 78),Z1111,Z1111⟩,⟨(R u102 Z2088 102),(R Z7137 u30 30),(R u102 Z2088 102),(R u102 Z2088 102)⟩,Z2869⟩,⟨⟨Z354,Z4588,Z354,Z354⟩,⟨(R u92 (R u90 Z1335 90) 92),(R (R Z5424 u23 23) u87 87),(R u92 (R u90 Z1335 90) 92),(R u92 (R u90 Z1335 90) 92)⟩,⟨(R u45 Z2300 45),Z7507,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R Z3099 u128 128)⟩,⟨⟨(R u92 Z605 92),(R (R Z4906 u12 12) u78 78),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u27 Z1584 27),Z5711,(R u27 Z1584 27),(R u27 Z1584 27)⟩,(R u113 Z2514 113),Z3420⟩,⟨⟨(R Z908 u26 26),(R (R Z5028 u12 12) u36 36),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1884,(R (R Z6712 u64 64) u128 128),Z1884,Z1884⟩,(R u49 Z2687 49),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3818,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1001,(R Z5072 u78 78),Z1001,Z1001⟩,⟨(R u102 Z1985 102),Z6824,(R u102 Z1985 102),(R u102 Z1985 102)⟩,(R u102 Z2763 102)⟩,⟨⟨(R u1 Z206 1),Z4232,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1145,(R (R Z5232 u23 23) u87 87),Z1145,Z1145⟩,⟨Z2196,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2196,Z2196⟩,Z2942⟩,⟨⟨Z388,(R Z4749 u12 12),Z388,Z388⟩,⟨(R u92 (R u90 Z1451 90) 92),Z5499,(R u92 (R u90 Z1451 90) 92),(R u92 (R u90 Z1451 90) 92)⟩,⟨Z2329,(R Z7658 u30 30),Z2329,Z2329⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z4936 u12 12),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u92 Z1656 92),Z5775,(R u92 Z1656 92),(R u92 Z1656 92)⟩,(R u113 Z2552 113),Z3515⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3868,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1027,(R (R (R Z5110 u23 23) u78 78) u87 87),Z1027,Z1027⟩,⟨Z2021,(R Z6928 u16 16),Z2021,Z2021⟩,Z2804⟩,⟨⟨(R Z270 u38 38),(R (R Z4384 u23 23) u87 87),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1224 u23 23),(R (R Z5313 u23 23) u87 87),(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨(R u107 Z2228 107),(R (R Z7366 u16 16) u30 30),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u90 Z2985 90)⟩,⟨⟨Z404,Z4795,Z404,Z404⟩,⟨Z1503,(R (R Z5546 u23 23) u87 87),Z1503,Z1503⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R (R Z7775 u30 30) u64 64) u128 128),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3255⟩,⟨⟨Z808,(R (R (R Z4969 u12 12) u23 23) u87 87),Z808,Z808⟩,⟨(R u102 Z1769 102),(R (R Z6026 u64 64) u128 128),(R u102 Z1769 102),(R u102 Z1769 102)⟩,(R u113 Z2613 113),Z3589⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3980 u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1091 u87 87),(R Z5156 u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u102 Z2076 102),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u102 Z2076 102),(R u102 Z2076 102)⟩,Z2844⟩,⟨⟨Z330,(R Z4554 u36 36),Z330,Z330⟩,⟨(R Z1250 u87 87),Z5378,(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨(R u43 Z2248 43),Z7429,(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u43 (R u27 Z531 27) 43),Z4864,(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R u90 Z1556 90),(R (R Z5576 u23 23) u87 87),(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨(R u49 Z2490 49),Z7834,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3373⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5012 u12 12) u36 36),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1866,(R (R Z6490 u64 64) u128 128),Z1866,Z1866⟩,Z2667,Z3661⟩⟩,⟨⟨⟨Z176,(R Z4112 u12 12),Z176,Z176⟩,⟨Z1124,(R (R Z5194 u23 23) u87 87),Z1124,Z1124⟩,⟨Z2092,(R Z7143 u30 30),Z2092,Z2092⟩,Z2876⟩,⟨⟨Z360,Z4684,Z360,Z360⟩,⟨(R u90 Z1341 90),(R (R Z5429 u23 23) u87 87),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u45 Z2311 45),(R (R (R Z7538 u30 30) u64 64) u128 128),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u45 Z3113 45)⟩,⟨⟨(R u92 Z611 92),(R (R (R Z4912 u12 12) u36 36) u78 78),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨Z1601,Z5735,Z1601,Z1601⟩,(R u113 Z2518 113),Z3458⟩,⟨⟨(R u90 Z926 90),(R Z5043 u12 12),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1888,Z6724,Z1888,Z1888⟩,(R u113 Z2712 113),Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3774,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z984 u87 87) u91 91),(R Z5050 u12 12),(R (R Z984 u87 87) u91 91),(R (R Z984 u87 87) u91 91)⟩,⟨(R u109 (R u102 Z1925 102) 109),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,(R u113 Z2720 113)⟩,⟨⟨Z185,(R (R (R Z4136 u23 23) u78 78) u87 87),Z185,Z185⟩,⟨Z1129,Z5212,Z1129,Z1129⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7171 u64 64) u128 128),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R Z2887 u128 128)⟩,⟨⟨Z372,Z4710,Z372,Z372⟩,⟨(R u92 (R u90 Z1347 90) 92),Z5460,(R u92 (R u90 Z1347 90) 92),(R u92 (R u90 Z1347 90) 92)⟩,⟨(R u109 Z2316 109),(R Z7599 u30 30),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u45 Z631 45),(R (R Z4920 u12 12) u78 78),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R (R Z1620 u87 87) u91 91),(R Z5755 u36 36),(R (R Z1620 u87 87) u91 91),(R (R Z1620 u87 87) u91 91)⟩,(R u49 Z2525 49),Z3467⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3830,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1016,(R (R (R Z5088 u23 23) u78 78) u87 87),Z1016,Z1016⟩,⟨(R u102 Z1990 102),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u102 Z1990 102),(R u102 Z1990 102)⟩,(R u102 Z2772 102)⟩,⟨⟨(R u65 Z232 65),Z4276,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1213,Z5265,Z1213,Z1213⟩,⟨Z2206,(R (R (R Z7331 u16 16) u64 64) u128 128),Z2206,Z2206⟩,Z2958⟩,⟨⟨Z393,(R Z4758 u78 78),Z393,Z393⟩,⟨(R u92 Z1456 92),Z5507,(R u92 Z1456 92),(R u92 Z1456 92)⟩,⟨(R u45 Z2336 45),Z7674,(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R Z3207 u128 128)⟩,⟨⟨(R Z749 u16 16),(R Z4949 u12 12),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u92 Z1668 92),Z5782,(R u92 Z1668 92),(R u92 Z1668 92)⟩,(R u113 Z2557 113),Z3525⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3878,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u92 Z1032 92),(R Z5138 u78 78),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨Z2043,(R (R Z6958 u64 64) u128 128),Z2043,Z2043⟩,Z2818⟩,⟨⟨(R u102 Z277 102),(R (R Z4404 u23 23) u87 87),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1239,(R (R Z5335 u23 23) u87 87),Z1239,Z1239⟩,⟨(R u107 Z2234 107),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u90 Z2992 90)⟩,⟨⟨Z459,Z4812,Z459,Z459⟩,⟨Z1514,(R (R (R Z5553 u23 23) u36 36) u87 87),Z1514,Z1514⟩,⟨Z2435,(R Z7784 u30 30),Z2435,Z2435⟩,Z3263⟩,⟨⟨Z813,(R (R (R Z4975 u12 12) u23 23) u87 87),Z813,Z813⟩,⟨(R u102 Z1775 102),(R Z6236 u16 16),(R u102 Z1775 102),(R u102 Z1775 102)⟩,Z2628,Z3616⟩⟩,⟨⟨⟨Z139,Z4040,Z139,Z139⟩,⟨Z1098,(R Z5172 u78 78),Z1098,Z1098⟩,⟨Z2081,(R Z7073 u30 30),Z2081,Z2081⟩,Z2853⟩,⟨⟨Z344,Z4577,Z344,Z344⟩,⟨(R Z1279 u26 26),(R Z5386 u36 36),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u107 Z2273 107),(R Z7457 u30 30),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R (R Z3075 u28 28) u64 64)⟩,⟨⟨(R u107 Z556 107),(R Z4873 u36 36),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1572,(R (R Z5581 u23 23) u87 87),Z1572,Z1572⟩,⟨(R u113 Z2507 113),Z7843,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3385⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5019 u12 12),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1877,(R (R (R Z6598 u30 30) u64 64) u128 128),Z1877,Z1877⟩,Z2675,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3799,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z989,(R Z5054 u12 12),Z989,Z989⟩,⟨(R u102 Z1975 102),Z6786,(R u102 Z1975 102),(R u102 Z1975 102)⟩,Z2734⟩,⟨⟨Z190,(R Z4176 u78 78),Z190,Z190⟩,⟨Z1136,Z5221,Z1136,Z1136⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7218 u30 30),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R Z2891 u128 128)⟩,⟨⟨Z381,(R Z4734 u12 12),Z381,Z381⟩,⟨(R u90 Z1352 90),(R Z5477 u36 36),(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨(R u109 Z2322 109),(R (R (R Z7604 u30 30) u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u109 Z3147 109)⟩,⟨⟨(R u109 Z660 109),(R Z4926 u12 12),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R (R (R Z1646 u16 16) u28 28) u30 30),(R Z5759 u36 36),(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R Z1646 u16 16) u28 28) u30 30)⟩,(R u49 Z2529 49),Z3495⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3858,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u92 Z1020 92),(R Z5099 u78 78),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨(R u102 Z1994 102),Z6889,(R u102 Z1994 102),(R u102 Z1994 102)⟩,(R u102 Z2776 102)⟩,⟨⟨Z244,(R Z4334 u36 36),Z244,Z244⟩,⟨Z1217,Z5275,Z1217,Z1217⟩,⟨(R u43 Z2221 43),(R Z7340 u16 16),(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z2973⟩,⟨⟨Z397,(R (R Z4770 u23 23) u87 87),Z397,Z397⟩,⟨Z1466,(R (R Z5538 u23 23) u87 87),Z1466,Z1466⟩,⟨(R u109 Z2358 109),Z7679,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3211⟩,⟨⟨Z756,(R Z4955 u12 12),Z756,Z756⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5786,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u49 Z2579 49),Z3550⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3882,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1038,(R Z5145 u78 78),Z1038,Z1038⟩,⟨Z2048,(R (R Z6981 u64 64) u128 128),Z2048,Z2048⟩,(R Z2836 u87 87)⟩,⟨⟨(R u102 Z289 102),(R (R Z4414 u23 23) u87 87),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1243,(R (R Z5339 u23 23) u87 87),Z1243,Z1243⟩,⟨(R u107 Z2238 107),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u43 (R u27 Z3009 27) 43)⟩,⟨⟨(R u90 Z495 90),(R (R Z4821 u23 23) u87 87),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1518,(R (R (R Z5558 u23 23) u36 36) u87 87),Z1518,Z1518⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R (R Z7790 u30 30) u64 64) u128 128),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3328⟩,⟨⟨Z823,(R Z5002 u12 12),Z823,Z823⟩,⟨(R u43 Z1801 43),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u43 Z1801 43),(R u43 Z1801 43)⟩,Z2659,Z3620⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4056 u12 12),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1105,(R Z5182 u78 78),Z1105,Z1105⟩,⟨Z2085,(R Z7098 u30 30),Z2085,Z2085⟩,(R Z2864 u64 64)⟩,⟨⟨(R Z351 u87 87),Z4582,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1299,(R (R Z5420 u23 23) u87 87),Z1299,Z1299⟩,⟨(R u107 Z2277 107),(R Z7492 u30 30),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u92 Z3093 92)⟩,⟨⟨(R u92 Z597 92),Z4901,(R u92 Z597 92),(R u92 Z597 92)⟩,⟨(R u27 Z1578 27),(R (R Z5585 u23 23) u87 87),(R u27 Z1578 27),(R u27 Z1578 27)⟩,(R u113 Z2511 113),Z3393⟩,⟨⟨(R Z904 u26 26),(R (R Z5025 u12 12) u36 36),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1881,(R (R Z6686 u64 64) u128 128),Z1881,Z1881⟩,Z2679,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3813,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z995,(R Z5063 u78 78),Z995,Z995⟩,⟨(R u102 Z1981 102),Z6801,(R u102 Z1981 102),(R u102 Z1981 102)⟩,(R Z2759 u38 38)⟩,⟨⟨Z194,(R (R Z4198 u23 23) u87 87),Z194,Z194⟩,⟨Z1142,(R (R Z5229 u23 23) u87 87),Z1142,Z1142⟩,⟨Z2176,(R (R Z7298 u16 16) u30 30),Z2176,Z2176⟩,(R u113 Z2930 113)⟩,⟨⟨Z385,(R Z4746 u12 12),Z385,Z385⟩,⟨(R (R u27 Z1383 27) u28 28),Z5495,(R (R u27 Z1383 27) u28 28),(R (R u27 Z1383 27) u28 28)⟩,⟨(R u109 Z2326 109),(R Z7654 u30 30),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3158⟩,⟨⟨(R Z693 u16 16),(R Z4933 u12 12),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z5770,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,(R u113 Z2549 113),Z3501⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3863,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u92 Z1024 92),(R (R (R (R Z5106 u23 23) u36 36) u78 78) u87 87),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z2017,(R Z6920 u16 16),Z2017,Z2017⟩,Z2782⟩,⟨⟨Z261,(R (R Z4378 u23 23) u87 87),Z261,Z261⟩,⟨Z1221,Z5307,Z1221,Z1221⟩,⟨(R u43 Z2225 43),(R (R Z7362 u16 16) u30 30),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u90 Z2982 90)⟩,⟨⟨Z401,(R (R Z4785 u23 23) u87 87),Z401,Z401⟩,⟨Z1494,(R (R (R Z5542 u23 23) u36 36) u87 87),Z1494,Z1494⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7686 u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R Z3236 u64 64)⟩,⟨⟨Z774,(R Z4962 u12 12),Z774,Z774⟩,⟨(R (R Z1754 u36 36) u38 38),(R Z5814 u36 36),(R (R Z1754 u36 36) u38 38),(R (R Z1754 u36 36) u38 38)⟩,(R u113 Z2604 113),Z3560⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3970,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1077,(R Z5153 u78 78),Z1077,Z1077⟩,⟨Z2059,(R Z7005 u30 30),Z2059,Z2059⟩,Z2840⟩,⟨⟨Z309,Z4536,Z309,Z309⟩,⟨Z1247,Z5375,Z1247,Z1247⟩,⟨Z2242,Z7406,Z2242,Z2242⟩,(R u107 Z3031 107)⟩,⟨⟨(R u90 Z505 90),(R (R Z4825 u23 23) u87 87),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u90 Z1550 90),(R (R Z5573 u23 23) u87 87),(R u90 Z1550 90),(R u90 Z1550 90)⟩,⟨(R Z2484 u128 128),(R (R (R Z7796 u30 30) u64 64) u128 128),(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3357⟩,⟨⟨(R Z827 u78 78),(R Z5009 u12 12),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u107 Z1827 107),(R (R Z6346 u64 64) u128 128),(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2664,Z3637⟩⟩,⟨⟨⟨Z172,(R Z4084 u12 12),Z172,Z172⟩,⟨Z1114,(R Z5189 u78 78),Z1114,Z1114⟩,⟨(R u102 Z2089 102),(R Z7139 u30 30),(R u102 Z2089 102),(R u102 Z2089 102)⟩,Z2870⟩,⟨⟨Z356,(R Z4608 u36 36),Z356,Z356⟩,⟨(R u92 (R u90 Z1336 90) 92),(R (R Z5426 u23 23) u87 87),(R u92 (R u90 Z1336 90) 92),(R u92 (R u90 Z1336 90) 92)⟩,⟨(R u45 Z2301 45),(R Z7531 u30 30),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3105⟩,⟨⟨(R u92 Z608 92),(R (R (R (R Z4907 u12 12) u23 23) u78 78) u87 87),(R u92 Z608 92),(R u92 Z608 92)⟩,⟨(R u27 Z1585 27),Z5714,(R u27 Z1585 27),(R u27 Z1585 27)⟩,(R u113 Z2515 113),Z3451⟩,⟨⟨(R u90 Z920 90),(R Z5039 u12 12),(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1885,Z6713,Z1885,Z1885⟩,(R u49 Z2688 49),Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3821,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1002,(R (R (R Z5074 u23 23) u78 78) u87 87),Z1002,Z1002⟩,⟨(R u102 Z1986 102),(R (R Z6828 u64 64) u128 128),(R u102 Z1986 102),(R u102 Z1986 102)⟩,Z2764⟩,⟨⟨(R u65 Z221 65),Z4242,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1146,(R (R Z5233 u23 23) u87 87),Z1146,Z1146⟩,⟨Z2202,(R (R Z7311 u16 16) u30 30),Z2202,Z2202⟩,Z2946⟩,⟨⟨Z389,(R Z4750 u12 12),Z389,Z389⟩,⟨(R u92 (R u90 Z1452 90) 92),Z5500,(R u92 (R u90 Z1452 90) 92),(R u92 (R u90 Z1452 90) 92)⟩,⟨(R u45 Z2330 45),(R (R (R Z7659 u30 30) u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨Z724,(R (R (R Z4938 u12 12) u23 23) u87 87),Z724,Z724⟩,⟨(R u92 Z1657 92),Z5776,(R u92 Z1657 92),(R u92 Z1657 92)⟩,(R u113 Z2553 113),Z3517⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3873,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1028,(R (R (R Z5111 u23 23) u78 78) u87 87),Z1028,Z1028⟩,⟨Z2022,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2022,Z2022⟩,(R Z2809 u23 23)⟩,⟨⟨(R Z271 u38 38),(R (R (R Z4388 u23 23) u36 36) u87 87),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R Z1225 u23 23),(R (R Z5329 u23 23) u87 87),(R Z1225 u23 23),(R Z1225 u23 23)⟩,⟨(R u107 Z2229 107),(R (R Z7368 u16 16) u30 30),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u90 Z2987 90)⟩,⟨⟨Z405,(R (R Z4799 u23 23) u87 87),Z405,Z405⟩,⟨Z1506,(R (R Z5547 u23 23) u87 87),Z1506,Z1506⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7777 u30 30),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R Z3258 u128 128)⟩,⟨⟨Z809,(R (R (R (R Z4970 u12 12) u23 23) u36 36) u87 87),Z809,Z809⟩,⟨(R u102 Z1770 102),(R (R Z6028 u64 64) u128 128),(R u102 Z1770 102),(R u102 Z1770 102)⟩,(R u113 Z2614 113),Z3591⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z3994 u23 23) u87 87),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1093,(R (R Z5158 u36 36) u78 78),Z1093,Z1093⟩,⟨(R u102 Z2077 102),(R (R Z7015 u64 64) u128 128),(R u102 Z2077 102),(R u102 Z2077 102)⟩,Z2846⟩,⟨⟨Z331,(R Z4556 u36 36),Z331,Z331⟩,⟨(R Z1251 u87 87),Z5379,(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨(R u107 Z2269 107),(R (R Z7433 u64 64) u128 128),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R Z3047 u91 91)⟩,⟨⟨(R u107 Z542 107),Z4865,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u90 Z1558 90),(R (R Z5577 u23 23) u87 87),(R u90 Z1558 90),(R u90 Z1558 90)⟩,⟨(R u49 Z2491 49),(R (R Z7836 u64 64) u128 128),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3375⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5015 u12 12),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1867,(R (R Z6492 u64 64) u128 128),Z1867,Z1867⟩,Z2670,Z3665⟩⟩,⟨⟨⟨Z178,(R Z4116 u12 12),Z178,Z178⟩,⟨Z1125,Z5198,Z1125,Z1125⟩,⟨Z2093,(R (R (R Z7144 u30 30) u64 64) u128 128),Z2093,Z2093⟩,Z2878⟩,⟨⟨Z363,Z4692,Z363,Z363⟩,⟨(R u90 Z1342 90),(R (R Z5430 u23 23) u87 87),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u45 Z2312 45),(R (R Z7560 u64 64) u128 128),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u45 Z3115 45)⟩,⟨⟨Z613,(R (R Z4916 u12 12) u78 78),Z613,Z613⟩,⟨Z1602,Z5743,Z1602,Z1602⟩,(R u113 Z2519 113),Z3460⟩,⟨⟨(R u90 Z927 90),(R Z5044 u12 12),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1889,Z6736,Z1889,Z1889⟩,(R u113 Z2713 113),Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3793,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z985 u87 87),(R Z5051 u12 12),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u109 Z1930 109),Z6779,(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u113 Z2725 113)⟩,⟨⟨Z186,(R Z4166 u78 78),Z186,Z186⟩,⟨Z1131,(R Z5213 u36 36),Z1131,Z1131⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z7179 u16 16) u30 30),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R Z2888 u128 128)⟩,⟨⟨(R Z377 u16 16),Z4712,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u92 (R u90 Z1348 90) 92),Z5461,(R u92 (R u90 Z1348 90) 92),(R u92 (R u90 Z1348 90) 92)⟩,⟨(R u109 Z2317 109),(R Z7600 u30 30),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u109 Z3141 109)⟩,⟨⟨(R u45 Z634 45),(R Z4921 u12 12),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1622 u87 87),(R Z5756 u36 36),(R Z1622 u87 87),(R Z1622 u87 87)⟩,(R u49 Z2526 49),Z3488⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3832,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u92 Z1017 92),(R (R Z5093 u36 36) u78 78),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨(R u102 Z1991 102),(R (R Z6862 u64 64) u128 128),(R u102 Z1991 102),(R u102 Z1991 102)⟩,Z2773⟩,⟨⟨(R u65 Z233 65),(R Z4280 u36 36),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1214,Z5271,Z1214,Z1214⟩,⟨(R u43 Z2210 43),(R (R Z7334 u16 16) u30 30),(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z2963⟩,⟨⟨Z394,(R Z4764 u78 78),Z394,Z394⟩,⟨(R u92 Z1457 92),(R (R Z5532 u23 23) u87 87),(R u92 Z1457 92),(R u92 Z1457 92)⟩,⟨(R u45 Z2339 45),Z7675,(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R Z3208 u128 128)⟩,⟨⟨Z751,(R Z4950 u12 12),Z751,Z751⟩,⟨(R Z1675 u128 128),Z5783,(R Z1675 u128 128),(R Z1675 u128 128)⟩,(R u113 Z2558 113),Z3545⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3879,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u92 Z1033 92),(R Z5141 u78 78),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨Z2044,(R Z6962 u30 30),Z2044,Z2044⟩,Z2819⟩,⟨⟨(R u102 Z283 102),(R (R Z4408 u23 23) u87 87),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1240,(R (R Z5336 u23 23) u87 87),Z1240,Z1240⟩,⟨(R u107 Z2235 107),(R Z7389 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z2993⟩,⟨⟨(R (R Z483 u12 12) u26 26),(R (R Z4815 u23 23) u87 87),(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨Z1515,(R (R (R Z5554 u23 23) u36 36) u87 87),Z1515,Z1515⟩,⟨(R Z2457 u16 16),(R (R (R Z7786 u30 30) u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3318⟩,⟨⟨Z820,(R (R (R Z4976 u12 12) u23 23) u87 87),Z820,Z820⟩,⟨(R u102 Z1776 102),(R Z6240 u16 16),(R u102 Z1776 102),(R u102 Z1776 102)⟩,Z2646,Z3617⟩⟩,⟨⟨⟨Z141,Z4048,Z141,Z141⟩,⟨Z1099,(R Z5173 u78 78),Z1099,Z1099⟩,⟨Z2082,(R (R Z7081 u64 64) u128 128),Z2082,Z2082⟩,Z2856⟩,⟨⟨(R Z347 u87 87),Z4578,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u90 Z1286 90),(R Z5387 u36 36),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u107 Z2274 107),(R (R (R Z7460 u30 30) u64 64) u128 128),(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R (R Z3077 u28 28) u64 64)⟩,⟨⟨(R Z559 u91 91),(R Z4874 u36 36),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u27 Z1573 27),(R (R Z5582 u23 23) u87 87),(R u27 Z1573 27),(R u27 Z1573 27)⟩,⟨(R u113 Z2508 113),(R (R Z7847 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3388⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5020 u12 12),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1878,(R (R (R Z6600 u30 30) u64 64) u128 128),Z1878,Z1878⟩,Z2676,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3800,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z990,(R Z5055 u12 12),Z990,Z990⟩,⟨(R u102 Z1976 102),Z6788,(R u102 Z1976 102),(R u102 Z1976 102)⟩,Z2749⟩,⟨⟨Z191,(R Z4180 u78 78),Z191,Z191⟩,⟨Z1137,(R (R Z5224 u23 23) u87 87),Z1137,Z1137⟩,⟨Z2155,(R Z7229 u30 30),Z2155,Z2155⟩,(R Z2892 u128 128)⟩,⟨⟨Z382,(R (R (R Z4737 u12 12) u23 23) u87 87),Z382,Z382⟩,⟨(R u90 Z1353 90),(R Z5478 u36 36),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u109 Z2323 109),(R (R Z7631 u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u109 Z663 109),(R Z4927 u12 12),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),(R Z5760 u36 36),(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩,(R u49 Z2530 49),Z3496⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3859,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1021,(R Z5101 u78 78),Z1021,Z1021⟩,⟨(R u102 Z1995 102),(R Z6892 u30 30),(R u102 Z1995 102),(R u102 Z1995 102)⟩,(R u102 Z2777 102)⟩,⟨⟨Z247,(R Z4336 u36 36),Z247,Z247⟩,⟨Z1218,Z5276,Z1218,Z1218⟩,⟨(R u43 Z2222 43),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u90 Z2976 90)⟩,⟨⟨Z398,Z4774,Z398,Z398⟩,⟨Z1477,(R (R Z5539 u23 23) u87 87),Z1477,Z1477⟩,⟨(R u109 (R u102 Z2360 102) 109),(R (R Z7681 u64 64) u128 128),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,(R Z3232 u64 64)⟩,⟨⟨Z758,(R (R Z4957 u12 12) u36 36),Z758,Z758⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5787,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u49 Z2588 49),Z3551⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3884,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1042,(R (R Z5148 u36 36) u78 78),Z1042,Z1042⟩,⟨Z2049,(R Z7002 u30 30),Z2049,Z2049⟩,(R Z2837 u87 87)⟩,⟨⟨(R u102 Z292 102),(R (R Z4416 u23 23) u87 87),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1244,Z5368,Z1244,Z1244⟩,⟨(R u107 Z2239 107),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u43 Z3016 43)⟩,⟨⟨(R u90 Z499 90),(R (R Z4822 u23 23) u87 87),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u90 Z1546 90),(R (R Z5568 u23 23) u87 87),(R u90 Z1546 90),(R u90 Z1546 90)⟩,⟨Z2479,(R Z7791 u30 30),Z2479,Z2479⟩,Z3351⟩,⟨⟨(R Z824 u78 78),(R (R Z5003 u12 12) u36 36),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u107 Z1815 107),(R Z6314 u30 30),(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2660,Z3632⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R (R (R Z4066 u12 12) u23 23) u87 87),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1107,(R Z5183 u78 78),Z1107,Z1107⟩,⟨(R u102 Z2086 102),(R Z7109 u30 30),(R u102 Z2086 102),(R u102 Z2086 102)⟩,(R Z2865 u64 64)⟩,⟨⟨(R Z352 u87 87),Z4584,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R Z1306 u91 91),(R (R Z5421 u23 23) u87 87),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R u107 Z2278 107),(R (R Z7500 u64 64) u128 128),(R u107 Z2278 107),(R u107 Z2278 107)⟩,(R u92 Z3094 92)⟩,⟨⟨(R u92 Z599 92),(R (R Z4904 u12 12) u78 78),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u27 Z1579 27),(R (R Z5586 u23 23) u87 87),(R u27 Z1579 27),(R u27 Z1579 27)⟩,(R u113 Z2512 113),Z3399⟩,⟨⟨Z906,(R (R Z5026 u12 12) u36 36),Z906,Z906⟩,⟨Z1882,(R (R Z6688 u64 64) u128 128),Z1882,Z1882⟩,Z2680,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3816,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z996,(R (R Z5064 u36 36) u78 78),Z996,Z996⟩,⟨(R u102 Z1982 102),(R Z6809 u30 30),(R u102 Z1982 102),(R u102 Z1982 102)⟩,(R Z2760 u38 38)⟩,⟨⟨(R u1 Z195 1),(R (R Z4200 u23 23) u87 87),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1143,(R (R Z5230 u23 23) u87 87),Z1143,Z1143⟩,⟨Z2178,(R Z7299 u16 16),Z2178,Z2178⟩,(R u113 Z2934 113)⟩,⟨⟨Z386,(R Z4747 u12 12),Z386,Z386⟩,⟨(R (R u27 Z1385 27) u28 28),Z5496,(R (R u27 Z1385 27) u28 28),(R (R u27 Z1385 27) u28 28)⟩,⟨(R u109 Z2327 109),(R Z7655 u30 30),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z4934 u12 12),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),Z5772,(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,(R u113 Z2550 113),Z3505⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3864,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1025,(R (R (R Z5108 u23 23) u78 78) u87 87),Z1025,Z1025⟩,⟨Z2018,(R (R Z6923 u16 16) u30 30),Z2018,Z2018⟩,Z2787⟩,⟨⟨Z268,(R (R Z4380 u23 23) u87 87),Z268,Z268⟩,⟨(R Z1222 u23 23),Z5309,(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R u107 Z2226 107),(R (R Z7363 u16 16) u30 30),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z2983⟩,⟨⟨Z402,Z4789,Z402,Z402⟩,⟨Z1497,(R (R Z5544 u23 23) u87 87),Z1497,Z1497⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7687 u64 64) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3237⟩,⟨⟨Z775,(R Z4963 u12 12),Z775,Z775⟩,⟨(R Z1756 u38 38),Z5869,(R Z1756 u38 38),(R Z1756 u38 38)⟩,(R u113 Z2605 113),Z3572⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3974 u12 12),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1089 u87 87),(R Z5154 u78 78),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z2069,(R Z7006 u30 30),Z2069,Z2069⟩,Z2841⟩,⟨⟨(R Z323 u23 23),Z4538,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R Z1248 u87 87),Z5376,(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨(R u43 Z2243 43),(R Z7414 u30 30),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u107 Z3033 107)⟩,⟨⟨(R Z507 u78 78),(R Z4859 u36 36),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u90 Z1552 90),(R (R Z5574 u23 23) u87 87),(R u90 Z1552 90),(R u90 Z1552 90)⟩,⟨(R Z2485 u128 128),(R (R Z7816 u64 64) u128 128),(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3359⟩,⟨⟨Z828,(R Z5010 u12 12),Z828,Z828⟩,⟨(R u107 Z1828 107),(R (R Z6348 u64 64) u128 128),(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2665,Z3639⟩⟩,⟨⟨⟨Z173,(R Z4100 u12 12),Z173,Z173⟩,⟨Z1122,(R Z5190 u78 78),Z1122,Z1122⟩,⟨(R u102 Z2090 102),(R Z7140 u30 30),(R u102 Z2090 102),(R u102 Z2090 102)⟩,Z2872⟩,⟨⟨Z357,Z4676,Z357,Z357⟩,⟨(R u92 (R u90 Z1337 90) 92),(R (R Z5427 u23 23) u87 87),(R u92 (R u90 Z1337 90) 92),(R u92 (R u90 Z1337 90) 92)⟩,⟨(R u45 Z2309 45),(R Z7532 u30 30),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u45 Z3108 45)⟩,⟨⟨Z609,(R (R Z4910 u12 12) u78 78),Z609,Z609⟩,⟨Z1588,Z5715,Z1588,Z1588⟩,(R u113 Z2516 113),Z3452⟩,⟨⟨(R u90 Z923 90),(R Z5040 u12 12),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1886,Z6719,Z1886,Z1886⟩,(R u49 Z2694 49),Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3823,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1005,(R Z5078 u78 78),Z1005,Z1005⟩,⟨(R u102 Z1987 102),(R Z6848 u30 30),(R u102 Z1987 102),(R u102 Z1987 102)⟩,(R u102 Z2768 102)⟩,⟨⟨(R u65 Z225 65),Z4244,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1147,(R (R Z5234 u23 23) u87 87),Z1147,Z1147⟩,⟨Z2203,(R (R (R Z7319 u16 16) u64 64) u128 128),Z2203,Z2203⟩,Z2947⟩,⟨⟨Z390,(R Z4751 u78 78),Z390,Z390⟩,⟨(R u92 (R u90 Z1453 90) 92),Z5502,(R u92 (R u90 Z1453 90) 92),(R u92 (R u90 Z1453 90) 92)⟩,⟨(R u45 Z2332 45),(R (R Z7666 u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3189⟩,⟨⟨(R Z746 u16 16),(R Z4941 u12 12),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1659,Z5779,Z1659,Z1659⟩,(R u113 Z2554 113),Z3519⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3874,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u92 Z1029 92),(R (R (R Z5112 u23 23) u78 78) u87 87),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z2032,(R Z6937 u30 30),Z2032,Z2032⟩,(R Z2810 u23 23)⟩,⟨⟨(R Z272 u38 38),(R (R Z4396 u23 23) u87 87),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1226 u23 23),(R (R Z5330 u23 23) u87 87),(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨(R u107 Z2230 107),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u90 Z2988 90)⟩,⟨⟨(R u1 Z414 1),Z4806,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1507,(R (R Z5548 u23 23) u87 87),Z1507,Z1507⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R (R Z7781 u30 30) u64 64) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R Z3260 u128 128)⟩,⟨⟨Z810,(R (R (R Z4972 u12 12) u23 23) u87 87),Z810,Z810⟩,⟨Z1771,(R (R Z6100 u64 64) u128 128),Z1771,Z1771⟩,(R u113 Z2616 113),Z3613⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z3996 u23 23) u87 87),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1094 u87 87),(R (R Z5159 u36 36) u78 78),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u102 Z2078 102),(R (R Z7026 u64 64) u128 128),(R u102 Z2078 102),(R u102 Z2078 102)⟩,Z2847⟩,⟨⟨Z333,Z4566,Z333,Z333⟩,⟨(R Z1252 u87 87),Z5380,(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨(R u107 Z2270 107),(R Z7454 u30 30),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3052⟩,⟨⟨(R u107 Z545 107),Z4866,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1560,(R (R Z5578 u23 23) u87 87),Z1560,Z1560⟩,⟨(R u49 Z2495 49),Z7837,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3378⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5016 u12 12),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1873,Z6504,Z1873,Z1873⟩,Z2671,Z3680⟩⟩,⟨⟨⟨Z179,(R Z4120 u12 12),Z179,Z179⟩,⟨Z1126,(R Z5199 u36 36),Z1126,Z1126⟩,⟨Z2094,(R (R Z7151 u64 64) u128 128),Z2094,Z2094⟩,Z2879⟩,⟨⟨Z365,Z4696,Z365,Z365⟩,⟨(R u92 (R u90 Z1344 90) 92),(R Z5455 u36 36),(R u92 (R u90 Z1344 90) 92),(R u92 (R u90 Z1344 90) 92)⟩,⟨(R u109 Z2313 109),(R (R Z7565 u64 64) u128 128),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u45 Z3121 45)⟩,⟨⟨Z618,(R (R Z4917 u12 12) u78 78),Z618,Z618⟩,⟨Z1608,Z5749,Z1608,Z1608⟩,(R u113 Z2521 113),Z3462⟩,⟨⟨Z932,(R Z5047 u12 12),Z932,Z932⟩,⟨(R Z1913 u38 38),(R Z6739 u30 30),(R Z1913 u38 38),(R Z1913 u38 38)⟩,(R u113 Z2714 113),Z3765⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28784 ok28784)
