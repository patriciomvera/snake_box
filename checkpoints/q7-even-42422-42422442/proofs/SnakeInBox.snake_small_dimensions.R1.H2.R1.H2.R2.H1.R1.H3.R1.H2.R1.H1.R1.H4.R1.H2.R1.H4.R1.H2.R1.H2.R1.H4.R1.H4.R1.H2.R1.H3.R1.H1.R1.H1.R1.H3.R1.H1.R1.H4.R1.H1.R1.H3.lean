import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s18364 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 13422362678) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4228210703) (lf 801730904363253796) (lf 4228210703) (lf 4228210703)) (lf 1925351) (lf 3506559)) (node (node (lf 112709673787525) (lf 1135039055815180400) (lf 112709673787525) (lf 112709673787525)) (node (lf 104466222547104) (lf 91270471270436) (lf 104466222547104) (lf 104466222547104)) (lf 132507057823949) (lf 9663905808)) (node (node (lf 1237129) (lf 6493992579054663139336) (lf 1237129) (lf 1237129)) (node (lf 1071978770998051014) (lf 8707664936990316838954) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 8523817079) (lf 1135019264605519900)) (node (node (lf 57727649128487) (lf 7010609501709550452748) (lf 57727649128487) (lf 57727649128487)) (node (lf 1843417) (lf 130855037943876) (lf 1843417) (lf 1843417)) (lf 3408159) (lf 113257751363624))) (node (node (node (lf 872488965) (lf 138546787582006) (lf 872488965) (lf 872488965)) (node (lf 132503030833297) (lf 792727003643379754) (lf 132503030833297) (lf 132503030833297)) (lf 15638241477) (lf 10939170856)) (node (node (lf 113809185431687) (lf 116009483894820) (lf 113809185431687) (lf 113809185431687)) (node (lf 8412670170696942895236) (lf 96768029491236) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7584211023) (lf 112159850332176)) (node (node (lf 10478164998020038606868) (lf 720654015100207116) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 53331750395921) (lf 9003074050948594499626) (lf 53331750395921) (lf 53331750395921)) (lf 16980599019) (lf 1008893184392462366)) (node (node (lf 26941055131661) (lf 792721504877281294) (lf 26941055131661) (lf 26941055131661)) (lf 1728667) (lf 3547567) (lf 954857684640104492))) (node (node (node (lf 2617368583) (lf 13825409102) (lf 2617368583) (lf 2617368583)) (node (lf 64325524299813) (lf 1098975076840013872) (lf 64325524299813) (lf 64325524299813)) (lf 9076870068535266164902) (lf 123158389325876)) (node (node (lf 44533509398537) (lf 1004396186532397094) (lf 44533509398537) (lf 44533509398537)) (node (lf 8560262138234951729288) (lf 8707908128071660404772) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 62129856913489) (lf 327708)) (node (node (lf 10805829777) (lf 1098966279404814348) (lf 10805829777) (lf 10805829777)) (node (lf 134704470204565) (lf 107763951239216) (lf 134704470204565) (lf 134704470204565)) (lf 139104127525053) (lf 927828392710619166)) (node (node (lf 59926403915789) (lf 6272631656766815633428) (lf 59926403915789) (lf 59926403915789)) (lf 15101305045) (lf 3375457) (lf 8855337969871575646252))) (node (node (node (lf 9597722763) (lf 17046683768) (lf 9597722763) (lf 9597722763)) (node (lf 1564735) (lf 127554087092304) (lf 1564735) (lf 1564735)) (lf 15906726059) (lf 15033983072)) (node (node (lf 12013723795) (lf 15973736558) (lf 12013723795) (lf 12013723795)) (node (lf 100344237589254090412032012) (lf 8781496947082539794470) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16577880243) (lf 442396)) (node (node (lf 29140078370853) (lf 6936741460621285212172) (lf 29140078370853) (lf 29140078370853)) (node (lf 2023635) (lf 8707718990081450033212) (lf 2023635) (lf 2023635)) (lf 9408965512754617893054) (lf 8053506088)) (node (node (lf 8707709976289488486564) (lf 8707655917696434176020) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 12986944728738600517712) (lf 3408249) (lf 983092)))) (node (node (node (node (lf 1335429) (lf 15033172022) (lf 1335429) (lf 1335429)) (node (lf 1450033) (lf 1044925284241702948) (lf 1450033) (lf 1450033)) (lf 1990891) (lf 1335324)) (node (node (lf 7527046280383705464964) (lf 1004399483054063624) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1663171) (lf 7010528450110397169700) (lf 1663171) (lf 1663171)) (lf 132507057627309) (lf 900799095143464976)) (node (node (lf 1319049) (lf 6567788562548890320904) (lf 1319049) (lf 1319049)) (node (lf 44535523156041) (lf 7231970447087142141994) (lf 44535523156041) (lf 44535523156041)) (lf 17114783975) (lf 131949449314332)) (node (node (lf 57727112224777) (lf 8707709956493916209164) (lf 57727112224777) (lf 57727112224777)) (node (lf 761883) (lf 134155988795496) (lf 761883) (lf 761883)) (lf 3309861) (lf 123153356161064))) (node (node (node (lf 9463472261) (lf 131954818023496) (lf 9463472261) (lf 9463472261)) (node (lf 11289650596080848748562) (lf 882798996190953514) (lf 11289650596080848748562) (lf 11289650596080848748562)) (lf 15906676901) (lf 107213926858796)) (node (node (lf 711647915559436422) (lf 122608298491966) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 15503794375) (lf 9002812838871671652388) (lf 15503794375) (lf 15503794375)) (lf 140203907735759) (lf 9664659472)) (node (node (lf 10551960965571011592206) (lf 6936642381429482881036) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 62128917192721) (lf 9002812845468741419056) (lf 62128917192721) (lf 62128917192721)) (lf 2072701) (lf 86869472100382)) (node (node (lf 59926403964965) (lf 7010555459613533536270) (lf 59926403964965) (lf 59926403964965)) (lf 9224371956932425629850) (lf 3391821) (lf 954857684640120876))) (node (node (node (lf 13355835527) (lf 131955623329876) (lf 13355835527) (lf 13355835527)) (node (lf 34638307680295) (lf 1044932980823097394) (lf 34638307680295) (lf 34638307680295)) (lf 62129453998121) (lf 138551552344116)) (node (node (lf 97316511015053) (lf 1004406082808283184) (lf 97316511015053) (lf 97316511015053)) (node (lf 13893214411) (lf 134151425392676) (lf 13893214411) (lf 13893214411)) (lf 13577312605488510795824) (lf 123151745089564)) (node (node (lf 15100813457) (lf 6567779557548658819084) (lf 15100813457) (lf 15100813457)) (node (lf 9002984002601856041108) (lf 9003074054247129382960) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1139548160517701820) (lf 94566053412904)) (node (node (lf 97318390292621) (lf 8707601874500905631764) (lf 97318390292621) (lf 97318390292621)) (lf 16980353237) (lf 3490145) (lf 1008900882584829996))) (node (node (node (lf 10403045515) (lf 8855355999663247949896) (lf 10403045515) (lf 10403045515)) (node (lf 8523341855) (lf 15839002732) (lf 8523341855) (lf 8523341855)) (lf 15772246187) (lf 1597560)) (node (node (lf 46732801187861) (lf 6124949611188743929864) (lf 46732801187861) (lf 46732801187861)) (node (lf 130305886871693) (lf 127554489745446) (lf 130305886871693) (lf 130305886871693)) (lf 68727597867093) (lf 138546787041308)) (node (node (lf 125355869642914) (lf 9002776796880513089548) (lf 125355869642914) (lf 125355869642914)) (node (lf 2023575) (lf 12617121852) (lf 2023575) (lf 2023575)) (lf 3293449) (lf 14227767336)) (node (node (lf 8707709976289488437388) (lf 9002812830075578630164) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1585320401457315920) (lf 3506553) (lf 954873077803057204)))) (node (node (node (node (lf 1335431) (lf 17046683702) (lf 1335431) (lf 1335431)) (node (lf 3288670225) (lf 765703206855852070) (lf 3288670225) (lf 3288670225)) (lf 1990819) (lf 131954482479132)) (node (node (lf 1171471) (lf 1004392886252634124) (lf 1171471) (lf 1171471)) (node (lf 117111747322053) (lf 93469494558756) (lf 117111747322053) (lf 117111747322053)) (lf 9298240007368016167116) (lf 79168461504528)) (node (node (lf 2080612379) (lf 91268592222216) (lf 2080612379) (lf 2080612379)) (node (lf 53331750412361) (lf 9002857878166480322602) (lf 53331750412361) (lf 53331750412361)) (lf 1693419988264583256) (lf 1080950779504033822)) (node (node (lf 94569476931722) (lf 104463000387596) (lf 94569476931722) (lf 94569476931722)) (lf 104576584825608356753915930) (lf 3244337) (lf 1144046255204073512))) (node (node (node (lf 10000375941) (lf 123158993305676) (lf 10000375941) (lf 10000375941)) (node (lf 133052920774802) (lf 11409817642) (lf 133052920774802) (lf 133052920774802)) (lf 7449944167) (lf 900827139401121836)) (node (node (lf 927828394254614662) (lf 1004400584444756004) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1646665) (lf 8560136017098110894116) (lf 1646665) (lf 1646665)) (lf 1144046262788374758) (lf 8265060158517142978576)) (node (node (lf 86441664369572064459407374) (lf 747685508469276684) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1728707) (lf 8560136023695180660784) (lf 1728707) (lf 1728707)) (lf 14020088513050138345532) (lf 113260301500446)) (node (node (lf 33538393350181) (lf 747685509006147604) (lf 33538393350181) (lf 33538393350181)) (lf 8389402717) (lf 3457359) (lf 112161729380396))) (node (node (node (lf 79791760605864921497911300) (lf 131956428636256) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11437512784544503480342) (lf 1062952876890751036) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 128108541542600) (lf 139651063988278)) (node (node (lf 6493974569610265067656) (lf 14966718512) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 8634004080183119200394) (lf 6936768496512700645414) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 132507192074417) (lf 94561624227868)) (node (node (lf 319523) (lf 8560027917512914272268) (lf 319523) (lf 319523)) (node (lf 729111) (lf 7010609522600271380530) (lf 729111) (lf 729111)) (lf 14093884496544902398014) (lf 112155286732840)) (node (node (lf 103915460059277) (lf 8560036929110215540756) (lf 103915460059277) (lf 103915460059277)) (lf 778319) (lf 3178861) (lf 8053506100))) (node (node (node (lf 1155085) (lf 8265069198701746569292) (lf 1155085) (lf 1155085)) (node (lf 12819341489) (lf 6494001601647080685604) (lf 12819341489) (lf 12819341489)) (lf 68727060930605) (lf 17047249022)) (node (node (lf 116558232961156) (lf 738678308946083848) (lf 116558232961156) (lf 116558232961156)) (node (lf 990904631520952460) (lf 7010555475006696325162) (lf 990904631520952460) (lf 990904631520952460)) (lf 139104664576213) (lf 15033171996)) (node (node (lf 3691323431) (lf 7231916387398939181068) (lf 3691323431) (lf 3691323431)) (node (lf 8120901717) (lf 130854501072956) (lf 8120901717) (lf 8120901717)) (lf 3178773) (lf 16912449576)) (node (node (lf 7449485355) (lf 8560145015501272629268) (lf 7449485355) (lf 7449485355)) (lf 123709958095008) (lf 3416479) (lf 1008919572671742004)))) (node (node (node (node (lf 1597579) (lf 113257751363638) (lf 1597579) (lf 1597579)) (node (lf 62125695672361) (lf 855775199403425830) (lf 62125695672361) (lf 62125695672361)) (lf 7315693605) (lf 13087522846)) (node (node (lf 5301854223) (lf 1004399483456716814) (lf 5301854223) (lf 5301854223)) (node (lf 117111747289221) (lf 7231916400593078714404) (lf 117111747289221) (lf 117111747289221)) (lf 9298226494919463764140) (lf 1134986279256490000)) (node (node (lf 33537051025429) (lf 103363220307976) (lf 33537051025429) (lf 33537051025429)) (node (lf 53331750412305) (lf 104465013653546) (lf 53331750412305) (lf 53331750412305)) (lf 2056315) (lf 774706000816341022)) (node (node (lf 128654337392778) (lf 9003074034455920082956) (lf 128654337392778) (lf 128654337392778)) (lf 2056413) (lf 3408183) (lf 11543150636))) (node (node (node (lf 13221666949) (lf 139651667968076) (lf 13221666949) (lf 13221666949)) (node (lf 29140480991253) (lf 96767761317936) (lf 29140480991253) (lf 29140480991253)) (lf 15638257831) (lf 548916)) (node (node (lf 26939175854089) (lf 1098994318561935396) (lf 26939175854089) (lf 26939175854089)) (node (lf 128107668906121) (lf 8707718976887310499876) (lf 128107668906121) (lf 128107668906121)) (lf 1144045712696983758) (lf 774706000279355420)) (node (node (lf 8191210140627843072142) (lf 855771899526365196) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 64327135043605) (lf 8707718983484380266544) (lf 64327135043605) (lf 64327135043605)) (lf 139105067245757) (lf 10604183582)) (node (node (lf 59927477755949) (lf 846764700808478740) (lf 59927477755949) (lf 59927477755949)) (lf 6241820701) (lf 3539285) (lf 131952938975276))) (node (node (node (lf 13490004101) (lf 16107110512) (lf 13490004101) (lf 13490004101)) (node (lf 68723570810909) (lf 1062953976402378814) (lf 68723570810909) (lf 68723570810909)) (lf 7449960523) (lf 13825761358)) (node (node (lf 792721505079361672) (lf 1071979319612260414) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 44535388872717) (lf 9002803832771928522790) (lf 44535388872717) (lf 44535388872717)) (lf 132506990739632) (lf 426012)) (node (node (lf 1368227) (lf 6936723446222775697420) (lf 1368227) (lf 1368227)) (node (lf 974871) (lf 104465550524466) (lf 974871) (lf 974871)) (lf 1148555360443678942) (lf 8053489704)) (node (node (lf 103915460010125) (lf 8707628896098669903892) (lf 103915460010125) (lf 103915460010125)) (lf 1827023) (lf 3482023) (lf 13825065012))) (node (node (node (lf 42334217805837) (lf 8855446074954330406990) (lf 42334217805837) (lf 42334217805837)) (node (lf 1548465) (lf 747687703466000420) (lf 1548465) (lf 1548465)) (lf 132507057873069) (lf 1135023667417153620)) (node (node (lf 1237127) (lf 87970057682952) (lf 1237127) (lf 1237127)) (node (lf 1062970472097415308) (lf 9002803834970951778346) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 138554908754132) (lf 17046683676)) (node (node (lf 26940786663461) (lf 96766418878476) (lf 26940786663461) (lf 26940786663461)) (node (lf 15101272277) (lf 130854635290686) (lf 15101272277) (lf 15101272277)) (lf 3473693) (lf 1008918473160097832)) (node (node (lf 7449485327) (lf 134150351650836) (lf 7449485327) (lf 7449485327)) (lf 1925349) (lf 3383707) (lf 1144037459110920244))))) (node (node (node (node (node (lf 1106053) (lf 13690830902) (lf 1106053) (lf 1106053)) (node (lf 7449600043) (lf 846766900637040676) (lf 7449600043) (lf 7449600043)) (lf 1990887) (lf 10939924496)) (node (node (lf 112711552868493) (lf 1144052852273938552) (lf 112711552868493) (lf 112711552868493)) (node (lf 565315) (lf 6494019616045590200356) (lf 565315) (lf 565315)) (lf 132507057823917) (lf 1080943082922541072)) (node (node (lf 1319061) (lf 8560027915313891016712) (lf 1319061) (lf 1319061)) (node (lf 999912930287337614) (lf 9002812842170206535722) (lf 999912930287337614) (lf 999912930287337614)) (lf 8121147447) (lf 113257751363612)) (node (node (lf 57727112241161) (lf 7231970430594467725324) (lf 57727112241161) (lf 57727112241161)) (node (lf 1777865) (lf 15570108496) (lf 1777865) (lf 1777865)) (lf 3490079) (lf 1144027563506122792))) (node (node (node (lf 2483101701) (lf 113263120072776) (lf 2483101701) (lf 2483101701)) (node (lf 16174686353) (lf 801734202898137130) (lf 16174686353) (lf 16174686353)) (lf 15638241445) (lf 1335336)) (node (node (lf 113810124972175) (lf 122606553661476) (lf 113810124972175) (lf 113810124972175)) (node (lf 8412670172895966150788) (lf 6936777502612443775012) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 8523735119) (lf 116557896908816)) (node (node (lf 10478164998020038606860) (lf 720657313635139596) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 62127843418129) (lf 129753781469226) (lf 62127843418129) (lf 62127843418129)) (lf 17114816755) (lf 86869472083998)) (node (node (lf 59926672416811) (lf 1071944681774759950) (lf 59926672416811) (lf 59926672416811)) (lf 2056395) (lf 3342661) (lf 1008900880973856812))) (node (node (node (lf 9597689991) (lf 138552290541646) (lf 9597689991) (lf 9597689991)) (node (lf 64325524299797) (lf 11812470832) (lf 64325524299797) (lf 64325524299797)) (lf 1908841) (lf 131952334995508)) (node (node (lf 10035389090457605750796) (lf 1004399485067329574) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1044953874296258696) (lf 127554355527716) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 62129856913457) (lf 109955994943516)) (node (node (lf 123705863954577) (lf 10738565132) (lf 123705863954577) (lf 123705863954577)) (node (lf 9003002018649834406084) (lf 11811815472) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1139548161054703836) (lf 1008893186003435550)) (node (node (lf 59927477723149) (lf 6493992585651732906004) (lf 59927477723149) (lf 59927477723149)) (lf 15101305037) (lf 3408225) (lf 900814491527741484))) (node (node (node (lf 10403029131) (lf 139654889193596) (lf 10403029131) (lf 10403029131)) (node (lf 4228309023) (lf 134151156957264) (lf 4228309023) (lf 4228309023)) (lf 16846282987) (lf 16107462768)) (node (node (lf 7748434236364146507923) (lf 16376291444) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 100344827885064449117683724) (lf 103365233573926) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 16846315699) (lf 112155286749212)) (node (node (lf 88255274378863047984037892) (lf 7010528436916257636364) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1827015) (lf 8781505966376422457404) (lf 1827015) (lf 1827015)) (lf 3162371) (lf 139646432886824)) (node (node (lf 8707655931444491223180) (lf 96766955749396) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 12986944728738600517712) (lf 3424633) (lf 16912449588)))) (node (node (node (node (lf 1597573) (lf 16107044918) (lf 1597573) (lf 1597573)) (node (lf 3288703017) (lf 1062939682751217700) (lf 3288703017) (lf 3288703017)) (lf 1925315) (lf 1597468)) (node (node (lf 918828891648401546) (lf 1044957718224109576) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1613893) (lf 8560054952304818077732) (lf 1613893) (lf 1613893)) (lf 139104127590605) (lf 1080943082922639376)) (node (node (lf 1777801) (lf 747672310303211528) (lf 1777801) (lf 1777801)) (node (lf 53331750412365) (lf 8560136020396645777450) (lf 53331750412365) (lf 53331750412365)) (lf 139654554599654) (lf 86864908582942)) (node (node (lf 57727649128457) (lf 9002857861673805905932) (lf 57727649128457) (lf 57727649128457)) (node (lf 1007691) (lf 134156257230956) (lf 1007691) (lf 1007691)) (lf 3326245) (lf 1135030259721961512))) (node (node (node (lf 10000343173) (lf 13422755912) (lf 10000343173) (lf 10000343173)) (node (lf 12013813906) (lf 1044928582776586282) (lf 12013813906) (lf 12013813906)) (lf 16443547845) (lf 94568939175980)) (node (node (lf 927820697673220230) (lf 1004393987374891044) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 13490512007) (lf 97867541135396) (lf 13490512007) (lf 13490512007)) (lf 140203773485263) (lf 138548129792016)) (node (node (lf 10551960982613777399830) (lf 8707529812508821061644) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 696403) (lf 97868346441776) (lf 696403) (lf 696403)) (lf 14020088513050675347548) (lf 1134993975837900830)) (node (node (lf 33538124898317) (lf 96766553096206) (lf 33538124898317) (lf 33538124898317)) (lf 1810525) (lf 3457357) (lf 1008900880973873196))) (node (node (node (lf 11208417415) (lf 14228062292) (lf 11208417415) (lf 11208417415)) (node (lf 11437260579116744491030) (lf 11946688562) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 66527500509225) (lf 1335350)) (node (node (lf 88520417992841) (lf 1044957720908464176) (lf 88520417992841) (lf 88520417992841)) (node (lf 13758980235) (lf 6494019617145101828134) (lf 13758980235) (lf 13758980235)) (lf 13577312605488242360368) (lf 131948911853596)) (node (node (lf 1843361) (lf 6936714439023520940044) (lf 1843361) (lf 1843361)) (node (lf 9003002017000365523092) (lf 129754184122416) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 9335178535360133824700) (lf 3624304680)) (node (node (lf 130304007577771) (lf 9002749779680795328532) (lf 130304007577771) (lf 130304007577771)) (lf 16980353229) (lf 3514795) (lf 1080958476622889004))) (node (node (node (lf 11476787339) (lf 8265069196502723313736) (lf 11476787339) (lf 11476787339)) (node (lf 17114325151) (lf 15973220462) (lf 17114325151) (lf 17114325151)) (lf 9224444023324234301610) (lf 16912769148)) (node (node (lf 10182981046450943836164) (lf 8559919828922833928200) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 130305886822541) (lf 134151559610406) (lf 130305886822541) (lf 130305886822541)) (lf 68727597867061) (lf 13422362652)) (node (node (lf 1026915284114751620) (lf 93467883945996) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 9076798002143725928598) (lf 8707908141265799938108) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3375377) (lf 15033172008)) (node (node (lf 3288686631) (lf 97866467393556) (lf 3288686631) (lf 3288686631)) (lf 123709958095064) (lf 3187075) (lf 1080973869248479284)))) (node (node (node (node (lf 1597575) (lf 1008918473160097846) (lf 1597575) (lf 1597575)) (node (lf 7583703081) (lf 792724804620124198) (lf 7583703081) (lf 7583703081)) (lf 8929278100447367282850) (lf 138551552344092)) (node (node (lf 2080514063) (lf 1004406080392364044) (lf 2080514063) (lf 2080514063)) (node (lf 125908377215173) (lf 6567833613938326896676) (lf 125908377215173) (lf 125908377215173)) (lf 9298240007368016167084) (lf 9664102416)) (node (node (lf 10671579283) (lf 8560081958509419560968) (lf 10671579283) (lf 10671579283)) (node (lf 62127843434569) (lf 103365502009386) (lf 62127843434569) (lf 62127843434569)) (lf 13872496543863466164312) (lf 86869471985694)) (node (node (lf 128654404575394) (lf 107761535320076) (lf 128654404575394) (lf 128654404575394)) (lf 1827037) (lf 3162419) (lf 138546787581992))) (node (node (node (lf 11074117765) (lf 131955086458956) (lf 11074117765) (lf 11074117765)) (node (lf 33538661834789) (lf 801737501433020464) (lf 33538661834789) (lf 33538661834789)) (lf 16040927463) (lf 107213927415852)) (node (node (lf 1187857) (lf 1004406082002976804) (lf 1187857) (lf 1187857)) (node (lf 57729259970569) (lf 8707709969688055742500) (lf 57729259970569) (lf 57729259970569)) (lf 1080995317913796814) (lf 954842293893496848)) (node (node (lf 8191075032088930599054) (lf 765699906978791436) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1990867) (lf 8707709976285125509168) (lf 1990867) (lf 1990867)) (lf 114852565098911132447113276) (lf 116558836432926)) (node (node (lf 26941055082509) (lf 765699907515662356) (lf 26941055082509) (lf 26941055082509)) (lf 6510321693) (lf 3490127) (lf 113261241024556))) (node (node (node (lf 9731907719) (lf 15033368672) (lf 9731907719) (lf 9731907719)) (node (lf 1548349) (lf 1098981673909780540) (lf 1548349) (lf 1548349)) (lf 131957033582792) (lf 13423108168)) (node (node (lf 720655664502898824) (lf 1062972120223285308) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1679437) (lf 7010555472807673069606) (lf 1679437) (lf 1679437)) (lf 1085498367919587504) (lf 11543085084)) (node (node (lf 352291) (lf 8707601870102859120652) (lf 352291) (lf 352291)) (node (lf 778263) (lf 9002857882564526833714) (lf 778263) (lf 778263)) (lf 14093884496544365527102) (lf 116553870114856)) (node (node (lf 130304812884139) (lf 6494019607249497178132) (lf 130304812884139) (lf 130304812884139)) (lf 1040479) (lf 3375473) (lf 139646432886836))) (node (node (node (lf 24740957921293) (lf 8855365009061525962828) (lf 24740957921293) (lf 24740957921293)) (node (lf 1564849) (lf 6567788577942053109796) (lf 1564849) (lf 1564849)) (lf 68726792233005) (lf 1008918479804039244)) (node (node (lf 3691241495) (lf 765699906710355976) (lf 3691241495) (lf 3691241495)) (node (lf 1062962225558880396) (lf 7231916403891613597738) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 139104664461525) (lf 16107044892)) (node (node (lf 11208507526) (lf 8560081960708442816524) (lf 11208507526) (lf 11208507526)) (node (lf 6510288969) (lf 134153036005436) (lf 6510288969) (lf 6510288969)) (lf 3375389) (lf 17046683688)) (node (node (lf 4228259879) (lf 104463537258516) (lf 4228259879) (lf 4228259879)) (lf 123709958062240) (lf 3441021) (lf 1080980466318344244)))) (node (node (node (node (lf 1335443) (lf 123153356161078) (lf 1335443) (lf 1335443)) (node (lf 11216124826914660876304) (lf 91270203179046) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 6778560549) (lf 900827138461597726)) (node (node (lf 87420906365067) (lf 1071979316391034894) (lf 87420906365067) (lf 87420906365067)) (node (lf 8412670172896167502018) (lf 8560081973902582349860) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 9298240007367613317292) (lf 1143993478645448720)) (node (node (lf 33537050976269) (lf 104462731952136) (lf 33537050976269) (lf 33537050976269)) (node (lf 53331750395977) (lf 8707746001783609655338) (lf 53331750395977) (lf 53331750395977)) (lf 8523849851) (lf 94568603549726)) (node (node (lf 1417261) (lf 129751768203276) (lf 1417261) (lf 1417261)) (lf 1810587) (lf 3424567) (lf 900814488306352172))) (node (node (node (lf 13221798021) (lf 116562057658446) (lf 13221798021) (lf 13221798021)) (node (lf 64324987412517) (lf 1044931881311469616) (lf 64324987412517) (lf 64324987412517)) (lf 16040911015) (lf 1597492)) (node (node (lf 26939175837705) (lf 1099000915631702052) (lf 26939175837705) (lf 26939175837705)) (node (lf 1044953874296258756) (lf 8781505953182282924068) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 1974385) (lf 86864908501020)) (node (node (lf 10805829777) (lf 882793497290637324) (lf 10805829777) (lf 10805829777)) (node (lf 102762974726248130400632900) (lf 8781505959779352690736) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 139105067180221) (lf 138549069316126)) (node (node (lf 59926672416781) (lf 855771900063236116) (lf 59926672416781) (lf 59926672416781)) (lf 8389369933) (lf 3359067) (lf 11543707692))) (node (node (node (lf 13490069641) (lf 138554572243056) (lf 13490069641) (lf 13490069641)) (node (lf 68723570745373) (lf 1098982773421408318) (lf 68723570745373) (lf 68723570745373)) (lf 16040960235) (lf 13826023502)) (node (node (lf 1204243) (lf 14161526846) (lf 1204243) (lf 1204243)) (node (lf 59928820162573) (lf 96768163708966) (lf 59928820162573) (lf 59928820162573)) (lf 111830139851395719213236274) (lf 112155286732828)) (node (node (lf 1400995) (lf 8560036924712169029644) (lf 1400995) (lf 1400995)) (node (lf 1777863) (lf 127555295051826) (lf 1777863) (lf 1777863)) (lf 1148555360443547838) (lf 139646432870440)) (node (node (lf 130304812884133) (lf 93468420816916) (lf 130304812884133) (lf 130304812884133)) (lf 2089183) (lf 3391859) (lf 14227767348))) (node (node (node (lf 95117487743115) (lf 9298167932724164952142) (lf 95117487743115) (lf 95117487743115)) (node (lf 1548449) (lf 8560036937906308562980) (lf 1548449) (lf 1548449)) (lf 139104127639757) (lf 123158389522528)) (node (node (lf 10671546515) (lf 1044923083607834632) (lf 10671546515) (lf 10671546515)) (node (lf 100949364644900102929465414) (lf 96768432144426) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 134706416615636) (lf 1080973869248479260)) (node (node (lf 22542605918217) (lf 6936777489418304241676) (lf 22542605918217) (lf 22542605918217)) (node (lf 14564368585) (lf 13153992772) (lf 14564368585) (lf 14564368585)) (lf 3490077) (lf 112158239719464)) (node (node (lf 4228210727) (lf 747687708834709540) (lf 4228210727) (lf 4228210727)) (lf 1990885) (lf 3408255) (lf 131949449314356))))) (node (node (node (node (node (lf 1138821) (lf 13825065014) (lf 1138821) (lf 1138821)) (node (lf 7449436175) (lf 855774099891798052) (lf 7449436175) (lf 7449436175)) (lf 1892547) (lf 13087408144)) (node (node (lf 774698310208405636) (lf 1004392885984198664) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1614019) (lf 6567806592340562624548) (lf 1614019) (lf 1614019)) (lf 139104396091597) (lf 86871082516496)) (node (node (lf 1220745) (lf 90169080578056) (lf 1220745) (lf 1220745)) (node (lf 1071978770998050958) (lf 97867943788586) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 8523800631) (lf 123153356161052)) (node (node (lf 26940786647049) (lf 846753701128798220) (lf 26940786647049) (lf 26940786647049)) (node (lf 761931) (lf 15838576720) (lf 761931) (lf 761931)) (lf 3195173) (lf 1080980466318344232))) (node (node (node (lf 4630683653) (lf 116561655005256) (lf 4630683653) (lf 4630683653)) (node (lf 131953275011216) (lf 846770199171924010) (lf 131953275011216) (lf 131953275011216)) (lf 16443613413) (lf 1597480)) (node (node (lf 113810124955787) (lf 122606956314666) (lf 113810124955787) (lf 113810124955787)) (node (lf 5302198343) (lf 7010564478907416199204) (lf 5302198343) (lf 5302198343)) (lf 140203907735787) (lf 123154966773776)) (node (node (lf 85837127663780156267462668) (lf 6272559594774731063308) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 62128917192777) (lf 134151828045866) (lf 62128917192777) (lf 62128917192777)) (lf 17114816747) (lf 10603642910)) (node (node (lf 33538124898341) (lf 6493992582353198022670) (lf 33538124898341) (lf 33538124898341)) (lf 1663131) (lf 3375433) (lf 94566053478444))) (node (node (node (lf 11208302727) (lf 139651802185806) (lf 11208302727) (lf 11208302727)) (node (lf 64324987297813) (lf 846774597218435122) (lf 64324987297813) (lf 64324987297813)) (lf 66528037642313) (lf 10939727924)) (node (node (lf 10035389090457605750792) (lf 1004399485335765034) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1044953874296242312) (lf 9003074047650059616292) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 62129856716849) (lf 112155286634524)) (node (node (lf 15100813471) (lf 6272631652368769122316) (lf 15100813471) (lf 15100813471)) (node (lf 8117540287063797563540) (lf 8707908134668730171440) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1139548161054703804) (lf 9298167906335885885470)) (node (node (lf 97318390292645) (lf 6567779561946705330196) (lf 97318390292645) (lf 97318390292645)) (lf 16980386013) (lf 3440993) (lf 918828890037256236))) (node (node (node (lf 11476770955) (lf 7600977402648716738632) (lf 11476770955) (lf 11476770955)) (node (lf 8523341879) (lf 1310800) (lf 8523341879) (lf 8523341879)) (lf 16040943787) (lf 16107724912)) (node (node (lf 1220629) (lf 16376389748) (lf 1220629) (lf 1220629)) (node (lf 100344827939109294114947084) (lf 104464745218086) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 9224480056519836713138) (lf 113254932594716)) (node (node (lf 125905692565637) (lf 7231889365801174908940) (lf 125905692565637) (lf 125905692565637)) (node (lf 2023623) (lf 104466221613116) (lf 2023623) (lf 2023623)) (lf 3514795) (lf 13422362664)) (node (node (lf 8707709976289488486540) (lf 6936777493816350752788) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 1585320401457348696) (lf 3449251) (lf 17046683700)))) (node (node (node (node (lf 1138823) (lf 983094) (lf 1138823) (lf 1138823)) (node (lf 3288702993) (lf 1098968479770247204) (lf 3288702993) (lf 3288702993)) (lf 1925283) (lf 112163272884252)) (node (node (lf 918828891447050372) (lf 116009215295500) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 46734412161093) (lf 8707628904894762926116) (lf 46734412161093) (lf 46734412161093)) (lf 139104127590573) (lf 774698304234946576)) (node (node (lf 972865490509791368) (lf 8560036922513145774088) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 62127843434573) (lf 8707709972986590625834) (lf 62127843434573) (lf 62127843434573)) (lf 13872496543863466164312) (lf 10603528222)) (node (node (lf 10920940892388331929636) (lf 103363488743436) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 614427) (lf 134156391448686) (lf 614427) (lf 614427)) (lf 3457321) (lf 131949449314344))) (node (node (node (lf 11074084997) (lf 138551887888456) (lf 11074084997) (lf 11074084997)) (node (lf 16241811618) (lf 1062942981286101034) (lf 16241811618) (lf 16241811618)) (lf 16443547813) (lf 11544059948)) (node (node (lf 927828394321764490) (lf 1004399484933111844) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 13893165191) (lf 7010609514903689986084) (lf 13893165191) (lf 13893165191)) (lf 140203773452495) (lf 139647641436176)) (node (node (lf 10551960982613777399822) (lf 81373255860236) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 942163) (lf 7010609521500759752752) (lf 942163) (lf 942163)) (lf 14020088513050675347516) (lf 109961766567966)) (node (node (lf 59927477723179) (lf 103363622961166) (lf 59927477723179) (lf 59927477723179)) (lf 6510321749) (lf 3490125) (lf 94566053494828))) (node (node (node (lf 7305658333200028598407) (lf 138552693194836) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11437512784544503578662) (lf 882808891795603516) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 132506789388489) (lf 1597494)) (node (node (lf 97316510998665) (lf 1062972119417978928) (lf 97316510998665) (lf 97316510998665)) (node (lf 15772278987) (lf 6936741474914936373286) (lf 15772278987) (lf 15772278987)) (lf 132507192107241) (lf 8053391388)) (node (node (lf 15100813457) (lf 7010501415318493364236) (lf 15100813457) (lf 15100813457)) (node (lf 729159) (lf 130853695766576) (lf 729159) (lf 729159)) (lf 1139544861982818492) (lf 426024)) (node (node (lf 103915460059301) (lf 90169885884436) (lf 103915460059301) (lf 103915460059301)) (lf 1135030266232471756) (lf 3539297) (lf 442420))) (node (node (node (lf 11476885643) (lf 8855365006862502707272) (lf 11476885643) (lf 11476885643)) (node (lf 17047216286) (lf 16375873652) (lf 17047216286) (lf 17047216286)) (lf 1941613) (lf 16913031292)) (node (node (lf 14295408787) (lf 76974940848136) (lf 14295408787) (lf 14295408787)) (node (lf 130306960629901) (lf 6567833617236861780010) (lf 130306960629901) (lf 130306960629901)) (lf 66528305913909) (lf 13690830876)) (node (node (lf 125355399856260) (lf 6936768482219049484300) (lf 125355399856260) (lf 125355399856260)) (node (lf 1777753) (lf 127555966140476) (lf 1777753) (lf 1777753)) (lf 3457297) (lf 16107044904)) (node (node (lf 4228259883) (lf 9002857866071852417044) (lf 4228259883) (lf 4228259883)) (lf 1013431976714764448) (lf 3219847) (lf 109959216431156)))) (node (node (node (node (lf 1204363) (lf 112158239719478) (lf 1204363) (lf 1204363)) (node (lf 7583703057) (lf 801732003874881574) (lf 7583703057) (lf 7583703057)) (lf 7315726437) (lf 139651063988252)) (node (node (lf 43432789811215) (lf 1062972117002059788) (lf 43432789811215) (lf 43432789811215)) (node (lf 117111478853765) (lf 6936768495413189017636) (lf 117111478853765) (lf 117111478853765)) (lf 8855504637150434525356) (lf 1008885487811067920)) (node (node (lf 10671579275) (lf 96766150443016) (lf 10671579275) (lf 10671579275)) (node (lf 44535523123217) (lf 8707718980185845383210) (lf 44535523123217) (lf 44535523123217)) (lf 1693419988264484952) (lf 1134993975837786142)) (node (node (lf 1053936882281627786) (lf 9395896332) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 1810643) (lf 3522869) (lf 139646433427496))) (node (node (node (lf 13221601413) (lf 13691191372) (lf 13221601413) (lf 13221601413)) (node (lf 33538661834773) (lf 846773497706807344) (lf 33538661834773) (lf 33538661834773)) (lf 16577798375) (lf 426019)) (node (node (lf 9346855575561) (lf 1044957720103157796) (lf 9346855575561) (lf 9346855575561)) (node (lf 99135754527527676485877828) (lf 9002857874867945439268) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 1144046262788374734) (lf 8855446040869469945872)) (node (node (lf 8191210140627843104918) (lf 792721504743063564) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1728659) (lf 9002857881465015205936) (lf 1728659) (lf 1728659)) (lf 14020088509751603462204) (lf 123155906297886)) (node (node (lf 59926672416805) (lf 792721505279934484) (lf 59926672416805) (lf 59926672416805)) (lf 6241820749) (lf 3391829) (lf 116559775957036))) (node (node (node (lf 13490004103) (lf 138553498501216) (lf 13490004103) (lf 13490004103)) (node (lf 33538661785629) (lf 12617777212) (lf 33538661785629) (lf 33538661785629)) (lf 131957033566408) (lf 13423370312)) (node (node (lf 792721505079378060) (lf 14161510460) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 59928551710789) (lf 792724799251415078) (lf 59928551710789) (lf 59928551710789)) (lf 132507124990128) (lf 1144008871808172060)) (node (node (lf 417827) (lf 90169349013516) (lf 417827) (lf 417827)) (node (lf 974919) (lf 103366038880306) (lf 974919) (lf 974919)) (lf 14093884494345342271550) (lf 123151745187880)) (node (node (lf 130303739125901) (lf 6567806583544469602324) (lf 130303739125901) (lf 130303739125901)) (lf 778271) (lf 3408241) (lf 13422362676))) (node (node (node (lf 42333143965709) (lf 8855446073854818779212) (lf 42333143965709) (lf 42333143965709)) (node (lf 1564833) (lf 6936723459416915230756) (lf 1564833) (lf 1564833)) (lf 110016382146554406048989228) (lf 1008922877850550356)) (node (node (lf 1237139) (lf 792721504474628104) (lf 1237139) (lf 1237139)) (node (lf 1062970472097464460) (lf 8560081977201117233194) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 1135041812513980628) (lf 983068)) (node (node (lf 15436406946) (lf 8707655913298387664908) (lf 15436406946) (lf 15436406946)) (node (lf 8120967257) (lf 127556100358206) (lf 8120967257) (lf 8120967257)) (lf 3391773) (lf 954873077803057192)) (node (node (lf 3288653839) (lf 129752305074196) (lf 3288653839) (lf 3288653839)) (lf 106994141370981130044981282) (lf 3506557) (lf 1144030862041055284)))) (node (node (node (node (lf 1597587) (lf 1135030259721961526) (lf 1597587) (lf 1597587)) (node (lf 11879686289) (lf 1071947981517602854) (lf 11879686289) (lf 11879686289)) (lf 15906709733) (lf 1080971123556745246)) (node (node (lf 113809185431691) (lf 950349691261059092) (lf 113809185431691) (lf 113809185431691)) (node (lf 7822338331541218279556) (lf 8707655926492527198244) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1957999) (lf 9664118800)) (node (node (lf 10478020865789331144716) (lf 127552476479496) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 62127843418185) (lf 107763548586026) (lf 62127843418185) (lf 62127843418185)) (lf 17114833147) (lf 86865042898974)) (node (node (lf 26941055131685) (lf 134149814779916) (lf 26941055131685) (lf 26941055131685)) (lf 2056415) (lf 3506487) (lf 918828887084269612))) (node (node (node (lf 7231862348606289805445) (lf 123159127523406) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 64324987412501) (lf 1062946279820984368) (lf 64324987412501) (lf 64324987412501)) (lf 16577781927) (lf 116561319460916)) (node (node (lf 44531361882121) (lf 14161313828) (lf 44531361882121) (lf 44531361882121)) (node (lf 972888033719779464) (lf 104464611000356) (lf 972888033719779464) (lf 972888033719779464)) (lf 62129856946281) (lf 10603446300)) (node (node (lf 1319071) (lf 1062937482385784844) (lf 1319071) (lf 1319071)) (node (lf 102762974726248130400632852) (lf 104465416306736) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 139104664527069) (lf 139648580960286)) (node (node (lf 33538124849165) (lf 1098966279941685268) (lf 33538124849165) (lf 33538124849165)) (lf 6241755165) (lf 3391835) (lf 138550008840236))) (node (node (node (lf 900799099506311300) (lf 139654083887216) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16980091053) (lf 12751994942) (lf 16980091053) (lf 16980091053)) (lf 16846266603) (lf 14228676692)) (node (node (lf 10403094675) (lf 14966833214) (lf 10403094675) (lf 10403094675)) (node (lf 59928551661581) (lf 6936777503711955402790) (lf 59928551661581) (lf 59928551661581)) (lf 16846332147) (lf 123151745187868)) (node (node (lf 1466531) (lf 6494019602851450667020) (lf 1466531) (lf 1466531)) (node (lf 2023641) (lf 129754318340146) (lf 2023641) (lf 2023641)) (lf 1148555359906676926) (lf 442408)) (node (node (lf 130303739076749) (lf 6567833605142233874452) (lf 130303739076749) (lf 130303739076749)) (lf 1826975) (lf 3252619) (lf 15033172020))) (node (node (node (lf 112709673787531) (lf 1080980466855444564) (lf 112709673787531) (lf 112709673787531)) (node (lf 12685025441) (lf 8707610890496253411364) (lf 12685025441) (lf 12685025441)) (lf 139104127639725) (lf 1135030264486920288)) (node (node (lf 10671546503) (lf 10738532360) (lf 10671546503) (lf 10671546503)) (node (lf 100948774286038799349235726) (lf 6936777505910978658346) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 138554908639444) (lf 109959216431132)) (node (node (lf 57727112241189) (lf 8707664920497642422284) (lf 57727112241189) (lf 57727112241189)) (node (lf 1777877) (lf 127556503011396) (lf 1777877) (lf 1777877)) (lf 3522845) (lf 1008919572671741992)) (node (node (lf 2886000655) (lf 765702107344224292) (lf 2886000655) (lf 2886000655)) (lf 1876163) (lf 3441023) (lf 1135039055815114804))))) (node (node (node (node (node (lf 1204357) (lf 14227767350) (lf 1204357) (lf 1204357)) (node (lf 7449403407) (lf 90170691551268) (lf 7449403407) (lf 7449403407)) (lf 1892515) (lf 13086670876)) (node (node (lf 918813498284261508) (lf 1004393985495842824) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1630403) (lf 6936741473815424745508) (lf 1630403) (lf 1630403)) (lf 139104396091565) (lf 9664004112)) (node (node (lf 1777813) (lf 6494001586253917896712) (lf 1777813) (lf 1777813)) (node (lf 1071978770998018190) (lf 7010609518202224869418) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 17114783987) (lf 1135030259721961500)) (node (node (lf 57727649128485) (lf 8560136003903971360780) (lf 57727649128485) (lf 57727649128485)) (node (lf 1007709) (lf 129757942218856) (lf 1007709) (lf 1007709)) (lf 3227941) (lf 1080987063388209192))) (node (node (node (lf 4630814725) (lf 123158724870216) (lf 4630814725) (lf 4630814725)) (node (lf 1466419) (lf 855777398426681386) (lf 1466419) (lf 1466419)) (lf 15906676933) (lf 94568939159596)) (node (node (lf 113810124955783) (lf 122607358967856) (lf 113810124955783) (lf 113810124955783)) (node (lf 13893181639) (lf 8707664933691781955620) (lf 13893181639) (lf 13893181639)) (lf 140203907735783) (lf 131951059927056)) (node (node (lf 10478164998020038557708) (lf 6493920523659648335884) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 53331750363153) (lf 8707664940288851722288) (lf 53331750363153) (lf 53331750363153)) (lf 1144052860663513322) (lf 1008893184392478750)) (node (node (lf 24741897609229) (lf 7010501416418004992014) (lf 24741897609229) (lf 24741897609229)) (lf 2056347) (lf 3424585) (lf 11543167020))) (node (node (node (lf 11208351879) (lf 123159530176596) (lf 11208351879) (lf 11208351879)) (node (lf 11363716799950764670996) (lf 855781796473192498) (lf 11363716799950764670996) (lf 11363716799950764670996)) (lf 66528037642281) (lf 13087211572)) (node (node (lf 79724190736521) (lf 1071979318270083114) (lf 79724190736521) (lf 79724190736521)) (node (lf 5302231115) (lf 129753378816036) (lf 5302231115) (lf 5302231115)) (lf 62129722695729) (lf 113254932480028)) (node (node (lf 1319057) (lf 6493992581253686394892) (lf 1319057) (lf 1319057)) (node (lf 9003002018649834406036) (lf 127555160834096) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1139548161054572732) (lf 11543085096)) (node (node (lf 103915728511147) (lf 6936714443421567451156) (lf 103915728511147) (lf 103915728511147)) (lf 14832804045) (lf 3473761) (lf 954857687056285740))) (node (node (node (lf 13624254603) (lf 8265060189303468556360) (lf 13624254603) (lf 13624254603)) (node (lf 69823216672799) (lf 15570567272) (lf 69823216672799) (lf 69823216672799)) (lf 16846250155) (lf 1335416)) (node (node (lf 46731190509587) (lf 720652915320127496) (lf 46731190509587) (lf 46731190509587)) (node (lf 100344827939109294114897932) (lf 1098969576328790054) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 2007157) (lf 123151745204252)) (node (node (lf 94569074278532) (lf 8707628891700623392780) (lf 94569074278532) (lf 94569074278532)) (node (lf 1630359) (lf 107764756545596) (lf 1630359) (lf 1630359)) (lf 3227913) (lf 13690830888)) (node (node (lf 8707709974640019669132) (lf 8560090972305744085012) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1585320401457348688) (lf 3473785) (lf 918844280247222324)))) (node (node (node (node (lf 1204359) (lf 16912449590) (lf 1204359) (lf 1204359)) (node (lf 7583703085) (lf 11007164452) (lf 7583703085) (lf 7583703085)) (lf 1990851) (lf 123158389325852)) (node (node (lf 918828891648401540) (lf 122606285062156) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 97926681079912863791333380) (lf 9002776810074652622884) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 139104127393965) (lf 94567664025616)) (node (node (lf 1269787) (lf 9002758780282980319240) (lf 1269787) (lf 1269787)) (node (lf 44535523155985) (lf 8781496949281563050026) (lf 44535523155985) (lf 44535523155985)) (lf 1693419988264583272) (lf 1008893184392364062)) (node (node (lf 1400875) (lf 8707718963693170966540) (lf 1400875) (lf 1400875)) (lf 1007643) (lf 3211569) (lf 1135039055815114792))) (node (node (node (lf 13221568645) (lf 116561923440716) (lf 13221568645) (lf 13221568645)) (node (lf 133052920774802) (lf 1098971778305130538) (lf 133052920774802) (lf 133052920774802)) (lf 15369543845) (lf 13087637548)) (node (node (lf 927828394321764486) (lf 950357388916310052) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 8486430125394151096454) (lf 846766895268331556) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 9372026984762366017742) (lf 900799098364952592)) (node (node (lf 10551960982613777367054) (lf 738678309214519308) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1745107) (lf 7231970450385677025328) (lf 1745107) (lf 1745107)) (lf 14020088513050675216444) (lf 112160789856286)) (node (node (lf 59926403964941) (lf 738678309751390228) (lf 59926403964941) (lf 59926403964941)) (lf 6510321741) (lf 3359055) (lf 109962706092076))) (node (node (node (lf 1122313) (lf 139652204838996) (lf 1122313) (lf 1122313)) (node (lf 11437512784544503578646) (lf 1044938478381236284) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 131957033582820) (lf 112163272884278)) (node (node (lf 97317584773261) (lf 1071979318672736304) (lf 97317584773261) (lf 97317584773261)) (node (lf 13893197963) (lf 93469628776486) (lf 13893197963) (lf 13893197963)) (lf 132507192107185) (lf 94561490010140)) (node (node (lf 303139) (lf 738667310071709708) (lf 303139) (lf 303139)) (node (lf 974937) (lf 134152230699056) (lf 974937) (lf 974937)) (lf 14093884496544902529118) (lf 109955995041832)) (node (node (lf 95119232770189) (lf 6567788569145960087572) (lf 95119232770189) (lf 95119232770189)) (lf 794719) (lf 3162467) (lf 123151745204276))) (node (node (node (lf 13624500363) (lf 8855446071655795523656) (lf 13624500363) (lf 13624500363)) (node (lf 1564861) (lf 6272640672762163413028) (lf 1564861) (lf 1564861)) (lf 68727060930637) (lf 17046986878)) (node (node (lf 14295408773) (lf 720654014831771656) (lf 14295408773) (lf 14295408773)) (node (lf 1062970472097464516) (lf 6936768498711723900970) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 68727329169461) (lf 14227767324)) (node (node (lf 1026915284114751620) (lf 7010555458514021908492) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6510288981) (lf 129754989428796) (lf 6510288981) (lf 6510288981)) (lf 3522833) (lf 983080)) (node (node (lf 3288686607) (lf 103364025614356) (lf 3288686607) (lf 3288686607)) (lf 1013431976714764448) (lf 3391869) (lf 1008918473160097844)))) (node (node (node (node (lf 1335435) (lf 1008919572671742006) (lf 1335435) (lf 1335435)) (node (lf 26941055115281) (lf 846768000148668454) (lf 26941055115281) (lf 26941055115281)) (lf 7047258181) (lf 10940039198)) (node (node (lf 5301739535) (lf 1004396184921784334) (lf 5301739535) (lf 5301739535)) (node (lf 125908377247941) (lf 7010555471708161441828) (lf 125908377247941) (lf 125908377247941)) (lf 9298240007368015970476) (lf 79172890689552)) (node (node (lf 86871821664394) (lf 8560090965708674318344) (lf 86871821664394) (lf 86871821664394)) (node (lf 62128917192783) (lf 8781505956480817807402) (lf 62128917192783) (lf 62128917192783)) (lf 1693419988130267224) (lf 1144001175226744862)) (node (node (lf 1053936882281627786) (lf 127552744914956) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 1810635) (lf 3359031) (lf 94561624293420))) (node (node (node (lf 11074183301) (lf 138552156323916) (lf 11074183301) (lf 11074183301)) (node (lf 64325524299827) (lf 855780696961564720) (lf 64325524299827) (lf 64325524299827)) (lf 15638257863) (lf 1335348)) (node (node (lf 26939175854093) (lf 1062972118612672548) (lf 26939175854093) (lf 26939175854093)) (node (lf 128106595131529) (lf 103365099356196) (lf 128106595131529) (lf 128106595131529)) (lf 1144046262788341966) (lf 1134986279257047056)) (node (node (lf 8191210140627843104910) (lf 846764700271607820) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1744981) (lf 103365904662576) (lf 1744981) (lf 1744981)) (lf 139105067245805) (lf 131951999451166)) (node (node (lf 33538393350157) (lf 801728704534691860) (lf 33538393350157) (lf 33538393350157)) (lf 8389369941) (lf 3424597) (lf 123156845821996))) (node (node (node (lf 9731907717) (lf 139653010145376) (lf 9731907717) (lf 9731907717)) (node (lf 68723570810925) (lf 104464342712382) (lf 68723570810925) (lf 68723570810925)) (lf 7449976939) (lf 13691543628)) (node (node (lf 792721505079378056) (lf 14966816828) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 59928820162629) (lf 8560081975002093977638) (lf 59928820162629) (lf 59928820162629)) (lf 132507124957360) (lf 3624304668)) (node (node (lf 1351843) (lf 6567788564747913576460) (lf 1351843) (lf 1351843)) (node (lf 581655) (lf 8560145031993947045938) (lf 581655) (lf 581655)) (lf 115457101795695841518534718) (lf 131948911951912)) (node (node (lf 130304007577765) (lf 6936741465019331723284) (lf 130304007577765) (lf 130304007577765)) (lf 1843423) (lf 3457393) (lf 13690830900))) (node (node (node (lf 42334217707533) (lf 9298167931624653324364) (lf 42334217707533) (lf 42334217707533)) (node (lf 12819243169) (lf 7010510435711887654948) (lf 12819243169) (lf 12819243169)) (lf 139104396091627) (lf 116561319755860)) (node (node (lf 1302679) (lf 855771899257929736) (lf 1302679) (lf 1302679)) (node (lf 8707854107422429315212) (lf 8707655929791062081578) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 138554908754148) (lf 16912449564)) (node (node (lf 126455045701766) (lf 9002803818478277361676) (lf 126455045701766) (lf 126455045701766)) (node (lf 8120901705) (lf 129755123646526) (lf 8120901705) (lf 8120901705)) (lf 3440925) (lf 1008916274136809512)) (node (node (lf 7449485351) (lf 130851816718356) (lf 7449485351) (lf 7449485351)) (lf 1892581) (lf 3359103) (lf 1135030259721961524)))) (node (node (node (node (lf 7158066364012550996100) (lf 1144037459110920246) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16174686381) (lf 11141382182) (lf 16174686381) (lf 16174686381)) (lf 16443580645) (lf 1144021518340046878)) (node (node (lf 87420906365063) (lf 1004392886789505044) (lf 87420906365063) (lf 87420906365063)) (node (lf 8412634141899923931268) (lf 9002803831672416895012) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 8523751535) (lf 79172890705936)) (node (node (lf 10478164980977407000588) (lf 134149546344456) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 62128917192781) (lf 127554758180906) (lf 62128917192781) (lf 62128917192781)) (lf 16980599027) (lf 10603626526)) (node (node (lf 33538393350187) (lf 747685508603494414) (lf 33538393350187) (lf 33538393350187)) (lf 2056403) (lf 3350935) (lf 927836086473228332))) (node (node (node (lf 2617319431) (lf 131955220676686) (lf 2617319431) (lf 2617319431)) (node (lf 33538661720085) (lf 1071953479075741744) (lf 33538661720085) (lf 33538661720085)) (lf 15503777959) (lf 123156241842228)) (node (node (lf 44533509398541) (lf 14966620196) (lf 44533509398541) (lf 44533509398541)) (node (lf 1044945627757707400) (lf 107763145932836) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 62129856946225) (lf 3489988636)) (node (node (lf 15100813471) (lf 1071944681640542220) (lf 15100813471) (lf 15100813471)) (node (lf 134704738771093) (lf 8707746005082144538672) (lf 134704738771093) (lf 134704738771093)) (lf 139104664527037) (lf 918821193455861790)) (node (node (lf 59927477723173) (lf 10738630676) (lf 59927477723173) (lf 59927477723173)) (lf 8389369885) (lf 3318163) (lf 139649520484396))) (node (node (node (lf 2885804043) (lf 16912449656) (lf 2885804043) (lf 2885804043)) (node (lf 16912982188) (lf 13154648132) (lf 16912982188) (lf 16912982188)) (lf 15906726091) (lf 15033720928)) (node (node (lf 12013707411) (lf 15839518828) (lf 12013707411) (lf 12013707411)) (node (lf 100344827939109294114947140) (lf 8560090982201348735014) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16443662515) (lf 138546787024924)) (node (node (lf 1351717) (lf 6567806579146423091212) (lf 1351717) (lf 1351717)) (node (lf 1777815) (lf 134152364916786) (lf 1777815) (lf 1777815)) (lf 1148553160883421374) (lf 123151745204264)) (node (node (lf 6936768500368374268044) (lf 6936768486617095995412) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 1843297) (lf 3375481) (lf 16107044916))) (node (node (node (lf 95117487743109) (lf 9298239993616737894484) (lf 95117487743109) (lf 95117487743109)) (node (lf 1450145) (lf 9002758795676143108132) (lf 1450145) (lf 1450145)) (lf 139104396091621) (lf 138551552344184)) (node (node (lf 1237141) (lf 6125057697579801018376) (lf 1237141) (lf 1237141)) (node (lf 100949364644900102929465358) (lf 8560090984400371990570) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 2023543) (lf 112158239719452)) (node (node (lf 26940786663433) (lf 97865930522636) (lf 26940786663433) (lf 26940786663433)) (node (lf 15101272265) (lf 129755526299716) (lf 15101272265) (lf 15101272265)) (lf 3359007) (lf 1080977167783411752)) (node (node (lf 7449436199) (lf 792723705108496420) (lf 7449436199) (lf 7449436199)) (lf 1876131) (lf 3473791) (lf 1144052852273938484))))))
set_option maxRecDepth 524288 in
private def p18364 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5a20b5c15702d5059e0ab81668323056c0c843ed87ae0fb21f5c3d707d505de0ac817682eb05640ba417382b205ca1a5c32f06950d16197834486930cbc1a442d185120b4214ec28505390a7e142829e86070f6418143f387ae0fca157c287055d06660ad81988327056c0c9419582b60652182c3d906090c061ec83008ac30f6c2b0455987b615622aec3db0ab908be0ae822e84570574115422d82ba08b209cc3dd027104ce1ee8132826b0f7409a413787ba04da2adc3db0ab5157e1ed855e982f141c60b458f82b6163a5e6c15917992ed60ad8bb498fb03d40864c7b85920bd263ccc03003d31de201844e97d314245f44c7588ee30ca639c43508a131c61ec82a706d531b61328c2698070f746014bf389de2fca60fc4ef18d9172e0888c1e8b5b172c2d64bf386560efc12c852f01d22fca637c17115c5144e61b85128137026c04f801e80d301a408b457f8bf215fc6154c6d877e09645f543e5879e0f92635c111185531a628185109877140428d83bf04b213ac61d852e984b055c6124c6781ca304a632c5210a3e104a2d3c5e50b4d15f62d0857c98c703dc09d805b021931861eb83c507d517de28a85df0bf20f4c2fb855098bf0f5c5f34c5d97ca14525f6cbed06a20d3c5d04c5b8a06145262cc21102e2284a2d2c2c706160dd41e7844b051a0a9415a82fd0b5e1692040c081003d0d0e03a812285270d0c60882930929315e22d8c328f83111c22587c098870ef46214beb81d22faa62ac0e902412ece0ad8bb2868f0cbc1e4834698a7016c06b4b9587aa099c5ca4c2b87aa30aa60ec2a7183931461c1805b01b2035c030808d006a00c415e8c4f86ce04322b7c5a10add16be2fc85ae8adb0f4c280856c9773056c5dc45c7878a0fbe1eb813f07dd15b624f84cb0aaa2ffc2e9456b871e0e1c090430f86320ecc1e782c7061e15ac2b685f90bb216bc2e382fd069a0f8a128c351069e0942626c32b06e203a427683b9067930461978c10861f01d418780c297bb0cbc5ee45d78bb2175a625c3cb090a150a624c17104a130ee28885ef987617ba5d0c3d31741311e61b8510988b146c5d3c25909d62e9a621c075023d31061648c2e984f0f3c1d8851b184d30fe2b98122987b03a41dc84ed17d530ee2f885e08af715ec2e585f497432e840954c2d87b630b261cc32b09d20cf21f7c38107dd0fc61eb83f0986f2eb42f04c3580ae014c00f4bef8a022fba5d3c3cf06ea0ec45d345978bf2165a619c5070a12104a5fdc38f17f50d1e1be8346986317fc2d8c5d90b6130be24282f4985b14742ad4c1f87aa099c60f4c2b84c62e52614c37507660f92613c55118020f925fcc3d304d22fe21f0c373064a0f825d2c0a3174930962118168983f146c60f8b9498470e9c2a34c2184822aaa2cdc5e50b35307e5cf8bfa983b12a41804c1b87b609ac09a83a70ab53016602857e983314942918412982f0ccc29184e4982b0cbc1e3834698270cbc1a34c1185220d0a607c41d09253036048812300e20342605c32f068517262e585c89813037c115412f87aa024c0974beb86562faa603c4a5094e104a5f6c3d317d930162fc85c097db0f942e085f90afe17dc5f64c03822a026c0994c018b822ffe2fc85f697fb0f2c242854897f70f4c28282670aa12fe624f855297ef0a9c1614bf58be217ba5f9c5f3067a16de2f285b697e30cac1b7833d175e2e5a5f7c3d30a362f8c2a885ef0be217ea5f6c12b06b215422dac5b50be216025f5c33d0b6e17942bb812097d310cc2ac4ba78a5e0f945d385ee8b07172c2c145758be215d25f3c3c507dd2f962e485cb0bd12f8e28d852e97c315fc2fc857289370f5c24d4bdf822a04d20b1c02702c52f761e3829106892f6e0328bb2887f10fc21e836a97b300c404641d1883a113a0cbc15b00ca07440cb4bd7819202122c7c46100ca07540cb45858b1e16125eac53f084a12625e9c06d0751023e111808b811600140474bd188c2064a5e7c42b09ed2f3621c85ec979701ac0ca4bc9800602a25e3c08d05db0ba417683a8978b07240cb4bc38556007a5e0c37b06d52ec601c834101e1164e01c8bb08ac7102425840018ac60002151c28505d60a8a0b7c157006e05ba2a6c5eb0b2515162a283990a992efe14282a2977b10cc22741d982ae00cc0ec81668bdb011c0bb458f8bda163a5ddc17302ea00342008198885f055c01d842f02d92ee6230819485f30a1401d842f053d0bce17c839705e52ede0ab803b085e05aa2c3c5dd0b0d2ed6234806f032d08c626f8230976711940ca449b87820de41f64497892e0fe424d478f8ad61ade2fc857e815f109c2a140ad815a003405746b38d2e1acc27786b68e931d2422487c28f0b1e3c3c684e90f09240e22d828905d2104c25682d088ab01ac230819888a711541fb8452860f06040bc890282a70f64183415182a2053c0a98a6e858b045400f42bf858a0d6c15f4bb1850a0d0421582a2975f170c5d6c5f10b692eae1d9811f07c62ea62ba8ba78be2170a2d9c2c705c115962b285b286a70d641a98550974b0f6415382c906050c1e153830697470b2417744b788ca066225ac4b7080212d25d0c551173f160c2e58600973b01b40cb4b9b8916104a5ccc47d091a104a5cbc3cf06de0eb41f24b9581e604aa5c9c3af06420b825c8c06300ce0ea25c7c14f02c5) (ReplayFast.packedGroup 6 0xda41ae8167005a00dc0864d3d9722240c0424d3b981603c261ec371187934e62718a4a9a6f116c1768085022e34c409c4d35803600746194d33888e144a698c0a3096534be27685129a5b10a40b44d2b806203c2694c009001630ca093c43b0bd9047608e8389024d10d621a850a9a4f0dd41f24d25879211fc27985429a470ebc1f14d2184d6026a68fc3af063e0f8a68ec4e718211c8e01b834a8e3b1c8c281871c9a3700dc01d83449a3305dc2b0c50908761582662c0f30a060dd41338cc5196b32d41f24d1784b6048a271c22d09c613842ad4b9f84ce2e7c5ca4d15887e05da07ec36701fa0c0c167801e97bb0dec5ee4d1384ea290a688c19508ca118426a4a1d83ea2872481c031006a0d122abc4a3054a0b1c48185568137340404d82c59a0204e409b80fd0589343e619855e83bb00cc0ee4d0d8952135a685c06b096d342635b8c6a9a0f0bbc1d18c4a995f32bc63f42ad855a02841814d05836a2a22681c40909f533be2808ccc936f26dc522ccef047208d450149b7936e291411f8a0099ab00cc66a4c278a0a309a680c11301f604d25d5c4ef0b79162e1d68baa851f162c14740e38226038a67fc59d0b0604c22f7c5110bde14d267ec01503292e6e22d8b9a87830dbc1dc832100ea0f8c2df85c3071a168c5d682e507820cf217fc2c705fd33ee0f081e919f301940cc4c8986e23222410c4870a91167e616851d0a0e151c2cf85488fa3208427787d0992332441f68c1b86ba0d7c60d4c9187360e641358c9119ef09ac2ad4cf587860fc2679c4e914d9144e1b88513067933c6204849499df26e411989ae99db077c22a81e899d7121c0f44ce599ca33b46758aef037a2572676c19d036606c44b04ceb834a069c4b64ce599ca2a544a381ab150533966728945036e2a1a674c19d036a06c45864ce7834a06a45994ce58342067c4a54ce3966a25dc0d58af899c310b40b54cdf99ba09a4392456d888a15b266ec26304ca1cf201cc039177d336e2aa8c0198020f8a66cc437086a0daa66bc3ad067933560ee85490a8a147c669c42d09f532ee20f8cba984306940d88afa96bf2d7c6698c2116a9334e11b823b156d2d7e5648b5f16e5022624284870111077621481dd02d533460518132999f0f741ed826c999b0eb46234ccb86e20ed42768503188d1a66276869899931444663cbe507c5207e2808503103d278e03289e2998b0e241c38ba096bf08cc5af48ef89d20edc62340bb924223bc05d89a099870ca41f344fd895213f2656c0f319592ebe5d78c4c99830f2c24282ee997f0c8403a85be8783139c1e04cbd81d213b462345b5825616d419e4cbb883a151265cc51b17e532de2bf85c0996b32142e04cb385120ea2062c56f018904be134812e996312a41804caf980a2e5a5cfcb9f0aa931b62828c6c995b098c0974bfb8b3a166c2c185fd17f532ae019816a9683140428849e387f206522cfc42509f5162e2cf858a895b2d0419c89e2895712b42558412853f304c605854301de109c14f40a5822a02940994b9582222e52654c5af05f9329e088812a855f0abc1b5435786ae04a2652c40309ed328e1b88c1e99432ea41f244dd89ba13da60ac061010917ae2ba8bf50bd50ad61e38c15068a139c14582b4993f0e2c1724c9d822204822acc4a90ab131d623f8c7499370d741b4810c9933121426c4bab97560cf264bc44b18b5325660283e28be314142f8435786ae0bf21bfc37f07e5311e623833c992700d414f4c9186d204d2647c3a305ed32362d58578991700c40424c89989a13b4623454f8716153a643cb910111321635b8bff17f72fec5ca44d38886134a641c51b190314042a74bb380d62eca633cc330ab130c628083d29853139c6334bf985960bc25f8c501184d2fae030808c97a30eb42748b97175e0cea5e2c3b307ca04445ddc5c10d6e04a25d5cbad0b860f92481cc3105f517e61d684ed0ae117c628d83d28bd715ac29744c988de13222f2c42b053d13f6164830089f313f41fd84f88b0b2e3c2c2821a8bc70eb4274857187c62ebc19e40e381f6038a1f5c43b02ed0f062368544856b0ad4286437987820de41f54001800215c215ac3550569177628e85588bb7127c1328554805f146c5fc402b805600bc1a245d9806e0d22149c32f0525173e1dc8bea80cf019c48145bf879e2eaa2dec3ad17e1058e20d81628b430f3c614455182b62eea1f4c15b17a10f460ad8bc4860f05fc183412d87aa04b2114c3cf07d105560aa8228851f0a0c14742fd87a20bf219ec32b06790cee195833a87cf0f3c1f343d387a61542098c3d5026104a61ea81288aa70f4c2a9454f87a6153a2abc3d30aad0bee1e882fa85ff0f4417f45958b4216522b3c5dd0acd16ae2ec85aa8b1b17642c645bb8bca178a26dc5f109b516a62f885bc8b4717c42d443918bf20e422cfc59f0b4515a62df856887eb17ac1fa40018bd6000226dc5db09b50fd62e783f4872316ec1c845bd8b7a0e421f0c3cf07c131fe079812b87aa04aa1f1c3cf07c530461bd83c7182115561e9855497d30f6c5f44c638706318a5efc3dd17bd30260ae8c0897cf0f6c5f34bcb82b62f2a2f6c1590bd92f6e0ad8bda88ab056c22a423182ba08c225bc15b096d05b60ab816c85370a1414d42a1850a0a82272c33309c92e760ad8b9c81c70cd4071416982ae)) (q (ReplayFast.packedGroup 6 0x1b4c03a87b087570eac1e08b150356263a1e0c1ad0386258a1d5cb61160e06bc4c0430f95e22a5c0d28b2c838b07141878ab903722ab2187c1b1036a2d820e2ca97167206fc596410386de15c2034c4a5185a141c27f806909960eac1e483c502060ffc27d85450c5a121c0e286450c7e188452c8642838b055c1138b5e8207129426583cb078a0f240348c2d0a0e0d941ae851d0aba07142548103043e088c26784d10e8e151427d842b05760f0404bc7a10d1a1e8c3d2879d0f3e1e6c04b85a48207132c1e481c50a3a15742548103094a0f2c1e2839b00d230b428383691a9604d4289874707821c64367868d0f461e743cf809304220c3a289c48703c2334c2a243c18da61ec434787b707821ed2123c56f0b99071626583cb078a0f241d58069185a13fc28981c51a7e129441982470f71144e25284cb07960f141e4806910a61bd43f087bb048e28620e2cc2d0a12129469984cb078a0f241d580690a0e13fc0e28b6c826b04f409a41c5838a18ec28982350cc918ee27384ed0a8a1e6431d8b98838b211c4248a590ed1040e25284cb07960f141e483ab185a142428384ff0a3a15740e282811a96040c4ac8d330cca20cc522876702ea2db411a89f104922742522ccbd10a61bd450cc8350d520f044254959944e12dc243801900ca1514603842d03d1071625284cb078a0f241d5851d0aba30b427f8a27038a087c25b8005002a03c413f8a450cc91d9e1e583c507921a74370880710060f0440446658fc21f7c3a68a590fb9189625281030501132e2528c2d0a3a15742a4845b06ba167c0578d3506c20f6c2658c5700320a2463083a9022e04f414084cf185a13fc33486650c4a1d9c30583b314b1132e2528c2d0a3a15241ae806909fe18b4243848f18c2199c33286230ece195c1d78a58848f08746a54069894a30b4284836506c20d7428e855d07b6066c123859f0a9202bc22d8ac51a5234d44ac84cb1432133c24a84b305920ea41818d3100d128660cd828119ca05045c88117178d256628e855d094a152422d815b032a006462b44cb8336091c28e855d185a12942a48ac512b2132c62b81590c9631bc1198a1898df066c12384cb18ae192c28e855d185a12942a48ac51a92056c008850918de321e4c681a71625132e0cd82470a3a12942ae8c2d06c215241ae859f015e2b1422d8d2909963524144828505e131be5568177049229d24acc6370c76315a3b3c65f0cc2315a332c6630cca315a265c45b03360f6c24a84cf144e321c6724247833612941e584cb18de3524123828102060c544b689291aa208e411e894b13161a862168168862b355403c80730d41091e0cd8c6f1a92132c1e583c507920eac4ac84a5185a142428384ff06ca0d7428e855d1aae12a426784d10a8a139c27d842b0576350c6ae82471ab601dc41e8827062a2612123c6ed0ece091c4174d5d8d021a8c343824782c2091a6adc0771ab5350e6a186930fba1f5c6adc3211309355e6998b6d106634fe65e84470e9920ce3ef86f310a221243538833078303a41e04c6f89960f141e483ab12b21294616850909fe352c111817518de34cc5b68cbd0de61db4424816109da091a65ec4470ed61b043b48375197934ce65d844e98df1f34637874c89970f2c1e283c907562564252851d0aba127461684ff1a7e352c1118d330fba1f5c3a684cb0fbd34ce12a8237046a1bbc3608d330de5354e13f81349a7f14742ae84a5033635241e58d571aa630b40cd8a27033609fc69f8d59926606944974d538502040c6a94d579a8609546aac68100ee1bb26a9c9791aa208d44964d518d26085c3a644cb888e0c7c2654d4f83822a1a4acc80d0336129461685090fc2199c33486f504aa315c1e5883500f21dbc0ba816102e229d44ac8d4d8066059a6a5c1470501315e2528c2d06ba14742ae859f0a9202bc62b4d49894a30b41b0835d0a3a0f6c04583cb1a7a167a232c465032d351e64a81289a871b640398692958b116c2e7c4291a5205aa252c27b094902be1e484f3015e302a2cac3710b9d091e62680e90b7216541234a8f951e2b140d18a9e894b097428e855d144e12922ebcaa112aa06ec56344a5985a097413c8d3f0bae12943e689910eba058455081ed152134e64a18a69035e28c262fcb9d07512dde548823b036a2c9429f8b2293232c6459e819d0346068455e8b7703ba26422ebc4a51a7230b412e851d0aba142462f44cb86ea14542f385e90bae172426583e304320ecc35f4cc7998e145262fc175144e317c58c8279167a34fc0ce8a1898bf0924567827903da2b6a513c4650325286655e8249150112965138c2d06ba317c12e850909fe14742ae87b70da60ecc3a387a714b21ee4252819302ea05c413c8a13143207b45084d25830629c252cc375088e31741f24a2784ba1eec13c851d0aba30b41b48d39144e203409c812714b2082c3b74a59946e09245094a278dea30b412e82530a3a157439c8d4310b212940c9880d022214742ae85070fc2199c3348c0718ea30ac1318d2514b21604513884b035e15d4074811c9a8709e46a14d45822232742bf85729a8734fc3f0876f043205844ff4aa79a862a9c0d481a712f92a9e55381af1291350e5808a850382257a576caed1a862c9c0ce8aa69a87068c0d48a929a8300540784aed96022bb40da8a849a7f) (ReplayFast.packedGroup 6 0x16d2167c06507a1027604e82cf0605132619184c8893b127426944638866118c209452d8a5a0e1c29a489387022f9a2f1c3750bc5191608886448c6718cc46288cf040a2262444c889112606c40df88cc912722b40dc88b6912321a43c142a3806a109c151488784fe22a23e5c1910326001444347c18f96224c44881bf112911ae23584128f071e0c3e0489788020652445c0090119222646988c9036a22ca443c3f902d521ce43988a2910b01940c84873914e0674452486d884632aa434c43902e9219e016816a8f971f2c0e081bd11a5219620084948f9722cc0e188b68f071e0c445818511691e0e0c387828f8322b44448189119518c61ed83dd19ba18c44084783831622123bfc43b02e91d3e023817288eb11d4461888902f622b223ac47502f205fc4424475910e0614455445788ae11d23a4c04502ed190e02281728c6718cc32146fb808a1b3e21c81768d970e741c988208d1b0f641ed868c8d8702643be468f87b20f6c3c884a30efd1a36250849f0f0519961d983731969191628d8bec8c87231c0f7889a8c670f641ee81f103ee07e44608897008e0184058462587b60f7438686250ee518c61ed83dd19bd1896133875c8c0304441d9811e849b09a438d424b849a0d6412545ff80462e3a2e7c46103962f2a266c4cd10d20c44439459f863e167a2d8c30d0626219a2cfc317064a2192266c30b063621b2259c37306220f8a252c0471a310d862ff86010b62172417d834d07c507261be805701de0432047c96d152a07045994069985a141c25280690a8a072404783fd0a3a190c2a440698392023c61683650a3a1574284806906c20f2c1fe840b092a1294009801905120da41cd81350966133410e80a8899b0a040a380a880d30d841e581c9011e0a14005840b003a00641fe801300d21294616850706ca0d7428e855d099e121c2668d19032a02340b582bb19ca18c4117868d0c66112c3a343618b9e0f6c0e4808f051230b41b0851d07520a14205801d00320ff40098069094a1424283835d0aba167c11783450c4a133c24a81cb02ee045c09e8a47142a07ec51140a981520c0a2e7c1c9011e102c00c848f032a123c0e4808f00160ff40b5848f0a3a12945fe83db0392023c1448c2d06c20ea4005801d003214241b4855d0b9e34dc0428141022d173e25281c9011e30b400e80690a0e173c11788328b9f0724317808e8783002400b83cb011907261ff84a5185a1424283851d0aba0724268864483931294034815b02ba055c0ac862303922a1455281fb14e507262e7815902ba05f41e08add020a072431b45cf82b605740ac868c89171bec22386c288571b2c22286c2844b1d5c222874e812f025c0c38181031623fa04bc749031205f4483408f8a3a1294332855d185a141c284808f044a1a3c2e78097085615145cc8c75084e122a310c6210d9e2cda3a4cd2512011b3e55081bd12f118863108ab703662632310c1b1036e2552245c4a5050230b41b2835d1a96188408482c088571474252848b07f20a04616850906ca0da41ae855d084a10ac2a48d4b072e0e6c09a81090582136425983030c4207840f480651792021a310c4a50a3a15746a48621144e3392347ccbb180e34ca2e7c5090a0e334c2a2845b1732173a2d2c5a516162ac40ce8b308b4b16940cf81b11515169654d81a515e915c62b88ab1130e06cc59845718ae225cc0d889508ae306f40db8a9a844b0f2462b409780d230b4283822d16b5023e2d284a5185a1424283835d0a3a199465d80af011e025c5cc8545085a079c252851d00d2157427184b7000a005407882250e9a2aac4f5823f16a9089613f8224839308fc4e74097812e0722245c3cb0916152204bc5a50cca15c404780970a3a30b41ae84a519760fe403485090a0e15743a384b3045a289c3dd868d0f82016c5fb468d95fe2b7c0fd8b568c431d1c3e087490f950f061e0818902fa24221e0cadf02f6245a112ca01142a05f452441c98b4a19942b8808f044a025e28e8c2d06ba02bc2528cbb00d20d942ae8bfd0952133c10f82230e8e15242a283c5085610b415d8097144e138c31081c907822522310cafd16a207ec56e41c9847e07240be817b13ce041448b41c98782255a047c4a50a3a07245fe821f011d072628e8c2d0cca12941fc85090a0e0d942ae868f0a9215141cb842d0d1a08740e484b3094a14742a483cb07360e5c616836506d20c0c03086210006354c054468f87f212345cd84250116151c0648397060612ca2b8c66507f2129461685090a0e0d9428e855d03361a3c5cd8c75084a151c1cb86cf0ae2022a419c833129e2bf40de895e929f06940d3897a90672a1455181ab12911b3e252868f08521b3c3b3c767152225ac0de8b128ecf1d9c0d581a512a91d9e6438ab68e331c6455781a713091c660d581a5129d1b3e28e819b144e1572347c19b07f201a4252851d0aba15242a28397085a1a3451384e3154d1a36616850906ca14742ae8d49044615c62b884b28ccb129461685070a3a1574619845b0c8b15242a28643879213ea31fc63f0c8625840d4894a8c8706bc6a7463f93122acc0d38b0c8c7718ec0d581bd151918ee4b381a512a51886112808703cd1696616850902e915c606483028adf2c7c0d28ac28a2705f40c08a9489a313340e844cb8032002c04643c18d1e))) (q (q (ReplayFast.packedGroup 6 0x1f4e28085030fa52e0e1ba844507c22f942864b2f82ae2cbc0b64b75967a2b940c0817f02f22dd448d8abd168700b44c2c42302d9120e01b84828fd70cd419780f0844b2614112844b0fd513065c18b4709822d0a5c1c4c509862e0a2e9c37d01de174a64ec4df0459325e07b8c030266035c0898c34992333b401b897702da07941fc8c8780d606624a5c0050155023e4a58c87011e06c40d98988811f321c4ba81bd011d321e0df81c1036a25b24a5cc871296251c0e1808e929706e44a54c87953a254c0db8ab281d7119c0c94001800203aa1cbc3af06420f9a1afc321192a32b20a1c0a306be050c1cb839b06060d9c09941cd800e00140e68195081208ba63ec461179531be1d983e48a1f0ec41f342ff861a0bfa1afc14306bd11a61b78cd6818f031c28743ed87060fb2037c46900dd0ad61bb82b498cf0cbc69e429f87920a7a2abc3090aad03f607d80fc98c30dc4666412f8b8209a40974ba189de212a1acc269093e0d622eac0f3174104be35b812f012617522aacc8518c1154e24084d886b3170435b8bff0aa615541c7835886a707944bb81de825f2ffc35b826906a604ba4a5c1bb129531862e083e698b732b460283e6974314145d040a98026006414380a885cb11cc1724331866232ca1c5c1ab15f50c16254830484530ca411442ab89fe0aaa182c2c906090d5e18c80950b5e1adc1c7838b06ad0a6614c834498af15242a3847f09f530de2768c4d186e0d3a617c3cb185d313e65b83e28c030ecc6508600975f2ebc5cb4c4999b2113a1b0c3af06c1311e2238c5a9873140c5c74c2d8a3a2ff260ec3b30d1d30665c8808c981b046c171464998260d2c1bd82f88ab719242ad4bed835228925f4ca0f02f2287a5f3c1c1147917961a285e5182517de28085f697a300dc0b34bcf91fa283c0bd8a1e807b0e0c077803c979304443784b998a062e645ab4bc78236250a5e1c4eb178316ec6344b9b86ea32dc585412d84d204b25ccc5df0b2e2e3e07982631891242612c890896fb109c2128c0a825304442ef85e10d6e15d46068128907f13ac634482989ce0d22411c823064a0c4441f482390460c5c41446538ca60c4432c4b598bd2172458f4b5786ee325a5a8c3bd00f2048a3c7c78f02592cd60b88a1e965f0ff400f43f387020fca596c4710a590a564818086807b0a5401589031a3600f2170c2c7191a0b8258fc375161525ee1db897a9637112c1a744dd8106036214bc4f907460e6426e8297084a0bba585c3b107c92bfe1d8837519912bf62dd834e95eb0d145e78c1285bf0eec298838b05bd2b7e52188fd030a283a3bac4450ee92b763b2844710510a6e213829a95af140c2f749f384422862153c2a70a2d21fe5ac89f304722af23fec447069d1fce43f87f30ff92b161438bc28f1f1e3c0614aaf833a2ada553c4e90a5d2a9628e8820951f0ffc20884f689070fe4241819903c52a2e019895094f70fdc652487f8fe613b443f4a7387fa10142274a49880a103c285848a948b0dc46234a1980b6036250acbe91a6527c61fc8401089d279e01b816c93bf2fec133824e93a30ffc2068494887f33640e8404b82e605d4025843e939f177c4c7cbff07590bee1398a5c80df01bc0cc42ab85560bea4c3c3fb19e10e165da83a885cf055c0ad81de85c70b8c1c282e68eeb111c3ba49858976111c112497b86e230e24bbc42902d91d8e28185010ec525ce212842706950d86163830b09460d842aa495f8142035a4acc42f057d255e2a28951885a05b24a7c26910ad058e254816292932c4c57d81b11521245e13a8a54859b14742a4416382c634341d182cd089a319a489c30b0b6524361308068876b0a8c15f433b84f2036216acbf5175a0eec1b884e906760b541da47f389d213ac3f942d585aa14aa344c3f91a050a4e1bd82928bab0e3c09645d380560432250c445088e1a2217fc4a105fd0f4e2e985d517fe168c1e98387193d2426275846f0a59241e54e88b515ed122e143833106d510ae245844b085524061ed832f079214745c848ff80f601fc00f48d386fa03b463e48cf83a2107443248cd951e23340da819d164123365a481a915f1232e4bb8339124d232646481bb03422c6a464cb3f035e2bca463c3f908021142026c0f9009923166968169085a150a146c28d08962df2461cb2f166a0ce44ef435b86b6313a2d4c2ab0099145e16182bd08422efa287c043005201721dac32b076a16a21a7c50f069e145a1f6c0f900aa04321afc3ed06b60d7c18188c1874a04ca45bc3b319691a3e2818a588d1b0dd46774343877a0d0a2fcc3750bf1176e346868e899b167c26645b1862e16c21d6c5050bb5040e1d68102916b067467348b386de2f4226dc3b319390cb619684da89a310cc268413581ee04d2456c02d02cd22ae035819082c70f6c60e414f829e058a0e5c1cb07d122a61c08c608cf3051464846498a12141c60c8c070ab90bee1978bc0854b0c4415282fa8c7b19e431e84e90c9119e627684eb0cf1134e144840b050e101426948a7850a103c1fe837d09ee302a269c4b106010c1e1d38548812f025c269830714f6061448648a587060b021acc3590255226e0af863f037e18ea1e8c3b907a1226614282891981225614282870b6b016c1c182bc8a6b0a241438cb089a7025c4898a9b02f62b5a1e8c0e90222) (ReplayFast.packedGroup 6 0xaae0a483f080ab0e0c562801f00aa0af2153c26b00d1091e0518c9683ab044c099417b82960fc207cc0f90276027c099416d80b60e0c1e3829117ba00f415e80ed158a01f45fc41318a0a277a094c17b030a2b6a08fc9bf0472292a070c0e1023e273411a8aaa823f08fc11989ea81c32adc4f7823916a9037e007801501550266001800f01e20fb2026c04d0072051c1bf87dc809b051c1bf803900b6087426e8831028e32940268099112a0384072803901bd038602d838307da043407a88fe81bf0dfc42988091996211a06ec22b1812038408640b182e6025a01cc14700b6087404c8895007203e407a88ff01b102860888bbb07cd00e60a3805b043a00e403f80d88073028401c83f9028e016c10e84dd07060134153810d112a0264078800f002a037c06e821d013604cc058826f076a3242058c015043a026c137819912b20782050c14700b60e0c086803907f60fe41fb821d09ba013415388950132108c226841d083e03c40078015066a03740bb80a1023e035c16883df079a0ea42938d210161047e12e854481430f6c23a84af0142234447088e511be12fc3c240a1873a0e4c12e854a8073051c02d8383021a013410e84dd0072028415482bc8143051c02d821d09ba0e0c086804d054e03c40078015014209bc68080df8162314a050c14700b60e0c086804d02da087426e80390142078406f8487023d037e0a3816d043a02840f088950132016c1c1810d009a03c406e80df09ba00e400a8335054e03941ef83cd09f20a04130812908f2145c15f82d108260d8c22183a9182e146427c813106ea2d7c2fb87f50fa623bc3ff413189f22d7c3f04129889e1244160845f08ba0d8c1d440a1828e016c10e84dd07060434026803901e2005419a80dd01be02840ea8129096e1352094c14700b6087426e8383021a013401c811f889e0afa050c16d028e016c10e84dd070601341538895013227cc0f48353089e118416082d1082612441b283630a3e139429e83a8813301340a3805b043a13741c183ff0012006c5df809901e2043204cc05b07060d9c15e404d828e016c026815702b22f3c311407b861610fa026c895028e016c469832f043a13741c18ca500fe01ec47f8ac507da3284026825d079216d42c980a1090e075408f80470131047e07c805b065e0e0c12382c303a2134466c85db0c4a333c46c40a183c2152c29081988133012c3bf8632809b016c0a3821d11a6329447f895f07da039403f807b158a01c424d84dd0706028402682e106aa026437387070dba1b24275817118a60af4023859315cd02660a3821d00b613744698ca500e201fc03d8ac511fe0fb4072895f0142013417083550936044408f834d02620aac09482fd04b21fc43aa80990fdd0bf60a3805b043a137424d88d3194a01c403f807b158a23fc1f680e512be028402682e106aa0444098811f069a21ec3c5887701330b1c61c80990b3a159417e42ab877a0efc43b4129828e016c10e84dd0936329403888d300fe01ec56288ff07da03944af82e1014201341aa8111026204942b986b70b2e04a2098c81d0f9e204c1df83d704b20aaa094c0f304c604c461c86c2823f051c10e805b09ba329403888d311fe0fb407280a1009a01fc03d8ac512be0b841aa81470936016c10e84dd023e204c3f7887701e613ac12c83bf025231a208fc11100b6051c10e895f07da0394038849b077a047c2b985790d6e16ac61583d780b60e0c40b85b305160af21aac37506aa04442df435587ae0ebc1ba85830dd21b9436b8099058e13ac1f18aff0b820d546544583875e016c1c185030586110c2bbc375198d0f5e38086db0dc60e26275850315fd0b8602680a100b6051c10e88d3194a23fc4af838307da01fc03d8ac501ca01c424d84dd01ae0b0c048844305c20dd430083890a0614542ef859707ae0c2c61c86c487af30e436343898dca0c2c37142e185c220743c5870704c630e4079811119fd0b86170875f0eaa1b24079826302220efc12c813117c20492170c44305c21b9c3e78111077e0964275812515fa15da170c0f304c630e42ce8583179204c2026c0a100b6051c10e88d3194a23fc4af838307da01fc03d8ac51942126c19784dd009a0b8406b82bd008e164c1c487270e421d14387817109d62b6453f8185121d0e26398830b0e5d0b8602d83ed0706314c16182bd008e110c2c982e107121cac38a817112150e261ba83b107c617142dd8515069e13ac38e42e18e4e1c843a2870f09d605c457340a18706016c0a388d3194a23fc03f807b158a328410e84dd01410aae646812482a715d42e183e68143051c1f680e500e20cbc02d8383009a1ca4050877f008e012c0ba815307260f5c21c8a7b18161e0c14582e0814303e41f680e500e2016c1c185a90122028415e849b05160b842cc847505560e222ccc815103620641858a071472061447c42e18f261d643bd87810d9a1e241dd830b04b20b8426d438981e6098c5c785990b3a168c2c1813107120444381870512261bfa026c3dd013e012c0264729828e03e4197805b07061c4c394873f02e21d04448804a8e8316a4050849b0e821d0c185890b921629e40c28ad4994b051c02d821d01b13286217816d08460b0264fc11106ea0ecc6a3443f89d62bfa123c475087e025a061c24701852f965ba827916c9)) (q (ReplayFast.packedGroup 6 0xdd46008c82829f050469040a187660282013c027029d02a614480a889a7134c04a4535805a2542200c53501290eee2f6840117950a7e1be829e85cb0eec172413181e604c2054c0a90129106e1d98676851f03dc0e4809a829f106c147814e895b06d40dd892e85330f1c14c4419895a2d3a138c3cb04bd04de4558136838f071c4558270858b10642ff427184e2071c09bc137022a0642138c1c704e222ac5138206838f071c25b8d0b02b6001400c826f058918661378d00838f071c5218a1f03ee29aa302c6bf02e21b5a245c3fb18ed0da6680822b148d0c6633a867c812b0da4334865b0916198430c86050c16025418c8c9f01e6193230cc1470c32225432a46198916198432d831114c9122e334840f07fa0de4454814b0cba19b427a8cf2880b2e343818b8086d318641b4866107ba0e04380839b02f50da630c83dd081e101407b86710e0a19541c1848b0a1619c43828655027a22541b44671827a03dc1ee866909fe14042458c1b0ce11c16334865b0c160c4409e840f07fa0ecc152867104d60a9c09a866d0736229c32e84f509d2298a381c33913ed0aee1c18285050e29cc15d463f87b618fa33ac4e90ce918fe153863e86d3006400983688e031ba437fc26b02690da613580ab06d11ba607b8a488dcf2c4c59b81a316dd0b8604182e08dc70f1c453468d8912160a168c89b05a118be3178a97151206844a64677992a329a322c37d0689162e1ba858a8c7f1474198439f8c7e19da134c2690c890e761cf839d06d50e4e1c9839519b118be31781b3034e2bc2317c96f033a258a183c39b060d18b668d89848c530f2460540b7816e239a313c0f10006252a2a1c48909a90d860b88ae8819f18bc3a380cf02e214a41b0825f15c61b4c12c879886c305040ac86c504e61d3c64b40cf82821ef437382a70f7e033c3a387b70f760dd43dc89cf188d033e3de82230f7e141436986e701ee09943db83b30c5a18a431382470f3e0d84152879d0f360f2c24280cf18c605b42a180e50f42139c34687a48c5b0ecc13285050c5e18b412387b306c20a943d887af18c605b407287b50dc61eea231c6e70f6d033e24283cb07460e9c28f8c2f05de033c26c84d50842118a2a9c3230aa51b9e45487bc85570f14155434386860e5a372c075072e2ea408e46e389da140c630437186e213a456b45578a0a09942ab43c3878605ea36ecd1b19c1154e08880930aa51b6e07481028257044426d8be102550d0e5d4834286bf0ebc1af46cd876604446274553842a01d43c7444d889a154a2afc223050110f60ba877f087a157a363c1750efe14242ee4369827204dc1b483a719ed1b160ba874f02e6101400182c48663006400e8117066119fe281867e8d87100c228467f81d219fa359c27500d11a6669686a10a8919fe1dc8d2e8567116c267849484030df4605403b856600ec0d781a30d3208044ff81d912690806159803b0cfe06bc0ec820104e224e2100c1fb04060804498893f024e248233fc699141d0ace01d81ad14a900ee34c846d033627f401d8d4d0c7500ee1598a2900761a644fe819b0cfe28bc0b381d902d2000c0038037005a24cc1fb83fb084626cc47982dd14560ce436186b3030605dc50846b38ea230443a942b38d3227f40cd8bb680771a644fe819b00763094515403b8d3227f40cd8bd10d6623cc34c89fd03362edc51482b31366353449982dd02ce001c3508169145e0fec19c803b0d8708f41178a2280771fa43f383c700751ace34c89fd033622b2357c00d010901860308bd68d3306a4518467f83361a8231dc63b126e24cc0d6893c8cef27f450581ad1405191e19c8a5e8c7f18fc0df8bec8c7f28b40d28a508c7b18f44fe81bd144918f60d581a7140518ee31d8a2d0356294231dc1c3035e2892312c625126606744974625836606844fe45f78bb6250c52181a11461176e0cd808a8b7f16fc0dd81af144116fe51681a11479153e49a893d034624ca01dc03b0e4512ce12e882089471414152c4b3094617042d78bff0a9e0a922c5c4e90b1505360a6849a8b670e9c09945a987920ea20a4c14907e504b6049812c8187030c1f3459d80e6345a2ccc4231891164e21689e68ac315840ba4583878e0a44177456596e22c4c0ff8ae28a972ed42308c5e8a4f1f845d0885e8023004400b80aa8a2f03dc09944af8c7a12ba05ac935016a23d226ec4490d5d12fe25f89fe89a306bc54144bf9442069c49a44798d6611e435144af8cee191c277867e89231fcc44087fb09de21f223cc4e90d31033e06780c90265117e22f8ce9116a2bba22fca951566068c543445d8a3a285220ec05300b6040415744138772315209fc13f07e50fc62808b8287db098461843d798ea133c2ee43cd91b6012c57243b584de09e459e437b931e17021b2c37517e10d8e5b78ab703522c4a1aac5c90b4100ae01585e4869b25cc1a58c1305d60dec64942fd83360642179c239047a2832170c48905e5090615b82bc840f081c51f8a1d1345081e12081f9040e284a120c9a103ee267a02ec00d000a017211fc2fd047e0b84120823313d10bf617e834d156a08f4551434d846a090c55442fd938a271c11b89ca85c308fc4f2823b13d908fe122823f04722d4a168c63f0c76070c0d689448583295452e8271148500e611181470072314215ec42108a1) (q (ReplayFast.packedGroup 6 0x51c111804d18a1186630c822a91171d3c32180d08fe723343f98aec811b02341164881812a1bec1ec80a3066121a604b86be8a3f2a14581824513a90236115851f002a001c625808c9033266411e897c89af000c006808c87d7088c3a384d710322d1c0be818915b60fac48a48198446061c0c28179123a0fac57444d784462b0c550818b0302241454083eb808a0fac26b46558fea08ba1c5c655166e0e2c4bc46fb8512206232ac655162606dc4b541f390d207b457d8adb03f62cf20f6c1f315ca07b456741f383d607cc58c443988721bec2f680d690fb252443e8aaf166d21f6610819f15410c0614382890602025222fc45f10fa22040cf81b91519220654e81ad150521f622f8ce9037e241a43dc40309f521de1118485176a13545ed8c2e90cb26044b781b11299119626a8bb308ca0352410c4d508661362278c3c90a3e13c42a3481d94de29c40cf8a749037206c566819d15a1206e0d881a51595206614383030129205e1268b74902b005c445441b8636106a409cce31026262c0d08b10902706dc0cf89688fff1ffc0c0817f11d51ffe474818b12b519560d0819f1319193632687ff1026068432a48138ffe2c340db89668fff06e40dd81a312c11fd600a800701191e3e3c789c28b530cbc2d447f3847608f44e647f18e8e290c50f87ef0302309453347ef97d2290a3f4c1d902ce00b406847e780d6342c5dc84d48583083c1604753801e000c078473f929e1cd22c0c73f0ea5134601d858109a228f22c0c03b145913460ce8a0a895b13442568a0b036624f2268c9ff17ce24d217cc2f909a1126e0c888ab074701b4099433b86761c7c15387e504a609bc3cf83a287db043c1c783ed02690cee36c811104f60974129849b0d261f343f385810d6e15d42e08b510fae09c467a87dd0766048c03887e90faa016c19d47e986e60f8c19283110fbe31043ec449b822201cc3f787db09361f741d987e88fdf04441dc87e9824615cc35b87cd0fcf04445ca8c7f121a1f923e9c7bf04ce1c6a36ec3c9176e1b74314434b87920d2a3e3c9d3037624923dccaf912d206ec59047b58f6a06840d789e08f6b249c0d1892a8f67168440447b18dba302a3d7c19d03462b1a3c1c19d036625aa2bfc783154113462bf87af038213423d7c947035225723cfc2650f991d4e3a98a968f271214045478f8e1e068c4e4412d8d6e04b23c2c015000e02123c1cafb034e25e23c0cb4b0ef707044bc4753967206a45784745800a35023a1c9551542068454847418a8214ec2a5473f8e7e2ae40ce8b148e7f068c682442d885a32aa204c22d0456102467e471d83522782387c9d913a606d44e047078412175c0da81b313351c06534827d169502b602180ad0156045409a45638806158a097c12f0b4117ae1ba8c6885f709cc38082fb11520fbc2f5871304c61d82380c2fb04e61afc03486268d7f1d74132877287df04d41cd83ee8d731c343ae876b0ede1b040888b9a8bd717ac313c5bf0ed517ae3a687710eba1b040a583bf0a0613ac24d876901d229122dfc76f0e9a1dc41ba8b0b0b8a2f0c3ae44a789aa1364253824081bf037c3134595844603622bfc2f9153a2bdc0d389748a9f2e741c245338b7e153a292cb9117b1148e1df85ea897b09ec5214457897a115a1eac3f710c905be1e582f082a710a40ed816e823b0ecc0a9811c87471c1c52e433d96ca2c4c0fd8ae285ef148c2928c071a1d0bd659b89ad03ea2b8a177c36f183d0b6e07c8c788207040c380870f05de0b6c2758259077e0e9c1cc86ff02f61cd408882f50b2a211a17ac3a70dfe0e640bd87350a46147435f80e51a8a202216dc39902f6214a081c7010e1e0bbc12c81030e3a148c28e839905b6044435f80e509b615cc2bf880c85b70e9c37f873882070bbc38787010a322e9c12c83bf07460e6442584ef01d20dbc19e81030b7216dc2be85f3023a14cc038846d05b60bd441a42ef8e021c3c1df83a7074614641cc87e10dfe05ec38f87dd07aa04442d085c317ea0bdc3ed84e905de22ca17bc3a70dfe1c7c1cc817b0fba04443f085a10b8a16ec2e1857506ea148c28e83a306fa1afc35c80e504b618043cc80710f9a1d3417b8b570fa91cae13187cc8e5307ec50f472382e22b8c13c8ada85df0b54295828b0fae11b417742f78d7e0394026869318861f5c608829109ee109417b472198561f3238ec519174d1c3e36c87010e1e1bc437a86e10e2b0dd42758b5918d11c3e1cc817a8e0f09ec5b247018a3a1bdc1d386ff0e0214741cc817b10a91c0628e87010e751086210841f18151c0628e880f04c6147438047058b821682381c373064a1b32380c11110be203c1ba8c7f0d6e170463746d589da217a368cc3502191afe1be8af48d730efc28c83990aea2fd40908c290a5d093612687be83a7074c1f446778da21b5413386b88ceb0924370443b887605dc00684b686670ccc197841f09f519c627784eb0f8d19763d284e90f41196e01887ea8cab067c4c4464d8c9a19544ae81ad12d919560e181af15dd19364ba8af703562cca17cc2f9036606ec0d08a8c85f30be44a9819d12cd0be60d181b512890b7617c859318150b665758b890306247a05ec0bd13262dec16d8b7e817b02f45c282d9133502f616b82dd1329008601080bd00a118964658970897f189425f45ff8762) (ReplayFast.packedGroup 6 0x1d603a83970686170c1c685a31725027604e80fc877b07f458943a383fa2b8a1cacbb70bb10e063e681710e9907560ea80fc86470e6c611431380f21ac217fc1c1126d0b4e2828b9e859326e4526833914a50af62ee847d18650abe5098a3b030623d2156c4b71a160e8a07acab7166e05e4571400f801e03d4157425183c22a2c0f2416f859205ba121c3a1026505ee0748baa814f208c4288823104e208c189883c814b0294053801e828701c463d407b82e20944623402f8dde00bc0a1813d027e211c03d82bd105e00d4351832114c901ee42682bd105e00bc0a1813f108e212c1ba88070a0601ec636884e80f704fc42386ff04d60e9c2ae84a90fb601ec41d41438e660ab442380c382960fca017c849005e0af441783bd018622a415381431096211c42786a3060617142dd85c30aea17045ff882f00ea0ef41ba83ed197e048c12187da828722a442382a7109e0af4417831f027a03dc425849f06ea140468f8cdb0b8209842d7817b0271030e15e882f109a11bc01780c30cf2213c403851b0a0a050c35180750646127c10a826507a613220a1c679109e04f415e882f06fe050c16940c3909a211c18f80c3109e127c2ff884a8187211c18f813d01ee0ef4135884b02720dd40488d1f0b8216bc0bd86a300ea0854061417b8122028c17f883a805f212401788a902f60af441783bd0e66211c18f83e70b823214403402f909205ec15e882f077a1ccc426851b08de00bc2fd8bf50a6209643ed436184262d1a0bdc2bd105e05ec35188490e66154c131880682f7051c4248733109e0f6c156884707020dfc0bd884b072a1da4229877500960d8440342d3900e20942ab883a857b0f0c16982bd108d0bde17b855a87d72cdc13b8b6486f70ca462d43038766330a17cc3cb04ba123c16642bd857a1bba16eccad180a08a215ec82f055a1ccc1d982bd1092212c1ba82dd07c617142dd880706ea311c3b442dd86520c9418b86a3104a2e9441d42bd855a1ccc425813d01ee201c15e884f054e09ac37f884d02720e9c25287690fb613e40b884eb15d50af61ba8265057a31b442642bd827a0ecc6938a5d0b822ffc618851904de2ff2156c80718d61adc2e085a110950a6e310828d8b1e21f2121c243168109a6192856c8497092c2d0424d8b8631ba040c3b304d101f603e8080849734242e0424586f608a211fc07304aa048a113c08b00e626320f9cd1b05ba254432441c990fa1d1a0c9c6710cb904de48c8ab703122db207fc98d16de06bc58940fd81fe028c37d813b01ee04cc1d28303026e03f4111803501ae04140ab841107fe057427b823f0c6d04de02b81c901a634ac1ad40fd8146007c07e88c1055903fe051814101ee09bc09c408d8fea34aa01ac24b028e088c0468281006a03fc12280d90b1e10e4226847f08a2121c696813704c222a443e874708ea064c1138b5f03e5092e0a38223006a03fc12280d9089a11fc2288403090e04dc32a419388fe121c29e8537032621ea123cb4f1592061448f424581fe0234226803508fe114421b840318e604dc02b81050202042c1c9839d0bca315a0f9c7a30f3a1e6c3cb831b075e112c281857681ff00d424381f301fe088c0a3888b0fe1089e3a387c50f4a1eb43e187c9075e2d7c1b9831b044e0f8c2e0859702e2092a0f9c0ff006a121c04682231a5a188207fc035090e02341118d2d0b1e03fa0cbc9c304862a7a015c37d020a00aa0c9c37d065e240c60c40ff90fa0faa01ac223006a1362058c10b083900d60468545026e051c111844d197631cc228887b086e0f241be862d0a9232741ce80ff020217941a2803519d602c40708798826f11341118136811b1134111808d026f32642428821090a21da058c0d111560be2046c08d04ba088c0a3826f01fe04140348bd103261d1c0cb81370272027c0584197849a246c1da81851579064e1118147011a09745e881050326065c5ec806509a1065e06887e705f1064e0a38223011a097423b8bd5089a14ec14f874517b2041406c408d848e1214226847704ba2f5429d85411102088c0a38d2d032620543fa819709ae02341228747057a0a34137806903e603dc6018173186a025a122c25d028e34b419d84651a5a051c28f829b033a27741228b28853734b45004193848e11dc12e8d2d053609bc034841f0446064a232c2f3135e08ec4de419383261afc317441f84ba091c696829b067611dc2428bd5083e058425c8465113a22bc11e88b8897322c444f823d1175119614d825d0446051c1238d2d08ee14ec2a0854f097d107e14d824704ba088c0a38d2d081212fa14dc24704ba088c0a3844d0e8e0af4146841f04de08b4115861900d2100c0078177102d0a3612e848508ee2f5429d829f05361e743d0879b051a1e9220fc223089a0af412e82470a8214ec44081471a5a09bc034887f03e603dc68080cf1806222c3158c3510d10af612e8c2504de01a409b879903e608b41fd86c283e7093443f4137828e04dc0f9424784ba094c2268223028e22a426c84d5104211946128451118e0af41fd83fd07fe107c1a5826f00d210e411687f30e8e2f9412386770f31091e0a38223048e12e233bc7d30cee1eb43d58baf0f5121de1e58451057a107c683444d8446051c50c8891010611346558877090a326421c84d10fe11fce3f9833a9123))))) (q (q (q (ReplayFast.packedGroup 6 0x206c40e435190c220443478772863b3474017430d843a033a184c0cf0f4d0b161628a68854b20b4152884285eb175c383877b0e010b960cd82d707d20b7e38387810bad0b5e2bf87830e850b160cd82c4858f0d645cb42c5893600ea15ecc0307ae30d215cc36f18d90ade4f08b3f06722d220f1cd0b03c50ac61df8b1f06a2170a120c30d058e0b9210dc4a909a907e62818c8883df09bc03441eb8a7e2d2a09bc9bf0c8e29b2093c8f5147606244ff40bf8b462fd416f402183de08240f5802103962c4c0fc8127179a075c5b88137017d07e601081ef03962c4c4d684130efe07aa0f7c1eb0e9e2cdc4d6841d166e26b40f581ef08762c4a0f5c1f903d600842e7847683d707e45718b37004207ac22a8b1283f32b8c17a89ad0042072c1de41f5899a21bc43a830910f107c63c28116839f167c18e41b59252260c19c898a82ff2ab458381a71301040631e893680a3123415e402188722cdc028802108762dc40fc8466819707044c64045808a04040858d14817f0bec10183ea80a32c4c0108051166e02fc0938456817f01440f88b3680a300843bf8b1307fe2dc201fc0030d5d009e1b9841a804713241d5402188722b8c010802716da008c028803f166e06044c68b6f098e2da405f81f50d16032c4d6403f966e2db40c08747039e00fa028c43915c6009c5b68023166e2dbc01f802d03361b9c0dd816b13c6263201fcb3703022dbc55b81b50e8e07840fa81f7089e26b2011cb370302008c028874703ee2dc410d8181007d014659b8b6f03361b9c0dd898d13c632aa011c91916de105459b84c7156e06d4011847f16d1009e21c8ae30042009a01fc1cf0e8d009e5b78b3709ee05fc46b88d508a60ac401f8919056e0ae45b48b67004e2adc0808598807f114c1588b6f166e13dc0bf803f097207dc5b8403f807e2cdc5b78ab700460b142c4856900a203045b4417f82f205fc55b8919084614d44f389ef16e6114c15b82b916ce0d241f3421b886e0792010c4d9166e2dbc1dc8021123213540fa89ad16de2cdc27b8b69086609045b38b430e8e2dbc55b81e9004e0ac4063402189ee1d1c25d803f03ee2dc45b480c1043616442c382c5156e1144010898d039f073c16b44f7833606ec0da898d10da2ada1dcc3b9166d0e661cc8c8e88ef11dc57144c984ee18ea006c17302ea003444b44bd84ce1cda25cc42317791146219842308a112de0da8b6a891f0844341447f81821612010c2b10ace00845b444779626295413b81fb16c9119e3a789ac87ff080c1ff8b648197032c52a443783ea342c4d642d783d62c4a013c2d7004d109e1fb8176883f109c649441d83f22dc2209c20516e107c60f88b1287ff09dc52a43ed88ce321a18ec5b110d60c7443843b9830205e40bf8b6d07fe2ada1cac1a713190e3e230806f17a606620f8c1f116e10e1e491893b0672250217fc78f0e1e067438e4125877225ec2dc85b70afa17cc092838f154d08fe0d98a02844f294417f8a02825705fc540407b844e1f7411f8227025601ec0cd88530a0232243b5802f02c20df455b86a1072a059a11fc07b0336097c11f8035044e04ac429865f0a0209bc644802f070e1cd44a788510ed608641da438786fa0f7407b8a49051d0c4e442887c847f0c4c0888227025601ec11f86950f9e01cc23b8c85070e30fa11fc313044e04ac03d86a5047e2022189c3ed044e1f74095822710a6140403d83130336022c2098c89005d104e113841d00f6066c1e48413086e1daa1f6c2270d4a089c3ee807b0256089c20f80730e6a10741e58227025601ec0cd80f710a61404644802f06fa03bc209876b07da10de0b08954883f04f413d872704ca11f2209c37d176e1ec21f6c3dd079a30542d9422780f622a41bc83c30336097c0cd8149044e107a11fc111190a11dc2b98387047d04ae3f2807b10ae0de401788a909f222a421b819b04be2dca03dc4130f6e104c03d894f0256097423e412b90a6253c42b812b07da215223ec91716c904ae09587f6849f08f412740d58442020c06a44139152104a23bc2670ba90a561978294882711dc03d83790296104a20fc4f9029211e45b9441389f200bc20f8a6d0fc6044461e84130fa232142b9441f8222107c2e587cc88ef1f9403d811106f200bc61e886088eb111415a441f89de104c2bd841e88cb10e459b445783de26b2227cd0b16e111361048371087309fc52a43ad8a36218203dc41d11521cd403d8853103e00bc64487dc80f7214c3db843910ae20244288265075a17f42dd859b00f510e612e813d01ee0f242e98487043e12cc2a2852112a233ea21bc4ef09da220a20fc3bf17c51076061880910ae21543ee83bf04ca17c42fd8bf517c613ac42943ed89d60fb21ffcb4312310fb61df8bee87cf0ce401743d7812a028c37d43d3873603e2189c07306250f3604583c718cd0ede507823b14950e5e210844e80f701ec3b5428f82760a3a1c6c41508ad0dc613c84bc83af075c69640ef86fa03ba05dc8dd079902e61db8370816f056436240b5817602d405c80b6852b2e4414a43518aea1672165c4850b0601561658bdd052203b402a434381ee04ec60186d0853310041eb424d94b6281411d8a4681df03bc14c412b8f9e172c3fc40fd89b604ac2ba8351049901d61cb86e5068601d42e180e5071e0a2c5fa88290a5d) (ReplayFast.packedGroup 6 0x90c1ba807f18762cd43b8405781621f92027c02900ae04f407b885f10c21f8412c817b005e0df43b7880d0486099462c827908f900a6014813d006a027402780c50b4217142dd8375006a01fc05880bb168207e418e8038809f0ecc42f880d10c21f84027825904ca013412f847c818b1f94060c8110e2a218a05dc3b30a0201fc0588715054902c63f1879f06c901fe4078c450f99013e027880c80b304e405280ac80af03ec355402d805a217a027c82b10c2128c420402d8fc20eb45f94029805204f402c804f005a09cc03f402d80b2041409e80f707ba04d4680813917be0e841158043008a00b402b8279136e29745258a1f04921f3202bc0b100b204f468080f717be04e4021802d07ba04d41d08045020a013c01486bf06d226ec502823900ae1d5a058c059027a340407b8bdf0272010c01683dd026a0e8402287ee80b300a409e805904e6290c10882150ed9016609e80f707ba04d41d080b1016e016450f8bcf11fa060c0628a66816300a409e80b10d7e23dc51b80c114ad02c601480b1026a0e8409e80f707ba02ec0628211055d031622983830b3102ee09e8ade816304f405b407f8c8601fc62c80570ed901fe0148057101500b60168b2e80b304f417d4057827a03dc1818329042a173406280911426081c0fe82ad144100a600786030d4e04f407b83dd0d0e01fc0858a49005209cc0584029820a04f407b83dd026a340409c8bdf07360e841158043003e01142e98059005200bc22980c900ae02ec1c68a4e8177094c5f28ae904922d6a03fc00f0d0e01fc09e80bb04f209cc09a830703ae02dc5e740c98942137205dc00f0d0e1a9c09e80b18426290a02bc69f0d22128461b400f801e016c02b805301ee04f460180e2801f003c40580b1061a09e401082550fbd02c6007880b0eda01fc09e80bb04ba013422981710042032404b80b1020e1ffc0688c91023626c2064c0f702e605d412180f907ee100c1be84fb064502ee09e800f10161db403f80f70936033c06481351a0202ec1cd83a102c90326137869910f902ee09e8135016e03d404b400f81ee04f4601807f001e097402680bb00a6015c082810b01c102ee007804d08a601fc12e821d027a008405d80df0192041c0688c910719041e0ee8a8b0a89037e604822d193a08ac1fd856309e2001c150802f09821012064c3b30e9a2d7c273875d0ede1dcc3b28505170502ee2298269042602c6058800712ee255a058c0f7180602c408381c7006e020c0fb40b181ee04341be82af0e9e222c099839b19a9003e09e80c900b622b4082810b0162003c13780ba819304f407b83d700fe037c13c8273004204d4680813907360e941918307019207241788bb10719072621289d1092a0a3c34440df827a03dc24d807f01be083c1378699039209a607b83dd042609a40838243012e114c2458d33086a33641548393073a0ccc2a3426998c6114c093420f827a04d468080b707360e8407a8165012e1dca0b2c0f707ba114c631838302c9037e09e80f7093601fc06f826f0d3221f418440df827a03dc24d807f07ba04d46808139016e0e6c1d080a3096a03d406f810702ca025c35f8747093e2cec58b819d1575059666c83971a56036206fcc6308a6025c35f80de81eb0e9c1cd88c481bf1d1c107876f04d21d9203fc3dd00fe0ed406f810502161a1c07a8535085e0d24017847911c627e45b9804501d209bc14e8be481eb03dc1ee80df0216292403f868702160ed409e80f704860594137827301e9059607b813d0216090c1da81351a0204e40568be507360a74355860306ba02942e9802e81bf01fc1da813d01ee00840b280df0d0d0ed634982590d550a763cf869a84870f743a782430095037e07b8107027a09bc13c813507360e8468081db02720f7405b809708a6122c66c83970a1631c406f41db8b2610bc01b8d3a82cb04341be8383005e11e427c845313f22e2407482250d2d01fe09e80f7180601fc029805700b6038e082810b016209bc070c00f165e02ea007c0f707ba044c0718133045a028c20184e1001d02ee09e80f704560af407086368163015c1eb813d01ee0f7409a813901360e8405184070822142c058407f81ee04f460183dd077208740268453017600840b28107038e01fc04187eb0096076c04b89e707ee0fec28581f70226334400741f79a562cbc1e981f283b71d3412c8770838f32440684165809a04341c6837d00fe020c01784f9053a04da05dc04d08a6087407b813d180609bc6808139016e027c05184b5038e041c05d86bf012e279c0b28b2e817702ec1da81f716f1071e09e80f70272028c25a809f1a0208ac09a83a7074a02dc0268453043a0f5c601810d1936071c1ad837d088213e427283bd02ae076c597816508d50ef622980970d7e29721dcc25f00420ee412d82550fc50ee63de80cf04b21f321c6cbc7137d0d761b7835c86cf03a436a85bc86bb32e435641d586ba141c57a406f87da01bc64385a90d1103ee356851b0d262e9c354409d83aa0d9c07d809c83ab028c60181d485ab05c41328ae48233096c58f85c50b76170c5fa837507660f3c274858b0a56143408c82d507190b2e13581410abd07c603181f080ab0a2402a422191320b2a0fac2210a85073e0e781f481df0bac20f405581de0152165c0ef0595003e19a800e86b3)) (q (ReplayFast.packedGroup 6 0xe44078cc501e60304131835f0d9a009c355830b105a088c0b18842807300a442f837500221cec00f883710b60c7c366880e805300a40088739002202c438f4029805a0df403a8111003e00440408b1f012217042e285bb013e1c5401c80290d3900e627583df0072200458d86b8810320d4406808101e600e41318027105501d600f802d06fa01d458f85c50b7602440498b1f0b862fd448487151015024e1ba87df0f9a311c3a640918fae1c5440140758fc220d442c825900e9020640686a901e60c8404980a080eb0c7c237850f0b8615d45fa84db0a5a139c2d180e506920a2c60680be803f007c42f80bb012216842e086b70159007e01683c700ea0f6c08180bb012202040558259003e16842758ba70e2a17042e1852306ae201407281d50ab1007e0598667101a007c079809310560c9c05040ab82221f8404f8704810302ec048802d010209641be80ab0b4213ac38a85c30b8a148c40585bb0b4e03941948bdd08ea2002055c0bb01560242040c3b30fbe0dec3e640758176024403a885f025e218a03ac0bb012200b41e380c500ea020412c8111076621842d08ba7056217042e183570f7e15d442284890286048a062c0750102218442e85a109d617142dd87fd0ee5020604080ba80eb01d405dc0110e761c7c39c80b18e2a1c92056ccad101d02ae1d9885906f6203204ec44b15b9020e041848905c207d406a842f03c502460488375015a044463785c10d6e02740488375015a31bc2e086b7022202ac0588c2b0d3902c61ba8c6f0b8a16ec2e18bf50aea1704088802d06fa0f1c1d981470446027c12c84eb107e311426d81230a5a2044072807108da0d142538594815702441ba80ad18de17142dd80ab0d2620fc34e40ab86ea31bc2e285a70b76170c2ba802d06fa02ac0588259107e136c405880101ca0c9423a40b186ea31bc2e086b702221c82056c02d01220dd400883b30d0a1cec30b816d0e5a02b439b82230e3e09642758725188a140c39e843f0bde0c44236821b0e6102b6008802d0c2e05b4396837d07660f8422283250b8617142dd85a7056a039438f825909d6148a055cc11151e05b203ac0750fc902460168011015602b435486670e72051c0b68a65101a20ac18880f306e621045e28091060902b601680110d522164333873902da20ac381880c81572184056808110bd01d604087e2805b00bc0168075015604441b783b307ca170c5d685c10162313409687e4816304441b783b307ca1704096886080eb01d401740ad80221ce2052c237026100b6017836f00b202c401680a5006a01a435486930d3a0984056409f8d6e1c82016c059005e02c401680350d522ebc349402d972e17142dd85c30b8204441b7809f005a0bbc31a86390fca22dc2808bf517fe0dbc19583b3079e13a42c58c831166146c5f1850d01ce10c420b8391023211642e8854d07ea055419640b186de004434280350e761c7c07484ef08d21c945d685e1107e1ce2056c0f309da0f4202cc059015700bc03a8111014e01a41308caf0f9a2ebc40640a7805e01d4052cb970b821adc088809f05de1c8203ac0110e3e01d439c409f86ce1f8a04ecc2b101d01fe223836080b300bc02c807f058e21845d787e480ff21645d787de80b3004402c873c80eb07e4392405980221ce439b850100220ecc52c870c80530964014405582e20632021c0f702760b6a014c3b300e9007e1c18221078e0a44608805505e20a5c34683cc802300a400f86ff074e09ac2ae84a9012a04f460d80f70272129408a811307360a9c02c807f002202ac17b8043021a076c3a98b7d0842027404f8bcf0ee1027e12c802104f2136204ec0290dfe0e6c00f805900fe044c09e8c1b01ee09ac09c8115074e157425480ab008604340ed84a5179e1d3203fc6ff074e09ac2ae84a919ee13fc15382cb04be013403f86530cd610fc31b40598dfe0e9c135855d027a03dc09c8d0b094a0a9c42f880d03da1f843b782590e45007e01482a70766027402c809f016200bc00f86030cc6192c335804986520e2200fc13d01ee1bfc1cd85d3054e229c1be826b0272045408983a107ba0f7c052801f015a01241b584ff0a120e5c053843f0aee216c2238770814f0b0c05340b181d207e42fc880b06521a7204fc05907661f343ef868f0e99016604e813d01ee00a413586ff0226043c1cd82a70766217c33386690d52216418185c30aea1f8412c817b024200bc072837d0ba60164086409d827a03dc014826b02720a9c1d980a3012a027404f8503016207e4017828f0cc619ac32c8317087d02c631b813d01ee04e40518095051e1f8c3ec87df005e0c5c2f184e901ca2e0c63187d4813f04f407b802904d604e40518095054e199c42c8841051e0c5c3f0802f0a4e1b6a04ec13d01ee00a4135813901460254405880d0c96201414783170f9a00bc07485f880ff04f407b826b0272027c10f86ff074e1574254809518360454089814f06860bdc47f848280df0dc42324057890e15141838251009f01bc0994029827a00a4027807f06ea16842e185c5175a16ec02b8c4d005e02746348b41102102761e4837d09ce0d1c60480ed03b60eda02bc13d0f9a1a4c3f280570e9901fe09e86a9101a21843b7805784ca084452e82731485013e09e80f7009e16842e18bad00ae3134017837d0182) (ReplayFast.packedGroup 6 0x29c1e482850c8a002c00980a7067e01ec0098539014e0f2404a83d9066218fc3744013814e01ec1e482850401002e005840b00320662005c00b003201ec44c8087003a004c0428487165e02da042c00b003201ec44c808701620214054838a810b002c00c807b1132021c1fe816b016d01ee03d80bd001e02c420583fd0932132c061867d0c1e19cc2398079133501ee05e800f0162029c04a82850016102c143801907fa0f1c062808517460534249867d0c1e13f412d807a817b003c20583fd003e033c0628499017a1832062c0a7050a0a2406240cf814e1b8c26540c5878e0bc2054c3fd05660c02053c0a70292029c09f80a8814f029c30780a7001e02c406780d5018a11c430840c5801e102c1fe80c501aa124c20783fd018a13d42578b8a81ab033c0538401005e185415c8606819f029c0628612817b0a1405e40a7801e02c406280a70cfa096c33d8319005e103c1fe84f500160074078864102d6313407485b7139604942f981c10a59031606780c5015200d426940cf8b8e182c0088660818b182c31f802d078a1982060c00f05ea02c205fc00f04bd02ee32681e5016102be05786e715f606b45a540b783ce0b44058c0b701620de43de814b09f2064c53640b181621eda05bc0b10a52118a058c6d300221c6c3d386d304961eea057c6e7033e06e459140ad86c602b456381ad152102b60d281bf164502ae47689550312265a052c0a5037e06f449e40a5925e070c50540a3833e249419c8964814306dc0d589d306722bca04ec1c31695024e12a81611405024649a8937036224ba041c20b152e2a0c0fd8a7080ff095c36c404f895a013c26840678ae222142d240518c7a3564080404f80ca322a026cac316da06f44cb4049941e29a40e0894280570c4c1724027878e0802007c00f0292009a007c00f0ed6003c42980270092003c01a821d009a114c03f8850801f009c015804f009200d4059800f00a21dbc1d983750eba1dcc65a870c80a3013c013802b009200d4059800f009a0144430873910561994406405186ea02740288c1d10ba22dc39b405190220294392402b809e00ac016876b009e00ac016802f0092009c01a804d0fba2024429809d0cfd00ae02486c70d660be428e82a707b6009c01a825d043a0cbc1e484f10c7e0b341c7845d009a0df401581f311a6077c04b8901022e16a4311848d00ce0142027c6c10dc2009c10e8049006a1bcc0b88213017d0126024804f003e0302027c049003e013c3b54057803e2152027c049003e013c404802704d6050407b81390146025432f87dd10a60a3c0fc802e809f012400f88090092007c013804d104e1cd45cc885280931bc437b86d90762009c10e804d028e1bd437086eb0a0613ac21f8b8306361bcc04186ec804f0124454805700920f7c0138771009e1dc4048874c809f009c02b80490cf21c34088876f06f21d34651802e8093009c02780570ed60124013825d005a0f2455284870a8a139c3b780b10159015e01386c0809f009c3134049804e1d7401386c10ede009c343876b0eda00441ba83290d9a1c32013c0491152013c10f802700ae024c37a4057809e09fc10f8273004e015c0558011016e202416a885680af013c10f80270df21bc434086f30a020282027c0491152013c02b80270092097404980c504ba024c24385450cd2214c01683c909e612cc4108c648127218440688590d52214c19480110766155439c404f80ae009c024825d1152024c24386cb0a8a0c1c12880af027a03dc02740af8092009c02b88a90126012412e84870a8a139c4548027015a02c439a8809014a127416940ad90ae20441ba80ad18d1024e0558011012620240b880be815702bc05d850101561cd405087368157029422380ab10a102960678501069e14541ba807b101202943ee40cf8bbe17a464285c90f6502ee42e885707660d42057c6a50d5a1a74662868481430dd42238c5d0451015e01380491152015c09e86f90dea1bc43708cc50d79015e024802704ba0a04667826d01ee015c05d80d4804f012403482730d66224c36382f90a3a0f6c12e80a1019e00b419783c906fa13c414a84b30c7e0b3405782e708ba01441c784ab004e00f41a940cf8d4a316440440c5802e00240ab815b05ce021c24481e08093030c02440a18d0231643704049818a09cc13c80490de20284060802116ca138c3218b5515c609244044049818a087c00f8681003e1bd437b86e10db2012437940c5818a033c13a80df148502fe05f8ada819f0314070880902e2038c06f80ce81c7099442b40e1887a20240b88adb01bf084435240cf95a615443bf874f15e22cec10289a88193032437040c5819e031206ac0bf15b605c437040cf803e033c68940c5818a007c067c2110d01031600f80c50dc22cf4064c2650df1031600f8b3d0206138c2b08b2b0cea2b6a060c0a100f502fe2a8877f0e9e2bec5a68205135502ee109848e8143215412c87dc8103049c04088f10316282204fc0a1013e04a409540b186ea2d04056c3550bd102ae662880a8143027c48281791221027e48a81291541024e10882130d69024612c807a804f073c0134081824e061c0c288fa80eb091c21182d8807308943ac87fb08921fb2014c25b1659009e5308a1b030228e200fc029003e004439d866d0cd620dc42f83750fc6))) (q (q (ReplayFast.packedGroup 6 0x2f441ad88a5008100e60558085009606f40e58a908033009400e80010056051c00780b1184a27c400c80850096303c00a80d302c2173c5484019805627c4000800f184a00740588019059e02b2013c001001e02c401380391a9a2b0a01cc15f037e15bc5c38461059d009e00780b1132e070c0de8b871a5a2b0a012c01d000200ac0a3800f0162033402d88ad00a6114c026401d84f2000600780b1000200e419d8161005600b4013847b0a8214ec6968147003a2a8445e8ac3117e06040c5854f1502241401282d6804f003c058804505be051c0158001008a017c007802d003a02c45db86a10fd222b40b4802707ee17b403a84910432245456d8183168d017e016800f0796017c5db83991189017e00784ad016101160008147001e02c40ec888509a100e605f8000803b0024612845300b605b404c86cf013d00060158147001e0074229805b0002006406c4001801e000400e8c250162023c032802b13e2065200ec001001e1f2c0058001001200ac00780b100be019400e88890102016c61a8335008a024c01c81610082144c53a409381262ac425b8b308127024c0d881bf1689024e56081b9153502060a38080808300e412a804080bf00040158147001e02c42b88053012e0eec068405380b600e4049804188561c2422486fc803b163c000c001028e0072012c00b001200ac0078053008a1d2419a807d07a9000600780b1008600ac6728017003216941ac8181000100660e888cf08a60aa417585b48003003c02180b106b2054400b8ce50056169404b817d0a26016c0828019018e2a0c12a80ef1386029c4d28a99046a0094212804100be0a0c549823109be036c27d833700010076321801c812b029404a4089801e0222053c197152900ae0538223001e00ac3e580428057088c007802b016101fe12d807e814f003c01a825e814b003c058818f05ae0d340178419033a2b2455f83391399025659289db06722c72046c72914b9006e13e800f003602c2044c4bf0161021e49f8933040624e2042c085034a0e52042cab703562552025c04b156e25540e18ac68097012c0658b6e809706fc025407b941e0694518404b837a266a01ec0a5044d00ee01d87b900960ce43e3403b834606bc312402d807a003c3e5827b001e02c401d802c80ef2c9c4be81a1160100b613d802d14d101c63da89d880db003c058833b04bd00f6016803d001e02c413c827b09a100f602a8279018200b600783e9001e02c413c8d2d05ae003c1ea81d11a5a09bc13c849703de00b413d80090186022c3fa84d702ee00f439f80f7057a21a201ec00f132202c2016c00f092e00f4017802d02a62edc13d853f026d00b600783e900da00f4016800f130e08b424b80b1067602341378069019221fa01ec00f092e14fc2a0853b065e0d1c14f803d0526118422d80710a4a2fac13c863280e3003c24b85410a7e14ec14f829308c201c4036c00f016209e416b402d80da003c05884970a7e11b4129802d002201dc405831f0e4a01e41d7811116a215e42ba85ab0b860b8c1f1828b06da18a203bc00f092e14fc016807701ca0d1a03bc00f092e14fc0368987045a1504016807100ee0c7c058807904a6047203bc27b001e02c419d826f00d2004442e84bd049901c60a9864880db200c376800f092e09ec00780b1067614fc06182531062004439780f303de20e4282826717f603f41278a6c809723244b24047890e02c200dca31141e069c4a1401783c2117c0584009801209e4023800f01620cec0ad815705ae0f0440a804b002e2a8457d823b035207ac5a7401782b6055c5bb80c302ae006c00b87af033a14ec17488bd117e197c30483a90022045a025c15b02ae05745558b05033a2caa023c0bf0013003c05886370012011c025815b02b20cf2025c2570cd50026004804784e6003c058815b02ae21f2004c637008e0024454865e8013002400780b102b6055c589804b015900260ad815d006a180c00780b102ae002400b806d00e212140448657106601dc119894480e3003c058815b02ae02b2036c00f0162055c0ac81ad034a012c55c81fb14f9012e01a8603001e02c40ab8009002e1214044865706421c62023c637001e02c402382550c11011e0ad866300d219bc20684070962011c24f8b0e808f198c337840d02b2101c258849f16c607ec57040439a5a059c01980ba803b05cc02380d68033016c456803908a6169200ac015028e003c00c832f06fa1b7400e80430096333c31888868087003c058833b0702003c05889fb1422069450b401d80320df400a800f01620cec36e887c8033006401686d8802b003c0c8800b001e02c419d8019003a019c075815b001a1f2c5da8005002a019403687c1008616a401686d70d76098c302827315c9019e00783e8803b003c3e580b10676051c00e8055011e31f40684055801e221200ec00f01620cec3e5803500b6114c01c806680330aac3ee40138de6003c05886f50db21b841ba86c1088e311c10c81610bce163402a400b8c16029c03d83c90c7e19a4142801306ea0df4100834509ce03940058c6f003217145e086508017029c03d83c9050a080427380130766004431f800b0cd2187c30e83f10576186a00cc0130cd20dd400780b100f602541428601116e01c403c816f0c9d004e03d88a90cc1002e03d803500f6) (ReplayFast.packedGroup 6 0xdd437b80c9184d006e37c82450dc100660018544802f1c1c00c8209037606dc0d08b6f164601b40128b8b006200dc0e6801680331c1c104804f133606e44c6802500da00c402c81cd00f1005e5ae823d13e900561e1800d802a09ec007800d00ce0e2c13f801580ce0054007842900e2006400b800d0b2a003c2fb831504e6021a00ac00f002a007c00e800d0035007e00e800d01110076020800e8033116c0068017099e003c0448429005600d42fb4017801e00b4017800d000e1d9a00ac00d00a100460ee887c801b163c00780110bb6088c0ee800d10f90046008800f03ba00341464011801e0184031827304fe163c0bb807c801b005405f400b8096016c0564009835a266a002c06d001e002c0048041006200e403b800507f2066431d400980120f0c00780170166176c005800f00da0144036800f0016005c004837f001a072c01e400d816601b40138029001a01ac02e80b4801709d4005400d88c20662005c0090296005c05980090786003c03685db001600f400483ef002e02cc1e1800f00da176c005804500320eaa005c00907e600240a2801701660f0c00785db009a01b4006801900150036007806d0715002e00784cf008201540bf81bd034a258a004c00d001e01b4004804310f9002603680090046003426780210c861592004c00b002209b400e8023001a005c059806d0012007c14c8047004d007e00787dd003e01d200ec00f0082008a005c023001e0104036801d00162d9200ec0110031002e006806d001e00741878023099e002c0de8054803b00740d88a888017008c006800f002e01b4106800b099e01540d28b1880ab2a2455d820503fe269c3a78a7680470034008800f00da008c02a801900ee2d9402f81ad034a2ae202fca89037e2c5202ac00d001e01b40578023001a003c036827700ee0e7a011c00d0022003c03680bb00460066395871e801b003c036800d008a0154014827f00c9003600880170012017c00687550e961c2c3ac837501020064240835f0ea1017e007804108c209d41398cf9001e01b402f400d801e0034007804100e6042413f809e80e7005c00782170082163c036846500e6250a040c7550e161d2c3ad8cc50eb101ee59b809d12f101ce007801700e606f430289fa80cb0114026803c807701ec52a40118fba004436c40178d26088c007806d002e011402140178446003c036829b0446003c03680170052019401d407580fe1b7a00ec19f0039004e0088012808f01d402340278716009a014c08f0051017e02f8091036e08fa02fc091146a06f44ff404f92d6068c4cd4025809e14fc012404f809e001417e805f04f614ca03ec08d146101e64bf892d047a2672021c19b008501de0cd8d4c801f003c058403f833600fa03ac19b0f2501c60cd886680df066c655400d83360032031c19b09ad01860cd83d480bf066c216405b8336221202cc19b17a1014e0cd8060809f066c670404d83360fa2022c19b0f9501060cd8d2c8077066c6884039833605a2018c19b02cd00be0cd84968057066c24c402983d202c2013c1df016100960cd825e803b068c0d0819d16c226040ee8aac80170714432858f061d001e0078bd1176e1a841a580030162002c00280330a8a2ee4017800704fe0b241c381ab145226cc19c8a2e800f204c00388c3036a06844eb83391611002e0078166800f02840518624800709ec13c8007000209e4001827b001e02c4012800b11462284500801d095a1d0425f401d84f62284451800f01620cec00a81f1003a09c44d782f30a7e14e41c284d0804b003c058840904561e1425f400b84f209ec00780b106760094519823b047229044da853f0015009600780b1067609e4001827b0366047c13d800f0162002c29d8541003a12fc447888d0a95007613d800b0a76003c058801503e2196c2c7887305d9002e007804f0161001e00780b11a5a35343e58532800709e40078007002a09c413d80551a9a0a9c00480b10676000c1378d010456002c00e80250a7e0d341758026804b160457682ff0472009200ac00f005a00d40454003801209ec0078003007e09bc00a4027812a00ba003c279001e02c419d8027176e34b40b4816717a21a843e5834b07f6001c017822f00760adc03b8071103208f40d087b8804f09ec013800f0162074c256402784f60222012c17301061afa00ec0311916305403185168017002c03e401980160bda00ac00b0135000600086c1004a005400e802b0002051c00780b100220ecc12a8019004e0dd40148711101632d43c84029828e00040158025003a016400a8019001e02c412a80270ec60dd400885a100de17042e185c517fe15d42dd85110a2a139c261834701ca136c2b58c810e2d009e1d980110ec21e34389879505a601bc2628554804b007400085be803b030c00e80090056000400780b10ebe1b243c387550f121e2c23882570a0613ac1df80b9005217bc01785f50be60db41bb85ad0b761ddc1a7805b02da110c3bc8bf700f209043be401d800222a43b5401980d2098400780b104aa0b043b64001804a0074010800f000235340008019004a00740158147001e02c40138383057e0b0c1ad888501ba02b415182eb0682125c5af8014804f0064013802b001e010405840018032009c012801d000200ac0a3800f016200e400780b1176e)) (q (ReplayFast.packedGroup 3 0x4c02b401d800e003c026801b8006006c01d800e803709fc007800310f900661e185da8013002459181c312d500260d58008802f005c03d401380fe003a006c42700dd001637a80c30de21b8400083750d02001437982dd00261af2002c0010d021bd400680c30de20dd437080050dee0a9c03486bd06be1bb41378c2c800b1bd406186f10dc21c540024003800602fa006c0c30de21b8437a83750036007400686ed00021a041908d230b8a16ec36c883f0bd61bdc27380188037006c000868080371bcc06186f10dea0dd400d401d81861bc437a86e1001e1be466286bd003a121409e80f70589007637c86f50dc2) (q (ReplayFast.packedGroup 2 0xc00780151a71001600780190007000c008800f000a02bc02d8016800b0044005801d00120014003800a8013000c00780090066014c01089ad1626033401f800d07450026001800901fd00760058013808a003a005c0030022002c0074011803a0044002844c8023003c0268003001e00441c54005800a) (ReplayFast.packedGroup 1 0x800704fe000c007800505c9001e0038003001e013402d8048800f006c001c0070296000a003c013000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18364 : (runProg 6 (evenMask 217) (s18364,get4 s18364 0) p18364).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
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
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h29 h64 h76 h78 h84 h87 h92 h93 h96 h104 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u28 := (R u92 Z1413 92)
  have u91 := (R u96 (R u92 (R u76 Z1445 76) 92) 96)
  have u90 := (R u96 (R u92 (R u76 Z1451 76) 92) 96)
  have u124 := (R u96 (R u92 (R u76 Z1458 76) 92) 96)
  have u32 := (R u96 Z1625 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s18364 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5654 u29 29) u91 91) u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u23 Z1162 23),(R Z7296 u16 16),(R u23 Z1162 23),(R u23 Z1162 23)⟩,(R u113 Z2511 113),Z3885⟩,⟨⟨Z286,(R Z5869 u124 124),Z286,Z286⟩,⟨(R (R u96 Z1675 96) u128 128),(R (R Z7410 u64 64) u128 128),(R (R u96 Z1675 96) u128 128),(R (R u96 Z1675 96) u128 128)⟩,Z2772,(R (R (R Z4757 u29 29) u78 78) u93 93)⟩,⟨⟨(R u92 (R u76 Z599 76) 92),Z6781,(R u92 (R u76 Z599 76) 92),(R u92 (R u76 Z599 76) 92)⟩,⟨(R Z2043 u104 104),Z7584,(R Z2043 u104 104),(R Z2043 u104 104)⟩,(R u43 Z3005 43),(R Z5170 u78 78)⟩,⟨⟨Z996,Z7001,Z996,Z996⟩,⟨(R u107 (R u76 Z2275 76) 107),(R (R Z7831 u64 64) u128 128),(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,Z3462,(R (R Z5400 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5705 u91 91) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1243,(R Z7320 u16 16),Z1243,Z1243⟩,(R u113 Z2551 113),(R (R Z4262 u84 84) u90 90)⟩,⟨⟨Z333,(R Z6234 u16 16),Z333,Z333⟩,⟨Z1781,(R (R Z7433 u64 64) u128 128),Z1781,Z1781⟩,(R u23 Z2797 23),(R (R Z4851 u29 29) u93 93)⟩,⟨⟨(R Z694 u16 16),(R Z6885 u16 16),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z2064,Z7628,Z2064,Z2064⟩,(R u109 Z3139 109),(R Z5242 u90 90)⟩,⟨⟨Z1098,(R Z7056 u16 16),Z1098,Z1098⟩,(R u109 Z2324 109),Z3620,(R Z5437 u90 90)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z5735 u29 29) u93 93) u124 124),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1325,(R Z7341 u16 16),Z1325,Z1325⟩,Z2626,(R Z4452 u90 90)⟩,⟨⟨Z372,Z6352,Z372,Z372⟩,⟨Z1887,Z7479,Z1887,Z1887⟩,Z2846,(R (R (R (R Z5077 u29 29) u78 78) u84 84) u93 93)⟩,⟨⟨(R u96 Z811 96),(R Z6930 u16 16),(R u96 Z811 96),(R u96 Z811 96)⟩,⟨Z2201,(R (R Z7672 u64 64) u128 128),Z2201,Z2201⟩,Z3204,(R Z5295 u124 124)⟩,⟨⟨Z1114,Z7189,Z1114,Z1114⟩,(R u109 Z2356 109),Z3758,Z5477⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R (R Z5751 u29 29) u93 93) u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1572,(R (R Z7383 u16 16) u104 104),Z1572,Z1572⟩,(R u113 Z2714 113),(R (R Z4536 u29 29) u93 93)⟩,⟨⟨(R u65 Z446 65),(R (R Z6708 u64 64) u128 128),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1965,Z7536,Z1965,Z1965⟩,(R u113 Z2934 113),(R (R (R (R Z5127 u29 29) u78 78) u91 91) u93 93)⟩,⟨⟨Z894,Z6962,Z894,Z894⟩,⟨(R u107 Z2233 107),Z7772,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3263,(R (R (R Z5360 u84 84) u91 91) u124 124)⟩,⟨⟨Z1143,Z7234,Z1143,Z1143⟩,(R Z2456 u64 64),Z3859,(R (R (R (R Z5605 u29 29) u90 90) u93 93) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5658 u29 29) u91 91) u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1201,(R Z7302 u16 16),Z1201,Z1201⟩,(R u113 Z2515 113),(R (R (R Z4146 u29 29) u78 78) u93 93)⟩,⟨⟨Z296,Z5984,Z296,Z296⟩,⟨(R u113 (R u65 Z1723 65) 113),Z7415,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,Z2776,(R Z4790 u84 84)⟩,⟨⟨(R u92 (R u76 Z608 76) 92),Z6795,(R u92 (R u76 Z608 76) 92),(R u92 (R u76 Z608 76) 92)⟩,⟨Z2050,Z7598,Z2050,Z2050⟩,(R u107 Z3042 107),(R (R Z5187 u78 78) u124 124)⟩,⟨⟨Z1005,Z7005,Z1005,Z1005⟩,⟨(R u45 Z2301 45),(R (R Z7848 u64 64) u128 128),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3495,(R (R Z5409 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5721 u29 29) u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1275 u29 29),(R Z7325 u16 16),(R Z1275 u29 29),(R Z1275 u29 29)⟩,(R u113 Z2555 113),(R Z4320 u90 90)⟩,⟨⟨(R Z347 u87 87),(R Z6264 u16 16),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u107 Z1818 107),Z7442,(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2821,(R (R (R Z4856 u29 29) u93 93) u124 124)⟩,⟨⟨(R Z746 u16 16),Z6908,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z2069,Z7641,Z2069,Z2069⟩,Z3158,(R (R Z5255 u91 91) u124 124)⟩,⟨⟨Z1102,Z7110,Z1102,Z1102⟩,(R u109 Z2328 109),Z3672,(R Z5448 u91 91)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5739 u29 29) u93 93),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1371,(R Z7348 u16 16),Z1371,Z1371⟩,Z2647,(R Z4464 u90 90)⟩,⟨⟨Z382,Z6460,Z382,Z382⟩,⟨(R u109 Z1918 109),(R (R Z7488 u64 64) u128 128),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R Z2864 u64 64),(R (R Z5083 u78 78) u84 84)⟩,⟨⟨(R u76 Z821 76),Z6935,(R u76 Z821 76),(R u76 Z821 76)⟩,⟨Z2205,Z7683,Z2205,Z2205⟩,(R Z3208 u128 128),(R (R Z5324 u84 84) u124 124)⟩,⟨⟨Z1124,Z7198,Z1124,Z1124⟩,(R u109 Z2361 109),Z3762,(R Z5500 u124 124)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5792,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u23 Z1592 23),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u23 Z1592 23),(R u23 Z1592 23)⟩,(R u113 Z2726 113),(R (R (R Z4544 u29 29) u93 93) u124 124)⟩,⟨⟨Z478,Z6717,Z478,Z478⟩,⟨Z1979,(R (R Z7560 u64 64) u128 128),Z1979,Z1979⟩,Z2958,(R (R Z5136 u78 78) u91 91)⟩,⟨⟨(R (R Z931 u84 84) u90 90),Z6969,(R (R Z931 u84 84) u90 90),(R (R Z931 u84 84) u90 90)⟩,⟨(R u107 Z2240 107),(R (R (R Z7786 u64 64) u104 104) u128 128),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3357,(R (R (R Z5367 u29 29) u84 84) u93 93)⟩,⟨⟨Z1147,Z7246,Z1147,Z1147⟩,(R (R Z2460 u16 16) u64 64),Z3863,(R Z5619 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z5662 u29 29) u91 91) u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u23 Z1207 23),(R Z7307 u16 16),(R u23 Z1207 23),(R u23 Z1207 23)⟩,(R u113 Z2519 113),(R Z4176 u78 78)⟩,⟨⟨Z300,Z6044,Z300,Z300⟩,⟨Z1768,(R (R Z7422 u64 64) u128 128),Z1768,Z1768⟩,Z2781,(R (R Z4826 u90 90) u91 91)⟩,⟨⟨(R u45 Z622 45),(R (R Z6805 u64 64) u128 128),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z2054,Z7603,Z2054,Z2054⟩,(R (R Z3075 u28 28) u64 64),(R Z5204 u84 84)⟩,⟨⟨(R (R Z1089 u87 87) u93 93),(R (R Z7015 u64 64) u128 128),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,(R u45 Z2312 45),Z3547,(R Z5414 u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5727 u29 29) u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1305 u90 90) u93 93),(R (R (R Z7331 u16 16) u64 64) u128 128),(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,(R u49 Z2576 49),Z4336⟩,⟨⟨(R Z352 u87 87),Z6308,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1837,Z7456,Z1837,Z1837⟩,(R Z2835 u87 87),Z4878⟩,⟨⟨Z750,(R Z6918 u16 16),Z750,Z750⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7655,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R Z3182 u64 64),(R (R Z5261 u29 29) u93 93)⟩,⟨⟨Z1106,(R Z7174 u16 16),Z1106,Z1106⟩,(R u45 Z2332 45),Z3684,(R (R Z5456 u29 29) u93 93)⟩⟩,⟨⟨⟨Z164,(R (R Z5743 u29 29) u93 93),Z164,Z164⟩,⟨(R Z1385 u28 28),(R Z7366 u16 16),(R Z1385 u28 28),(R Z1385 u28 28)⟩,(R (R Z2678 u84 84) u124 124),(R Z4512 u91 91)⟩,⟨⟨Z400,(R (R Z6492 u64 64) u128 128),Z400,Z400⟩,⟨Z1939,Z7503,Z1939,Z1939⟩,Z2873,(R (R Z5090 u78 78) u91 91)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6941,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u43 Z2214 43),Z7697,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R Z3234 u64 64),(R (R Z5344 u84 84) u90 90)⟩,⟨⟨Z1129,Z7210,Z1129,Z1129⟩,(R u45 (R u43 Z2393 43) 45),Z3810,(R (R (R Z5595 u90 90) u91 91) u124 124)⟩⟩,⟨⟨⟨Z247,Z5818,Z247,Z247⟩,⟨(R u96 Z1653 96),Z7399,(R u96 Z1653 96),(R u96 Z1653 96)⟩,Z2749,(R (R Z4552 u29 29) u93 93)⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z6764 u16 16),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R Z1991 u104 104),Z7570,(R Z1991 u104 104),(R Z1991 u104 104)⟩,Z2978,(R (R (R Z5143 u29 29) u78 78) u93 93)⟩,⟨⟨(R u23 Z941 23),Z6975,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R u43 Z2245 43),(R (R Z7795 u64 64) u128 128),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3412,(R (R (R Z5371 u29 29) u84 84) u93 93)⟩,⟨⟨(R u23 Z1152 23),Z7267,(R u23 Z1152 23),(R u23 Z1152 23)⟩,(R (R Z2485 u104 104) u128 128),Z3875,(R Z5633 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5690 u91 91) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1214,(R Z7312 u16 16),Z1214,Z1214⟩,(R u49 Z2529 49),(R (R Z4212 u29 29) u93 93)⟩,⟨⟨(R u23 Z320 23),Z6124,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1775,Z7427,Z1775,Z1775⟩,Z2785,(R Z4836 u90 90)⟩,⟨⟨Z677,(R (R Z6855 u64 64) u128 128),Z677,Z677⟩,⟨Z2058,(R (R Z7611 u64 64) u128 128),Z2058,Z2058⟩,Z3105,(R Z5209 u90 90)⟩,⟨⟨(R (R Z1094 u87 87) u93 93),Z7032,(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,(R u109 Z2316 109),Z3574,(R (R (R Z5432 u29 29) u90 90) u93 93)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5731 u29 29) u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1315,(R (R Z7337 u16 16) u104 104),Z1315,Z1315⟩,(R u113 Z2605 113),(R (R (R Z4427 u29 29) u90 90) u93 93)⟩,⟨⟨Z359,Z6342,Z359,Z359⟩,⟨Z1883,Z7464,Z1883,Z1883⟩,(R Z2839 u87 87),(R Z5058 u78 78)⟩,⟨⟨Z775,(R Z6924 u16 16),Z775,Z775⟩,⟨Z2175,Z7663,Z2175,Z2175⟩,Z3191,(R (R (R Z5265 u29 29) u93 93) u124 124)⟩,⟨⟨Z1110,(R Z7179 u16 16),Z1110,Z1110⟩,(R u45 Z2336 45),Z3715,(R (R Z5460 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R (R Z5747 u29 29) u93 93) u124 124),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1538,(R Z7373 u16 16),Z1538,Z1538⟩,(R u49 Z2693 49),(R (R Z4526 u29 29) u93 93)⟩,⟨⟨(R Z405 u104 104),Z6620,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨Z1956,Z7510,Z1956,Z1956⟩,(R (R Z2892 u104 104) u128 128),(R (R (R (R Z5116 u29 29) u78 78) u90 90) u93 93)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6950,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u43 Z2224 43),(R (R Z7711 u64 64) u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R Z3258 u128 128),(R (R (R Z5349 u84 84) u90 90) u124 124)⟩,⟨⟨Z1138,Z7223,Z1138,Z1138⟩,(R u109 (R u107 Z2419 107) 109),Z3830,(R (R (R Z5601 u29 29) u90 90) u93 93)⟩⟩,⟨⟨⟨Z267,Z5843,Z267,Z267⟩,⟨(R u96 (R u92 Z1662 92) 96),(R Z7405 u104 104),(R u96 (R u92 Z1662 92) 96),(R u96 (R u92 Z1662 92) 96)⟩,Z2764,Z4688⟩,⟨⟨(R u107 (R u76 Z547 76) 107),(R (R Z6773 u16 16) u104 104),(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨(R Z1995 u104 104),Z7576,(R Z1995 u104 104),(R Z1995 u104 104)⟩,(R (R Z2995 u90 90) u124 124),(R (R (R Z5147 u29 29) u78 78) u93 93)⟩,⟨⟨Z990,(R (R Z6981 u64 64) u128 128),Z990,Z990⟩,⟨(R u107 Z2269 107),(R (R Z7816 u64 64) u128 128),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3455,(R Z5392 u84 84)⟩,⟨⟨(R u23 Z1158 23),(R (R Z7292 u64 64) u128 128),(R u23 Z1158 23),(R u23 Z1158 23)⟩,(R u113 Z2507 113),Z3881,(R Z5646 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5655 u29 29) u91 91) u93 93),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u23 Z1163 23),(R Z7298 u16 16),(R u23 Z1163 23),(R u23 Z1163 23)⟩,(R u113 Z2512 113),(R (R Z4006 u29 29) u93 93)⟩,⟨⟨Z289,(R Z5872 u124 124),Z289,Z289⟩,⟨(R u49 (R u1 Z1688 1) 49),Z7411,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2773,(R Z4764 u78 78)⟩,⟨⟨(R u92 (R u76 Z603 76) 92),Z6788,(R u92 (R u76 Z603 76) 92),(R u92 (R u76 Z603 76) 92)⟩,⟨(R Z2044 u104 104),Z7586,(R Z2044 u104 104),(R Z2044 u104 104)⟩,(R u43 Z3009 43),(R (R Z5175 u78 78) u124 124)⟩,⟨⟨Z999,Z7002,Z999,Z999⟩,⟨(R u107 (R u76 Z2277 76) 107),(R (R (R Z7836 u64 64) u104 104) u128 128),(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,Z3465,(R Z5402 u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5718 u29 29) u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u96 Z1247 96),(R Z7321 u16 16),(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u113 Z2552 113),(R (R (R Z4270 u29 29) u84 84) u93 93)⟩,⟨⟨Z335,(R Z6236 u16 16),Z335,Z335⟩,⟨Z1782,Z7435,Z1782,Z1782⟩,(R u23 Z2807 23),(R (R Z4853 u29 29) u93 93)⟩,⟨⟨(R Z695 u16 16),(R Z6901 u16 16),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z2065,(R (R Z7629 u64 64) u128 128),Z2065,Z2065⟩,(R u109 Z3143 109),(R (R Z5244 u90 90) u124 124)⟩,⟨⟨Z1099,(R Z7065 u16 16),Z1099,Z1099⟩,(R u109 Z2325 109),Z3641,(R Z5438 u90 90)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5736 u29 29) u93 93),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1326,(R (R (R Z7342 u16 16) u64 64) u128 128),Z1326,Z1326⟩,Z2628,(R Z4454 u90 90)⟩,⟨⟨(R Z377 u16 16),Z6356,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R Z1888 u104 104),(R (R Z7482 u64 64) u128 128),(R Z1888 u104 104),(R Z1888 u104 104)⟩,Z2847,(R (R Z5079 u78 78) u84 84)⟩,⟨⟨Z812,(R (R (R Z6931 u16 16) u64 64) u128 128),Z812,Z812⟩,⟨Z2202,(R (R (R Z7677 u64 64) u104 104) u128 128),Z2202,Z2202⟩,(R Z3205 u128 128),(R Z5304 u124 124)⟩,⟨⟨Z1115,Z7190,Z1115,Z1115⟩,(R u109 Z2357 109),Z3759,(R Z5478 u124 124)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z5752 u29 29) u93 93),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u23 Z1589 23),(R (R Z7386 u16 16) u104 104),(R u23 Z1589 23),(R u23 Z1589 23)⟩,(R u113 Z2718 113),(R (R Z4538 u29 29) u93 93)⟩,⟨⟨Z455,(R (R Z6710 u64 64) u128 128),Z455,Z455⟩,⟨Z1966,(R (R Z7538 u64 64) u128 128),Z1966,Z1966⟩,(R u113 Z2937 113),(R (R Z5130 u78 78) u91 91)⟩,⟨⟨Z906,Z6963,Z906,Z906⟩,⟨(R u107 Z2235 107),Z7773,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3317,(R (R Z5362 u84 84) u91 91)⟩,⟨⟨Z1144,(R (R Z7237 u64 64) u128 128),Z1144,Z1144⟩,(R Z2457 u16 16),Z3860,(R (R (R Z5606 u29 29) u90 90) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5659 u29 29) u91 91) u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u23 Z1202 23),(R Z7303 u16 16),(R u23 Z1202 23),(R u23 Z1202 23)⟩,(R u113 Z2516 113),(R (R (R Z4148 u29 29) u78 78) u93 93)⟩,⟨⟨(R Z297 u78 78),Z6012,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1731,Z7418,Z1731,Z1731⟩,Z2777,(R Z4795 u84 84)⟩,⟨⟨(R u92 (R u76 Z611 76) 92),(R Z6800 u104 104),(R u92 (R u76 Z611 76) 92),(R u92 (R u76 Z611 76) 92)⟩,⟨Z2051,Z7600,Z2051,Z2051⟩,(R (R Z3047 u91 91) u124 124),(R (R Z5195 u84 84) u90 90)⟩,⟨⟨Z1008,Z7007,Z1008,Z1008⟩,⟨(R u45 Z2309 45),(R (R Z7851 u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3496,(R Z5410 u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5722 u29 29) u93 93) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R Z1301 u90 90) u91 91) u93 93),(R Z7327 u16 16),(R (R (R Z1301 u90 90) u91 91) u93 93),(R (R (R Z1301 u90 90) u91 91) u93 93)⟩,(R u113 Z2556 113),(R Z4322 u91 91)⟩,⟨⟨(R Z349 u87 87),Z6296,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u107 Z1819 107),(R (R Z7443 u64 64) u128 128),(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2827,(R (R Z4857 u29 29) u93 93)⟩,⟨⟨(R Z747 u16 16),Z6913,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7642 u64 64) u128 128),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R Z3179 u64 64),(R Z5256 u91 91)⟩,⟨⟨Z1103,(R (R Z7117 u64 64) u128 128),Z1103,Z1103⟩,Z2329,Z3675,(R Z5449 u91 91)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z5740 u29 29) u93 93) u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1381 u28 28),(R (R (R Z7352 u16 16) u64 64) u128 128),(R Z1381 u28 28),(R Z1381 u28 28)⟩,Z2648,(R (R (R Z4470 u29 29) u91 91) u93 93)⟩,⟨⟨Z384,Z6476,Z384,Z384⟩,⟨(R u109 Z1925 109),Z7489,(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R Z2865 u64 64),(R (R Z5084 u78 78) u84 84)⟩,⟨⟨(R u96 (R u76 Z822 76) 96),Z6937,(R u96 (R u76 Z822 76) 96),(R u96 (R u76 Z822 76) 96)⟩,⟨Z2206,(R (R Z7684 u64 64) u128 128),Z2206,Z2206⟩,Z3209,(R (R (R Z5340 u84 84) u90 90) u91 91)⟩,⟨⟨Z1125,Z7200,Z1125,Z1125⟩,(R u109 Z2363 109),Z3763,(R Z5503 u124 124)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5797,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u96 Z1608 96),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u96 Z1608 96),(R u96 Z1608 96)⟩,Z2731,(R (R Z4546 u29 29) u93 93)⟩,⟨⟨(R Z481 u12 12),Z6726,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1988,(R (R Z7566 u64 64) u128 128),Z1988,Z1988⟩,Z2959,(R (R (R Z5139 u29 29) u78 78) u93 93)⟩,⟨⟨(R Z932 u84 84),(R (R Z6970 u64 64) u128 128),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u107 Z2241 107),Z7787,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3392,(R (R (R Z5368 u29 29) u84 84) u93 93)⟩,⟨⟨(R u23 Z1149 23),(R (R Z7247 u64 64) u128 128),(R u23 Z1149 23),(R u23 Z1149 23)⟩,(R (R Z2482 u104 104) u128 128),Z3866,(R Z5621 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5682 u91 91),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u23 Z1208 23),(R Z7308 u16 16),(R u23 Z1208 23),(R u23 Z1208 23)⟩,(R u113 Z2521 113),(R Z4184 u78 78)⟩,⟨⟨(R u23 Z308 23),Z6068,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1771,Z7423,Z1771,Z1771⟩,Z2782,(R (R (R Z4827 u29 29) u90 90) u93 93)⟩,⟨⟨(R u109 Z657 109),Z6824,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z2055,(R (R Z7604 u64 64) u128 128),Z2055,Z2055⟩,(R Z3076 u28 28),(R (R Z5205 u84 84) u124 124)⟩,⟨⟨(R (R Z1090 u87 87) u93 93),(R (R Z7021 u64 64) u128 128),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,(R u109 Z2313 109),Z3553,(R (R Z5415 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5728 u29 29) u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1312,(R Z7332 u16 16),Z1312,Z1312⟩,(R u113 Z2602 113),(R Z4360 u124 124)⟩,⟨⟨Z353,Z6316,Z353,Z353⟩,⟨Z1853,Z7457,Z1853,Z1853⟩,(R Z2836 u87 87),(R Z4891 u124 124)⟩,⟨⟨Z772,(R Z6919 u16 16),Z772,Z772⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7656,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3183,(R (R Z5262 u29 29) u93 93)⟩,⟨⟨Z1107,(R Z7175 u16 16),Z1107,Z1107⟩,(R u45 Z2333 45),Z3686,(R (R Z5457 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u76 Z172 76),(R (R (R Z5744 u29 29) u93 93) u124 124),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1519,(R Z7368 u16 16),Z1519,Z1519⟩,(R (R Z2679 u84 84) u124 124),(R (R Z4518 u29 29) u93 93)⟩,⟨⟨(R Z401 u104 104),Z6588,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1943,Z7504,Z1943,Z1943⟩,(R Z2889 u104 104),(R (R (R Z5091 u29 29) u78 78) u93 93)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z6942,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u43 Z2221 43),Z7703,(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R Z3235 u64 64),(R (R Z5346 u84 84) u90 90)⟩,⟨⟨Z1130,Z7215,Z1130,Z1130⟩,(R u45 (R u43 Z2394 43) 45),Z3826,(R (R Z5597 u90 90) u91 91)⟩⟩,⟨⟨⟨Z261,Z5819,Z261,Z261⟩,⟨(R u96 (R u92 Z1656 92) 96),Z7400,(R u96 (R u92 Z1656 92) 96),(R u96 (R u92 Z1656 92) 96)⟩,Z2754,Z4632⟩,⟨⟨(R u43 Z531 43),(R Z6766 u16 16),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1992 u104 104),Z7571,(R Z1992 u104 104),(R Z1992 u104 104)⟩,Z2989,(R (R (R Z5144 u29 29) u78 78) u93 93)⟩,⟨⟨(R (R (R Z983 u84 84) u87 87) u91 91),Z6977,(R (R (R Z983 u84 84) u87 87) u91 91),(R (R (R Z983 u84 84) u87 87) u91 91)⟩,⟨(R u43 Z2247 43),(R (R Z7796 u64 64) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3451,(R (R (R Z5372 u29 29) u84 84) u93 93)⟩,⟨⟨(R u23 Z1153 23),(R (R Z7271 u64 64) u128 128),(R u23 Z1153 23),(R u23 Z1153 23)⟩,(R (R Z2486 u104 104) u128 128),Z3876,(R Z5639 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5699 u91 91) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1227 u32 32),(R (R Z7314 u16 16) u104 104),(R Z1227 u32 32),(R Z1227 u32 32)⟩,(R u49 Z2532 49),Z4220⟩,⟨⟨Z328,Z6160,Z328,Z328⟩,⟨Z1778,Z7429,Z1778,Z1778⟩,Z2786,(R Z4837 u90 90)⟩,⟨⟨Z688,(R (R Z6862 u64 64) u128 128),Z688,Z688⟩,⟨Z2060,Z7614,Z2060,Z2060⟩,(R u45 Z3108 45),(R (R Z5211 u29 29) u93 93)⟩,⟨⟨Z1095,(R (R Z7033 u64 64) u128 128),Z1095,Z1095⟩,(R u109 Z2317 109),Z3575,(R Z5434 u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5732 u29 29) u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1316,(R Z7338 u16 16),Z1316,Z1316⟩,(R u113 Z2614 113),(R (R (R Z4428 u29 29) u90 90) u93 93)⟩,⟨⟨Z365,Z6344,Z365,Z365⟩,⟨(R Z1884 u104 104),Z7465,(R Z1884 u104 104),(R Z1884 u104 104)⟩,Z2840,(R (R Z5060 u78 78) u90 90)⟩,⟨⟨(R u76 Z808 76),(R Z6925 u16 16),(R u76 Z808 76),(R u76 Z808 76)⟩,⟨Z2176,Z7664,Z2176,Z2176⟩,Z3193,(R (R Z5266 u29 29) u93 93)⟩,⟨⟨Z1111,(R Z7180 u16 16),Z1111,Z1111⟩,(R u45 Z2337 45),Z3733,(R (R (R Z5461 u29 29) u93 93) u124 124)⟩⟩,⟨⟨⟨(R u76 Z185 76),(R (R Z5748 u29 29) u93 93),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1539,(R Z7375 u16 16),Z1539,Z1539⟩,(R u113 Z2708 113),(R (R Z4528 u29 29) u93 93)⟩,⟨⟨Z406,(R (R Z6626 u64 64) u128 128),Z406,Z406⟩,⟨Z1959,(R (R Z7511 u64 64) u128 128),Z1959,Z1959⟩,Z2916,(R (R Z5119 u78 78) u90 90)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6954,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u107 Z2228 107),(R (R Z7726 u64 64) u128 128),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R Z3260 u128 128),(R (R Z5351 u84 84) u90 90)⟩,⟨⟨Z1139,(R (R Z7226 u64 64) u128 128),Z1139,Z1139⟩,(R u109 (R u107 Z2420 107) 109),Z3835,(R (R (R Z5602 u29 29) u90 90) u93 93)⟩⟩,⟨⟨⟨Z276,Z5845,Z276,Z276⟩,⟨(R u96 (R u92 Z1663 92) 96),Z7406,(R u96 (R u92 Z1663 92) 96),(R u96 (R u92 Z1663 92) 96)⟩,Z2768,(R Z4700 u124 124)⟩,⟨⟨(R u107 Z551 107),(R Z6774 u16 16),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z2017,(R (R Z7577 u64 64) u128 128),Z2017,Z2017⟩,(R (R Z2996 u90 90) u124 124),(R Z5161 u78 78)⟩,⟨⟨Z992,Z6983,Z992,Z992⟩,⟨(R u107 Z2270 107),(R (R (R Z7822 u64 64) u104 104) u128 128),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3456,(R (R Z5394 u84 84) u124 124)⟩,⟨⟨(R u23 Z1159 23),(R Z7293 u16 16),(R u23 Z1159 23),(R u23 Z1159 23)⟩,(R u113 Z2508 113),Z3882,(R (R Z5647 u90 90) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5656 u29 29) u91 91) u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u23 Z1164 23),(R Z7299 u16 16),(R u23 Z1164 23),(R u23 Z1164 23)⟩,(R u113 Z2513 113),(R (R Z4008 u29 29) u93 93)⟩,⟨⟨(R Z294 u78 78),Z5972,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z7412,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,Z2774,(R (R Z4773 u29 29) u93 93)⟩,⟨⟨(R u92 (R u76 Z605 76) 92),(R (R Z6792 u64 64) u128 128),(R u92 (R u76 Z605 76) 92),(R u92 (R u76 Z605 76) 92)⟩,⟨(R Z2046 u104 104),(R (R Z7587 u64 64) u128 128),(R Z2046 u104 104),(R Z2046 u104 104)⟩,(R u43 Z3018 43),(R (R Z5184 u78 78) u124 124)⟩,⟨⟨Z1001,(R Z7003 u104 104),Z1001,Z1001⟩,⟨(R u45 Z2299 45),(R (R (R Z7839 u64 64) u104 104) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3489,(R Z5404 u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5719 u29 29) u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1250 u84 84) u87 87),(R Z7323 u16 16),(R (R Z1250 u84 84) u87 87),(R (R Z1250 u84 84) u87 87)⟩,(R u113 Z2553 113),(R (R (R Z4272 u29 29) u84 84) u93 93)⟩,⟨⟨Z341,(R Z6244 u16 16),Z341,Z341⟩,⟨(R u43 Z1789 43),Z7436,(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2815,(R (R Z4854 u29 29) u93 93)⟩,⟨⟨Z696,Z6904,Z696,Z696⟩,⟨Z2066,(R (R Z7632 u64 64) u128 128),Z2066,Z2066⟩,(R u109 Z3145 109),(R (R (R Z5247 u29 29) u91 91) u93 93)⟩,⟨⟨Z1100,Z7070,Z1100,Z1100⟩,(R u109 Z2326 109),Z3652,(R (R Z5440 u90 90) u124 124)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5737 u29 29) u93 93),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1327,(R Z7344 u16 16),Z1327,Z1327⟩,Z2645,(R (R Z4458 u90 90) u124 124)⟩,⟨⟨(R Z378 u16 16),Z6404,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R Z1889 u104 104),Z7484,(R Z1889 u104 104),(R Z1889 u104 104)⟩,Z2850,(R (R Z5080 u78 78) u84 84)⟩,⟨⟨(R u96 Z813 96),Z6933,(R u96 Z813 96),(R u96 Z813 96)⟩,⟨Z2203,Z7678,Z2203,Z2203⟩,(R Z3206 u128 128),Z5305⟩,⟨⟨Z1122,Z7191,Z1122,Z1122⟩,(R u109 Z2358 109),Z3760,(R Z5485 u124 124)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5789,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u23 Z1590 23),(R (R (R (R Z7387 u16 16) u64 64) u104 104) u128 128),(R u23 Z1590 23),(R u23 Z1590 23)⟩,(R u113 Z2720 113),(R (R Z4540 u29 29) u93 93)⟩,⟨⟨Z459,(R (R Z6712 u64 64) u128 128),Z459,Z459⟩,⟨Z1967,(R (R Z7545 u64 64) u128 128),Z1967,Z1967⟩,Z2942,(R (R Z5131 u78 78) u91 91)⟩,⟨⟨Z928,Z6964,Z928,Z928⟩,⟨(R u107 Z2238 107),(R (R Z7775 u64 64) u128 128),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3337,(R (R (R Z5364 u29 29) u84 84) u93 93)⟩,⟨⟨Z1145,Z7239,Z1145,Z1145⟩,(R (R Z2458 u16 16) u64 64),Z3861,(R (R (R Z5607 u29 29) u90 90) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R (R Z5660 u29 29) u91 91) u93 93) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u23 Z1204 23),(R Z7305 u16 16),(R u23 Z1204 23),(R u23 Z1204 23)⟩,(R u113 Z2517 113),(R Z4160 u78 78)⟩,⟨⟨(R Z298 u78 78),(R Z6038 u16 16),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1742,Z7419,Z1742,Z1742⟩,Z2778,(R Z4800 u90 90)⟩,⟨⟨(R u76 Z613 76),Z6801,(R u76 Z613 76),(R u76 Z613 76)⟩,⟨Z2052,Z7601,Z2052,Z2052⟩,(R Z3073 u64 64),(R (R (R Z5197 u29 29) u84 84) u93 93)⟩,⟨⟨(R Z1011 u28 28),(R (R Z7008 u64 64) u128 128),(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨(R u45 Z2310 45),(R (R Z7852 u64 64) u128 128),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3512,(R (R Z5412 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5723 u29 29) u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R Z1302 u90 90) u91 91) u93 93),(R Z7328 u16 16),(R (R (R Z1302 u90 90) u91 91) u93 93),(R (R (R Z1302 u90 90) u91 91) u93 93)⟩,(R u113 Z2557 113),(R (R Z4326 u29 29) u93 93)⟩,⟨⟨(R Z350 u87 87),Z6304,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u107 Z1828 107),Z7453,(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2830,(R (R Z4858 u29 29) u93 93)⟩,⟨⟨(R Z748 u16 16),(R (R Z6916 u64 64) u128 128),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z7652,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R Z3180 u64 64),(R (R Z5259 u29 29) u93 93)⟩,⟨⟨Z1104,(R (R Z7144 u64 64) u128 128),Z1104,Z1104⟩,(R u45 Z2330 45),Z3677,(R (R Z5451 u91 91) u124 124)⟩⟩,⟨⟨⟨Z139,(R (R Z5741 u29 29) u93 93),Z139,Z139⟩,⟨(R Z1382 u28 28),(R Z7363 u16 16),(R Z1382 u28 28),(R Z1382 u28 28)⟩,Z2666,(R (R (R Z4472 u29 29) u91 91) u93 93)⟩,⟨⟨Z391,Z6480,Z391,Z391⟩,⟨(R u109 Z1930 109),Z7492,(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2867,(R (R (R Z5085 u78 78) u84 84) u124 124)⟩,⟨⟨(R u96 Z823 96),Z6938,(R u96 Z823 96),(R u96 Z823 96)⟩,⟨(R u43 Z2212 43),(R (R Z7686 u64 64) u128 128),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R Z3210 u128 128),(R (R (R (R Z5341 u29 29) u84 84) u90 90) u93 93)⟩,⟨⟨Z1126,(R (R Z7201 u64 64) u128 128),Z1126,Z1126⟩,(R Z2381 u78 78),Z3764,(R (R (R (R Z5587 u29 29) u90 90) u91 91) u93 93)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5798,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R (R Z1624 u87 87) u91 91) u93 93),(R (R (R Z7397 u16 16) u64 64) u128 128),(R (R (R Z1624 u87 87) u91 91) u93 93),(R (R (R Z1624 u87 87) u91 91) u93 93)⟩,Z2734,(R (R Z4548 u29 29) u93 93)⟩,⟨⟨(R u76 Z489 76),(R (R Z6730 u64 64) u128 128),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1989,Z7567,Z1989,Z1989⟩,Z2962,(R (R (R Z5140 u29 29) u78 78) u93 93)⟩,⟨⟨(R (R Z933 u84 84) u90 90),Z6973,(R (R Z933 u84 84) u90 90),(R (R Z933 u84 84) u90 90)⟩,⟨Z2242,(R (R Z7790 u64 64) u128 128),Z2242,Z2242⟩,Z3395,(R (R (R Z5369 u29 29) u84 84) u93 93)⟩,⟨⟨(R u23 Z1150 23),Z7263,(R u23 Z1150 23),(R u23 Z1150 23)⟩,(R Z2483 u104 104),Z3868,(R (R Z5622 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5684 u91 91) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u23 Z1211 23),(R Z7309 u16 16),(R u23 Z1211 23),(R u23 Z1211 23)⟩,(R u49 Z2523 49),(R Z4188 u78 78)⟩,⟨⟨Z309,Z6088,Z309,Z309⟩,⟨Z1772,Z7425,Z1772,Z1772⟩,Z2783,(R Z4833 u90 90)⟩,⟨⟨(R u109 Z659 109),(R (R Z6828 u64 64) u128 128),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z2056,Z7608,Z2056,Z2056⟩,(R (R Z3077 u28 28) u64 64),(R Z5206 u84 84)⟩,⟨⟨(R Z1091 u87 87),(R (R (R Z7026 u64 64) u104 104) u128 128),(R Z1091 u87 87),(R Z1091 u87 87)⟩,(R u109 Z2314 109),Z3570,(R (R Z5416 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5729 u29 29) u93 93) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1313,(R Z7334 u16 16),Z1313,Z1313⟩,(R u113 Z2603 113),(R (R (R Z4425 u29 29) u90 90) u93 93)⟩,⟨⟨Z354,Z6332,Z354,Z354⟩,⟨Z1858,Z7459,Z1858,Z1858⟩,(R Z2837 u87 87),Z4894⟩,⟨⟨Z773,(R Z6920 u16 16),Z773,Z773⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7658,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R Z3184 u64 64),(R (R Z5263 u29 29) u93 93)⟩,⟨⟨Z1108,(R Z7176 u16 16),Z1108,Z1108⟩,(R u45 Z2334 45),Z3708,(R (R Z5458 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u76 Z176 76),(R (R Z5745 u29 29) u93 93),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1536,(R (R (R Z7369 u16 16) u64 64) u128 128),Z1536,Z1536⟩,(R (R Z2680 u84 84) u124 124),(R (R Z4520 u29 29) u93 93)⟩,⟨⟨(R Z403 u104 104),(R (R Z6598 u64 64) u128 128),(R Z403 u104 104),(R Z403 u104 104)⟩,⟨Z1949,(R Z7506 u104 104),Z1949,Z1949⟩,(R (R Z2890 u104 104) u128 128),(R Z5101 u78 78)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z6945 u64 64) u128 128),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u43 Z2222 43),(R (R Z7704 u64 64) u128 128),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R Z3236 u64 64),(R (R Z5347 u84 84) u90 90)⟩,⟨⟨Z1131,Z7216,Z1131,Z1131⟩,(R u45 (R u43 Z2395 43) 45),Z3827,(R (R (R Z5599 u29 29) u90 90) u93 93)⟩⟩,⟨⟨⟨Z262,Z5828,Z262,Z262⟩,⟨(R u96 (R u92 Z1657 92) 96),Z7402,(R u96 (R u92 Z1657 92) 96),(R u96 (R u92 Z1657 92) 96)⟩,Z2757,Z4676⟩,⟨⟨(R u107 (R u76 Z542 76) 107),(R Z6767 u16 16),(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨(R Z1993 u104 104),Z7573,(R Z1993 u104 104),(R Z1993 u104 104)⟩,(R Z2993 u124 124),(R (R (R (R Z5145 u29 29) u78 78) u93 93) u124 124)⟩,⟨⟨(R (R (R Z984 u84 84) u87 87) u91 91),Z6978,(R (R (R Z984 u84 84) u87 87) u91 91),(R (R (R Z984 u84 84) u87 87) u91 91)⟩,⟨(R u43 Z2248 43),(R (R Z7811 u64 64) u128 128),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3452,(R Z5384 u84 84)⟩,⟨⟨(R u23 Z1154 23),(R (R Z7289 u64 64) u128 128),(R u23 Z1154 23),(R u23 Z1154 23)⟩,(R u49 Z2505 49),Z3878,(R Z5642 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5700 u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u96 Z1241 96),(R Z7317 u16 16),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u113 Z2549 113),Z4240⟩,⟨⟨Z330,Z6174,Z330,Z330⟩,⟨Z1779,Z7430,Z1779,Z1779⟩,Z2787,(R (R (R Z4838 u29 29) u91 91) u93 93)⟩,⟨⟨(R Z692 u16 16),(R (R Z6877 u64 64) u128 128),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z2061,(R (R Z7617 u64 64) u128 128),Z2061,Z2061⟩,(R u109 Z3134 109),(R (R Z5235 u90 90) u91 91)⟩,⟨⟨Z1096,(R (R Z7036 u64 64) u128 128),Z1096,Z1096⟩,(R u109 Z2320 109),Z3578,(R Z5435 u90 90)⟩⟩,⟨⟨⟨Z87,(R (R Z5733 u29 29) u93 93),Z87,Z87⟩,⟨Z1317,(R Z7339 u16 16),Z1317,Z1317⟩,(R u113 Z2616 113),(R Z4448 u90 90)⟩,⟨⟨Z366,(R (R Z6346 u64 64) u128 128),Z366,Z366⟩,⟨(R Z1885 u104 104),(R (R Z7467 u64 64) u128 128),(R Z1885 u104 104),(R Z1885 u104 104)⟩,Z2841,(R (R (R Z5062 u29 29) u78 78) u93 93)⟩,⟨⟨(R u96 (R u76 Z809 76) 96),(R Z6928 u16 16),(R u96 (R u76 Z809 76) 96),(R u96 (R u76 Z809 76) 96)⟩,⟨Z2178,(R (R Z7666 u64 64) u128 128),Z2178,Z2178⟩,Z3201,(R (R Z5267 u29 29) u93 93)⟩,⟨⟨Z1112,(R Z7186 u16 16),Z1112,Z1112⟩,(R u45 Z2338 45),Z3735,(R (R Z5462 u29 29) u93 93)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z5749 u29 29) u93 93),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u96 Z1560 96),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u113 Z2712 113),(R (R Z4532 u29 29) u93 93)⟩,⟨⟨(R u65 Z437 65),(R (R Z6628 u64 64) u128 128),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1962,Z7513,Z1962,Z1962⟩,(R u113 Z2924 113),(R (R Z5122 u78 78) u90 90)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6959,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u107 Z2229 107),(R (R Z7729 u64 64) u128 128),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R Z3261 u128 128),(R (R (R (R Z5352 u29 29) u84 84) u91 91) u93 93)⟩,⟨⟨Z1140,Z7227,Z1140,Z1140⟩,(R u109 (R u107 Z2421 107) 109),Z3854,(R (R (R Z5603 u29 29) u90 90) u93 93)⟩⟩,⟨⟨⟨Z277,(R Z5857 u124 124),Z277,Z277⟩,⟨(R u96 Z1665 96),Z7407,(R u96 Z1665 96),(R u96 Z1665 96)⟩,Z2769,Z4704⟩,⟨⟨(R u107 Z556 107),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z2018,Z7579,Z2018,Z2018⟩,(R (R Z2998 u90 90) u124 124),(R (R Z5162 u78 78) u124 124)⟩,⟨⟨Z993,Z6988,Z993,Z993⟩,⟨(R u107 (R u76 Z2272 76) 107),(R (R Z7826 u64 64) u128 128),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,Z3458,(R Z5398 u84 84)⟩,⟨⟨(R u23 Z1160 23),(R Z7294 u16 16),(R u23 Z1160 23),(R u23 Z1160 23)⟩,(R u113 Z2509 113),Z3883,(R Z5648 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5657 u29 29) u91 91) u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u23 Z1167 23),(R (R Z7301 u16 16) u104 104),(R u23 Z1167 23),(R u23 Z1167 23)⟩,(R u113 Z2514 113),(R (R Z4144 u78 78) u91 91)⟩,⟨⟨(R Z295 u78 78),Z5976,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z7414,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,Z2775,(R (R (R Z4788 u29 29) u84 84) u93 93)⟩,⟨⟨(R u92 (R u76 Z607 76) 92),Z6794,(R u92 (R u76 Z607 76) 92),(R u92 (R u76 Z607 76) 92)⟩,⟨(R Z2047 u104 104),Z7597,(R Z2047 u104 104),(R Z2047 u104 104)⟩,(R u107 Z3037 107),(R Z5185 u78 78)⟩,⟨⟨Z1002,Z7004,Z1002,Z1002⟩,⟨(R u45 Z2300 45),(R (R Z7845 u64 64) u128 128),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3491,(R Z5408 u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5720 u29 29) u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1254,(R Z7324 u16 16),Z1254,Z1254⟩,(R u113 Z2554 113),(R Z4318 u90 90)⟩,⟨⟨Z344,(R Z6248 u16 16),Z344,Z344⟩,⟨(R u107 Z1815 107),Z7440,(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2818,(R (R Z4855 u29 29) u93 93)⟩,⟨⟨(R Z697 u16 16),Z6905,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z2067,Z7639,Z2067,Z2067⟩,(R Z3153 u93 93),(R Z5253 u91 91)⟩,⟨⟨Z1101,Z7074,Z1101,Z1101⟩,(R u109 Z2327 109),Z3654,(R (R (R Z5443 u29 29) u91 91) u93 93)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5738 u29 29) u93 93),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1333 u28 28),(R Z7345 u16 16),(R Z1333 u28 28),(R Z1333 u28 28)⟩,Z2646,(R (R Z4460 u90 90) u124 124)⟩,⟨⟨Z380,Z6440,Z380,Z380⟩,⟨(R u45 Z1892 45),(R (R Z7485 u64 64) u128 128),(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2853,(R (R Z5081 u78 78) u84 84)⟩,⟨⟨(R u96 (R u76 Z820 76) 96),Z6934,(R u96 (R u76 Z820 76) 96),(R u96 (R u76 Z820 76) 96)⟩,⟨Z2204,(R (R Z7681 u64 64) u128 128),Z2204,Z2204⟩,(R Z3207 u128 128),(R (R (R Z5316 u29 29) u84 84) u93 93)⟩,⟨⟨Z1123,Z7193,Z1123,Z1123⟩,(R u109 Z2360 109),Z3761,(R Z5496 u124 124)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5791,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1591,(R (R (R Z7391 u16 16) u64 64) u128 128),Z1591,Z1591⟩,(R u113 Z2725 113),(R (R (R Z4542 u29 29) u93 93) u124 124)⟩,⟨⟨Z466,(R Z6715 u16 16),Z466,Z466⟩,⟨Z1969,(R Z7555 u104 104),Z1969,Z1969⟩,Z2946,(R (R Z5133 u78 78) u91 91)⟩,⟨⟨(R (R Z930 u84 84) u90 90),Z6967,(R (R Z930 u84 84) u90 90),(R (R Z930 u84 84) u90 90)⟩,⟨(R u107 Z2239 107),(R (R Z7781 u64 64) u128 128),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3353,(R (R (R Z5365 u29 29) u84 84) u93 93)⟩,⟨⟨Z1146,Z7243,Z1146,Z1146⟩,(R (R Z2459 u16 16) u64 64),Z3862,(R Z5617 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5661 u29 29) u91 91) u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u23 Z1205 23),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u23 Z1205 23),(R u23 Z1205 23)⟩,(R u113 Z2518 113),(R Z4172 u78 78)⟩,⟨⟨(R Z299 u78 78),(R Z6040 u16 16),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1754,Z7421,Z1754,Z1754⟩,Z2780,(R (R Z4802 u29 29) u93 93)⟩,⟨⟨Z618,Z6804,Z618,Z618⟩,⟨Z2053,Z7602,Z2053,Z2053⟩,(R (R Z3074 u28 28) u64 64),(R Z5203 u84 84)⟩,⟨⟨Z1042,Z7012,Z1042,Z1042⟩,(R u45 Z2311 45),Z3546,(R Z5413 u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5726 u29 29) u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1304 u90 90) u91 91),(R Z7330 u16 16),(R (R Z1304 u90 90) u91 91),(R (R Z1304 u90 90) u91 91)⟩,(R u113 Z2558 113),(R (R Z4328 u29 29) u93 93)⟩,⟨⟨(R Z351 u87 87),Z6306,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1833,(R Z7455 u104 104),Z1833,Z1833⟩,Z2834,(R Z4873 u124 124)⟩,⟨⟨(R Z749 u16 16),(R Z6917 u16 16),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7653,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R Z3181 u64 64),(R (R Z5260 u29 29) u93 93)⟩,⟨⟨Z1105,(R Z7173 u16 16),Z1105,Z1105⟩,(R u45 Z2331 45),Z3680,(R (R Z5455 u29 29) u93 93)⟩⟩,⟨⟨⟨Z141,(R (R Z5742 u29 29) u93 93),Z141,Z141⟩,⟨(R Z1383 u28 28),(R Z7365 u16 16),(R Z1383 u28 28),(R Z1383 u28 28)⟩,(R (R Z2676 u84 84) u124 124),(R Z4484 u91 91)⟩,⟨⟨Z393,Z6484,Z393,Z393⟩,⟨(R u109 Z1931 109),(R (R Z7500 u64 64) u128 128),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2870,(R (R Z5089 u78 78) u90 90)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z6940 u104 104),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u43 Z2213 43),(R (R Z7687 u64 64) u128 128),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R Z3232 u64 64),(R (R Z5343 u84 84) u90 90)⟩,⟨⟨Z1127,Z7204,Z1127,Z1127⟩,(R u45 (R u43 Z2383 43) 45),Z3765,(R (R Z5593 u90 90) u91 91)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5807,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u96 (R u92 Z1652 92) 96),Z7398,(R u96 (R u92 Z1652 92) 96),(R u96 (R u92 Z1652 92) 96)⟩,Z2748,(R (R Z4550 u29 29) u93 93)⟩,⟨⟨(R u76 Z500 76),(R Z6732 u16 16),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R Z1990 u104 104),Z7569,(R Z1990 u104 104),(R Z1990 u104 104)⟩,Z2965,(R (R (R Z5142 u29 29) u78 78) u93 93)⟩,⟨⟨(R Z934 u90 90),Z6974,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u43 Z2243 43),(R (R Z7793 u64 64) u128 128),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3399,(R (R (R (R Z5370 u29 29) u84 84) u93 93) u124 124)⟩,⟨⟨(R u23 Z1151 23),(R (R Z7264 u64 64) u128 128),(R u23 Z1151 23),(R u23 Z1151 23)⟩,(R Z2484 u128 128),Z3874,(R Z5627 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5688 u91 91),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1213,(R Z7311 u16 16),Z1213,Z1213⟩,(R u49 Z2525 49),(R (R Z4210 u29 29) u93 93)⟩,⟨⟨(R u23 Z310 23),Z6120,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1774,Z7426,Z1774,Z1774⟩,Z2784,(R (R Z4835 u90 90) u124 124)⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z6834,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z2057,Z7609,Z2057,Z2057⟩,(R (R Z3078 u28 28) u64 64),(R Z5207 u84 84)⟩,⟨⟨(R Z1093 u93 93),(R (R Z7030 u64 64) u128 128),(R Z1093 u93 93),(R Z1093 u93 93)⟩,(R u109 Z2315 109),Z3572,(R (R Z5431 u90 90) u91 91)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5730 u29 29) u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1314,(R Z7335 u16 16),Z1314,Z1314⟩,(R u113 Z2604 113),(R (R (R Z4426 u29 29) u90 90) u93 93)⟩,⟨⟨Z356,Z6336,Z356,Z356⟩,⟨Z1879,(R (R Z7460 u64 64) u128 128),Z1879,Z1879⟩,(R Z2838 u87 87),(R Z4901 u124 124)⟩,⟨⟨Z774,(R Z6923 u16 16),Z774,Z774⟩,⟨Z2155,(R (R Z7659 u64 64) u128 128),Z2155,Z2155⟩,Z3189,(R (R Z5264 u29 29) u93 93)⟩,⟨⟨Z1109,(R Z7177 u16 16),Z1109,Z1109⟩,(R u45 Z2335 45),Z3710,(R (R Z5459 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R Z5746 u29 29) u93 93),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1537,(R (R Z7371 u16 16) u104 104),Z1537,Z1537⟩,(R u49 Z2682 49),(R (R Z4522 u29 29) u93 93)⟩,⟨⟨(R Z404 u104 104),(R (R Z6600 u64 64) u128 128),(R Z404 u104 104),(R Z404 u104 104)⟩,⟨Z1955,Z7507,Z1955,Z1955⟩,(R (R Z2891 u104 104) u128 128),(R (R (R Z5115 u78 78) u90 90) u91 91)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6948,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u43 Z2223 43),Z7707,(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3237,(R (R Z5348 u84 84) u90 90)⟩,⟨⟨Z1134,Z7218,Z1134,Z1134⟩,(R u109 (R u107 Z2409 107) 109),Z3829,(R (R (R Z5600 u29 29) u90 90) u93 93)⟩⟩,⟨⟨⟨Z263,Z5830,Z263,Z263⟩,⟨(R u96 Z1659 96),Z7403,(R u96 Z1659 96),(R u96 Z1659 96)⟩,Z2762,(R Z4684 u124 124)⟩,⟨⟨(R u107 (R u76 Z545 76) 107),(R Z6771 u16 16),(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨Z1994,Z7574,Z1994,Z1994⟩,(R (R Z2994 u90 90) u124 124),(R (R (R Z5146 u29 29) u78 78) u93 93)⟩,⟨⟨(R (R Z985 u84 84) u87 87),Z6980,(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨(R u43 Z2250 43),(R (R Z7814 u64 64) u128 128),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3454,(R Z5385 u84 84)⟩,⟨⟨(R u23 Z1155 23),(R (R Z7291 u64 64) u128 128),(R u23 Z1155 23),(R u23 Z1155 23)⟩,(R u113 Z2506 113),Z3880,(R Z5645 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5701 u91 91),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u96 Z1242 96),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u113 Z2550 113),Z4252⟩,⟨⟨Z331,Z6176,Z331,Z331⟩,⟨Z1780,Z7432,Z1780,Z1780⟩,(R u23 Z2796 23),(R (R Z4846 u91 91) u124 124)⟩,⟨⟨(R Z693 u16 16),(R (R Z6883 u64 64) u128 128),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z2063,(R (R Z7626 u64 64) u128 128),Z2063,Z2063⟩,(R u109 Z3137 109),(R (R (R Z5236 u29 29) u90 90) u93 93)⟩,⟨⟨Z1097,(R Z7054 u16 16),Z1097,Z1097⟩,(R u109 Z2323 109),Z3613,(R Z5436 u90 90)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5734 u29 29) u93 93),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1324,(R Z7340 u16 16),Z1324,Z1324⟩,(R u113 Z2617 113),(R Z4450 u90 90)⟩,⟨⟨Z369,(R (R Z6348 u64 64) u128 128),Z369,Z369⟩,⟨(R Z1886 u104 104),(R (R Z7473 u64 64) u128 128),(R Z1886 u104 104),(R Z1886 u104 104)⟩,Z2844,(R (R (R Z5075 u78 78) u84 84) u90 90)⟩,⟨⟨(R u76 Z810 76),(R Z6929 u16 16),(R u76 Z810 76),(R u76 Z810 76)⟩,⟨Z2197,Z7669,Z2197,Z2197⟩,Z3202,(R Z5289 u124 124)⟩,⟨⟨Z1113,(R (R (R Z7187 u16 16) u64 64) u128 128),Z1113,Z1113⟩,(R u45 Z2339 45),Z3756,(R (R Z5463 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R (R Z5750 u29 29) u93 93) u124 124),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R (R Z1570 u78 78) u90 90) u93 93),(R (R (R Z7382 u16 16) u64 64) u128 128),(R (R (R Z1570 u78 78) u90 90) u93 93),(R (R (R Z1570 u78 78) u90 90) u93 93)⟩,(R u113 Z2713 113),(R (R Z4534 u29 29) u93 93)⟩,⟨⟨(R u65 Z440 65),(R (R Z6700 u64 64) u128 128),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1964,Z7517,Z1964,Z1964⟩,(R u113 Z2928 113),(R (R Z5125 u78 78) u90 90)⟩,⟨⟨Z883,Z6960,Z883,Z883⟩,⟨(R u107 Z2230 107),(R (R Z7732 u64 64) u128 128),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R Z3262 u128 128),(R (R Z5358 u84 84) u91 91)⟩,⟨⟨Z1142,Z7229,Z1142,Z1142⟩,Z2435,Z3858,(R (R (R Z5604 u29 29) u90 90) u93 93)⟩⟩,⟨⟨⟨Z285,Z5858,Z285,Z285⟩,⟨(R u96 (R u92 Z1668 92) 96),Z7409,(R u96 (R u92 Z1668 92) 96),(R u96 (R u92 Z1668 92) 96)⟩,Z2771,(R Z4724 u124 124)⟩,⟨⟨(R u92 (R u76 Z594 76) 92),Z6779,(R u92 (R u76 Z594 76) 92),(R u92 (R u76 Z594 76) 92)⟩,⟨Z2020,Z7583,Z2020,Z2020⟩,Z2999,(R (R Z5169 u78 78) u124 124)⟩,⟨⟨Z995,(R (R Z6991 u64 64) u128 128),Z995,Z995⟩,⟨(R u107 Z2273 107),(R (R Z7829 u64 64) u128 128),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3460,(R Z5399 u84 84)⟩,⟨⟨(R u23 Z1161 23),(R Z7295 u16 16),(R u23 Z1161 23),(R u23 Z1161 23)⟩,(R u113 Z2510 113),Z3884,(R Z5652 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18364 ok18364)
