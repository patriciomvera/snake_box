import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s37146 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211529) (lf 90117) (lf 90117)) (node (lf 88521357582479) (lf 16107724912) (lf 88521357582479) (lf 88521357582479)) (node (lf 12101532526851584983048) (lf 109962706092076) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 7852564517) (lf 10738581518) (lf 7852564517) (lf 7852564517))) (node (node (lf 110510650499207) (lf 3211577) (lf 110510650499207) (lf 110510650499207)) (node (lf 57727112224777) (lf 918813493921579024) (lf 57727112224777) (lf 57727112224777)) (node (lf 8707854107422429315212) (lf 138552156323916) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16846250155) (lf 855785095008075832) (lf 16846250155) (lf 16846250155))) (node (node (lf 43432789811215) (lf 3178857) (lf 43432789811215) (lf 43432789811215)) (node (lf 16040419471) (lf 9298077831044803428376) (lf 16040419471) (lf 16040419471)) (node (lf 974931) (lf 14161084424) (lf 974931) (lf 974931)) (node (lf 132507057856721) (lf 127554758180906) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 29139004465157) (lf 102265520603164) (lf 29139004465157) (lf 29139004465157)) (node (lf 1126004372998078618) (lf 1144026463994478620) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6241820749) (lf 87970057191432) (lf 6241820749) (lf 6241820749)) (lf 1777849))) (node (node (node (lf 1597587) (lf 3195157) (lf 1597587) (lf 1597587)) (node (lf 1008894837821472912) (lf 112155286855744) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 128107668971721) (lf 113261777895476) (lf 128107668971721) (lf 128107668971721)) (node (lf 7986864231) (lf 129751902421006) (lf 7986864231) (lf 7986864231))) (node (node (lf 7379454317793297612932) (lf 3547567) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 12416524425) (lf 1143997876691763224) (lf 12416524425) (lf 12416524425)) (node (lf 8781650092566125265038) (lf 139654889193596) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507057823949) (lf 134154378543220) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 13892706443) (lf 3539313) (lf 13892706443) (lf 13892706443)) (node (lf 837768498751226002) (lf 92363272028188) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 2023647) (lf 1826836) (lf 2023647) (lf 2023647)) (node (lf 16846315699) (lf 129754720993336) (lf 16846315699) (lf 16846315699))) (node (node (lf 10671546515) (lf 900827138461597726) (lf 10671546515) (lf 10671546515)) (node (lf 175926223028280) (lf 98966650126366) (lf 175926223028280) (lf 175926223028280)) (node (lf 778271) (lf 8707610875103090622472) (lf 778271) (lf 778271)) (lf 16846250171))) (node (node (node (lf 11074117765) (lf 3359007) (lf 11074117765) (lf 11074117765)) (node (lf 99517413531813) (lf 83572547584016) (lf 99517413531813) (lf 99517413531813)) (node (lf 15772262603) (lf 1144013269854847028) (lf 15772262603) (lf 15772262603)) (node (lf 13282160193960349040712) (lf 11006148628) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 11476885643) (lf 3391821) (lf 11476885643) (lf 11476885643)) (node (lf 15772115115) (lf 8264952076524132401176) (lf 15772115115) (lf 15772115115)) (node (lf 132505178579089) (lf 927853678659469376) (lf 132505178579089) (lf 132505178579089)) (node (lf 69826572574823) (lf 107763145932836) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 88520417992841) (lf 3539325) (lf 88520417992841) (lf 88520417992841)) (node (lf 101716973740197) (lf 98960341893148) (lf 101716973740197) (lf 101716973740197)) (node (lf 15101272265) (lf 1044957720103157796) (lf 15101272265) (lf 15101272265)) (node (lf 16443662517) (lf 15973613678) (lf 16443662517) (lf 16443662517))) (node (node (lf 119309428007049) (lf 12080021539) (lf 119309428007049) (lf 119309428007049)) (node (lf 97926681079912863791333380) (lf 9371783745845017919518) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8302034753247350751392) (lf 1098992667415445512) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 14093884496544902529118))) (node (node (node (lf 13356032135) (lf 3309863) (lf 13356032135) (lf 13356032135)) (node (lf 10847144904496058220550) (lf 6862999522521609830416) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 130305886871749) (lf 13422362688) (lf 130305886871749) (lf 130305886871749)) (node (lf 132506789159081) (lf 747687708834709540) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 112709673787531) (lf 3391835) (lf 112709673787531) (lf 112709673787531)) (node (lf 11611185293) (lf 7600896311467144855576) (lf 11611185293) (lf 11611185293)) (node (lf 64327135043605) (lf 1144052852273938496) (lf 64327135043605) (lf 64327135043605)) (node (lf 16040911055) (lf 104464745218086) (lf 16040911055) (lf 16040911055))) (node (node (lf 1204243) (lf 10201096216) (lf 1204243) (lf 1204243)) (node (lf 1405154423310975000) (lf 102258876825628) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1810587) (lf 1728720) (lf 1810587) (lf 1810587)) (lf 2023667)) (node (node (lf 12550627475) (lf 1335360) (lf 12550627475) (lf 12550627475)) (node (lf 8412670172895966150788) (lf 123156577386536) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892515) (lf 97865930522636) (lf 1892515) (lf 1892515)) (lf 2072801)))) (node (node (node (node (lf 1138821) (lf 3244301) (lf 1138821) (lf 1138821)) (node (lf 8191210140627843104918) (lf 17046683683) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 114912455614661) (lf 123156845821996) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638241477) (lf 90169483231246) (lf 15638241477) (lf 15638241477))) (node (node (lf 84122371432581) (lf 3506491) (lf 84122371432581) (lf 84122371432581)) (node (lf 11342766245) (lf 1134986279256588304) (lf 11342766245) (lf 11342766245)) (node (lf 12322920488879339946054) (lf 131955220676686) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 68727060930667) (lf 1098979474886524984) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 9961593097067841052682) (lf 3342697) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 1974445) (lf 9298167903037351002136) (lf 1974445) (lf 1974445)) (node (lf 581655) (lf 116009215295500) (lf 581655) (lf 581655)) (node (lf 16175177937) (lf 101167015591986) (lf 16175177937) (lf 16175177937))) (node (node (lf 83418980732527781374738436) (lf 123158389325852) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1564735) (lf 1080980466318344220) (lf 1564735) (lf 1564735)) (node (lf 6241755165) (lf 828750301493657608) (lf 6241755165) (lf 6241755165)) (lf 8523849851))) (node (node (node (lf 1409359877) (lf 3375385) (lf 1409359877) (lf 1409359877)) (node (lf 352291) (lf 1080976073842098252) (lf 352291) (lf 352291)) (node (lf 8560262142083443769540) (lf 138550545711156) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638257863) (lf 1044949472289554446) (lf 15638257863) (lf 15638257863))) (node (node (lf 1006739467) (lf 3260741) (lf 1006739467) (lf 1006739467)) (node (lf 8560118005452542083208) (lf 86871619387416) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 132505178595533) (lf 954865381221597242) (lf 132505178595533) (lf 132505178595533)) (node (lf 139104127590605) (lf 936839992964333604) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 13892837519) (lf 3342709) (lf 13892837519) (lf 13892837519)) (node (lf 1089973376418857106) (lf 954855485616750620) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 2023575) (lf 1310803) (lf 2023575) (lf 2023575)) (node (lf 68727329415221) (lf 107764890763326) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 31337759285257) (lf 1080971123556745246) (lf 31337759285257) (lf 31337759285257)) (node (lf 21475369016) (lf 102265185058846) (lf 21475369016) (lf 21475369016)) (node (lf 1826975) (lf 101164197019656) (lf 1826975) (lf 1826975)) (lf 1711436586065756268))) (node (node (node (lf 1105927) (lf 3490079) (lf 1105927) (lf 1105927)) (node (lf 99517413499013) (lf 756683904920027152) (lf 99517413499013) (lf 99517413499013)) (node (lf 8634004080183119200394) (lf 9371954894725486215220) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13282160193960348811304) (lf 828760191729549332) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 15944059559947) (lf 3408207) (lf 15944059559947) (lf 15944059559947)) (node (lf 59926403964965) (lf 10201071640) (lf 59926403964965) (lf 59926403964965)) (node (lf 132506252353681) (lf 1144026463994478656) (lf 132506252353681) (lf 132506252353681)) (node (lf 69826438291535) (lf 130852890460196) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 14026940559) (lf 3473791) (lf 14026940559) (lf 14026940559)) (node (lf 134152768102578) (lf 1008905279020367900) (lf 134152768102578) (lf 134152768102578)) (node (lf 14564270233) (lf 116012436733990) (lf 14564270233) (lf 14564270233)) (node (lf 16443547861) (lf 134155988795496) (lf 16443547861) (lf 16443547861))) (node (node (lf 972878684850667656) (lf 918833290969448500) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 125907840344261) (lf 8855392005370522796062) (lf 125907840344261) (lf 125907840344261)) (node (lf 942183) (lf 738667307118788620) (lf 942183) (lf 942183)) (lf 115457101795695841518534718))) (node (node (node (lf 40134925950983) (lf 3195179) (lf 40134925950983) (lf 40134925950983)) (node (lf 15503532199) (lf 9664200720) (lf 15503532199) (lf 15503532199)) (node (lf 114912724033677) (lf 15033172032) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315742795) (lf 1044925284241702948) (lf 7315742795) (lf 7315742795))) (node (node (lf 112711552835717) (lf 3408225) (lf 112711552835717) (lf 112711552835717)) (node (lf 1062944631225090188) (lf 918817891968090136) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 102762974726246480931749908) (lf 9372081008709192351820) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 62129856946281) (lf 129753513033766) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12013756563) (lf 837753098071392280) (lf 12013756563) (lf 12013756563)) (node (lf 12416524441) (lf 113254932676636) (lf 12416524441) (lf 12416524441)) (node (lf 1728715) (lf 15839420524) (lf 1728715) (lf 1728715)) (lf 17114783975)) (node (node (lf 10478164980977407000588) (lf 13826023502) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 5302181895) (lf 900812289283194920) (lf 5302181895) (lf 5302181895)) (node (lf 1990851) (lf 107761535320076) (lf 1990851) (lf 1990851)) (lf 3187075)))) (node (node (node (node (lf 1138823) (lf 3293455) (lf 1138823) (lf 1138823)) (node (lf 88521357598865) (lf 102265520652346) (lf 88521357598865) (lf 88521357598865)) (node (lf 114912455614601) (lf 8855392013067104190508) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906676901) (lf 93468018163726) (lf 15906676901) (lf 15906676901))) (node (node (lf 110512261111941) (lf 3309887) (lf 110512261111941) (lf 110512261111941)) (node (lf 101716168335497) (lf 9372080975723843518480) (lf 101716168335497) (lf 101716168335497)) (node (lf 100949364644899552838074382) (lf 131955623329876) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 68727060930605) (lf 15570567272) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 113809185431691) (lf 3285391) (lf 113809185431691) (lf 113809185431691)) (node (lf 11611218065) (lf 756691601501437980) (lf 11611218065) (lf 11611218065)) (node (lf 1827033) (lf 116012436520972) (lf 1827033) (lf 1827033)) (node (lf 1974481) (lf 13960101938) (lf 1974481) (lf 1974481))) (node (node (lf 1677910035) (lf 810737553727979550) (lf 1677910035) (lf 1677910035)) (node (lf 69823216705567) (lf 1144037459110920220) (lf 69823216705567) (lf 69823216705567)) (node (lf 16980386013) (lf 1071944681372106760) (lf 16980386013) (lf 16980386013)) (lf 17114833147))) (node (node (node (lf 2483134469) (lf 3490073) (lf 2483134469) (lf 2483134469)) (node (lf 1400995) (lf 1080980471888609364) (lf 1400995) (lf 1400995)) (node (lf 8560262142083443769480) (lf 9297996781644673400884) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15503777959) (lf 101165807632404) (lf 15503777959) (lf 15503777959))) (node (node (lf 2885804043) (lf 3424585) (lf 2885804043) (lf 2885804043)) (node (lf 10994736873683535806474) (lf 9297870665461944008728) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 114912858284177) (lf 1144016568389730362) (lf 114912858284177) (lf 114912858284177)) (node (lf 9298240007368016167116) (lf 6789203550022498926628) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1224988445433233416) (lf 3187075) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 64325255864371) (lf 11543085084) (lf 64325255864371) (lf 64325255864371)) (node (lf 5973385241) (lf 14161674400) (lf 5973385241) (lf 5973385241)) (node (lf 68727329169461) (lf 134153170223166) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10330573028832560988168) (lf 11275624488) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1614019) (lf 113260301500446) (lf 1614019) (lf 1614019)) (node (lf 1585320401457348696) (lf 13959757832) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 1711436585663037532))) (node (node (node (lf 9597689991) (lf 3227941) (lf 9597689991) (lf 9597689991)) (node (lf 6641602578041397330052) (lf 1134986279256293392) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 59928551661581) (lf 109963645616186) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638257833) (lf 1098979471933243412) (lf 15638257833) (lf 15638257833))) (node (node (lf 24740957921293) (lf 3391829) (lf 24740957921293) (lf 24740957921293)) (node (lf 1351139264859291684) (lf 116558433779736) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 8855446076609906933904) (lf 1144027563506122816) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16175194347) (lf 1062963872275464228) (lf 16175194347) (lf 16175194347))) (node (node (lf 10805715085) (lf 878285499884830736) (lf 10805715085) (lf 10805715085)) (node (lf 1515577) (lf 13422362652) (lf 1515577) (lf 1515577)) (node (lf 761883) (lf 14161428530) (lf 761883) (lf 761883)) (lf 139104664461493)) (node (node (lf 2080612379) (lf 1144013269854748707) (lf 2080612379) (lf 2080612379)) (node (lf 125907571875973) (lf 98967321215016) (lf 125907571875973) (lf 125907571875973)) (node (lf 1892581) (lf 114359947853836) (lf 1892581) (lf 1892581)) (lf 140204310388927))) (node (node (node (lf 40133852274697) (lf 3391789) (lf 40133852274697) (lf 40133852274697)) (node (lf 31338833174565) (lf 116557896908816) (lf 31338833174565) (lf 31338833174565)) (node (lf 130306960629957) (lf 116561655005256) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449960491) (lf 11141382182) (lf 7449960491) (lf 7449960491))) (node (node (lf 918828891648401546) (lf 3514795) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1958059) (lf 1080947480969347096) (lf 1958059) (lf 1958059)) (node (lf 1098999269854716114) (lf 9298239993616737894484) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 202317723713640) (lf 1062963872409681958) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 46730922074131) (lf 1080971123154092056) (lf 46730922074131) (lf 46730922074131)) (node (lf 11585104751532957909018) (lf 139646432968732) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1663131) (lf 116012436979780) (lf 1663131) (lf 1663131)) (lf 16577798329)) (node (node (lf 1302559) (lf 14228676692) (lf 1302559) (lf 1302559)) (node (lf 15503843527) (lf 7822320299542938452008) (lf 15503843527) (lf 15503843527)) (node (lf 1876069) (lf 130851279847436) (lf 1876069) (lf 1876069)) (lf 3260675)))) (node (node (node (node (lf 1204363) (lf 3457297) (lf 1204363) (lf 1204363)) (node (lf 88521290481808) (lf 1135014320964337722) (lf 88521290481808) (lf 88521290481808)) (node (lf 114912455598217) (lf 102266661453876) (lf 114912455598217) (lf 114912455598217)) (node (lf 9003074085041038983332) (lf 936849887092736014) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 110512261243017) (lf 3440961) (lf 110512261243017) (lf 110512261243017)) (node (lf 11342749833) (lf 918817891967795224) (lf 11342749833) (lf 11342749833)) (node (lf 131405532684431) (lf 138553498501216) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507057873069) (lf 114362363936836) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 113810124972175) (lf 3441009) (lf 113810124972175) (lf 113810124972175)) (node (lf 11289920812058490978322) (lf 1144001175226662940) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 1728711) (lf 14161281044) (lf 1728711) (lf 1728711)) (node (lf 7986896947) (lf 104465953177656) (lf 7986896947) (lf 7986896947))) (node (node (lf 2080563207) (lf 10603749406) (lf 2080563207) (lf 2080563207)) (node (lf 140200551866527) (lf 92369580261406) (lf 140200551866527) (lf 140200551866527)) (node (lf 1135030266232471756) (lf 8560027915313891016712) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 17114816755))) (node (node (node (lf 4630814725) (lf 3440925) (lf 4630814725) (lf 4630814725)) (node (lf 88253503491431971867082756) (lf 1135039060579942512) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7181295691) (lf 927840484519837748) (lf 7181295691) (lf 7181295691)) (node (lf 62129454243881) (lf 130852622024724) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 11476770955) (lf 3244363) (lf 11476770955) (lf 11476770955)) (node (lf 11611234443) (lf 94568200896536) (lf 11611234443) (lf 11611234443)) (node (lf 132505178579145) (lf 927851479636181056) (lf 132505178579145) (lf 132505178579145)) (node (lf 9298226494919463764140) (lf 936849888569131044) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 149534722326536) (lf 3416479) (lf 149534722326536) (lf 149534722326536)) (node (lf 31339638464533) (lf 1135001672419213340) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101272277) (lf 950360687451242532) (lf 15101272277) (lf 15101272277)) (node (lf 112434676543674628493180980) (lf 130855037943876) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 101715094462601) (lf 13087637548) (lf 101715094462601) (lf 101715094462601)) (node (lf 46734412161093) (lf 138549069316126) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101304993) (lf 134149546344456) (lf 15101304993) (lf 15101304993)) (lf 16980549869))) (node (node (node (lf 10134610055) (lf 3162407) (lf 10134610055) (lf 10134610055)) (node (lf 8412526040113556504708) (lf 92368640737296) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 100344827939107644646129676) (lf 123157785346106) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15638241449) (lf 15570108436) (lf 15638241449) (lf 15638241449))) (node (node (lf 80999653353768227677749252) (lf 3539285) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11611234445) (lf 139648178307096) (lf 11611234445) (lf 11611234445)) (node (lf 1728707) (lf 1144030862041055296) (lf 1728707) (lf 1728707)) (node (lf 16175194319) (lf 93469628776486) (lf 16175194319) (lf 16175194319))) (node (node (lf 114909770817673) (lf 13087408144) (lf 114909770817673) (lf 114909770817673)) (node (lf 35737953443865) (lf 15033171996) (lf 35737953443865) (lf 35737953443865)) (node (lf 104576584825608356753915930) (lf 1044951124375568440) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 2023543)) (node (node (lf 3959676955) (lf 12483584058) (lf 3959676955) (lf 3959676955)) (node (lf 8412670172896167502018) (lf 11274813480) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876131) (lf 936838891842076684) (lf 1876131) (lf 1876131)) (lf 17114833121))) (node (node (node (lf 79791760533807327459983364) (lf 3277107) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 57728185999399) (lf 139647641436176) (lf 57728185999399) (lf 57728185999399)) (node (lf 8707854109071898132676) (lf 139651399532616) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906726091) (lf 11409817642) (lf 15906726091) (lf 15906726091))) (node (node (lf 17043571204107) (lf 3228003) (lf 17043571204107) (lf 17043571204107)) (node (lf 1564815) (lf 9371846792941266337816) (lf 1564815) (lf 1564815)) (node (lf 729159) (lf 9372081028500401651824) (lf 729159) (lf 729159)) (node (lf 132507192074449) (lf 101166478721066) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 15944596496389) (lf 107212987154460) (lf 15944596496389) (lf 15944596496389)) (node (lf 102816351084699) (lf 954875276826345500) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510321749) (lf 76974940848136) (lf 6510321749) (lf 6510321749)) (lf 16443580601)) (node (node (lf 10551960982613777367054) (lf 15033983072) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 40136939708425) (lf 7822230229749414133804) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852630117) (lf 1071971069919608844) (lf 7852630117) (lf 7852630117)) (lf 3326211))))) (node (node (node (node (node (lf 90119) (lf 3227913) (lf 90119) (lf 90119)) (node (lf 105014166282391) (lf 16912449571) (lf 105014166282391) (lf 105014166282391)) (node (lf 99135754527523827993837576) (lf 112161729380396) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 6778560549) (lf 882793497424855054) (lf 6778560549) (lf 6778560549))) (node (node (lf 92919001325703) (lf 3277113) (lf 92919001325703) (lf 92919001325703)) (node (lf 57728185999369) (lf 927820693310537744) (lf 57728185999369) (lf 57728185999369)) (node (lf 8707854109071898083468) (lf 139651667968076) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15772246187) (lf 114361558630456) (lf 15772246187) (lf 15772246187))) (node (node (lf 43432789794823) (lf 3211625) (lf 43432789794823) (lf 43432789794823)) (node (lf 1071961176328683662) (lf 9298086838244058185752) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 679959) (lf 14966390792) (lf 679959) (lf 679959)) (node (lf 16175177961) (lf 129753781469226) (lf 16175177961) (lf 16175177961))) (node (node (lf 46731190509573) (lf 109964249595932) (lf 46731190509573) (lf 46731190509573)) (node (lf 1126004372998013082) (lf 954876376337989660) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 8389369941) (lf 9126969352) (lf 8389369941) (lf 8389369941)) (lf 15638143161))) (node (node (node (lf 7158066364012550996100) (lf 3227925) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 123156108083344) (lf 139648916504640) (lf 123156108083344) (lf 123156108083344)) (node (lf 119311039013001) (lf 116560312827956) (lf 119311039013001) (lf 119311039013001)) (node (lf 7449927719) (lf 130851414065166) (lf 7449927719) (lf 7449927719))) (node (node (lf 7379454317793767399558) (lf 3178821) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 15637881001) (lf 6198817661073102192664) (lf 15637881001) (lf 15637881001)) (node (lf 8781650092016033906830) (lf 900822184887844922) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507057823917) (lf 1062977066146562152) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10671480967) (lf 3178869) (lf 10671480967) (lf 10671480967)) (node (lf 1089973376486105250) (lf 900812289282998300) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 1826967) (lf 116011630624788) (lf 1826967) (lf 1826967)) (node (lf 9224480056519836713138) (lf 134152767569976) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10671546503) (lf 918841536971112478) (lf 10671546503) (lf 10671546503)) (node (lf 175926223028280) (lf 6862999530218191224862) (lf 175926223028280) (lf 175926223028280)) (node (lf 1843423) (lf 8781397851398063046664) (lf 1843423) (lf 1843423)) (lf 9372081034555501134010))) (node (node (node (lf 13221601413) (lf 3408159) (lf 13221601413) (lf 13221601413)) (node (lf 95119098552453) (lf 684626312492679184) (lf 95119098552453) (lf 95119098552453)) (node (lf 13758980235) (lf 9371846808334429126708) (lf 13758980235) (lf 13758980235)) (node (lf 13282160193960349040680) (lf 882795691481792532) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 13624500363) (lf 3457357) (lf 13624500363) (lf 13624500363)) (node (lf 8633913990596238000266) (lf 8855247886883911794712) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 132506252353737) (lf 1008918473160097856) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856897103) (lf 13959987236) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 9731956873) (lf 3359103) (lf 9731956873) (lf 9731956873)) (node (lf 134702322573477) (lf 900818886352863260) (lf 134702322573477) (lf 134702322573477)) (node (lf 1843417) (lf 950360687585460262) (lf 1843417) (lf 1843417)) (node (lf 16980549861) (lf 16376266868) (lf 16980549861) (lf 16980549861))) (node (node (lf 828750302635278472) (lf 12080930868) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 97926681115941660810297348) (lf 918821190502973470) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 843877) (lf 8781695088973470040072) (lf 843877) (lf 843877)) (lf 14093884496544902398014))) (node (node (node (lf 7305658333200028598407) (lf 3326247) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 10847144904496058220550) (lf 810727102059282448) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 112713566560397) (lf 13690830912) (lf 112713566560397) (lf 112713566560397)) (node (lf 15638012073) (lf 828752502127525924) (lf 15638012073) (lf 15638012073))) (node (node (lf 112711552835723) (lf 3490139) (lf 112711552835723) (lf 112711552835723)) (node (lf 15906218149) (lf 8855274908481676066840) (lf 15906218149) (lf 15906218149)) (node (lf 102762974726248130400632900) (lf 9371954905720602493000) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114718415) (lf 107763280150566) (lf 17114718415) (lf 17114718415))) (node (node (lf 1543675923) (lf 13087473688) (lf 1543675923) (lf 1543675923)) (node (lf 101716973658265) (lf 954865381221548060) (lf 101716973658265) (lf 101716973658265)) (node (lf 1827019) (lf 1827024) (lf 1827019) (lf 1827019)) (lf 2089207)) (node (node (lf 12550627467) (lf 1597504) (lf 12550627467) (lf 12550627467)) (node (lf 1630279) (lf 131952670539816) (lf 1630279) (lf 1630279)) (node (lf 1990891) (lf 101164465455116) (lf 1990891) (lf 1990891)) (lf 1974497)))) (node (node (node (node (lf 1204357) (lf 3293453) (lf 1204357) (lf 1204357)) (node (lf 8191210140627843104910) (lf 17046986878) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 128106595147973) (lf 131952938975276) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638241445) (lf 936838891976294414) (lf 15638241445) (lf 15638241445))) (node (node (lf 110510650499205) (lf 3522875) (lf 110510650499205) (lf 110510650499205)) (node (lf 12416524455) (lf 1143993478645547024) (lf 12416524455) (lf 12416524455)) (node (lf 12322848423038629232654) (lf 138552290541646) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 68727060930661) (lf 12751994942) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 9961593097067773902854) (lf 3178861) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1384593) (lf 9371954879332323426328) (lf 1384593) (lf 1384593)) (node (lf 974871) (lf 14161117196) (lf 974871) (lf 974871)) (node (lf 16175145169) (lf 9002839868166017318962) (lf 16175145169) (lf 16175145169))) (node (node (lf 83418980840614172431630340) (lf 131954482479132) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 35738356244511) (lf 1135023662652096540) (lf 35738356244511) (lf 35738356244511)) (node (lf 8389369885) (lf 10738532360) (lf 8389369885) (lf 8389369885)) (lf 8389615723))) (node (node (node (lf 2483101701) (lf 3408153) (lf 2483101701) (lf 2483101701)) (node (lf 417827) (lf 1135019269370642508) (lf 417827) (lf 417827)) (node (lf 7969930299079227113608) (lf 139650057355316) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638257831) (lf 1062963870799069198) (lf 15638257831) (lf 15638257831))) (node (node (lf 2885787659) (lf 3293509) (lf 2885787659) (lf 2885787659)) (node (lf 1400875) (lf 711652308303462424) (lf 1400875) (lf 1400875)) (node (lf 114912858316945) (lf 1008908577555349562) (lf 114912858316945) (lf 114912858316945)) (node (lf 139104127590573) (lf 8560036937906308562980) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7600770206283894702214) (lf 3252619) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1482805) (lf 1008898681950502940) (lf 1482805) (lf 1482805)) (node (lf 9076798002143725928598) (lf 1728672) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 64329148440629) (lf 13960200254) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 10330428896601853558792) (lf 1134996726899245086) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1597507) (lf 10603724830) (lf 1597507) (lf 1597507)) (node (lf 1843297) (lf 8560117987306438590472) (lf 1843297) (lf 1843297)) (lf 1711436586065756252))) (node (node (node (lf 1006706695) (lf 3522847) (lf 1006706695) (lf 1006706695)) (node (lf 125906229502117) (lf 9663905808) (lf 125906229502117) (lf 125906229502117)) (node (lf 1679437) (lf 9372026952319524274228) (lf 1679437) (lf 1679437)) (node (lf 13282160193960214593576) (lf 11945787412) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 24740152582155) (lf 3440975) (lf 24740152582155) (lf 24740152582155)) (node (lf 59926403964941) (lf 109961363914776) (lf 59926403964941) (lf 59926403964941)) (node (lf 8855446076609906966728) (lf 954876376337989696) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 13503521126143666995278) (lf 134151425392676) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 88520417976457) (lf 3506559) (lf 88520417976457) (lf 88520417976457)) (node (lf 1098979476296319140) (lf 1144013269854748700) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1777817) (lf 1044957720237375526) (lf 1777817) (lf 1777817)) (node (lf 16443547829) (lf 130857722298476) (lf 16443547829) (lf 16443547829))) (node (node (lf 7969822190145161576584) (lf 1008905283517022260) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 112713432342661) (lf 9371900839435329765406) (lf 112713432342661) (lf 112713432342661)) (node (lf 942187) (lf 9395404812) (lf 942187) (lf 942187)) (lf 17114816759))) (node (node (node (lf 13745036271621) (lf 3244331) (lf 13745036271621) (lf 13745036271621)) (node (lf 15503515783) (lf 109960827043856) (lf 15503515783) (lf 15503515783)) (node (lf 130306960662733) (lf 16107044928) (lf 130306960662733) (lf 130306960662733)) (node (lf 7315742763) (lf 1062939682751217700) (lf 7315742763) (lf 7315742763))) (node (node (lf 774698310208405636) (lf 3440993) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1400999) (lf 927825091357048856) (lf 1400999) (lf 1400999)) (node (lf 134704738771141) (lf 9372081009808703979598) (lf 134704738771141) (lf 134704738771141)) (node (lf 1657386792662171752) (lf 130853024677926) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 945853788618670227) (lf 918841536568459288) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 101716906541208) (lf 116553870213148) (lf 101716906541208) (lf 101716906541208)) (node (lf 2056403) (lf 15839518828) (lf 2056403) (lf 2056403)) (lf 2023669)) (node (node (lf 1279072873654468628) (lf 14227767331) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 13893181639) (lf 954855485616947240) (lf 13893181639) (lf 13893181639)) (node (lf 1990819) (lf 13959790604) (lf 1990819) (lf 1990819)) (lf 3195139)))) (node (node (node (node (lf 1204359) (lf 3375377) (lf 1204359) (lf 1204359)) (node (lf 123705863954585) (lf 918841538850160698) (lf 123705863954585) (lf 123705863954585)) (node (lf 128106595147913) (lf 9371900847131911159852) (lf 128106595147913) (lf 128106595147913)) (node (lf 16443547845) (lf 7010528438015769264142) (lf 16443547845) (lf 16443547845))) (node (node (lf 92919001391241) (lf 3350935) (lf 92919001391241) (lf 92919001391241)) (node (lf 128105521160359) (lf 756688302966538264) (lf 128105521160359) (lf 128105521160359)) (node (lf 114912858300615) (lf 138552693194836) (lf 114912858300615) (lf 114912858300615)) (node (lf 62129722466349) (lf 15839002732) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 87420906365063) (lf 3342703) (lf 87420906365063) (lf 87420906365063)) (node (lf 16174620817) (lf 10603446300) (lf 16174620817) (lf 16174620817)) (node (lf 1777863) (lf 1062965519932293132) (lf 1777863) (lf 1777863)) (node (lf 1990771) (lf 127555295051826) (lf 1990771) (lf 1990771))) (node (node (lf 2080579607) (lf 878300893987373086) (lf 2080579607) (lf 2080579607)) (node (lf 1432213954964701214) (lf 1135039055815114780) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 14832804045) (lf 90169080578056) (lf 14832804045) (lf 14832804045)) (lf 16980599027))) (node (node (node (lf 4630618117) (lf 3522841) (lf 4630618117) (lf 4630618117)) (node (lf 1466531) (lf 1144030866671910996) (lf 1466531) (lf 1466531)) (node (lf 8560262142083443753096) (lf 9371783757939645825076) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9076870068535266164902) (lf 1310740) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5033517067) (lf 3457353) (lf 5033517067) (lf 5033517067)) (node (lf 90068884532266470469812234) (lf 92369177608216) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 123709085573265) (lf 9371900854828492554298) (lf 123709085573265) (lf 123709085573265)) (node (lf 9298240007368016167084) (lf 97867541135396) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1224988445433233416) (lf 3219847) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 29140480991253) (lf 918828887084204060) (lf 29140480991253) (lf 29140480991253)) (node (lf 6510288969) (lf 14966980768) (lf 6510288969) (lf 6510288969)) (node (lf 64328208916533) (lf 13960249412) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 10330573028832560971784) (lf 13087604776) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1630403) (lf 116558836432926) (lf 1630403) (lf 1630403)) (node (lf 193520556818524) (lf 127552476479496) (lf 193520556818524) (lf 193520556818524)) (lf 16980599029))) (node (node (node (lf 10134560903) (lf 3260709) (lf 10134560903) (lf 10134560903)) (node (lf 8412526040113757855906) (lf 1143993478645252112) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12249124504285601153092) (lf 112162668904506) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 128108608430249) (lf 12751192084) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 42333143965709) (lf 3424597) (lf 42333143965709) (lf 42333143965709)) (node (lf 1351139264859291660) (lf 123155503644696) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 8855446076609772716176) (lf 1008922871206674496) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 132507192058063) (lf 1071971071530221604) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 114909770817677) (lf 9663963152) (lf 114909770817677) (lf 114909770817677)) (node (lf 35737953542185) (lf 13690830876) (lf 35737953542185) (lf 35737953542185)) (node (lf 1007691) (lf 14161477688) (lf 1007691) (lf 1007691)) (lf 139104664330421)) (node (node (lf 1946378259) (lf 1144013269854871604) (lf 1946378259) (lf 1946378259)) (node (lf 125908377247941) (lf 810740296198815784) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925349) (lf 1062937482385784844) (lf 1925349) (lf 1925349)) (lf 9408965512754617893054))) (node (node (node (lf 40134926016521) (lf 3457325) (lf 40134926016521) (lf 40134926016521)) (node (lf 22542605918217) (lf 123154966773776) (lf 22542605918217) (lf 22542605918217)) (node (lf 121509793800333) (lf 123158724870216) (lf 121509793800333) (lf 121509793800333)) (node (lf 7181262891) (lf 114360350670886) (lf 7181262891) (lf 7181262891))) (node (node (lf 918828891447050372) (lf 3539297) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1564839) (lf 1134990677303099416) (lf 1564839) (lf 1564839)) (node (lf 1098997070630109380) (lf 9372081013107238862932) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 202317723697256) (lf 1071971071664439334) (lf 202317723697256) (lf 202317723697256))) (node (node (lf 29139004465171) (lf 1134996726496591896) (lf 29139004465171) (lf 29139004465171)) (node (lf 11585104751532957843482) (lf 954873077803057180) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 2056347) (lf 127557510496360) (lf 2056347) (lf 2056347)) (lf 2007273)) (node (node (lf 10551960965571011592206) (lf 15033172003) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 13893165191) (lf 9298167911833444024360) (lf 13893165191) (lf 13893165191)) (node (lf 7315726437) (lf 134149814779916) (lf 7315726437) (lf 7315726437)) (lf 3285391)))) (node (node (node (node (lf 1335435) (lf 3490065) (lf 1335435) (lf 1335435)) (node (lf 1008894837821472912) (lf 1144021520219095098) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 128107668906181) (lf 12080119860) (lf 128107668906181) (lf 128107668906181)) (node (lf 1892455) (lf 107761669537806) (lf 1892455) (lf 1892455))) (node (node (lf 6198790635083801870468) (lf 3473729) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 15637749925) (lf 927825091356753944) (lf 15637749925) (lf 15637749925)) (node (lf 8781650092566125297862) (lf 139653010145376) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104127639757) (lf 1062957274937262148) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 13892722831) (lf 3457393) (lf 13892722831) (lf 13892722831)) (node (lf 102816485367955) (lf 810740295393411100) (lf 102816485367955) (lf 102816485367955)) (node (lf 2023635) (lf 14966587412) (lf 2023635) (lf 2023635)) (node (lf 16846332147) (lf 107764488110136) (lf 16846332147) (lf 16846332147))) (node (node (lf 10268893331) (lf 13087522846) (lf 10268893331) (lf 10268893331)) (node (lf 17114325151) (lf 756691603112132638) (lf 17114325151) (lf 17114325151)) (node (lf 794719) (lf 8781388844198808289288) (lf 794719) (lf 794719)) (lf 17114816747))) (node (node (node (lf 9463472261) (lf 3473693) (lf 9463472261) (lf 9463472261)) (node (lf 88255274414894044227608610) (lf 1144052854756982908) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 5302214667) (lf 1008905279020466228) (lf 5302214667) (lf 5302214667)) (node (lf 62129454227529) (lf 134151156957204) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 13624254603) (lf 3293515) (lf 13624254603) (lf 13624254603)) (node (lf 102815948431499) (lf 7527046284777389129752) (lf 102815948431499) (lf 102815948431499)) (node (lf 114912724066449) (lf 954873077803057216) (lf 114912724066449) (lf 114912724066449)) (node (lf 9298240007367613317292) (lf 8560118002699601379364) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 79724190736521) (lf 3441021) (lf 79724190736521) (lf 79724190736521)) (node (lf 64325255864357) (lf 1144008871808172060) (lf 64325255864357) (lf 64325255864357)) (node (lf 14564368585) (lf 14161313828) (lf 14564368585) (lf 14564368585)) (node (lf 13724936101521842143284) (lf 134153572876356) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 101715631349897) (lf 918841537910636588) (lf 101715631349897) (lf 101715631349897)) (node (lf 55531042054213) (lf 139648580960286) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101272273) (lf 936853185225015304) (lf 15101272273) (lf 15101272273)) (lf 16980484317))) (node (node (node (lf 11208351879) (lf 3211559) (lf 11208351879) (lf 11208351879)) (node (lf 1368103) (lf 756683906530738192) (lf 1368103) (lf 1368103)) (node (lf 114912724082885) (lf 131953878499386) (lf 114912724082885) (lf 114912724082885)) (node (lf 128108474212521) (lf 15838576660) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 81000833945388945089052676) (lf 3359063) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 15906218155) (lf 837753097870065688) (lf 15906218155) (lf 15906218155)) (node (lf 1990867) (lf 1080987063388209216) (lf 1990867) (lf 1990867)) (node (lf 17114718443) (lf 101166210285606) (lf 17114718443) (lf 17114718443))) (node (node (lf 14026940553) (lf 107212584484888) (lf 14026940553) (lf 14026940553)) (node (lf 11511056563710483300376) (lf 16107044892) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1810643) (lf 14161526846) (lf 1810643) (lf 1810643)) (lf 8523800691)) (node (node (lf 10671579283) (lf 12482797626) (lf 10671579283) (lf 10671579283)) (node (lf 7822338331541218279556) (lf 112161460944936) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925351) (lf 91268860657676) (lf 1925351) (lf 1925351)) (lf 2089201))) (node (node (node (lf 79791760605864921497911300) (lf 3309875) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57727112241161) (lf 837748699823554576) (lf 57727112241161) (lf 57727112241161)) (node (lf 8117504253868195217548) (lf 116561923440716) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906726059) (lf 1062942981286101034) (lf 15906726059) (lf 15906726059))) (node (node (lf 43431850270731) (lf 3260771) (lf 43431850270731) (lf 43431850270731)) (node (lf 1958079) (lf 7600977376260437671960) (lf 1958079) (lf 1958079)) (node (lf 974937) (lf 1004392885984198664) (lf 974937) (lf 974937)) (node (lf 16175194345) (lf 104465013653546) (lf 16175194345) (lf 16175194345))) (node (node (lf 29139004497941) (lf 107213926793244) (lf 29139004497941) (lf 29139004497941)) (node (lf 138001260109995) (lf 1008918473160097820) (lf 138001260109995) (lf 138001260109995)) (node (lf 6510321741) (lf 7231754255613330292744) (lf 6510321741) (lf 6510321741)) (lf 16443449529)) (node (node (lf 88521357615255) (lf 16107044899) (lf 88521357615255) (lf 88521357615255)) (node (lf 57729259970569) (lf 9371756731943835041836) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315693637) (lf 1098992667683880972) (lf 7315693637) (lf 7315693637)) (lf 3350935))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3293449) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 105014032031895) (lf 16912769148) (lf 105014032031895) (lf 105014032031895)) (node (lf 12101532535098123534344) (lf 113261241024556) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 15906709733) (lf 114359947870222) (lf 15906709733) (lf 15906709733))) (node (node (lf 110511187370119) (lf 3359035) (lf 110511187370119) (lf 110511187370119)) (node (lf 10920940896786378440712) (lf 1008885487811166224) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1695823) (lf 116562057658446) (lf 1695823) (lf 1695823)) (node (lf 9224444023324234301610) (lf 1044936279357980728) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9961376916589078724614) (lf 3228009) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1417385) (lf 8265096191712208519192) (lf 1417385) (lf 1417385)) (node (lf 778263) (lf 1044957718224109576) (lf 778263) (lf 778263)) (node (lf 16175177937) (lf 130853293113386) (lf 16175177937) (lf 16175177937))) (node (node (lf 46732801187861) (lf 116559171977244) (lf 46732801187861) (lf 46732801187861)) (node (lf 1126002723126591642) (lf 1008919572671741980) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6241820701) (lf 738678308946083848) (lf 6241820701) (lf 6241820701)) (lf 1108019664322756792))) (node (node (node (lf 1089541) (lf 3277077) (lf 1089541) (lf 1089541)) (node (lf 303139) (lf 139651063988288) (lf 303139) (lf 303139)) (node (lf 128107132035209) (lf 123157382692916) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040927463) (lf 134149948997646) (lf 16040927463) (lf 16040927463))) (node (node (lf 7379454317793767399556) (lf 3195205) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 15637749897) (lf 6346391613663047041048) (lf 15637749897) (lf 15637749897)) (node (lf 114912858317001) (lf 918836583665762362) (lf 114912858317001) (lf 114912858317001)) (node (lf 139104396091597) (lf 6272640672762163413028) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 113810124955783) (lf 3277173) (lf 113810124955783) (lf 113810124955783)) (node (lf 1089970077883973778) (lf 918826688060915740) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 2023623) (lf 116009483894820) (lf 2023623) (lf 2023623)) (node (lf 2007157) (lf 936853188446240824) (lf 2007157) (lf 2007157))) (node (node (lf 711652314142883974) (lf 954870333990141982) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 21475369022) (lf 810734798640676894) (lf 21475369022) (lf 21475369022)) (node (lf 1827023) (lf 93467615510536) (lf 1827023) (lf 1827023)) (lf 2072701))) (node (node (node (lf 13221798021) (lf 3440927) (lf 13221798021) (lf 13221798021)) (node (lf 125905692598437) (lf 7526956208386795044880) (lf 125905692598437) (lf 125905692598437)) (node (lf 15772278987) (lf 9371864822732938641460) (lf 15772278987) (lf 15772278987)) (node (lf 108807456308923179341512744) (lf 1098968476816801812) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 7453250302387237781643) (lf 3490125) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1417261) (lf 9297969744653746339864) (lf 1417261) (lf 1417261)) (node (lf 123709085524113) (lf 1080976068271767616) (lf 123709085524113) (lf 123709085524113)) (node (lf 69826572574799) (lf 127554355527716) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 114908697059465) (lf 3383707) (lf 114908697059465) (lf 114908697059465)) (node (lf 134702591025317) (lf 927840484519739420) (lf 134702591025317) (lf 134702591025317)) (node (lf 15101272217) (lf 14161330214) (lf 15101272217) (lf 15101272217)) (node (lf 16980549845) (lf 129757942218856) (lf 16980549845) (lf 16980549845))) (node (node (lf 972865490711134344) (lf 12080144436) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 97926681115943859833552900) (lf 954849988058808350) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 876645) (lf 9003056017858387312648) (lf 876645) (lf 876645)) (lf 14093884496544365527102))) (node (node (node (lf 1122313) (lf 3424553) (lf 1122313) (lf 1122313)) (node (lf 1324114368157466630) (lf 9371756716550672252944) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 121510062301381) (lf 13825065024) (lf 121510062301381) (lf 121510062301381)) (node (lf 8855486620552901755048) (lf 11007164452) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 112709673787525) (lf 3318163) (lf 112709673787525) (lf 112709673787525)) (node (lf 15906218125) (lf 9297996766251510611992) (lf 15906218125) (lf 15906218125)) (node (lf 102762089264516544363790356) (lf 9372081006510169096264) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9372026984762366017742) (lf 13960003622) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 3422724115) (lf 837753097467224088) (lf 3422724115) (lf 3422724115)) (node (lf 12416622761) (lf 109955995140124) (lf 12416622761) (lf 12416622761)) (node (lf 2056415) (lf 15570985064) (lf 2056415) (lf 2056415)) (lf 2023655)) (node (node (lf 837756402512576650) (lf 13423370312) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 5302198343) (lf 138549740404776) (lf 5302198343) (lf 5302198343)) (node (lf 1925315) (lf 936849886958518284) (lf 1925315) (lf 1925315)) (lf 139654890127584)))) (node (node (node (node (lf 1335429) (lf 3162383) (lf 1335429) (lf 1335429)) (node (lf 8191210140627843072142) (lf 17046683715) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 110514274869385) (lf 138550008840236) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443613413) (lf 91268994875406) (lf 16443613413) (lf 16443613413))) (node (node (lf 92919001325701) (lf 3162431) (lf 92919001325701) (lf 92919001325701)) (node (lf 11342766217) (lf 7600977371862391160848) (lf 11342766217) (lf 11342766217)) (node (lf 12322920488879339945998) (lf 139651802185806) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 62129722662957) (lf 13154648132) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 87420906365067) (lf 3309933) (lf 87420906365067) (lf 87420906365067)) (node (lf 1974441) (lf 9298239960631389061144) (lf 1974441) (lf 1974441)) (node (lf 103367511432038938879508502) (lf 14966423564) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1974505) (lf 104465550524466) (lf 1974505) (lf 1974505))) (node (node (lf 83418980840616371656237060) (lf 138551552344092) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 69823350956091) (lf 1144030862041055260) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101305045) (lf 1044923083607834632) (lf 15101305045) (lf 15101305045)) (lf 8389615675))) (node (node (node (lf 4630585349) (lf 3424537) (lf 4630585349) (lf 4630585349)) (node (lf 1351843) (lf 1144026468625399884) (lf 1351843) (lf 1351843)) (node (lf 8560226109437932765320) (lf 837768491032854580) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040911047) (lf 1071971070053826574) (lf 16040911047) (lf 16040911047))) (node (node (lf 5033271307) (lf 3342661) (lf 5033271307) (lf 5033271307)) (node (lf 10994520700901422022666) (lf 7526983234382605828120) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 123709085573321) (lf 1080966172667019322) (lf 123709085573321) (lf 123709085573321)) (node (lf 130307497500845) (lf 8781397866791225835556) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1187857) (lf 3277175) (lf 1187857) (lf 1187857)) (node (lf 31339638579237) (lf 1134999473395925020) (lf 31339638579237) (lf 31339638579237)) (node (lf 6510288981) (lf 1826976) (lf 6510288981) (lf 6510288981)) (node (lf 68727329300565) (lf 127556100358206) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 10330573011789929414664) (lf 1135014319085289502) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 565315) (lf 109961766567966) (lf 565315) (lf 565315)) (node (lf 1585320401457348696) (lf 104462731952136) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 1711436586065690716))) (node (node (node (lf 2617319431) (lf 3178789) (lf 2617319431) (lf 2617319431)) (node (lf 125905692565637) (lf 837748699420655632) (lf 125905692565637) (lf 125905692565637)) (node (lf 42336231399437) (lf 9372080995515052818484) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175145191) (lf 1098976173398310932) (lf 16175145191) (lf 16175145191))) (node (node (lf 24740957888523) (lf 3457359) (lf 24740957888523) (lf 24740957888523)) (node (lf 59926403915789) (lf 112160387203096) (lf 59926403915789) (lf 59926403915789)) (node (lf 8855378520966094717072) (lf 1008919572671742016) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 13503584176538450182222) (lf 8560145024297365651492) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 9731940489) (lf 3539327) (lf 9731940489) (lf 9731940489)) (node (lf 134152566751396) (lf 12482723868) (lf 134152566751396) (lf 134152566751396)) (node (lf 761931) (lf 14161362986) (lf 761931) (lf 761931)) (node (lf 16443416757) (lf 134156257230956) (lf 16443416757) (lf 16443416757))) (node (node (lf 972878685320454280) (lf 1008913530995081268) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 125908377215173) (lf 9371954882630858309662) (lf 125908377215173) (lf 125908377215173)) (node (lf 876611) (lf 882782497342128140) (lf 876611) (lf 876611)) (lf 17114816751))) (node (node (node (lf 22541129293829) (lf 3309867) (lf 22541129293829) (lf 22541129293829)) (node (lf 1035920284480454790) (lf 112159850332176) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 121510062301325) (lf 16912449600) (lf 121510062301325) (lf 121510062301325)) (node (lf 8255299691) (lf 1098968479770247204) (lf 8255299691) (lf 8255299691))) (node (node (lf 918813498284261508) (lf 3473761) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1564843) (lf 954846689523925016) (lf 1564843) (lf 1564843)) (node (lf 9003002018649834406084) (lf 9298167936022699835476) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1657386792662171752) (lf 134151559610406) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 15944596496403) (lf 954870333587488792) (lf 15944596496403) (lf 15944596496403)) (node (lf 1531963) (lf 123151745286172) (lf 1531963) (lf 1531963)) (node (lf 1728667) (lf 15973638254) (lf 1728667) (lf 1728667)) (lf 2023657)) (node (node (lf 1279072873654468620) (lf 14228414548) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 15503794375) (lf 1008898681950699560) (lf 15503794375) (lf 15503794375)) (node (lf 1597603) (lf 127552744914956) (lf 1597603) (lf 1597603)) (lf 3227907)))) (node (node (node (node (lf 1335431) (lf 3408145) (lf 1335431) (lf 1335431)) (node (lf 123705863954577) (lf 1008913531397734458) (lf 123705863954577) (lf 123705863954577)) (node (lf 119311039013061) (lf 8855446056262632734764) (lf 119311039013061) (lf 119311039013061)) (node (lf 16443547813) (lf 97866064740366) (lf 16443547813) (lf 16443547813))) (node (node (lf 110511187435657) (lf 3375425) (lf 110511187435657) (lf 110511187435657)) (node (lf 128104447402121) (lf 10200776728) (lf 128104447402121) (lf 128104447402121)) (node (lf 131405666967695) (lf 139652204838996) (lf 131405666967695) (lf 131405666967695)) (node (lf 68726792233005) (lf 15973220462) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 113809185431687) (lf 3375473) (lf 113809185431687) (lf 113809185431687)) (node (lf 131952939434128) (lf 86865713807388) (lf 131952939434128) (lf 131952939434128)) (node (lf 2023641) (lf 14161133582) (lf 2023641) (lf 2023641)) (node (lf 8255348851) (lf 129754318340146) (lf 8255348851) (lf 8255348851))) (node (node (lf 1677910023) (lf 10603487262) (lf 1677910023) (lf 1677910023)) (node (lf 12819325087) (lf 1144046255204073500) (lf 12819325087) (lf 12819325087)) (node (lf 16980353237) (lf 7010501413119470108680) (lf 16980353237) (lf 16980353237)) (lf 16980599019))) (node (node (node (lf 2483200005) (lf 3375389) (lf 2483200005) (lf 2483200005)) (node (lf 1351717) (lf 1135030264486920288) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 900818886352961588) (lf 1663051) (lf 1663051)) (node (lf 1908841) (lf 13959954452) (lf 1908841) (lf 1908841))) (node (node (lf 9597722763) (lf 3490121) (lf 9597722763) (lf 9597722763)) (node (lf 10994736881380117200906) (lf 756688304577249304) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 132505178595473) (lf 9371954898024021098554) (lf 132505178595473) (lf 132505178595473)) (node (lf 8855504637150434525356) (lf 9002812838871671652388) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 149534722342924) (lf 3375485) (lf 149534722342924) (lf 149534722342924)) (node (lf 64324987412517) (lf 927836086473162780) (lf 64324987412517) (lf 64324987412517)) (node (lf 6510288921) (lf 127557510103144) (lf 6510288921) (lf 6510288921)) (node (lf 13724936101522781798452) (lf 127556503011396) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 88520954929289) (lf 810742501865848876) (lf 88520954929289) (lf 88520954929289)) (node (lf 1663171) (lf 123155906297886) (lf 1663171) (lf 1663171)) (node (lf 193520556818520) (lf 129751499767816) (lf 193520556818520) (lf 193520556818520)) (lf 16980599021))) (node (node (node (lf 11208302727) (lf 3309861) (lf 11208302727) (lf 11208302727)) (node (lf 8412490009117514285188) (lf 86871082516496) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12249052438445024641036) (lf 113262180548666) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16175145189) (lf 13153894420) (lf 16175145189) (lf 16175145189))) (node (node (lf 42334217707533) (lf 3473749) (lf 42334217707533) (lf 42334217707533)) (node (lf 1351139264859242508) (lf 131951596797976) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 696403) (lf 1080980466318344256) (lf 696403) (lf 696403)) (node (lf 16175194343) (lf 8781695104366632828964) (lf 16175194343) (lf 16175194343))) (node (node (lf 14026940557) (lf 10939924496) (lf 14026940557) (lf 14026940557)) (node (lf 35737953542169) (lf 13825064988) (lf 35737953542169) (lf 35737953542169)) (node (lf 614427) (lf 14966784056) (lf 614427) (lf 614427)) (lf 134705544077493)) (node (node (lf 1946378251) (lf 1144021519816441908) (lf 1946378251) (lf 1946378251)) (node (lf 117111747289221) (lf 9371756729744811786280) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990885) (lf 90169349013516) (lf 1990885) (lf 1990885)) (lf 2089213))) (node (node (node (lf 40134926082057) (lf 3162419) (lf 40134926082057) (lf 40134926082057)) (node (lf 57727112241189) (lf 131951059927056) (lf 57727112241189) (lf 57727112241189)) (node (lf 130305886822541) (lf 131954818023496) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040960235) (lf 1044926383753330726) (lf 16040960235) (lf 16040960235))) (node (node (lf 918828891648401540) (lf 3162467) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1368207) (lf 1143997876692058136) (lf 1368207) (lf 1368207)) (node (lf 1098999269653364932) (lf 9298240000213807661152) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 132507192107217) (lf 8781695105466144456742) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 46731190509587) (lf 1135014318682636312) (lf 46731190509587) (lf 46731190509587)) (node (lf 11585104749883086422042) (lf 1008916274136809500) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 9224371956932425629850) (lf 129756331606099) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 2007257)) (node (node (lf 10551960982613777399830) (lf 15033720928) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8486430125394151096454) (lf 9372080988917983051816) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047258181) (lf 936853185493450764) (lf 7047258181) (lf 7047258181)) (lf 3293443)))) (node (node (node (node (lf 1597579) (lf 3522833) (lf 1597579) (lf 1597579)) (node (lf 123156108132504) (lf 112155286831139) (lf 123156108132504) (lf 123156108132504)) (node (lf 119310502109321) (lf 109963242962996) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449944167) (lf 13959806990) (lf 7449944167) (lf 7449944167))) (node (node (lf 7379382255801213173892) (lf 3506497) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 101716168319113) (lf 954846689523630104) (lf 101716168319113) (lf 101716168319113)) (node (lf 8191291231262545068174) (lf 138554572243056) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104127639725) (lf 127557308776552) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10671480971) (lf 3482023) (lf 10671480971) (lf 10671480971)) (node (lf 133603213615283) (lf 11274616860) (lf 133603213615283) (lf 133603213615283)) (node (lf 1728663) (lf 116009617113108) (lf 1728663) (lf 1728663)) (node (lf 16443662515) (lf 13960151096) (lf 16443662515) (lf 16443662515))) (node (node (lf 10671562903) (lf 878304192522305566) (lf 10671562903) (lf 10671562903)) (node (lf 139650796044446) (lf 94568603549726) (lf 139650796044446) (lf 139650796044446)) (node (lf 778319) (lf 91268592222216) (lf 778319) (lf 778319)) (lf 17114816699))) (node (node (node (lf 11074084997) (lf 3490077) (lf 11074084997) (lf 11074084997)) (node (lf 88255274378863047984037892) (lf 1144052856904466556) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 99740291179273090748661770) (lf 1080962874132135988) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129454227497) (lf 801730896981164052) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 10403045515) (lf 3342667) (lf 10403045515) (lf 10403045515)) (node (lf 129205167038635) (lf 7600833261072361553944) (lf 129205167038635) (lf 129205167038635)) (node (lf 132506252353741) (lf 1008916274136809536) (lf 132506252353741) (lf 132506252353741)) (node (lf 1957999) (lf 9002839860469435924516) (lf 1957999) (lf 1957999))) (node (node (lf 9731956877) (lf 3473789) (lf 9731956877) (lf 9731956877)) (node (lf 64325255864341) (lf 12080021532) (lf 64325255864341) (lf 64325255864341)) (node (lf 1777877) (lf 14966620196) (lf 1777877) (lf 1777877)) (node (lf 16980549875) (lf 15570960488) (lf 16980549875) (lf 16980549875))) (node (node (lf 119307817394313) (lf 1080971124496269356) (lf 119307817394313) (lf 119307817394313)) (node (lf 46734143692805) (lf 837756396404949022) (lf 46734143692805) (lf 46734143692805)) (node (lf 15101272225) (lf 8560145008904202862600) (lf 15101272225) (lf 15101272225)) (lf 1139548161054703836))) (node (node (node (lf 13355835527) (lf 3227943) (lf 13355835527) (lf 13355835527)) (node (lf 1324080283297005574) (lf 94567664025616) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 130306155323595) (lf 138550948364346) (lf 130306155323595) (lf 130306155323595)) (node (lf 16175145161) (lf 16375513108) (lf 16175145161) (lf 16175145161))) (node (node (lf 81000834017446539126980612) (lf 3424599) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 95119232770189) (lf 7379535382582227583000) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728659) (lf 1144037459110920256) (lf 1728659) (lf 1728659)) (node (lf 16040943823) (lf 936849888703348774) (lf 16040943823) (lf 16040943823))) (node (node (lf 14027071633) (lf 10200834072) (lf 14027071633) (lf 14027071633)) (node (lf 1405158271937314856) (lf 16912449564) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 1810635) (lf 14161576004) (lf 1810635) (lf 1810635)) (lf 8523800679)) (node (node (lf 10671579275) (lf 13087752250) (lf 10671579275) (lf 10671579275)) (node (lf 8412634141899923931268) (lf 113260972589096) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990887) (lf 936839991353720844) (lf 1990887) (lf 1990887)) (lf 2089185))) (node (node (node (lf 79791760605869319544422404) (lf 3326259) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 31338833158153) (lf 9297996761853464100880) (lf 31338833158153) (lf 31338833158153)) (node (lf 8707800064226900869260) (lf 123158993305676) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16846282987) (lf 11946688562) (lf 16846282987) (lf 16846282987))) (node (node (lf 17043571204103) (lf 3309923) (lf 17043571204103) (lf 17043571204103)) (node (lf 1958031) (lf 8265060162915189489688) (lf 1958031) (lf 1958031)) (node (lf 729111) (lf 950350789967396872) (lf 729111) (lf 729111)) (node (lf 1974511) (lf 107763548586026) (lf 1974511) (lf 1974511))) (node (node (lf 46731190542357) (lf 1335324) (lf 46731190542357) (lf 46731190542357)) (node (lf 855786745484361882) (lf 1080976068271767580) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 8389402717) (lf 78074452492296) (lf 8389402717) (lf 8389402717)) (lf 1908953)) (node (node (lf 88521357615247) (lf 16107462768) (lf 88521357615247) (lf 88521357615247)) (node (lf 12101532535098123534404) (lf 102266124582956) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 7315693605) (lf 87970459844622) (lf 7315693605) (lf 7315693605)) (lf 3547567))))) (node (node (node (node (node (lf 1106053) (lf 3178765) (lf 1106053) (lf 1106053)) (node (lf 8191075032088930599054) (lf 16913031292) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12101532535098123517960) (lf 116559775957036) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 16443580645) (lf 1098966279539032078) (lf 16443580645) (lf 16443580645))) (node (node (lf 110512261111943) (lf 3391803) (lf 110512261111943) (lf 110512261111943)) (node (lf 10920940896786378424328) (lf 1080943082922835984) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 61028197556295) (lf 123159127523406) (lf 61028197556295) (lf 61028197556295)) (node (lf 1941613) (lf 1062950677867495480) (lf 1941613) (lf 1941613))) (node (node (lf 9961593089371192508422) (lf 3309929) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1417361) (lf 8855446045267516456984) (lf 1417361) (lf 1417361)) (node (lf 974919) (lf 116007872135180) (lf 974919) (lf 974919)) (node (lf 1974509) (lf 134151828045866) (lf 1974509) (lf 1974509))) (node (node (lf 83417800140907063963435012) (lf 116561319460892) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9224227823600260169882) (lf 1008922871206674460) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8389369933) (lf 747685508200841224) (lf 8389369933) (lf 8389369933)) (lf 2056315))) (node (node (node (lf 872488965) (lf 3293461) (lf 872488965) (lf 872488965)) (node (lf 319523) (lf 1135017070347386952) (lf 319523) (lf 319523)) (node (lf 128107668906121) (lf 131953475846196) (lf 128107668906121) (lf 128107668906121)) (node (lf 16577798375) (lf 936853185627668494) (lf 16577798375) (lf 16577798375))) (node (node (lf 1138699) (lf 3227973) (lf 1138699) (lf 1138699)) (node (lf 128105521160329) (lf 6641539518842936737816) (lf 128105521160329) (lf 128105521160329)) (node (lf 123709085573325) (lf 927843783054721082) (lf 123709085573325) (lf 123709085573325)) (node (lf 132507057627309) (lf 91270471270436) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 13892706439) (lf 3309941) (lf 13892706439) (lf 13892706439)) (node (lf 8929061900174174208146) (lf 927833887449874460) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1630359) (lf 116009618112550) (lf 1630359) (lf 1630359)) (node (lf 68727329415253) (lf 1044949475108126776) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1253401) (lf 1008913529518686238) (lf 1253401) (lf 1253401)) (node (lf 175926223028280) (lf 7527082316872943042590) (lf 175926223028280) (lf 175926223028280)) (node (lf 2089183) (lf 97865662087176) (lf 2089183) (lf 2089183)) (lf 14020088513050675347548))) (node (node (node (lf 882795696314450053) (lf 3473695) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 99517145063557) (lf 711647907975233552) (lf 99517145063557) (lf 99517145063557)) (node (lf 13893197963) (lf 9298167918430513791028) (lf 13893197963) (lf 13893197963)) (node (lf 13282128667113555558440) (lf 11408850964) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1155085) (lf 3359055) (lf 1155085) (lf 1155085)) (node (lf 24741897609229) (lf 102264782405656) (lf 24741897609229) (lf 24741897609229)) (node (lf 132505178546321) (lf 1135019264605519936) (lf 132505178546321) (lf 132505178546321)) (node (lf 69826438324303) (lf 129753378816036) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10805715087) (lf 3408255) (lf 10805715087) (lf 10805715087)) (node (lf 101167217918116) (lf 954862082686615580) (lf 101167217918116) (lf 101167217918116)) (node (lf 1777865) (lf 14966636582) (lf 1777865) (lf 1777865)) (node (lf 16980549813) (lf 130857453863016) (lf 16980549813) (lf 16980549813))) (node (node (lf 972878685320454294) (lf 13087703092) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 117111747322053) (lf 1144001175226941470) (lf 117111747322053) (lf 117111747322053)) (node (lf 876647) (lf 78074720927756) (lf 876647) (lf 876647)) (lf 14093884494345342271550))) (node (node (node (lf 13745036271623) (lf 3162411) (lf 13745036271623) (lf 13745036271623)) (node (lf 11342766215) (lf 102264245534736) (lf 11342766215) (lf 11342766215)) (node (lf 130306155323589) (lf 14227767360) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449976939) (lf 114360216453156) (lf 7449976939) (lf 7449976939))) (node (node (lf 112711552868493) (lf 3375457) (lf 112711552868493) (lf 112711552868493)) (node (lf 130303739076749) (lf 900803493190172696) (lf 130303739076749) (lf 130303739076749)) (node (lf 102762974726248130400632852) (lf 9298167931624653324364) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1974385) (lf 127554489745446) (lf 1974385) (lf 1974385))) (node (node (lf 12013723795) (lf 837759151089598488) (lf 12013723795) (lf 12013723795)) (node (lf 12416622745) (lf 112155286831132) (lf 12416622745) (lf 12416622745)) (node (lf 1826971) (lf 15571083368) (lf 1826971) (lf 1826971)) (lf 17114783987)) (node (node (lf 1279038238836817932) (lf 13691805772) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 6912811079) (lf 139649252048936) (lf 6912811079) (lf 6912811079)) (node (lf 1925283) (lf 104463000387596) (lf 1925283) (lf 1925283)) (lf 3162371)))) (node (node (node (node (lf 1597573) (lf 3244303) (lf 1597573) (lf 1597573)) (node (lf 8191210140077751713934) (lf 17047249022) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 128107132035271) (lf 139649520484396) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906676933) (lf 936839991487938574) (lf 15906676933) (lf 15906676933))) (node (node (lf 110511187370117) (lf 3244351) (lf 110511187370117) (lf 110511187370117)) (node (lf 15637749927) (lf 9298077826646756917264) (lf 15637749927) (lf 15637749927)) (node (lf 12322920488879339913230) (lf 123159530176596) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 68727060930637) (lf 1704096) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9731956875) (lf 3342701) (lf 9731956875) (lf 9731956875)) (node (lf 1974417) (lf 9372080980121890029592) (lf 1974417) (lf 1974417)) (node (lf 1777875) (lf 950367282910494732) (lf 1777875) (lf 1777875)) (node (lf 16175145169) (lf 107764085456946) (lf 16175145169) (lf 16175145169))) (node (node (lf 1237015) (lf 139651063988252) (lf 1237015) (lf 1237015)) (node (lf 69823350956063) (lf 1080987063388209180) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101305037) (lf 1062937482117349384) (lf 15101305037) (lf 15101305037)) (lf 8523833403))) (node (node (node (lf 1409392645) (lf 3473689) (lf 1409392645) (lf 1409392645)) (node (lf 1368227) (lf 1008922877850550356) (lf 1368227) (lf 1368227)) (node (lf 8560262138234951729288) (lf 8855274923874838855732) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16577781927) (lf 90170691190804) (lf 16577781927) (lf 16577781927))) (node (node (lf 1812062219) (lf 3408201) (lf 1812062219) (lf 1812062219)) (node (lf 10994736881380184383522) (lf 8264852997332330070040) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 132505178595529) (lf 1135009369000771642) (lf 132505178595529) (lf 132505178595529)) (node (lf 139104127393965) (lf 93469494558756) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 9346855575561) (lf 3449251) (lf 9346855575561) (lf 9346855575561)) (node (lf 31339638579221) (lf 1144006672784883740) (lf 31339638579221) (lf 31339638579221)) (node (lf 5973385289) (lf 116011631378500) (lf 5973385289) (lf 5973385289)) (node (lf 68727329300533) (lf 129755123646526) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 10330573028832560988180) (lf 1144021518340046878) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 614467) (lf 112160789856286) (lf 614467) (lf 614467)) (node (lf 1585320401457348696) (lf 107761266884616) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 14020088513050675347548))) (node (node (node (lf 2617368583) (lf 3195173) (lf 2617368583) (lf 2617368583)) (node (lf 125906229436549) (lf 79169132396560) (lf 125906229436549) (lf 125906229436549)) (node (lf 59928551710733) (lf 12482773050) (lf 59928551710733) (lf 59928551710733)) (node (lf 15638257865) (lf 12348489748) (lf 15638257865) (lf 15638257865))) (node (node (lf 15944059559941) (lf 3539279) (lf 15944059559941) (lf 15944059559941)) (node (lf 1351104630041640972) (lf 113259898847256) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 8855446076609906966672) (lf 1135020364117164096) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 132507192090831) (lf 1044949473765949476) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 114908697043081) (lf 1597475) (lf 114908697043081) (lf 114908697043081)) (node (lf 134152768102564) (lf 524316) (lf 134152768102564) (lf 134152768102564)) (node (lf 1007709) (lf 14966669354) (lf 1007709) (lf 1007709)) (lf 139104664461525)) (node (node (lf 1269787) (lf 1135014320561684532) (lf 1269787) (lf 1269787)) (node (lf 117111478853765) (lf 94569274638376) (lf 117111478853765) (lf 117111478853765)) (node (lf 106994141370981130044981282) (lf 10738565132) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 17114816703))) (node (node (node (lf 22541666230281) (lf 3326251) (lf 22541666230281) (lf 22541666230281)) (node (lf 1384489) (lf 113259361976336) (lf 1384489) (lf 1384489)) (node (lf 130306155323533) (lf 17046683712) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449960523) (lf 828753601639153702) (lf 7449960523) (lf 7449960523))) (node (node (lf 7527046280383705464964) (lf 3490145) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1400975) (lf 1008889885857677336) (lf 1400975) (lf 1400975)) (node (lf 990910679573217476) (lf 9371954912317672259668) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 202317723713644) (lf 1044949473900167206) (lf 202317723713644) (lf 202317723713644))) (node (node (lf 29138736029715) (lf 1008913529116033048) (lf 29138736029715) (lf 29138736029715)) (node (lf 34638576115755) (lf 131948912050204) (lf 34638576115755) (lf 34638576115755)) (node (lf 2056395) (lf 16376291444) (lf 2056395) (lf 2056395)) (lf 2023609)) (node (node (lf 1279072873654419468) (lf 14227767363) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 13490512007) (lf 1134999473396121640) (lf 13490512007) (lf 13490512007)) (node (lf 8929278100447367282850) (lf 129751768203276) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3252619)))) (node (node (node (node (lf 1597575) (lf 3440913) (lf 1597575) (lf 1597575)) (node (lf 123705863905425) (lf 1080971125435793466) (lf 123705863905425) (lf 123705863905425)) (node (lf 128107132035269) (lf 9371954890327439704108) (lf 128107132035269) (lf 128107132035269)) (node (lf 15369543845) (lf 101164599672846) (lf 15369543845) (lf 15369543845))) (node (node (lf 110512261177481) (lf 3408193) (lf 110512261177481) (lf 110512261177481)) (node (lf 12416524453) (lf 900803493189877784) (lf 12416524453) (lf 12416524453)) (node (lf 131405532717199) (lf 131956428636256) (lf 131405532717199) (lf 131405532717199)) (node (lf 110016382146554406048989228) (lf 16375873652) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10671497359) (lf 3408241) (lf 10671497359) (lf 10671497359)) (node (lf 1466419) (lf 918821190502694940) (lf 1466419) (lf 1466419)) (node (lf 1777815) (lf 14966439950) (lf 1777815) (lf 1777815)) (node (lf 7852679219) (lf 134152364916786) (lf 7852679219) (lf 7852679219))) (node (node (lf 2080563219) (lf 10940039198) (lf 2080563219) (lf 2080563219)) (node (lf 17114325179) (lf 1144052852273938460) (lf 17114325179) (lf 17114325179)) (node (lf 16980353229) (lf 7231862342004387381256) (lf 16980353229) (lf 16980353229)) (lf 16980598971))) (node (node (node (lf 4630683653) (lf 3391773) (lf 4630683653) (lf 4630683653)) (node (lf 29140078370853) (lf 1144037463741677664) (lf 29140078370853) (lf 29140078370853)) (node (lf 5302231115) (lf 918833285130879028) (lf 5302231115) (lf 5302231115)) (node (lf 62129454243913) (lf 129753110380564) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 10403029131) (lf 3162443) (lf 10403029131) (lf 10403029131)) (node (lf 12550774955) (lf 7822176175558769311768) (lf 12550774955) (lf 12550774955)) (node (lf 123709085556937) (lf 918844280247222336) (lf 123709085556937) (lf 123709085556937)) (node (lf 9298240007368015970476) (lf 101166076067876) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 149534722342920) (lf 3391869) (lf 149534722342920) (lf 149534722342920)) (node (lf 64324987412501) (lf 1080958476085461020) (lf 64324987412501) (lf 64324987412501)) (node (lf 5973286937) (lf 1004393987374891044) (lf 5973286937) (lf 5973286937)) (node (lf 13724904574675183108148) (lf 129755526299716) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 101715631349911) (lf 11544059948) (lf 101715631349911) (lf 101715631349911)) (node (lf 1613893) (lf 131951999451166) (lf 1613893) (lf 1613893)) (node (lf 15101305041) (lf 130851011411976) (lf 15101305041) (lf 15101305041)) (lf 139105067245805))) (node (node (node (lf 13355786375) (lf 3326245) (lf 13355786375) (lf 13355786375)) (node (lf 8412526037914533249156) (lf 711647910256951312) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12249124504285601153036) (lf 116560715481146) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 15638241481) (lf 1703956) (lf 15638241481) (lf 15638241481))) (node (node (lf 42334217805837) (lf 3490133) (lf 42334217805837) (lf 42334217805837)) (node (lf 11611234469) (lf 138548666662936) (lf 11611234469) (lf 11611234469)) (node (lf 1745107) (lf 1135023662652096576) (lf 1745107) (lf 1745107)) (node (lf 17114734831) (lf 8781713118765142343716) (lf 17114734831) (lf 17114734831))) (node (node (lf 10805715081) (lf 9664225296) (lf 10805715081) (lf 10805715081)) (node (lf 31339638497305) (lf 14227767324) (lf 31339638497305) (lf 31339638497305)) (node (lf 1007643) (lf 116012436881464) (lf 1007643) (lf 1007643)) (lf 9298262528114529304756)) (node (node (lf 3959660571) (lf 12482723875) (lf 3959660571) (lf 3959660571)) (node (lf 125908377182341) (lf 102265856147496) (lf 125908377182341) (lf 125908377182341)) (node (lf 1876163) (lf 7231862344203410636812) (lf 1876163) (lf 1876163)) (lf 17114833137))) (node (node (node (lf 79790579942186610048679940) (lf 3227955) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 31338833174537) (lf 138548129792016) (lf 31338833174537) (lf 31338833174537)) (node (lf 130306960629901) (lf 138551887888456) (lf 130306960629901) (lf 130306960629901)) (node (lf 16846266603) (lf 1062940782262845478) (lf 16846266603) (lf 16846266603))) (node (node (lf 1171471) (lf 3195235) (lf 1171471) (lf 1171471)) (node (lf 1958055) (lf 7822320290746845429784) (lf 1958055) (lf 1958055)) (node (lf 729171) (lf 9372081019704308629600) (lf 729171) (lf 729171)) (node (lf 16175194345) (lf 97867943788586) (lf 16175194345) (lf 16175194345))) (node (node (lf 46732801122323) (lf 1144021517937393688) (lf 46732801122323) (lf 46732801122323)) (node (lf 94905178124557991190806554) (lf 1135017065582231580) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1810525) (lf 129756533751916) (lf 1810525) (lf 1810525)) (lf 2007225)) (node (node (lf 10551960982613777399822) (lf 15033172035) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1646665) (lf 98967589650476) (lf 1646665) (lf 1646665)) (node (lf 7047258149) (lf 1044949472155336716) (lf 7047258149) (lf 7047258149)) (lf 3318163)))) (node (node (node (node (lf 1335443) (lf 3178773) (lf 1335443) (lf 1335443)) (node (lf 123156108132496) (lf 112161125400640) (lf 123156108132496) (lf 123156108132496)) (node (lf 128106595131529) (lf 112162266251316) (lf 128106595131529) (lf 128106595131529)) (node (lf 7047274535) (lf 127552879132686) (lf 7047274535) (lf 7047274535))) (node (node (lf 7379454313395251101828) (lf 3522881) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128104447385737) (lf 1008889885857382424) (lf 128104447385737) (lf 128104447385737)) (node (lf 8781650092566125297806) (lf 139654083887216) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 130307900154029) (lf 129756332032108) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 113810124955787) (lf 3506545) (lf 113810124955787) (lf 113810124955787)) (node (lf 133602810945683) (lf 837761893560287260) (lf 133602810945683) (lf 133602810945683)) (node (lf 1827015) (lf 1728532) (lf 1827015) (lf 1827015)) (node (lf 16577880243) (lf 127555697705016) (lf 16577880243) (lf 16577880243))) (node (node (lf 10268893319) (lf 89620801388574) (lf 10268893319) (lf 10268893319)) (node (lf 175926223028280) (lf 7527046288075924013086) (lf 175926223028280) (lf 175926223028280)) (node (lf 1040479) (lf 8560036922513145774088) (lf 1040479) (lf 1040479)) (lf 16846315707))) (node (node (node (lf 13221568645) (lf 3522845) (lf 13221568645) (lf 13221568645)) (node (lf 88255274414891845003001860) (lf 684626310076760080) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13893214411) (lf 1135006070465888308) (lf 13893214411) (lf 13893214411)) (node (lf 62129453998121) (lf 828752495148040212) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 13624270987) (lf 3375437) (lf 13624270987) (lf 13624270987)) (node (lf 12550758539) (lf 98966247473176) (lf 12550758539) (lf 12550758539)) (node (lf 123709085556881) (lf 1135017065582231616) (lf 123709085556881) (lf 123709085556881)) (node (lf 69826572574827) (lf 104464611000356) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 114908697059469) (lf 3506557) (lf 114908697059469) (lf 114908697059469)) (node (lf 64324987297813) (lf 837768490630152220) (lf 64324987297813) (lf 64324987297813)) (node (lf 14564368537) (lf 116012436717604) (lf 14564368537) (lf 14564368537)) (node (lf 16443662549) (lf 15839395948) (lf 16443662549) (lf 16443662549))) (node (node (lf 119309428072601) (lf 1135014320024813612) (lf 119309428072601) (lf 119309428072601)) (node (lf 46734412128261) (lf 9297996769550045495326) (lf 46734412128261) (lf 46734412128261)) (node (lf 15101206689) (lf 1044949471886901256) (lf 15101206689) (lf 15101206689)) (lf 2089087))) (node (node (node (lf 11208417415) (lf 3260711) (lf 11208417415) (lf 11208417415)) (node (lf 1324114368224616482) (lf 98965710602256) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 114912724082829) (lf 139650460008506) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175145129) (lf 130855843250196) (lf 16175145129) (lf 16175145129))) (node (node (lf 81000834017453136196747268) (lf 3359067) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 130303739125925) (lf 7527109335172172431384) (lf 130303739125925) (lf 130303739125925)) (node (lf 1744981) (lf 1135039055815114816) (lf 1744981) (lf 1744981)) (node (lf 17114718439) (lf 8560118003799113007142) (lf 17114718439) (lf 17114718439))) (node (node (lf 7674566190327676371080) (lf 10939990040) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1405158271937314840) (lf 17046683676) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 2056413) (lf 1704019) (lf 2056413) (lf 2056413)) (lf 1684415537856004198)) (node (node (lf 12550660251) (lf 524323) (lf 12550660251) (lf 12550660251)) (node (lf 8412670170696942895236) (lf 116559507521576) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892547) (lf 93467883945996) (lf 1892547) (lf 1892547)) (lf 2072817))) (node (node (node (lf 84122371432583) (lf 3178809) (lf 84122371432583) (lf 84122371432583)) (node (lf 57728185999397) (lf 900799095143661584) (lf 57728185999397) (lf 57728185999397)) (node (lf 8707854109071898132620) (lf 131955086458956) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040943819) (lf 12349341752) (lf 16040943819) (lf 16040943819))) (node (node (lf 43431850270727) (lf 3342691) (lf 43431850270727) (lf 43431850270727)) (node (lf 16040583339) (lf 8855355973274968883224) (lf 16040583339) (lf 16040583339)) (node (lf 680007) (lf 1004393985495842824) (lf 680007) (lf 680007)) (node (lf 16175177961) (lf 13960036394) (lf 16175177961) (lf 16175177961))) (node (node (lf 46732801155093) (lf 1597468) (lf 46732801155093) (lf 46732801155093)) (node (lf 1126004372998078634) (lf 1135019264605519900) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6510321693) (lf 936826796945555464) (lf 6510321693) (lf 6510321693)) (lf 1908921)) (node (node (lf 105014166282395) (lf 16107044931) (lf 105014166282395) (lf 105014166282395)) (node (lf 12101460469257547055112) (lf 11543248940) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 7852564549) (lf 9529622542) (lf 7852564549) (lf 7852564549)) (lf 3178761))))))
set_option maxRecDepth 524288 in
private def p37146 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42e67a78022a16f05ec0f550b58a1206b2859c071035940b63058252a02307443c4839103d6404481650b183b6008a857c5330b5d42b62ca84f08b5b15fc2d650ab822e088a834c895113a2514478884111de41a40fa50a9871a0dca801c4d72005429e2d6819311e607d4425c8a1109542962c784bf0b81428e2bf85350b5a42860d7909f91d620b6497882ca13b1d943b085eea13724e449b87aca133225444e894511e2210447781f50aa216c280dd01b03e9405e80b8942a12f16a41ca8f5ea0f3167c2bf9078a12b16a4849c395201d416e82d8840a1231e6c3cc85eea11f136c3cc8722a11b18143324fc589ae3f12845c5a70f3a0e643e9508982321272843c4d70b2613c2842cf1d06723b0a841c4d709e113b61e384eca10312ac21f847aa0ff1814359507d89ae13b283dc8f111dd41e629a90530b6141de0eb81eaa0eb407c415501383a2064c80981f4a0e7064c81f507186a20ea2837c389074902960d183ef0a55028e0518007014941b6420894520d722541d2506989fa16c2833c73f0e92419636d86df0bdd418e3a0874b0bdd41860be902b89aa40aa82fc78d0f5541762a581c6a0b3167c82c505b928a239a816c59f205941662d888e7128a40b64208943205941162cf9044a05f162c817505783ba043410350559eb2414e1d1905191de23c444e504b8af2412a827c8e7209b25144a1504b82fe40d2824c8e71eb140be1c7902ea08f1f0c4a18945112a0e8a822c57d202a40cc49b84fb127223a42d8504387d610c2820c939126d40fe2d0838b03b207d281ec93b11a6139a81dc8d711e224fc3d548d181a61a3c6e948af91a224e445750398f563e047ac48d3925e234a81bc585206b135429684e71f1a3d62819c59f0f1240543e189371272251a818c8d1127220aa817c59f0f12405449b89391086251c816c1f50a161f0a815c4e711a624bc41c81eaa0531eac2d88f819f0224da813c4d70e923e542f750258e4a1eaa811c73d0e8617ba424c8f1109140867c181eaa03f24e441b501d80ca04da80dc3a32033210480bc945112940563c487aaa02707ac4209011928a20d2807c19d1ebd1aee2d186ba847b00e411e500d8b260f1c277500b888e3dba42cc07b10b224c43ff46318c6218bc2954061845e18c4030483191e220c212fc6050d6904f609e80ea81eb188c12f40c1818215d2078c0f1001203d2804c54b1fff1d8c3c2486990b224c443f83608b8719c48024261809e089443482610b86171c11d8fff200921a6112885910b624c4499884d10d208ec2e29004a00f0164295500581620ac2801c58d09e140062a386630f09097e112827104bd3ffe433884c915723944554ffd9fae21327fdc3ed08613fe630f86469fef0b641614ff587de008a7f9c3ad09c20f0a7f8c38b17413fbe29d852a9253106c332406180c209b23fdc7fb1251241649589049fdb19d43594feb83c607840114fe990d621747da47e78fce00123f5c7eb00093f9e30886b287c30ec423a83e09fcb0eb42ff84e107893f8e29d84f09fc311c4230857490eb24c443a483383621ff63fe8832924f15bc23f47f78fee249a485c5cf121624c447a4fdf8eda14aa7eec05d0a553f6e1d883e09fb322a4492c91112491fbe05582b110d61fbc43b83189f7308b47dc490f8ff6243a7ebc93110b13f5611680450c2e095a7e9c90b0d2d190e321885890bb1fbc42e42af855e19ac43788ff8b9e1fec47f4fd18766017424c862d07e90abe33582ae9f9f1ac43f4c6770cf215d2321c7e91202190a7e6c85b10f324cc43447f38fe621e27e5c867100d3f261d880450c2e0f727e3c3b1008a185c1ef4fc58a7a13ca7e1c22704bd209e0c587f78fee209a433c93110cd120e28b878488fb120c2ae847c9f831524218480b91ca202a7dfc809114f24ac4534fbd8e3a0c9a7ddc22d008a185c12a485192562142061c68301860b0a7dcc6150e3a0c9c005825891f31fbc47c85ce9f6f219c498890a8d77163429c85c08d6f1adc2e986ba9f6b08a402782609f67204c7d8c94510813eb67d68ec49f5f0cfc6c14fad867e3962219c04d08653eae06185749f5302f405f8574916724744594fa78b46150426285c09f4b168c26b85390a553e8e2d184a7087e12727d0c5a51ee13a96113822504523a927cfc0b905b203aa20dc41b081614aa7cecf950dc93e6e3d0879f0bdd3e667b3820f1f2f077401144338c3e098a216c4330a2610b27cac67f0cfa15d27c9c4450aea19f42514f918a9207227c7c54903953e36474864b92722342324c64b0b8619227c5c1dd01893e262c284e503d23e1e469892f10713e162bf81e90b5e3e0e41b8f81927223a27bfc43708a93df622384a29ef7169c29587cb0ae9141628585050f853de62d283eb087e129424e4f778f2e3dd615b83829ee7168c2568f7187d612827b7c3eb0b4612b424e4f6d8f2e1ef27b5c30107053da62a581ca86ff1f0c42488f1129507360eb83708387073428b81c286fb0dfc2b9837c9ecf06840ed820e9ecb1a6c35485ee9ec7034c09a4f618d3a1aac2f74f5f83be08227aec5250a2a02642174f5b86c607227acc59b0a5a15e42d84f578af611527aac59b0a6a16d27a9c57b1ea3166c2d6c5350b593d3e05b80bb0ae9365e112823c9af7365c018802b1af5365e6eb80271b2d3b5e2fd86031dad) (ReplayFast.packedGroup 6 0x2096488882491c324c4470443d926210f23f3c9310fcd2236498888c901b24c4406475f925a1d7a2e7c8fb0b9d238647a85ce91bf23f42e748dd91ee173a2acc8e30ab122f646f8558916f23842ac450d91ba143221ec8b7087922ee45d843c917322e421e47f9917a10f2002c7f900091fc63f880048fdb1fb400250e98f1e076487451718c3e098e1138262a15f166c85741f58b4207d28a9c71d02ce0c92276c53b0b2613b2852c19d04111f1e2cf87c691df168c85248378a9223ba257c4af106d403e2d4900e9fcb00dc7f245c38452170a7dec2331f793ee61a18fb89efb16947be4259845a096212bc22d04ad0f661d883d887bf0ec41ef472389b61c8a0b5c4dd02d5094e116825284ab08b412a4251845a0942136c22f04d917062d185c089eb135c27a44ef89ae13ba279c4d709e511261da844887b70ec41ed43dd87620f7224ec5a509390fd61d983f4858708c4161449f8b4a127a24dc5a5093512862d284a08947169425147d38b4e1f4a193c233064d0ca61198328864b08cc192432184660c82191c233064508362d4820c840f16a41034f5f8b523d7a104c5a90411082e2d4820aa11f15048a947678ece423a061c23101853d9e2d48f66a2df151c32e8784841f16a4107516d87da14aa8b5c1f30aaa122a8b4c3eb096210c28b3c43f08fd20ce41988f2a2cb00ec04d51638b4a0fac29551618f7e1e243f287ab0cba1c943c2515f8c6a101a8aec33d067e3ada8adc27b1d4d45664438842a0af16a482b5157882614aa8aac0c7076e1a1c23e48af8e6222ba8a9c5a30b1e12dc2e051478b1641da87dc731228d22c637890fb1161454649f88c591e22312457c4d50b1622ba8a7c8d7127d45360e881eaa2971af437551498c16199281ec7890b161eaa814c59b205122be3d58185207916b645783fc8227166c2d6410d821a044c01146d78dae422a8a3c58b205542fe0ce90be8b63166c2d85145861e088a8a1c43f0b1e129c23c51418b46084c8074937927224dc3d547198faa1c6289fc5a1032607d2816c58502fa41da44fc22d2059210641681b08e331c643f08c088e332ffc4208bcf17fa303c2cd878f071a1c641d284fb113e1f0c450894ca27b1e543c985eea27712ac23c51398ac215cc3de5137925e22c288cc39f220606c27b8c4fb208d250e4799077107f228441f48ef833a084404a81c4906f1b647b847ef928a167c4a187c28e33075c2bf859b0f1e0e342d888e711d223bc4a2893911e222144a18837113a0dc41b987c30f8a41dc0f691190456059438c86710fdd21de4958876a26b15fc3c781d70722416682c913389fa13ec1bf50898b520fac2589088a23714fc88d4f718b523dc2898c0e500453dc60948f7089cb1354272512f8b520e2408b820c90831f84420512d82f644ae88283a8a253407c44b5127922a1bc2892c8b1125e205a891c58521e544861f28404a1cb162487250fb925e246287cc2171f4d21064208c0897f314f48564841a1f62ffc4209123071e447455c4841981221042968bcf21f62ffc8908bf90a9643e46034bf98e8e1d145fc4841a1f62ffc5e7854b224244943cb8bf706ce43e460391230afe16843ef8c0b0b6223ac49788b111de23c448f88e9127223044738945128621040e8838f20b207d40fb8553031e142428580f70f8e1af43628c050b4a449c29284a10946157421f87bd18061a1c22b86f3222618fc2588c00a24f1f7c60587850c6a169437986870f7a156c2cb852b18060fac60083b907f944963a38bf6a2434484891c7d5181d44862bf81d10b420e3c8349118a23f06140f5502b830a40aa3fac00511ca1fd288ec57f03a2429e2d090a6a2371d4c87c511986a60e8a88bc193035d13c626b859509e144560f184430ae9444e52e80d3180544464748939106e07b2887d01f1029443608d8f6ea1f71f8487d51018b12440246bc8f111ad2076450881c9b4720b440b4d9b9b86366c13a8da2918f2514463510b807603aa0d9d10b0de106ae0d984fd0355424e2d182132125442e8268914a213155c2a781eaa20f0cdc0f55105835e440e4168898a15b135c85645af8afe166c21b8f63102620644a2891d118e23b424584f90b5d13b626b84eca01b135c806491b923a246a880c0d303dd43ee3ea90fa9fc7135c2ca87531fc543ee6078bff21f62e72856c745215943ee1ca8c0903be16a45e790fb06a20d641a98ab917ee0674807854b0e8e083c10890f901ee29746038f5911e6228440e90ffa03a072287ec1df0b523d7c855820ea1f7167c2bf90f50b65430629890c0a1f3135c85650f7833a08440e350f591de23c444e83a8a1e705f40f5501b8b42406a878c12f03d940661c581930746406481f50efa082225a876c58b02f642dc875d075035d43a61c8837f8b3e0dfa823c59f208d439e0eb90b6a1cb034c0f450e3887e15d2870c5710901413e2cd857d0f12413a86fc1a9026d437641e88f1127d0dfe1bf81f4a1b714fc0e350d9887e134a86bc3f3013d435680b83a4a1a714fc843407f811201fc01148879272221a868c4d50772138a867c03b01dd236e4a288db0a1943363b387690bdd13c629f84f0a197228444f50c99292233648e88cca18f3d5c862c55503d9430e03881b0a18305f40d7504f8f86413c2d850bf8b520e647af50bd8c56199285dc0711b61)) (q (ReplayFast.packedGroup 6 0x43ae87590e6892b125426752a7807603b2952c43709194a8e0ef8f76a543431422b529f856e0df294ec7970701464e0d19192a04f10dc1f29026a537064c5895299822e083294bc68f25254a56069858903d94a4e3c687aca523178c35a528f8ab224fa422c3e5108940ee81d84e6a51b1e6c3e9528b90a22022944c6950f594a1e30a8258908b01c442252858a9e16c2210c421081e14aa941c6290c4e14aa940c57909cd49fe30882e704b149f61dc84e4a4f702c41565279857a17ba93bc1d70b1607b28a6c57f229949d60bd892c9f6f19ac2fc86971f6e0ac2939c1d703d949c641690c0a4df1fbc47346a58b2e1a9423c526d81a623ea935c17d125949a60948f78a4cf47c424752658a8e1974214524f8b0a493c7ac5263912620d2456c0d3019200161e088ad0009498602080eaa4bf021c01148b991f222e292ec1290945496e43782b0a4b31a3c22b52578f1222ba7f3c67b1fcd49568a392539f06044a928c17d0b0a044c927c8e9203e4532810c17d0b0a074460490210225493602a9164a4970ed42ba524980ca10b2923c073026d4916479881d026d490e398905ea48318d4378523f8a52083a91ec1d907221e3c82c465b80820962329c6530cb617ba46fc8df11560f0291dc79d0701479608091e5091948e61608382a46f04040f951d783b2475a91ac68f166548ce315800704d948c630783dc8b5b06142d6522f83ba047c103522d8d8a1e2482691e10f8a03dc1c4820ca45707440fa522983ba04741035227906a3ec446391eda3da07ca912c3f3024e3e8a911c4e1080d222e1b8888b128148862218480a43f0e247af521da0f616c2702c1011c09486e05a80eaa4331e743e9521787d6126a90ac8e9231b407c820918ca427154c22b5211927e483e83d85b28107020c0cf91f4a41b10dc449520b8ec21c8a904c5150a520712903c529038d34d62b8847e9a4f0f9485b4d259a4a349c13a8d34a40b15e429683b9232d480e1079201823a048c011519b895210fc8cd51ffa39a1ef27e9c8e11fa547f6334889284cf099c03151fb8a26149c0e451f98cb217ba8fbc43f094547d62a5836903913a7630b8fda9ce73a7473982751ccd47ce29481caa3e3233447651ef833a072a8f6c509091547ae1db842ea3d31d8419151e78d8a123c246850923cb15540f951e387d6133a8f0d04d118e1e2436287c10a0e123a8efc6bd0fa5467e8cf8f90a3bb19d435a51db876e41f28ecc3b708a9475e1c8913ea3ab010c1ee514fa29e1e9a8e9c48921921f02422c193020206b44168844a3a302d407751cfa26e0ffa85ac407080a138485a519f8a8e149c294842f233e1e120d8c509036147362b78480a39716fc11151c9818e12028e3c0f7041d471622b88c11075470e4668846a38344f42ba51bf8f121f028dec03f007611f2818d031035546ee2a987c0a373155c3e151b7857e0e0a8dacf4f01dd1b3e2f784450d9e126a8d9c37b0ae946c61c491af83be083a422c845119625128d6c50907fd46ae34386eea3531c9484144979f2a125c22451a787d612728cfc725233d46961f2848aa34700fc1ed51a18736083a8cfc3b709c546762208574a3371b6424f51998afe16c40e888e71f6207ca8b4c0970a8e198c8b4519789ca192c8cac8e90b6116b62c083b90b5a13928c9c1a1004546463c487c2a31f15c4251518da2121eaa8c5c68f0ddd427e2a38663213e10ba8c4c93b0f55461e31a8784a30b184c1ee51838d7a460621f849aa2ff0f94247517d8aaa122a8bdc5f71b2d3e362d88f8d09cd45e60d0816aa2ef0e2410751758fea237a8b9c60907b945ae2c5905ea2c31f9c40f512d808a185c12c50b7886e1222851c6630862427e2928784a1331e141db863507f941a622985530f59418641a81eaa023404406e5039887e127281ac45d0ae940ae2aa81eaa04f1b1424450138cc610b23afc75f0b9d40463f68808a00b427c0894ff7807e13ba7ccc0570a553e4e34784530912231c45f4f898f4a45827c2c73f204d25162ce916a92730d5489642af84520aba499c585205524c62be9038925f162c808492d8b36428a495c59b213124762d090129227161483049118b3641a2484c5a91f3123f626a8f8891f7166c7c248f78af240d247ac58b216d23c62d28f92847b180c11e40a58b52029246ec2311fed22861139004886709ec21941f78b4207da12ec22704b916d62cd85b4863308ac18c4265844e0992158c22905610ab611482ac856708a415942b584520ad21e0c3ad07810f0e1d683c2878b0eb41e2423b844a08ea245c59d0915139e26a84e689c7135427144e989aa13a22d9c59b0b651f0e2cf87c283e716840f941f98b4207e23e2c59f0f891f062cf87c08f93167c3e444918b3a1242247c59d091d12262ce8488891b1674246423f844a08fa11cc2250471222e450888a8ab323c42ac481b91e2206a41ec8f1107922d647888b48fdb24ac3f648239256208a401c92b1005230e49988dc8fd724cc3f548a592662292410c9331041213e499884e918324744614873923a21ca40cc91d10311436497850c90cb24bc43248b7927222da45ec939118121c649c88709127251445e4885928a22123fcc8930ff12396449891291c7224c48448ad912622b245dc8e5117520464728810900b2394402475f92221d7a441c9111105) (q (ReplayFast.packedGroup 6 0x71a903c515240d4ede0cf806284cf0fbc13353a187164e829dac6091fb54ece01d809e930f13542c088b6930b26144c380228fe725fc4be80228b9f1fcc2e753b1869e0d1c38e8328a75f04847be53ad932e266c01153ab8716299a4d5c9ab135a008a9d4c395256d469e08d84b1234d4e9e2a084ad0b814e961c68b5ea74712cc2e085130a2e12742b88206a4fb160493e53a1871a2eea9cfc587252d24c63988930a6df19ec9b7426b845e09aa9aac15b26a93b3619e8ecc91770ebc45d443d875e10f23fcc3af0ff140be0e8902ea713169c9c4524d851a493208fc447023d3ac601e8eb0847b089411e51978a5a15e48cb51f98a7247e29c0c31d0ecd4b5e36292d70f89493e0c2924e91131e241c7905890930dc444488871092251c9c0539da0da07da964c4a1093e0fcc964539ba15e4e66476939792361bca7f7c4d71fdd4e561f28488892f15d405f8496a727015c20683f49f2710dc2c38f92a72343ec2ab88aea71f077c2d487970b2e15d29c6c1df040d4e2e21b91a4a71313641d9854b270f1d8c29553858f1e4c129c1c5290f094dde7908f4d06763b1a4dfc9bb137e28ac3498a38a0771cc481d49bda43a24fa4ddc9bb0d1e1a544de49bb94521a444dd4ead8a72163483e4dc387620ed42c784bf08f1366e6e18d9b04f60a047564ef589764dda728c7a30ae9391671e8e51065a391276ac29904a9370e6e18ef504e63b528cad1951dfd4e060ec937f87221f0c9bec50b03e91a9626086a4a6f708d46ef46a587620ed43525379918223b29bbc3b1076602542a4842aa4cb0ec41d99264a6eb15e48888f58a6e70a6c9b253718a7a13ba9b7c2db0d69237605c88dc82230444223849ca29f160c8a784e6a3f316342774b9f81a2034c5cf49138ca247e23d8c53112251ea63d4854f0f614db634886ee8dab212c4a687c487c3010c30783e08da31b5436885eea5eb16942d192f4a6d70a6c12a535d85d618ca6a5c23304620e126a0c6850bdd34de01c823e8867089c2194d039a0634f41398d469a0b3ff411f4cffa6ba0e0267dccff1a6e350413d8cfa99ff352c67f82751a09352e13982811a9549360a6924ca6d3053c07552f180824bc29b3c151043d4d9630593438082095298fd31f268634b2411c82310d54c7e98f8d2ca6c7197c3f253618c160a7c9afc03d04a94d76176838480ef01dc42a531fa63e4c6a03bc80500ed4d6e03d880510a94d662ed86b4a63f055c2d185230b52144498f53578fca1c343c25355854a1c3c18a53538b4e168c38887e4a6a3169c2d187070fc94d3e212809ea6870d9c9a1426b8bbe09ac011534d8c5609b29a5cbab18de4d261c88c4ea68f19ac1585345a26e44829a1c5a30b5208729a0c12f009601da99fcffd26554cf62998cbaa6770e3c1c68ba8a5174a2c06c48778e2e21dc18c533987162f5a99bc91107494cd60269326a667168c2d48157043d4cc60268262a65f19c4158532d825a03b2995c04f264d4ca6027825ca64f188c13153258d3e17ba991c04f22e14c860e8857f03d14c7e0e4821ca63b44442d9531b8b4616a410f531984c61916322931791c6218a766c3391d9536566ca827f04fa36f26cacecd0506365298ac4191f9124b60bd835712594c4e2a2821711dd4c4638e8324a5bf00ec09d92dea61f19d4358530d8a7a16543a2907c8da71b4c7c5c3f109351a862c9843f09521a841e98478823f047c7c551c18b2e4702985c41f0c1200fc1ef53098a6616d2983cae709da2ba282dc4f90a1216c482d81f4a60b1b1476f87c109f6141c2d891f109113b7e4a4894b119a41ec24484f90b61022629f808903893aee2bf90530b61196632c87849d571e140e48dab807e182420f83dc9b3f19ec30882df0d6936666cf8ebb1d5609dc6cc4d9f9b5609c413e8d9e9b5736ac1398edea607246c4765301a5b623b297fc5950b2e3f6a00dc00d003603aa97ecd8d1cea09cc73452fb9d663bdc1638de0a32b3b0c1638dea9bbf4bec8ca8ddf059237528cac2cb23294bee6f78ec7058e3c0a97cc2cb1e7d4bde7978efb0596379a97ac46f099d4bce01e92f18c2209526e6c035007200c46e65113a2262cc2977cf2d06de3c02976c81d11e54bae0698138a5d3185412952e781ae03445365195859a3aba875c04104a124ce0eb89329e17407c8ca4eb5a4a6439a758c29904a1393629a90ea9c933d3c96180ea9c7b39247268eb5067a38f2726c33b06723932724cf0b1c920cfc75841ef8c22094a0f3c1e70aa207ba972c48d25c715342d852e18af616c296fc0b501d9431e47488bd203e15fc86352dd808a13ba96dc91b0ddd4b662be85b0a5af154c24452d5876e101a969c949119a409a968c55f0ac20e0a330c4c70cc210c2967c2690c654b36268900d099d4b2e7b392cb041e24242b883f309394b2e29381a3093a4b262238022a58f128424f85270ae2083a806c53b20194b1629d8430a587010c277410da56204347cbd2b1041a082c0d18f96a4ff010493f52c18f4e035490952bf8baa0c8a95ec8e310ad4aee45e9194a57315bc23c52b783be082a95ac5170a4e10ba08ac3f3022a1272959ce7d1c660ccc7325159a2b20dc2958c1db03420822957c73111ed3e362bc8f8ca2f3076c8bc48ad819e22b2956c64500f6201448352ab91d2044a875c17b0afe43aa954c1db0ae9) (ReplayFast.packedGroup 6 0x24dc44b47ef8fde22529becfb1209a1f143e3855726f94a1630a875692570e3c44a889d1256413483d92850a0954361a88784aa1718fc9cd550991ce16caa83c60d0ead541694383d304b1540e1da83b1090154063c487aca9ff137426d8324a9fb1b8ca7054fba8ca1cd2a7cc7c70a0e4b5aa7bd305159d0afe15f80c4a9eb3de417e9216a7d310fc9f44f898a8e3e22a79c53d210d45f64638fb1020207e40fb850922f953c6393872d22e953be3718c54a9db41442da54d186c65342088c4b10221452e31a914aa86f0104a1b54eb8d2a115aa74c4430189492e26c924aa81f503c47354e7890211f421f84d0a9cb15f480a53d384664f4aa71c0851f21538608d84ab29bf10fc24f54dd8d5e1ef2a6dc57d25b253667c087ac9153209445444e38af2138aa6bc4dd09b60ca2a29c43f28a6128aa6ac78d29a71a443d654d181323e42a67c06503911b4e25486a107664602350c4d70b4a10fc25486d30d41438e2d290e2a99b04048f6c8c71f62155c2a991eca9970f5427754c98d7a0f8c8fb51e78202479a9f2c12127c9531e2928062a98b229448154c38d0e1baaa60c10123c946ae21f84a5242e11fc35e91aaa3cb4794284848ea97f1a4437954bd80e6101290bc43f094a485aa1ac071026d4b8e4238fb1119a239c971848a8d431a84a1a54bb886e52e608091eca96f07cc8f28551118e239c7a852e5908e3ec446688e725c9473e8e790ae9b7f36fc76782731ddd42e628e819f217152d61f8852aa3e714548f951b79fd646dc01154b38d8a2da2a58c17d09cd52be35e90cd0fa552b67a780f2a957420c27a853b1f9152a63078fdaa94f0b2473c54a5805617f411f5491a9220e8aa51c5971ed9528615b8e78a93f2d5c1dc8b52a93b2394431518589de4614841549b87ca4c2447388c7216d526690e889ca92f3d943de5495912e0ea2a49c38f16bd524644b901f22114cee1c7933aa91f24441d1548da0a616d2a45c1d1203552263929002a90f08cc118837ca90b05fc5a154838e4a421a459c8b32241520615f8302a8ff183c306907c9d330ee474c48cf919e212c0f9547d8d1e318aa3dc58b0d2a518ca3cd0dd0f5940e62559038a8ef1c9427951d9886e4762a3ad25324ed179e2f386b2a8e73f54240503b8b0640ea803c05d200d429e2be90a6a8e31c1c35b546f85f2057a894c3a5225207b2a36c19315ad4ef6015823e96ef2e2c5bb83b916fd07860f093bca8d744a41d254698a9a07b2a33c4bf0d7551964708922a8c7162406b81eca8c30c5c1b84fb39f6607da260c4c108f9209e0b28826a8bf0e5ca1e545da10e31f28acc0d715710f4e1e984f482c7058c0b29158a8b7161c63d5459a1960e92a2bc6950d1e302aa2ac397253d209e413887aa84b03440f644499e9e1122961c6910f511e9e22994250f4d011e1e78ff725864b74023506da0da07d22a7c68f0b16034c0f6883b107e23044a0854ea2b3456481f54538a3215d2a28c58320bd513e3c693cd0f555136080939ca897129c2e05449898a1aeaa23c5450b81473e8e788eaa88b11041608684a8870e2c62e50698b0e41a2a20c91b1279489e0808437244e07b28f5c3e323d550fe06991c5252950f615b92d0a8770e2c60c4c2f871630baa1cc43709151a0e3418574a86f0b749f751b5858a46d21d0d3cf07414a262c392889f57217440446838f3a3eac1c18683089150d67cd8574a52f0e2c94b54338d7a4862a18c0f7203950bea128458a00714e4801542d8a820fac256842a9feb0ecc7fa542b902604daa14c60f0c0a10a2a13c0d50d26115a7d9cfb3026950961db87251d59508e25986baa07705fc81d54218f121e346584987886e261aa0fc38f19355076219804d10b11d3e3a786ab0f79506e2588fa0a833025c2184cb5886e231c44984ff216d32aea0c8cab071e32d2a0cc38b07223372a0bc04127d53c2675b8f090666393a445c88b20bd50562b484a2a82718c413653fd8ba24ff2728c5e90bca0ed4728541185324fe2a07d04d0f8d3a760228e9c9b47368c09b540d8c1a4dbaa05c6930de50dde114822b06ed50262ec85e70d69501e29c9003230a47e2948c5d52521501633d82c2a80709a42f75401a72e24f28b9c41722e54ffe30786790d614ff62ed86b0a7f704042454e8780a2026a71bce371d0d4fe630a82e1268538de71b81a91b1d4fde17186b68a2314442ba53f58baa178c35853f387de10c29f8c61104b14fbe05c80eea7db0aec1c153eb8c2a095a9f4c3f309454f9e2d283eb1fdd4f960938022a7c731dc0388a76a7c331440388a66a7bf3e0482f53dd87da18ca34cc6990bdd4f6e34a80d508ad4f664fe8a010045478e21791e308594f5e0f980f7094504461f58110a7ab0a3402a809ea61f127c25183eb09a54a36987928d0d613eae2d3879d1f560e0a960d041117a161c34a92c0a7a708b41a353d19fee07129e7c91b11354cee1c58c5e97834cec9d08bc0a52f161c94b93cda1de0e929e4c541095a410a792ce8b0b7e3caa740ce810b7e3c929e3d3c71cfd153e2a787aca4274f24749454f8a9e484a92fc6530a8212b41f58429086200fc92f53cb8d1e1ea29e4c5bf1e7d4f1e2df8f1ca78b3cbc781836f1e294f0e1d984d90a554f0634986eea77f0bdc17987d2a77b0c6c0b553bb8a1e14740e2416b833605aa9dcc50f0a3a)))) (q (q (ReplayFast.packedGroup 6 0x316c4a18b5aa3ff165c35791feabc3151c21855b1833a56c2aa1c5f52a8522860ef879d07320e0a001c6230ce2000a2e3cfd710ce3ed42e388a0abbf0a8c3324dbfabbe3aa413d8dbeabbf08d41408dbe8c87190c1314d7b805a35ea9ccd3990b6557761cd81290fa615bc2b984a30a4e083a9b1d3630f09576e0cd95aaa0630d640be807520610306061867b01820b0aaecd0530225575e26784ed09a1575633580ab01be3f2c15855d3846608c41c355d188a61ba41fe55cf80760712ae6c38b18b53efe7df80deab97067c7cc4449889215d29dec601277942e60cd90b8ab930e3c0e88789208e406e285901a8c4f189c941841b2b8f14f41ef55c59e823cf43748f3eab87077410355c180160ca2adfce7104ee362aadec27d04ee3a9a8aecee504e23b0a791ce4f22ba3c8aaddc29b113d4fb60118feb27d9447e2c2911ea17f084485f55b98b2e1abc7b655b7a11215a48b1520b8bde3e6c3a0831d24155316a628646837f06fc0db852aa543162c0699501127e20f446292a0ab671b143c4918b122a534e463904d216e141e28387c098231a543478c1084cf067c133544b8b1e512aa4cc58b29a53e067c092e0a4ab05ec92a51618b1645820e6c78d039951960ef95b2a43b52641d2492f89f6487243ec35528ca1cda424c72520791fee8b583170e4a0d2a0b1c78d07160764817892f0b1621249bf8163066e562438b893510fa54043fd85f90e6d56d68ce85eeab670e547bb52a387364a8aa6fc4a729bd56c61098545038d222e3c6888aab5f0da480055adaa421bbaad5c36720b946e6aa988e6925722544958911209a13ec8dc4f8f833e02147c75133a2664dfc473548d8a6a523291fd23f0fa556a680f9462ab4f0e3c9be906a9eb714742878f5aab4b4104a8051cf8a660f948e751859fee4612a03c58d1fee501aad1c0e301d2008a855c2092156083a46fc3ad11bd3fa67f488a09a83136426d85690ad6350292dce331d2e0cf473f473b8bfe1cea7ecd25b0fa51ad616286b48e7713847f98fd90e755686389959f89c23fcc7ec8736ab3b145caca559b9d160dbc73c55998bb61992159c66b0565565e315959580c209b402f852aa67f4cfc11f559381d6564605b8206ab1f0044004809e9e2f3c5c7208ecb066e3aca78bcf171c960cd472e4f17867e0ccc78b558d8022002404d558b806e55ea213c427006a00e472a44279c8200dc76041c18382109c05155898e2e0c62ac3c601067e00d411f41078162170c083881110d956162fb823eab0709c411f400384c6000c158558182524b1aabfc38f1239430e29b90c2aafb15247fa8023010a10aaa5dc1452137076c10350278d1e162c3c4902721362322818d03124f91fde4638fb103a252ea3e4c4b30f911ce60b284e10e2e062c3fb8738aaf7062c45483c4830f05940c355798c264752abbc039109e229411e8693078155d622284a2aae70c840b381c4aae315e42bd857f16f155be3dc8722926714b4398893299cf16242c58ce6aadb407cab5c8e90b6555a610a8fa6aacf0354aa49565a5da04d243acfd710ea4cc42e48318aac73e0c8a35561807a182c12b53d18a7e4f42aafc71d06453c2e2c380d31e1649daaaec04b004e04bc03d555b8bea10cc1e088a510b5556615081bb01351a0e1cc81df0f3a169c341440589fa1424202555780e636c27b5c1df0f3a3dac84555558a7e420a023c53b008d1a0634082c29a6704047164d319a6234cc2ba47ef8f120e3c0e8906d074a142c3f75553918e413424655518b0654daaa7c58b2082522482f554d926a52248b54e43868a4faa6ebc0a901b937266e68e431b9200dc6eb4e43805e00cc7214e3f9c7e0cdc75e516182f624720c4d1610311552e4638fb1297155262bd85b2aa43245448f88c720f616cc2da854d09f212229e4c4d709b61d5a8ddc66301324f22246c48f091a141c8dd53a38226432647990cb119f0e341d247c982324e8c10a855d0ac212742938206892353044739521119d07e60fc81f70a12142c2aa8557092243243e45547820207440f9884710323d8aaa2c19d04260832aa1c3fb078155060e8906caa7f0d9c87b553da1ea16caa9dc4fb206554e62bf85b0aa6f05f448e553583b20e2c0fb551b871e546a9ebc18f0a4e4f5aa99c12727d154c69858480a4b7195c3279090a26707643c791330b691fe63fc925aaa3741347d8951aa983231c7d894c0a5cb211c97288cd09f2123a467c5b30b6a1534467552f8afa16ca8e1d17d11ce470aa96c8e9208254ae2be94d487a71d241e94267810e099aa94c35520312f0699d8bc0a74708549d152818a5a4a02271c52d09c54ffe23093fea4fb14bc93e50b58a6e42d2724c4d71c9122262be88888b5b14bc2d64f859f0a13b2a93c6e1230154962208684a7bf15f49ef92d8aa471c743ab537f83b241347d8878f26fd525e1c786c526f91b7637086dd2046525a9fdc38f1929470e08095170b6a15442a684f903ee470c9fd48cf89fa233aa90c5510b65233e08088cf0919479608095170b660e2447387d31f62231c35e91e4a8b35164479551f80e64482a8ed30b007e0f7c3098784aa3707dc0fc85570a0954661a983a8aa2f16cc8be88e6aa2b0fb421455138dc2128a971c35518d925160808533215e0f9447392e3118e2512a88c3972431543e1a89186926f) (ReplayFast.packedGroup 6 0x407c325904103ce13948aa87ac9167056456a882f86a20d645f1815915aa14c45ad817d072a46bc294900118ea01c40c78529035a1e144178635116558962df93a8a71b056456a8b5b107220b4860818f2b9d498e2cf858509aa075c816878f24c520de41b8c9114ea325cb118c5b16b6056456a817d0afe14d42d888eb105a23a43258c6b04464e340c785292182139e1a8835909ce2f8ab11cb5b02b22b54b10c17d0afe587629a89430b6157d60eb9294a547056456a853516b616542c98c9d1e1631fa8a0c3fd18e920de64b8a7516b6056456a857f0a6a16c4474901f044620dc9d48c5a906f1c945ad81d7252a53cc63f4159a54620dc0ac87e491130744444415982b220dc64e8c6b2546327c5ad82132be905660ac961d192105669518c9f106e32743c48c6b16b6162c0ac8c27115e1cc427d902f20662edc1c4838d2282316ab0ec837193a31ac9518c9f16b657d45ad92a3193e31ac0ac8c27106e3274b0e838d2a9a553c4428897039a0e8c1978331228e587e86e903c906f20dcb07561da12a316a41bd61916b615fc41b8a7502b2309c2968f59030a40dc4748725203e192c0f384e5018e034406983b7181647fc63f561b8fc2087a41bcb5b0fc2325c0ac8c27106e2edc927961997f2324241bcc6b0fc220dc64b5615906a407c82688e90f86584e27d85b082b30564b098c9d2c2a2edcb0bc19d2b5541be44b83a482b3056464b85bf20dd58566358b5b25461fbc64f561382b2583e3f08c96919f1d1cadc4159ac1e316c9518c9f20de31ac5ad857f0b66239c0ac80f72a362edc08b85ab0252048c08e88cf09a1583e9518c9f18d62d6c2bf9607a19216ca467d2a3193e31ac5ad857f0b66239c0ac80f72a362edc0ce81e127b2023cb08415998d64a8c64f88cf14ea583c62d9607176e0e3c0ac560fa546327c5ad857f0b66239c9bf960e82b3233c53a8b5b0afe41bc2d988e71f62581c5db81d103ea063cad581592c23152c1b381c8ac0f0674108938ca1ef16ac3f248cfa546327c6358b5b0afe16cc47990cb119e43dc5db9603833a573e1ca91aea1ef04b49518c9f18d62d6c2bf906f0b66239c7d885ab03e20e3c0e8917d03ea087c9be8c89031e1af487b81c70a26152486cd0d9094543de6358b5b0afe16cc47990cb06a20e9a837cc6b2546327c5ad89fd140243dc64b857f2c0629d48378bb7043e0e3c0e891352a2e41644448c5b19121e1c64e81e1223632447ac88e711d23ec4a8d937d0c9607d407b86bd2c0e063c25092c91ba2144cae7506f98d643dc64b8b5b0afe16cc47990cb20de4a8c64f8c6b21ee325c5ad857f0b6623cc8659611119f233c62d5611a1ee325c5ad857f0b6623cc40e83670a960674b018a75235e03dc87f5603ac06583ea9f8bb6ac1b57c462d553f8a9654fab01cb5b18d643dc64b92a3193e15fc1c795ef92560e9287bcc6b2546327c5ad85452bde29d410b85c10b2232741b390f72beb1fbc5db55ef98d64a8c64f8b5b1d1e084c5db838f03a257bc63f96031f624df40fb86bd01ee0404afa560398d64a8c64f838f20d557be7478b5b04262edc63592a3193e162406995ef0fc23272af7c1d1071e07b441a8fb1209a48ac2859190a9771d34aaa52a3a54631aa897d2830cc920de0ce821120ae27f4500883700fe076c0a18206906f20dc63a8533042206748978b5aa5472d6c3ee8c972bde06744fe8a012546580c53a8211106e31d429994bb225f070c1a8912f1d7552ee0ce821120ae52ec03f56038faa2d6c3ee8c970afe583462d85b311d2407c0eb81ed01a631fc063904111ce166caf7819d193a1e348b587630a961eb439296030d0e420c64884d5223e224c613843506ce12040e4930b0f095836af7819d073246bc07b8b5b0fba325c2bf95f98b6623cc40e90cb0a96533a951cb5b0fba325c2bf95f918b657bc0ce8399235e03dc85f8a752546582eab285b2a54757bc0ce95f918b60e648d780f7217e29d43ee8c97254632742a59609aa5e580647990cb103a533e1d4813706a2533a951ca7516b603449518c0aabf35804afc5607818e2d6c06880d3181631fc357859708fa1ef41db872509c5581607b906f041d58065ad81d70fba325c2bf859b0f1a1d8c2a596032a5e239c474901f208249dc3d6916b018e1a1c3929083192213544498435089e5802b01c7dd192e57bc0ce85a70ab614ac1f185610abe0e6c3e9820f0d7a03dc24c8c8924ce54ba913c1d101a6489aaf7d5ef0fba325ab00c47f18fd57beaf795f98faa3272af7cc6b0ec62d6c5db857f03a227f450095ef0a5a43ec7ac8c2711ce23a447588c7203e410489b81eb2bf20e24ae692190d7a1b7c36d86e30a960d9c8318c890f0a18d4905865718ea0f949ca95ff8aa60ff4afec4e10f5557e663594591eb157be6358b5b0ec62edc2bf81d12bf229d499b8b5b0afe0e24ae692190f3a57baafccc910a7e2d6c0e889fd140257f41c495cd2432419c8438c7f2bf254baafecb5b2bf715fc0e89336abf323a480f9463060e302aafbc0f70261139e0d684e700e21c948008c74abeb537c64455f380a6015c7ef55a5ab4a225aaf8c117275157be8f286e3191157b684f8be2abd7206c44e51638a8e458aaf4c19b20b9579e2b8856109760f2caf355e396b615fcaf185b0abcf039423d55e58796022c21555e383be)) (q (ReplayFast.packedGroup 6 0x2d6c60584ff0b16112ca2b80d70d6e440c41b513fa2a21eb2881c83b107e23044a087ad0f52154ca17483796b6035c225858d008e518c0e88bb723f2400c10a95692af2374a27fcc9d192e440c0ac8ad516b614d496c88eb226e23a4820901f11ce164c63f85610abe166c2c58837227e327c3b18c6b22aa2edc8d98c0b09fe0d44aec83890fa61af4a1e86e318b632240eb878d196913fe5ad859318fe14f43a691b318161d8c3c2839b09fd422618b8241069513fe31a859318fe157c2ae8b5b0b16011c4fe8a010fa61af4312918918b6075c3c692770f5a11442278cb51126322427f9089228146269c09188a367518c2ab9288a3134b4415e85ef0c1213ca8aac15915aa2d6c29a92d911d2407c0e8911d28c60e248aa95cca27f056456a853525b223a4820913f18d54556a1e8c0aa27f056456a8b5b0b1654049d1888928ae316c5db8395287920de0ac8ad516b614d496c88e9203e011c613817b24aa453462d8bb7072a045c107818f106e49d2888d0690622515a881cc97193a14f4156815915aa2d6c29a92d911d2410480f858b184e05ec88490f1a3521eaa872c37923653d5e3ce87e49bf71614a584dc18b1a14e41564a7591a6155c8c448b3878e10a23aac1e70c93407ca4a406b8752440c0d5404798d6011c0358b5b02b22b5453a87e10a861f7464e8c9f0b1640f449f8941107a20c445a88d721960e7c61382bb03ce07ac06780d101a603240e98c0b18fe163c3aa81ab06b22f8c120864918ea14dca5881ad192214243a691db07fd19261fb84b70cc63b0c79e9585257a19223aacc0b184e056456a89ff13f601c4037806718ea2f8c3f384b70482213411c8ec2873f0d541d442bb8a86056456a8b5b02fa32442c682ad8e9a420a07ec0c90fce228c1e240f98e9a53ca023c04700d6056456a8b5b192e15fc29a811311d2192ca588c9118d6088c07e80f9184d03f60ac8ad516b6044c47990cb11d620b429a857f02f63ad462d8355035e063c90f839e81f30564111806b0e9a3a5a023c04718fe056456a8b5b192e044c475882d11d2407c4738fb10a6a15fc53a89ff13f62edc10d819303a244fc91b81f3191203dc07e80f91ef231d403881ad02da05e43f6886b03da03446058c6b20e6573415694a0808f056456a8b5b192e044c474901f14ea011c0e89294808f056456a8b5b192e044c474901f14ea011cafa8c5a808f056456a8b5b192e044c4748a7501a6407c0f38bb703be011c6e085a9116601ac0ac8ad516b6325c2bf8535022623a432594b1192229d44fe8a0102f6309c7f18755193a4b046058dfb07321e74450838105760af48c990cd1fde0c6c7fa4dfb993a325c0ac8ad516b6044c474904100d640f464f40479b822edc53a8b5b00d6056456a8c970afe14d408988e90c9652c4648804718b63d5c07b8dfa808f4a8c0234f57992e29d45ad815915aa044c479881d01a604cc032806f17c601ac2bf853511d2192ca588c911b8214ec1e7844b0cc6478a6fdc22327513706225815915aa29d463a84d300e237046fd803b1b6137ee0ac8b5b14ea112c26980d31bf5370653a8b5b01a6112c26981591b8203b46fdc2231ba1370653a815915aa31d40388011001202746d848b394ea2d6c069844b192e01ac0ac8ad5116631d426980711bf6370401d809d002203b2459c06b02b22b545ad857f0a6a044c474864b2962324429d8a7501a622f480f88b30aaa3d5c47ec3b709e522ce94a8b5a80d72d6c0ac8ad514ea01ac5db819303a222cc47e8c970afe044c47388e91f62407c87881f291fb29d40ac8ad5116601c463a806500d62edc39288fd18fe086484748fd96b607440ac8ad501a6400c648817d0a6223f488783b7106a50b43fb8c88916701ac5db872514ea4394648900314ea2d6c4598c7f01a616240358bb703a2056456a8c972222044a459ca7500d62edc87288b3192143965ad81d102b22b540c9858502fa14c40d68829105620b47d8901f0c9623ac91b910f21ca13940898c89018e31fc1db8c97087e163c253847aa21f16140be81e8800b161480f864b03d213940e981d50bfe0012880c763200122b63ee8c9e80d7455403588ad192d23ee88781e6915b2d6c648815915aa05f47198b5b02b22b54648817d09cf16fc72b406b82b22b548aa8c910a622d6c0be858509ce03dc53a89ff13f616ac7ac91972c4623a447588f30bfe316c80f882d103a4404035822311f601c403388ad271b074c0f548fb82b22b540d6818f212d01ae09988fb00d601c403381d303aa0012880cb5b02b22b5453a915519223d64474901f02fa44028aac4e701ee5224094815915aa325c3928b5b14ea3224aeb811311e620748aa8c7f09da50d463a515582b22b545ad811311e6207447488bd11ce231c0698437105e122c9c58133076e0f8c63a80650a7610aa459c72529e520de1aa8c6a89cf1c9441b900309cd20be2c480d31efd139e41b8c9118d6056456a853116b605f42c2872514ea1f743f08c9f193a20bc62d902d071a20d441c901f209a20b4469889723220e8c3ac850b09cd20be53a8b5b0a86056456a817d116631fc06981e71072234c93e8c7522aa3224417938ca2ab12b472b48b3916632247d185272b9d22ce3ee8c9f0fc232743c48b5b0a86056456a853102fa1614b1288b3072a46bc0c790c11056) (q (ReplayFast.packedGroup 6 0x303a0fcc38f03f150d634787892a021b14a698934a74f22fc22b528fa51e4e7a950c19d022e081a86ac3a906a256c20fcc6c5091a04040fc4c018d1e4a8259dd22d126923464688c00967304a49d44b35892e4862599d0d50f8923461de86e7211e50d49d38fa701e21f8435b8b33181a29744688c0296672ccc59a8b392b661f7459d54579ffa10caa1ac3bd0b2230348478c030b6e1b9c84785910d6e1a3c74f43bd8fc60ef2a17c1932a8d42ce29b90b2a85b468c0e1540fa5ba4a1a367c5250ec21b3a9edc1d10f614aa626e92a8a71b3e0c94a4e759cea09fc7305075a0ea06b29b5c329069e002c9b5537d805a550a998c017004206949e15321ab7a36720f9c1f311ce13f42d8531da03e4a52350c5930d414c6600e802103ca492a98bc1d121f54b062c29536a57b162491352a383a2064c8764da380e2368c86152539022218290fc4172bbd478e2349172a3b721ac15a46438c3e09e432145c98b921a1c16287351d1a462474751b9835200a403e518982aa11a407851558e1e055418a47e7845202c402587e68e7313842fd8738a2a30b149b9473982ca1ce434a957aa2831dc4ae551118a7e41f2322c27b0c8942f64718646a0d700ec0a6921a8b93529c73285c904de0a6414d82891b163a4473886458c3e0fec01685fb2ab610cc34986448b931a1ca538e650e6a0104162825126ca4fe474885c91c6540c638883148b933a5c19582c5206200dc2fd8ff30e76567c45586910b92241c320503187ee0fec8188d8a9fe700dc7f9487582ca21d2818c14d2b1e03aa454cfe5006e1384454502b80a606e404d4c9184ea187c02793188c87013c3214925851e42f2429c3f708d2475209ec0b502791cd66488dce8c0318041fd8281277a214c42b892511c61cd42e48646a00b529c749425f8e06097a76ac61f0c8528fe5228c91147e0b143088d8b1d7700f476a4c9f807e48c251fca3f1489325e30f9330948b39e41638e64947f325c74e8e8d192201941628e33148a327c73f81c3147d327e1a2829703dd2de698b8646948b2de474b4a3f8352291406a80d7147d291652280d1153132763dc82c528e1325e1628c9117f251c2648ce93059639e25bcc4e114e2034406a8b7899130b1407848a99152063263fc0930fa131d608081d101a204d440988152a96407ca344c6b913244dc4168405880a430a62dd2011211309e1aa92749817202c06e4be39f7613ca5dbd1850391211e1c7937c8a0715fc0eb80d126390dfe281850106fd1236425894d108e233408086c509192d6ea6f86bd0f8d14164a388430f1e141481f4ad5871a3aea500c223043e06748d7491d8b0a05f41c5891c93ff464c29549fd871e27ee9bf906a9277076483647d18a961f4246ac43727b522b68dc8f588fa30da40e54715a5da491a336c1d120da0e942858895112e413480f91090f8514362bf84ff81a2582a15dc17d09c9001600282bb16b6056456a817d2c310ef63f082ba800b0aec002960e81cb0e3c88e400585760014b0c40cd8afe41da002c15915aa2d6c802815915aa2d6c00288eb022500160ac8ad50a6a2d6c2bf804711a613941db8005191203340d6806501ca31d41f584b1022b151c21540e596b615fc0ac8ad50a6a13941db82bb008e27f4500927d18fe044c2cb84ab087e23a408a847b203e031c07280e103d24c8401181d7176e13749c78c5a819b16945ad857f02b22b5429a84e5076e0aec02389fd1402064c5db8119019a31d493e8c7f0b2e12ac21f849f093a045423d84790c5a146407280e10d5244f48588574819b011c0ac8ad503262edc08c850b031e14d45ad84b11f42578c35e820f0712033464f87d10a8e56da066d40f0225001663583bd18ea2d6c2bf815915aa14d446984e5076e4a043928005218206b41a8835900ca57b2002c15915aa2d6c08988e9203e15fc29a88d309ca001401981e6800b056456a8195032223a4469928116b615fc29a84e5076e31d428685ff0576011c4ff89fb09fe31fc00283c10976031c451847d0fce1abc0668c0a89ff23a480f88e7118e056456a8b5b0a1206440ca90b7091602bc27f450d82b22b545ad82bb008e155421a843718fe165c25d847b018e494c88743bd96b615fc0ac8ad5022623a480f902b02b22b545ad811311d2407c47388c707ca15fc29a88d309ca0ef494085ff272a469441b80af271a13fa057c0a9015e443a27fc4d516b615fc2cd8047025a056456a89ff13f61fb440784ff0cda45d438a850c8cdb15fc2cd866d0a1b224c0e8810489ff14d42cd8621020a064c28642bb808e04b40ac8ad516b627fc4fd8c9d0b1613fc648817d0a620aec64b92d911ce23a447588c7203e192c820882d221245340f581e709ca1eb42aa81d303aa031c01983b70d0e114463f847d095612ec6448c75234a20dc3f6880f020920de025819503590aee6358c9d09fe324415d858f18fe20dc3ee8c9f02b22b545ad817d0b16011cabf8bb70f92322421b92632c1920de2dc82bb993a011c6358837042a0aea41bcb5b193a011c635815915aa13fc648854302fa3e9c4778c7518fe40c493e83b917c6235446988c11276444227fc4ff193a011c41b821518d60aee5db88ad16b6162c0ac8ad52b9255fc1aa82bb184d20de27f8539008e23bc63f8837060e011a881c19303a20e3c1bf4837993a) (ReplayFast.packedGroup 6 0x1d8c2d381d112d64cc429e8963206627c24b5c1d10b56212c4f487d50fb616cc47488e7118e1d8ca8886bd072e25aa4bbc3970f3a169c1da84d9287a15d24b5d52108960014503896b26da4e544dc8553287a39424b7d5f1076a13649c7896f12ee1d8c3ce908b24961af450385ab109616cc476891b138e4db400249c7a8be26e24bbc96f076a13649c790f692df1f6c1d882110b56212c1da84d9271e271c260868713aa16cc474901f2082281ca8087ad12ee25bc88449d58b56212c4c6898f2a5e1e24a6c49c78422003c010801d002e031c4b187f3022623a480f81e702fa05ec4e380f913e125be0bd896f13a9429e0378136a143064c08092e5296d07ce2bf81d102024b94a6081f2a0b31e749258399287940ce2bf90f29f9720f48a34ef58b7e397a728c58b07620ed480f904103da47243d64e398422067471c4e458b16451c41f894120bd38fe3c78e3d871a1b145994d27a5c247c46934e3987364a6263fc211253128ce7ac88eb226e23a445e85790a660f9421b83b92ba2526a517c78d0b3a10dc94749cd886e1624a3180d7238926ae10a9466931301c44f24971aa421bc24b7c3b102fa58ac519433582fa27c2198ce451c7a0cc419a8e3e92db0ec40078021003a005c4d2930d1355212e42589890b161614517496b93ca3bd44f3484b8afa212a0b1c16313c5256e47789e692a3085447746378e4a417a1bfc7632661058e0b186370fc2281a0b1c63702c628f44f4836d001e008400e801703ca1fcc2c587dd0f1a1e942d181d906da167426c8e51141e163c1bf843713cd1e8e3c6858b24ee451c3d6802f015603747e593468c6f1e8c4fc41638f46058c4a8863712b627e43f1815892b725bc3f1897092a30e344e68a0e8c6f1e8c0b189e90b3a18dc4b785432c5a256c4b681d709aa161463f8951042a23bc3f0896b12ea10dc3c6928e98ff256cb16896d0b0a075c1d29129112a225c06380d3294241044b589770b1e1f54a8189750d0e4a4a31bc7a313d218dc4fc49cf842231fa31bc50504261f842a585a9033a4f0c3ac83b1001e008400e8017141e281c3f991910b1650d481989e70e4a423c75689e50c6e27c23d1c7a3001e008400e8017139e4eb2518c38d0979273e3d189cf146238e45079389031e40fc7d888e71eb216cc2bf90a09c730e2c8994a318f1a15f45188a3d0716076482c8a0e947b003c010801d002e4eb2518d389031e003c010801d002e4eb449dc38b1275273e0b189628f47058c3d189cd8a0a258a3d1c1630f46258c3c685a90a9606749e1952f11ce413485347a38f46281a425c57f0af242823d1c16312c6152c2d4819d27861d641d8930d141e27c43c7838d24de3d62282c19d271113be1d88a31261a28e20b1c4ef02c627a21bfc38d0a0a0dfc45b44c7898e499225ec78f0d8a1f120b1c1a7097a07c41c5907310962534b17891d223a058c51e8a2f0f1e168c2a190a72661058e48e89cf02c658b451944bdac5e12f44e68a3d0f464e8c5174a3d876228cc9868a3c945f0ec451749cd8756283c3c7859d205a20d42c284d503ae224c21c901f112e20e4469904d110a14c41c687c506ee1f0c1d186c90eb6269e1aa94fa897b12f43d183b113e227e4507838d139a41123d1d62d13e112f60078021003a005c3f9878d2076160c26a85e906da17943d287a30b3a075c816817d106a407c41f904d112623a44a0843702261eb434389a72c3a1e3485385a90f4a0db41d883b509b2279c507858f08f20e343e28e51097a1af471c50a78eb2283c1c687c29c7358940fd8005141e28d63628e38934f264c4d189a7263e163c98c4a2f946a4c3451750a18762003c010801d002e2614986898c939f07641c590a720e6210c820901f07622624816916b145e27363928fc489df13bc3ee962f02fa1614b0e44ef89de27c22bbc359075113be3b185a707624c3429e93c3031e1f7427784f32c5e15dc392874d139e417c850893f02f641ec08989cc939f273c9719275146958760078021003a005c4fc961d0fe542864fc89c70a6a0d5485092d8ac5f003c010801d002e1fcab16c3b123f140ee298903aac5714f43a684f2ac531d3475e56278a7e13ba925c5a903be492a75ec53f09e5391671e8e45065e0ccc75e56258b46150c9e15561853e5582802d0051cc943ee29790faac4715ac2b2852aaacb55942d8561983da04cc8e3c1cf238d583e2ca907c9aff3864705827d1afd56a60a980f08d4756a447446998d461a629dec33b27793e4e1f283b91f254856089817b2429583616b8eba8d9b0a7472146698ce21b321f3c3e507ce22e231bc9472082160ca6a89491236221c3c7859f09aa075c0e6916b06ee22dc9cf87ad06e61c5c39683af0cd202cc158886b10da23e445d86c90c6e1bc2afad07b2a5d57b696c84fb232123fe113862311fd4afe95f8256abc74a0c3c24c7f833a31faaefc59721c5575e36294d2915b1b1445655cf842a57c29e7d3cf0ddd57360c791aeab931b1489355b78fc23032abdc17b00d5466e094919a8b5b0f942d6557989c207aaa7dcdfb057617fca7d548b86aa522aaa3c8292165550e3c78b32aa6f15c423c51c98d0e47229c6d38d2a9153e606995491f06079a824c847209152c60ce8211212d529e2d884fd207d528682688c70d8a53e2a38c19d040e0be410454698fba))))) (q (q (q (ReplayFast.packedGroup 6 0x1f5e3eb880f192525662bf85b311ce3ec4a9a8bb312b22b444bac19d2bf1208e0eb878f071a41dc0f6837106e60e8c017816501920cbc158882303152566089857f11d2407c83b88f3103a25d4002895921be54f24acca71022e256470e4975822643244b7c7db192925b6371819d073604a4aee820f0a4a463a4acc57f0b6623a48208959190a12ac63d939f192643244a849598afe16cc47388e9208241345188c9512b653544ac495b860e301a4acc7d5192525463ea8c9491ab301c4448c950b161e741cb88d524321b8c64291e5129f0c1c538490b8152040e081901091ab22243b18c94915f1af43718c85109754849b6480f98ce1f6c64a83a511122ecc0ce8389071a315c0fb91af14e203dc28686eb8612301a352cc670d4a41c4afa889c8d4b319c4448bb3033a152c0e446a38a4a57822f2c52d115d07a62c280cf030607a22efc57f242913be35192e086ff034409a433586a2071a10dc17d1f1907de0ce8c7e82c703dcab34047808e28f44f184ef13d2003c010801d002e1f8c9ec837f141e1f84503897f0b160e3c36287890f8a251c820950103f250d434389591b86279a076c1d103ed011e07689f90436058c3f1804682c7058cb1689e90bca177c37387dd0dca283c36282131dea258c19a897e87d30fa41d441638436058c3ee8a0e82c7058c4ee87bf12b21f844f485e50bbe42541de86e70dca281c00780172b66279c847809d0d8a36444c4896289df03b44fc421b81da058c4f4821b09de1bac35287e10fc657c450b95b314311a96375816301da1a92375c0ed0dd513be27786eb842a27e2277c4ef0d4b57c450a44ef8a86256a229c54312a10fa693888988437086c1bfc0ed0fba27e210dc0ed02c628dcae78a1a81db086c076837f0d4a0fa43ed8a0e87d3279c51a81df13d215ec21b81f1025a16ac50787630faa422c3ce89770d7a492c4df949b2a4216642d984df11ce23a446388bd20824a9485b845308ae0fa40548033020a203c45383c30bea17fc37587a909dd1a960b189dd043603b41bf89e713d215ec1d894b112c625fc7a888e9203e1a9446a85570f1240cc503930d13e11a9636284d9861e0012263d5532a110dfe10d89e702c627741bf8005098e1d8c4f487d52a221af43528a06898f00144f48a3d0af616cc47389e3292e283a1bfc00f0042007400b93ad0fb6278c50780ed098e27941c7930911ce41341bf850b23221f7c503437fa612239c7d8800f0042007400b922b0fe503b610d89e912b203b426c884b06fe26b4515857b244e263246ac57b086e3b7ca6987c111ce584a425c7df09b327a44ac85ab07620ecc26784d90f4a212c08089a3135225b43ea8a331eb226bc4d088ed0d8a151c214891b2481212e26c85ab099e005c00e812b13d225642f285df11aa1f543728e2d0d8a212c4d748d58b5626a4425c21f1c0913662d584cf002e007409589e912b2058c2f285d70d62136487b87630f3a212c71588d5135228a42bd91e491ab23548e18491071250ca46ac9a30d1e26b2425c101134626a44d695110d7a1a96a90918a89b3175c2f286b1142628644ce8a1702021a3c715415994024ea2076c21b0d4a28d44f489590b56003c2f2801d0bbe1364076884b099e1b9446a89e70b5651940ac80d501a625ea0accdd11bf2088c362815891ab003c00e80ed0b5628b44c780d30b5e374407b83951401212e3ef84d98436136450346a5946a13644f485ab07620ecc3b187db0faa141484584cf147228ac4ba86bd0a6a349ca9086f1144e18d42a3842889b328d43d285d70bca136435885ab099e1a9474f89bb20b21f92352c6a50b56088a352c7a509b216ac28287e489b327a44ac837f86fe279a1d5c547085d0dfe2be85b311d222f446a83091371086e10d86a512b1086e10d89e9146a0dfc1d58a0f23860e3c4f143ab8b561d8c3ce884b23c90dfe00b801d06fe003c01093ac86ff28d435289e9212a0ed426c938f140e0dfc2828a0e86ff16ac42585b311d24104473904d0b52152c0ce93c30eb2112c3c487c30712280407b837f0762003c010801d002e1fcc4f88593109241f21bfc7890b56212c2d988e7209a1f0436486c70d8a23a482083ab001e008400e80170fe6253ca80903d0a1a17e434b87271215086e4b1821b13aa1a940078021002e02742d5801d13ca1fcc4f8807102fa088c6c0421b8b56086c35282228437086c51a85350b56003c010801d002e212c4ea85b111d620b41bf83350fe50dfe2a383b10766425c0c781ad00ca01bc21786631365086e51a86a50b5627a400e80170256212c4ea821b1306151c824898512f226940be896f1a360dfa4c2c5350b56212c2d888e71f620ec40078021003a005c08090a1032645f491b8e031bfa1af41c481d1130a262c27086c51c0e263c3b59218930714d42d888e71f62003c2d5821b002e02747288193246e25140e889829ca326844bc89a500e23942824c4b924c939460be8d80946b058c4ee46a582c61a944ee496f935e27a42f285df0dca28d44d4496b8c7e4482352c00f0042007400b87f312de25ac4f48e51141e281c35283b1000a281c362930d13c641244f84e5192de25ac507888913c525be4b78a3c92d725bc0078021003a005c4b593ac93ab0ec44e3c59326e125ae0078021003a005c3f985ab109625bc2d988e9203e) (ReplayFast.packedGroup 6 0x41243588505133541264be8ff313e91ac63a487dd0a7a1d8c1c4879b0f2215cc2b585a7212240fc0ce82090422588c941820f0c5a0fb41f887db000a1344ae286b102d62354900503f8a7a2c4c5da8ff38b16405cab54fcda6e2420c784861328063f5249bc937075139760c792748ef739341c48e2b0f3a2d345d48fcd158e0d547f9853d169a2b1c0bd8c571c9e1cc43bd8e5c9fe71e745a68e2b071239345d48fcd158e1e1c7f9903b18ad3fce3ce8e2b169a3f34563858b1fe61c943ee921518b13fce2af90829f9b162c3ce87990f3615cc3c3855f033a08241098c591262315c29f87632c46420c4ec89dd0e4a1d243d585ef127e0fb483d90af18a1393671587990f361e743c3838b13ba2d344ec858b1c9a0d441a9835526722b1c48987630a961f743c28c590e4a48443d54e4d8f3a0e2c5a681d11c563f345638ff318a243ec62b853f207e393280bc58b0f0e157c80b503f8b161e1c2af853325b223a480bd04121e13fce2a481d10b160e2c3ce87870abe0ea444b901f2082447c3d591a918ad3f363ce838b169a4a8c29a8e4d8fba3162715ce4d1c563f343ee821c9f9b1e743c887cf1fe6510c7454e2b8f221e747e68e2b28863fca7e6c7990f3a0c8a715d03f0f22393471587dd043e0c2c5f24e2b86a6405c137854b0ec61e643cd856b0b4e40fc0db81bb037e4f0c0308e2b1f9a1f3c7704fcd84de3f343c8855f209209ec13a8d831b2606147ea9371192541263e78f2c9c571de49418f17045a38aa81fc7cf1d15405e3e78f189fe71e447268bb89fcf4a0c1fa4e4d87363f9c7e687910ae63fcc80b87dd193216ac72690aaa02f1e442b9819d0426084410780f7193229dc4bac57f12e94046b0085b29fe71e743c88c5c9fcf1e743c88c5d0ae63f343c88fe71c9a1f3c1044e4d831e067456b83551c993f9e3c887dd19313f363c88b5c979f221444a48d185023a9a3e8c7dd181e23445e783690fa21c94adb8b31205e56c45ce48d1ab6e3f3446847d1ab6e1f4459887ef28d13f363f78b308fa31f445e788d18a962e740ce8213212a2ff43ee8c0f077a2344adb863f1f1a300c2c785c1094e301491695c89f1b1a3ca00939e9ee3075c51747d196621f443ee95b7181e1fbc5ce47d186d2067410987d11d2e39fc14c8e6506760d3c5fb4f6b872a480a6bbc78f071a24be1d19047125e227265accb51aed3d46054880b01ba037c07f81750fe919661b286589e4711446ae4ef58376028a76fc419234539469798d009c5b15a426b855b1d3a3f1c20b847e9c57182c2f74e079106217a43bc87710d538164518867268d380e0a08e869bfb147428781c89bf718543c24df9807e52a26e8c85511563f926e1c3f70145364619f933e9b030bec2514d7b8c3a191a6b8c2fb041d286e1fd8a1a9a4f2f049a54d1d9a3e06a46804cfd99fa06a468e45118a1e144203bc27300560ce40d480772b05346e42e82648d97188c995949d0d95339e38884d2996b11446b84c7f8a5e434256ac3a7202e1f1251ecf231d9a390419d8e5c947332fc1dc8cd6946f539c2694a358ce24cd47e682b094671f94516c7730f7928ae0ef923a87870fec1e1492b871e24aa39dc0370e7528a6294959c944f0e647b54a1b805a556a50cc6032aed285e0139340843714b410d4a158b165402422c53710890aee29882ba942714e4a0349e982ae55624c4c6031311279e16f8fe693cb09f49de49bf80ca35ea153c5311bf5070615381c0937717fc7f949af8afe339a366c03d0d9926b6170937293530b9c97843d38b260f4a36ec5970db91b4e2c986d2934b167465a49a38b2654124d0c58729d526762d29452931f160c921498d8a6a445a330c0970cc1262e1c79348931300e41e249858b1226142aa855328f24a524c2c58901a6115ca1f88c10aae24f43d647158e2a42ba4c1c1d1284925fe83683a509fa53b24bdc1d90afa4cda4bcc03b2435253e01d80b926d1244602183e108ea4b1491848d58b26532a457c5ff2b3d20962d485750a3a0822411c47f09a20f2c24047d787121f5464987dd191e319c3ed80050ec61f5c62b9219104629c485f8bb3115e23545ab48238fb6001463383890faa324c3ee8c8f0afa16cc47990cb11da246c40e854b0ec6486435e936d16ae23545d9819d03be5814a6747d796ae062e2bf81d703162ecc352c38b266d062e3eb818b14e2075c2bf86a5192a1e3c1c6961503da03442d988e711e6221482690cb06e6208c33887c48faf044c4738fb120e62ecc8648c950d4b1d8c3ea8c930d4a1f5c64287f18dc657720c5cad103ae15fc4f589ef129e2ecc1c58911074625dc47388e91f62407c81f953520ee07b40c78197033202a401787f1104a062c1a98bdf012647d24bbc57f0b65253e4a78e391929253e3c7838d226a2ecca9f89cf18462f7c1a98f7115a91a96538811713da27c44a7897715a206740fb8211040e415c1cd8b5703b6325403f86a492ef301c29a92d911d24104a9584d892b34e7c3d147cb87361b8c09495dd0f9648fa3ebc57f0a0616cc60388f321960ea43eb8ad106b20c145ef47d78afe16cc47990cb03ae23a480f81ed12b20ea41a8810117660e6c063929518f623b448d8503180e12142d5812d13da27c40ce96050ac215c42b987d7000a203c34386ad0d3e52bc377480f890211fc26884191f21)) (q (ReplayFast.packedGroup 6 0x43c15f410382061f5c4ba4a0185de0e0a4bac5ab17664254a588395140203dc63394b112ea29c280ed01d2c2144c632b920a9bf754fc5d9498d8c1637ea3ebc10318ce263486187d72bf5430e64a8889192526363ea84828c7749944894483a7f657ea081c4830c762b440818c568daf1d8c3e941038b56324c5ab811311d223cc47690412196246c08181df072a42ac29486d7000a1f9484586bd26da226460346d78a52319c2bb8bdf0dae324c64a903d0e4a31aa081cb57022623b448d88e9203e319c2be89eb13de14d45d980e5032607448cc914d192a26340f680a902f205b43ce87630fb61f4c00286bd0dc632148f2936d02054116070913098d714a428b83650cbe1e124c6c389072e26325e5c527235d2cd6a1285572931263688e8bca91330adc45046518d1645d2241cc7b0c762d5c5688c5712a2319c08988f3219616ac0728bb303be1e5c4f68c6713e2165c3a38f6d0d521a6c84e83a9074a49941a8835907123d945ef8651090642aa31dcb5715a2044c475882d11d2407c2bf85ab18ce308c1aa817b24ea57644c681eb031e0e245d981cf215506c606881e683230e643ce81df0a4e149428c8b35235d03f61d4889b10322264416807118d6430c0d58139036218ec0c8819502f203f2413c1d7039a162c8b5914724ee441c413487d8f1215f429a904525b2413c47388e911e61d6c3ae904d2082432c3e29501074617e4333887c90830e9482388990a1613ec4204335866a0e8a8f5d4391efe13e495d4f7fa87247ac7bf4c6b80e231ac1d4543f9e8a3b141668dec8f4f1b143c485870d1e10dca6988bf126a1e9aa19c53700ea25aaa0ec545042606740e254078b1e438aa01c3251e2d456e8ad8d92a8030d5478453d984ea3b6a9decdcb1cb60b2c7235371872a4dc282cd05917b14dce1a98359157d4dc636c92c6a30b14fc8c252ad809a187c95653698a261454319535982ce069225ac3b509694d2e1fd8ff0a6930ecc1da849b008d45668ac8acc98ff02e416145818b0231fa9a0c0392673180c99f44b5876612d402346d18db2011c36849878b3a261a736c33d1cd912d625a849ca66f48047cb4e7b8b9239ea4bcc03b12f2564a98cc129008d4bce0b481e4a5e3006400580eaa5df185432d52e9807a094273ac34525d11da636f87692a2139be9778e751cdd4bbe9778e8504e239a2977c27504f2398a6c3cd8504ea361a972ce7f1b160a0c74852e3a48a3d52970c58f288d4a3e962928f1cfe39f41978e32a58b39fc73283391c654aae2cb94dca53315c42b082e128e54a4e49f883d03cd4a3e92d8fbd00164342938c97b17c949be0cf94e2a36f1e5c8db5265863a1c8a27ac59309e9492e25d86af08f9490e2a185c09fa717e47e9497b92f62e6291dc57d24224e7a918c44f0f4525ee5f08bd717b20e2c4bd52278d1e3cc289dc43f227547f61b28097213d45de2bf9425074a14340e791768f171e2c8fe87aca2ef03dc8bb51f186d247148fa51c9839247160e191c3833a087a8d4c8e92a91463e1ac8353154d46361d28895113a413483d95eca2fb162c069868f1e624a524a1c57f12863d6289fc6a9090144ce0ec838b291d3e5628d8f95213943ce2c5918ca1e3084cb0b50e79f8e0d3a86fcf8724f906c629b9137105a06c41ff4a2b873228aa868c34327d543262fd80330781429630882e31d76119c1718fc71f760a6c21850a18bee0a046cb5049858e34ea81fc5d126b13fc613d8ff08e7b1cf43914ff38b2e11fa7f8c0272839106e304841b2b8e14aa7e6c53d0a553f2e305829b0cc93e062bf956d03cd3cc62aa8557227e115a729c1d70a9d369e6d68da506de369a4d2c5392105243eacd8e7c8f23039c23f45e59f024e7a115c7dd1ca626942a5890f0f2208ac3c38c690bca3fcc6334f19aa562562468c8d11b3926961158c1b04562b2411587dd18d21e44487925513493ad680b92aa9ca708ac60d49a584561e74627490f84562d3a45dc57f2556407c8738c5c8f2308ac3c88c6c90df075c2c489a5106a439a337c57f1d6909a6005809e84571e441348c291e32394c2b987cf214a084c10882690a96297c612952f11e62074865819d0ae6083c07b94ce816708ac0eb857d0b36407c4439041116e509494a83730f561eb41d7866f01660ac438b85f910d621b443788f91176243c36186969e331e741348e4d0f9e09a47928ba10f3a30644bd8c249e1b4f343d64e538fba1e7413485731832309459e8abf0226075c47388e91f62407c83990331742308c1cd90ab0a2e405a726cff128762e8a413c165005e209cac4426984d21f3c3cc879d1ca63c3479883371c993c363cc879d0eee3c641978e4d86463c32468c8d11dcd38ae03f81c4926305fc54f477b8f0a558451e46b1a5de3c4a134ce2b0ef61e1c13486b10fba24c42c58fcb107e25044c78e4c9f97075c88f90e715a11ac61348e2b0ef61e1c3ee89311c9a1dec3c38e2b04d21f7449881850d6124c65ac893116ad39360c58c8e8d631f5c4c792af127e3f2c5ac42698abe14f4841879d1c561e64191877b1c9a1ac4134823112be25f40bd8e4b06de391a134c7dd0f3a38ac3cc83231c9a0e24358903f0e92157c82490910a7a1d8c3ce879906461e6c2b990652156149c3bb87730c6609a47e6835320b30d54559504987624dc2358c53d0fba) (q (ReplayFast.packedGroup 6 0x7442c289f5190e418c9c0878520ca18d432b8c730a5e0f943788915122e247c463901f208222d4406491d8f1a075c1d28895112e221480f904106e653544ac488d9c722ed243dcf9307ca242c24748239932493c614480d891257fc0f5443b976a2e845dc83fd830a4aba18cc23328aa26da057c7dd015e10ec18c83fc8d131d8c2a38fd90f09142688f94c110690ff61fe8ad3090f2aa43528ac687fb1d8c2c2879d2a221b8c5698a41155247945674319887602bc18c800515a614b42c285b111da246c475913711d2410480f88e7158e075c83b9273018e1d8c3f880470faa0e6c296859b09aa257c5678ad7145e54f43c6905f159a0d4444987ad0e4a138421a86870a12145c3c286350de21af42438fd907fa2b2a284c047044642aca2c856110450c66111879d063110ee057843a892f554464c443b8876001424b8509077f044c92888e9203e0efa284cc59123a2ed224bc7632a221b8c35e87d5092e044c92888e911e6407c82090cb1772295459a83a9173a0d641828b98892f05f42c28bb503a2321c53994c120c110ee21d902d203e23a4089883f1282225c3ea8585000a3264a6a83a918120d641828be088771d8c3f887d503e21efc24b879d08761a2224bc39b0faa088c3b185a709be1f4c28484970d1305f42c28c5d000a316408988e9203e410488487ad0d1e314a284c2230ec61fc43ea81f10f7e0c6421dc44b08760fdc62e817d0b0a316410d91971f021cb401983c1114622341c987d6887713440be82231c690c663b1839b0fa60bf495b40af8fba14240578c05000a2af43b1839b0faa1fc456b852d0b0a16c4476891b11d2410480f88e7110a166c096876309aa4e443448175030620345638acf03ae48ec93987a30f1a51441ba88930e4e0c6421d887a901b52643c391df26d91a2629685850b6223a4820864b203e239c463812d11ee41dc27281e703d64424393872d12ca25a457083b7018e00cc2aa81d529321eb4343868f0d122b7c06e847d101212ec47c880d15b92af63b1908b0d7a0e643ce81df2ba61f5429685850b6223b448d88f321961fc43b490ab0db6011c28b8abd030a40e45628e13a0c6384a87ec307181940e629685850b6223b448d92a4957b1d8c3f8908b0d7a1f5455e8ad69c270ea4a8786f0957b23dc29685850b6223a432584e50bfe410480f88e7118e04b488481e703d652643d680330aaa075434780dd1012229c1e09395060e2af2602c509015e2b4a24bc1df1ebe082c28e849685671a3c96d883a815f02bc159811311d2407c816800511961f5462e48cb8436161408988e90c960aec2ff83b702fa407c81689d713b6410447388c7025a1c9c884903303ce1eb4a4c855503aa031c01986870d1e1a2462980dd08fa202425584bb11f23154628880d8d864e52159c00505661f5464c42b38b0a3164816883f12825354084c307181102be09687630faa422c35e88cb0226239c47488eb118e407c325882d000a04241598c8103e21fc40578c8a8c7749043c242b3822623ac3ea87630212281c89b821b0e4a0e643ce81df2ba6422c3f890ab0db6529c6458517031e31dc935943306a20d545f287850c7630a2084c21b0b0a044c474864b057617fc0be9041203e239c463908b0d7a0db409691092066079ca4c87ad0aaa0754019868f01ba202440388a710ce203444683c105664e541cc836d03e204b43df81170fe20e4c0848c05056e384a465c0050faa326487e88ca8233046481c514f8a621eb48a7893f127a1c94418891b035e543c37648cb8ec61e741cc908b0d7a077cae9817d0b0a1fc40238c7d294e321c63983e529ce07ac8848555091223244659041226e5264a1994e2a9cf20e441d9137123650cc9b694e397c20c1460450fd8ec61f541cc84df21fa147422585990fe21a0aa6ec87b06315366a7887aa892f166424b45098faa1422860c185157d14263ee8509155200140e8812d15a614b4a9c88e711d223b4442901f2082246c56b92a521822b1a952c7632a221af49b68307157143061c5878d1e320dca284c7dd0a1200140be8bb5022623a480f904117724424a4c8837860e2e72284d2510fba064c0e8817d0b0a07ac41c882d21820d641858be0877f40b45d440af8b0a0aec1dc817d0a5a4a9485b88370a12161415d817d21820efc0d6835900f61ffc40680af0209534e2c28ac718a20ee415d47fb8ff60732a65c35900de0ea4af58130a96f0e640ac54afa8ca301aa53c4bb03be42ac08785170a4e57948c9531da63a251a59ac58b1669528662b818b191d209e4438826a93b579c7f550efa1de0ea2a4dc725230d4e9e0698589086e1fdc9d34cf198221a4c67854979ca60012a47d30f099d26163478984a8f315bc2b88380a8e7410480f91b2a8d3075ca315441a93251049b650dd8b16526486e9424a1d34dfc47385b509fa13ec8745467871a21f25e7cbcf06e151861c69128a8b34ac4900820ca5330bf4178820f25320ba2a29c0d12251040e0c58102a88b157c2b7847a8d4b075c2bf86a4a7f720d480f8fb111d2529a605c071239d21ee605887aa577075ca1251758d92199c7e95147a8c20d224bac8e711d2221480f8827a082209a0c5c18b18cd040e0818b568faf51642d941038206315a27fc6c91fa50afe2bf946509fe1c620f1d4450bdd043e070844303c6) (ReplayFast.packedGroup 6 0x19b60c2866c958b573c5dc821706ce29f61c781d120da063c82e4a6180ba289c3108ca115ae05f42c295cf2afe2ee2310ca2700ba573c31081850e624e4487984fb0a5e225c4a38a610f1240bc3e08005175a1b14a8c8bb122d22e62530c731272214c456c93131776074488f80051906236e41f89412795188651386210fde001446d95cf1742085c98995cf0b0a137c1b38baf286a2ec425992430aba44345d6942d1d31236e3f780050f12573c554830b17320d6441bc8370ebf43bca4c4621944e017431080052626320c347821726263a4c18386b68c43573c02e8bbb000a017456c83f983a2168402e858509aa05f429893db032607ac39287270e5a28345048835107220ec41f882d11a6246c4a09117035a0aec3c5835106b201941db8be7213e31e41fc83fb11b61bc4310875e944f01743f249c9831e309a4b6cc2b184a208e444882292cb25949288ad892cb507c9608b0a91f3077c1ca90aa8d87155c2aa8ad929ee2b4a0cccf5911d2410445e8585101a53e441785572bf9065e39890f280db20d42d084d5107e25043c5883b10323ec408094c1246e552c09b91ed0d8606640cb8135015a01b4a6c487b979e0e92284c8870a11203e3569324830716142ab81d30f5a24fc49e883d10e6079c16982d503061f9c4269584901b034c9ba46ed8d22135441a883b203e20fc439891b112e250437683a90f521e2c31e827f0c721c9c16882d511f202ac8ed4809a03e410459a479ba1160e6429491ae8d130e640ef838689230d4c5cc431988be11b42ba405d8fb6017206ec58509be07b406395312c2101763ee805c815f1b8c023906480bb001402e80dd015e1a2410f83190c6e08ac3b1858509221f4c1c487d6892314b42c285b111da246c2a587630d7a1b8c3788635092223dc392878506a254f2248c185184212445d0463794aa493c52f43198a5a16142d888ed12360c6429685850b6223cc865879b0b0a1f5c1c4854b0a5a16c44738fb111da246c1b387630c6e07443528adf2b561f4c0c7856f246e4f5c62a46378b0a1f5c1c4854b0a5a16c4474901f208223b448d83670faa1d8c26f899b17722ea431b917d20be1e3493987d3175e1c943d680c70abe15bc3c286872a62070a3cdc3a52756295218cc3670a961d8ca8886bd0dc6011c44686ef0462172418c468980ba0374057879b0d111fee52f83fd14ed1a26115819d0a5a16142d888ed123623cc40e90cb11d2192c80f854b0ec6169c3ea896d07361f4c35e86df0d121feca9e86ef0de20d4434386350f0a1c9447b84e3030a0edca6781c901ee01947b3820f2c324bac2b0856d0ae20774063852b2b9612041fa89c9011e3fd23fdc52d0b0a16c4474901f0ff6201e0eb911f14bd1fee53083fd14f91e6e057805d01ba1f541b38505033a14b42c285b111da246c479881d11d241042a58763073610f43cd86370fa615cc10787ed81ee407231bcadf111a08cc1168a050c6e0d2a3cdc52d0b0a16c4476891b087a0e6c4b687d506ce14140ce88e9203e166c2a5876309aa299c4aa8a6f14ee075c9398a2f0f1a22dca6d80c7111a29b421a86870fa6157c407405d80ba0012284d0410ff5017606e805d0fda14243ea879a8a1329cc3b195110dc61af45da81d1184a142464347ed8faa1a243cdcc9918b230940c287311c891a263b1822b07361f4c17e815880bb0374057805d043e1a245da8c5903a20e2c836818f2b551a263ea83670a962ed44068c9880bb1f5421e8505033a0d9c2a587630b0a25b41cd8a7318b227d464c8c870f1a394c2ce8c7d0f3622343e985732c46083c02e80f70d121c943d5893f1282206c86594ce8d131d8c3e996230ad6169c344479b8f1a075c0ce858509aa245448b891f1242224c80f90411036432c21a92770f5a031c34394cf101e1584b0246898f0a1a247f3443d873205643b18a2681bb03740024403a16e31f2159d11f184903763ea80af0ec61614159852d0b62239c47488f311da231c80f864b2082432c48d83a507520e241a8896503a245341c581ed02ea060c06e822b0fa61af4371924f0a5a04b42a58585104627044e28c21158a21ec3788c1d0c6a02548cf40dd8a5a16142d888e9203e07b447990cb07520d441d2838911da246c47591372082239c096854b15ba060c0ba852d0b361f543b1858509aa27644ee89db13ae31743c58adf0fa61e1c3cd879911261eac3d680ad0e4a138434787850d1218d44898c5117ae100ca4c80dc8807202440387ed087a0f94034840295bf27744ec888d8ec61af436f86db11192b761d483510faa152c3b195110ed21af437186db008e2b745628a051c252b163488ac495bb1d8ca8886e3008e1b6c35e876906322232562c7a9157b526c376496592ca1f5471c843a92d3075c78c878d06e925963ea8e391772135429685850b6223cc86588ed1236259419588e92082407c47388850b3638e40968ba903ae48ec78c878d24e641dca6a905f11260dd4056817503061c9ca6e496587520d4471c854b0ec654443b486bd0dc61b6c0238997111b418c31d42b3815e22343ea812d0b0a3264159895998b213a61c5891c856707443b185852a221af44ac8c25030a1cc488f90fb21e620e463982b3112e234c04a8c7d2a3213a425d8be1076e404a4acc54b06ce20363b195110dc6011c36d86bd0ed2)))) (q (q (ReplayFast.packedGroup 6 0x129c8c0406d832e0d4ca4a4001800a074c51385ad00ba000403680dd21261fbc3c4858517421cc492b8197126e13ec297894706a61f045d68b990d8a02fa06ed09303c21fbc3c48c0106da2ebc4cc82d31732060c3e882b701ba225c48b8947074a0e2494f831d09ce2ec436281b30dde1bc48df8e790d1618e43ad82ae89cf163c4cd8997094e10fc91284e722ce203c3708f8a89cf03a407193ac83671b1437786f1237e1a2c31c875b09f903763c487ef18022ebc5cc818313320d9c26f901f208240f450a87250e4e1cb434384e7176203743628e79055e1d7431c81b30f81139e2c784a7087e459c23c80e901c64eb493790e681bb1a1c5cc899906ce2ec436293c709ce03743ac87c11292246c378863909fb0abc2df8efe81bb163c1b385430b461e142df8d611e824a0c7ce86e50cfe073c06e44e786ce150c294819f036a1e142df934d1b620fe613b8ee4830726640c142d39332060c16940bfa3762ec2036d0930fde2952000c1d3144e16b402e8a790002424c5dd81d118564c5c0cb90fb09fa210c44b8c79246e546464691bb17cd00062d68a2703a6017453c909306ce0db40008bbb03a22f9c1fc87d100da0d9c2a185a30a9e320ca2584a729ea358463c80730c7e36c479e81b50ee64a0c7e5834e80db282450681d10b0a323495e810100da4f1c64181ed0b1e031c2738c79096e49bc70e812b05ea02fc8ae82e308fd139e2978073248e18fc9a2881687f3282450681d10b42161434880d11012260c37690dd112e205441d806d0d7a154c1d4887311823234a1382d5190609f4afb94de800301742c28bbb0b420744000898305a50006137832b034e0db42c284d5106a20ec80f883f10e6225c4a083a90f160d8443f888110ce213c00082d3860a1f42000c69101a21ea416982d50e5a0ad4000823e872716141c941d383a62b5c2d681d300ba289c6508a7702fa1614abf8bb9072a0fe40ca830517c90fe6298817d0b0a56dc1fc80d1107220ec80f882d11a6206444b82bb054e0ea41db872506a20d645f284e7026206b407b95cc89cf019484f93e287f306c4adb41d3800a289c2d681d307f21fbc60087890b0a137c2738aa912c22b340c18ab911ae2afc398893726e60c1482c48d7856e0e540ef896312be4a7c74c831b0ade0c1455988d9111e1a1ca80893d12361bbc37986c50c7e235a46cc0e301d2464c90141838d22034440494990ebe43743fe8815122e24f40c2887305aa52fc13f818291af2b2c9348ace89cf05f42738e32912342748c386f2911f163c174848108fe12dc7e347fd81a24a4ca4c43f98b0a29040be957f14aa0e541fc8a5d1d3215bc44787fd14d9223e34794352a0229bc49f812911ae3dbc93e8a6a8ffb16140be957f14aa0e541fc8a5d03aa1ff41ac830514b11ff61d483e9112a142c82691be87f305f42c2957f14aa1e242a18691293224d449f904d107a079c97381d50f821d6470941d58d7a1b1453784a72b01074e51385ad00ba161453c81d503a60e9444b901f0c964104404917d15b2303c641817d0576163c88481e7076e1eb40638687090215bc74c43938f6229d415341d383a6075602e8ad907f22eea0e9c1f106da01742c28ad9141a28241c9817d0a62223c448885100ce23640cac35900de01aa033c7fd107e07ac0f381d503a6033c3fa819500ce06b246cc5312722161446c894105760a9c2ff8f930d22034459a883b10e634dc16a4f9397ce3dd61828c0e832f06140cb418381a21bcc1bf818302713dc61c68c189d33077c1ca8f7499f304a4b0147ed833a1fb4b014bcf8d8a321a4c3c7fb14e525961fe8c2a8f472f5cb038be08c4325945dd45ad80ba18843d18a27179e085c2d6839d17823a2a2d6d3130f9216b40028c5d03ae1e3c6458c81130e28c2530c19d20b916b6530819d139e1f2410b931319d233ac5fa8cf9189a045c103856121f2339431f85ac94c3067410b854b06ce47bc53082070ac2056c9214bcf9d32017431087a3144e3dc45e787ef17513a6602e86210f46289c5e78c5f000a4c4c02e8bbb252e320a5e7cbcf000a161474c838d025a247274cc00503e2152c6024bcf842e1f24989858509aa2f3c0eb8005190628bc6464bcf939e54fc619928f0e621ddc74b4ae598ba2ac65dc913519311e8e5e787a30a86188474c8f93161a2b940eb838d1fb227ec5584fd98f1e1f2410a8b0311de28c44c38b009f2718843d18bcf1d323e4c0eb902d071a1e3c93187b1106a20e480f83af110a4134469889706e60dc41bb89a78ce61c5c29885850f860e8c3ae89a69f2718843d18bcf18ba3a6674c8ac71ee33dc40024987930e251a7b8c38d025a161448e4e999d323c66816838d28d53a66002858502fa55fc2a18c049c2705f43c48585237e142c8a74c0597521f2410a8c5511de50d46294bcf80ba328431087a3000a017456c854300ba161426a83f917761f2410a88ef1906317c56ecf7119191e8e3108add0f462b8664c8f5911d2407c56b902d18b91e8e3d180049197161456f47a38f1204b44658ad31eb2239c4748885203e410450a9499158e1a3c3d181d72151232e09685851196316456fc38d12392b7602e8621000a328456c88cb19352b162c287312a76495a530c54b06ce050c8f749258c0a2492310c62100ba289c6508a612b9e2ee41c78ac51852) (q (ReplayFast.packedGroup 6 0x2b02104c093025a088c0be8e3283f31a2c5da41b383ee024c000805d041219fc049837703ee000410d872500ba08240d981f886ef000404981f706ee082609682232752425ca3280f7031e0824296850d157224e45fb420995a614c449c8c2483ef0174000809303ee08242c28bc10fae0174000809303ee0ddc104c62104123d64474901f0a5a161490e8389071e2aa40be90331f02073c0688f77059d08263108ad30b0a05f4abf8bb483ef00043a38093025a088c02e81f703f20ddc0d9cf5911e6432c475882d11d2407c296812d0446161433f921d2a7a05f481690330aee0e241a881cf0f4606cc10443778f4a017427e867e83f301741dc867e83ef1e5c9d481df072a2802049c0010fc207e4000805d06ee13bc3768f5911d2407c049880714cd024e02e86ed03ee3d64474901f012618de62f81d7223e30aa049c6dd012507de0fb83890c6e0d4482a46ed94e61bb42c28c591936024c9bf8c25106a061483b46ed833a07dc10881170712081c0e7863706a20e8c159c897203e0aca31bc21114c113be0fc837700ba1614277852d0c6e1bb490e8719871a299a36ec52d0b0a1b72376d53f0a5a16145e0921c8c6f13bc29685850c6e4cec90e463794f254fc5dd44ef89de32ac64d89fb18b113be5da953f14e50dde02e800103f20ddc27786ed0c6e29ca376c05d0b0a18e4049838f0d161b0e296921c8d17060c61240938b0a2ed42968f5911d223cc80f864b21962e840c2911f2a3223dc88481e709ca15545cc8725018e0edc982809306d2427c5d88bad0b5a48145d74639977630ac9278c9a89df01740fc837706ce13bc10f8a7914fa2952277c00103f201741bb83070e8e017427786390b0a1a2c2968f5911da246c36186dd871e4872361c6bf0f2e266c4cb8b9d06162e6436186bd0dba4f045d746c382365384a0d8baf175a18fca0546bf8f2e1d8418e873c8d172ed40e8941f1812569c89486bd01ae538463e46398c723d6447988ed2196246c18384e789ce0e3c1d244e797622e7436293c10dde139c5d74639976a2f3cad344ef993613bc7ac88e9203e1614183874706ce0c2c38c8bbb03a207b4a3180c719060d3c7dd85ac89df3d64476891b0a5a161418380470e8e0d9c2a5830b0e3248741c49487177607442778c830b2e3db434386a90d3622421bbd4b12c0603dc094837714f10efeb018129008e048c3cb839503be574c0ce836703c21d1c8db834f007a58420fcc0010fc207e402e86390cfe00043d283bf09f918e60fc800100ba18e433f424984920d3a33fc58515a614b45638ad90cdb0e3490e46398c7229ccb108a668c73045c02e817d0f4a16141dc84fd1eb223a4476901f0c96246c816910903d6079c15d8555018e0edc9828c550b5a314ca6984510a8e12c4a0d83eb229610a22d6c597210113f602e83b918b227dc4f981d7205a498c1c6878f0f6220d441c901f110a4134469889706e6269c1b843b99936588462f41f9800201740fc4335948229549288a72859f40845ce41f98fc207e4167833504460e5495b80f702520dde53988ad14dd0b3e16783770b0a2aa41c795ef15a50dde2c2817d2afe2ed47ac88f321960ea41ac830b17310b3e2c281df28ca0e5447c852706ee2ae45698f5911d223cc80f887121960ea41a883b921821e5c3a3838305560d3c11a82cf05a24564273c68729450ee60f581e70d8604648ac437791f214a40c78517022e0e54a3281df02fa14c449c837722560d641dc830b17a10ee63cb95d30e8e4994185858517c226cc7ac88e9203e07ac0f391090aaa035c9828bdb17ba165c36e899c86ef1c644dc81d317ed0cd6520858502fa55fc52a41d38f2e574c3a3926506ca074a0fcc62103be0e5447c8517031e14a40fc8ad883a70e0c0e9878483f31e5cae985311272326c5078c2b24d61d1c932835106b20e0c3c28be703a70b044894197929a432c19a40dd8eba3f4a000c0050b5a000406e805d0b0a135453b8c5d03ae32842cf838d0f1e550c89483a528a61afc36280d30192225444288930ff20dca06ec001144e03740cb81f90fde30042a181d305a72ea4629819d0426512c62a922d112a43520fccc010f12167c2c284d503ae0e34aa1944f22520e9435f86c10d8a1c9c39680c9112a22144498377075e22e20e9c789158e05f40e6c1950ffa2f5c1828bfc8367063c29481ad20024f820cbc0dd000216b44658a6681bb03740008a2700ba06cc2c28bc1074a225444b8885203e4104404819718be075c3c6944f039a0dcc83b92730f5a05d40648877268d06ce0d9819d0426074c8788c5f1ca607e40c2905d17aa31143bf908f1d2218fc62141f99c8a1cc461541d3833a0da482e41b383662f9c56c817d032906ce62f81d70f1a43747ba40dd8b5a017453c4001800a00040e98a2700ba328406e9093177230a40c1c38f0cd9037602e85ad144e074c0008ca114ee424c0f0858509be060c5dc8be503a20e3c0fc80dd19160adc0d98c8101a63ecc07b82af18ee3dbc7b9856f0ae20bec1c142af8a5e01cc31f83b925d6449420341b383f2322c1c78a07140a0d9c2a1858f244a129c21f81b301ee048407680231f6209240748895069e53d417c847b074e1dac3b9951d1b2906ce0fc8c8b1ef2537c63b86bd0c7e211c89341838b0a2ee40e8838f060a0376a2995b6817f) (ReplayFast.packedGroup 6 0x1b441da925d008d01b61668dce80cf00043f1800100ba01b403380b3026205d429692d911d2239c826888507fa13540cc807f1831066629692d911d2407c1fe858518664aec1848bfa826302cc09881759eb223a480f8c5d03ae447c61441318a5a4b644749041203e239c44283fd0b36161426a8c2b0f12285460c81d7071a49cc4498373059648c2059cc99193631641c68ac5184901fe3c480b280cf04c403680670002161403f852d02ea19b462e417582ea01fc7ac88e911ce413444284d50f120664059c1d7071a0dc405987c483333d644749041207a1c9c473904d11e6207486588eb226e407c2968367033a152c2c2830d17ae07dc0cc81f918aa12bc62841f793b6275c81e8725142a1e243738c53233631548bb81f70eb245d43e041f79f121e1462886352a3d05d603f81752a7e29da0bac6e72a7e3d644749041207a1c9c50a88e7209a1e2480f88850a5a167c2c284d512a61c645338957209e1f140eb92730eba199c45b83730596113c7e9407f99320cac03f8c59071a51ac2c2838d03ae1e2483b929502ea27dc4f98c7d23362ccc104944f190e1b1cac487270e5a1b242e74135910e04d203fca7306ce06742a58211022e415caed91ef096a27d403f41e98ada083a098c06d00ba04c4650852d25b223cc40e90cb11d2410480f88e70b36019c0ce854b00021b9c02e858509aa54fc53c8c5f141a28240eb8f0b0f1a4aec83b927320be1e2c0f48c830f5a1cb434b919b121a32347a894ce8263017464d406d8566019c00086e700ba04c40fb806d057e1fec7ac88e90c96407c47388c70a5a019c2c2960319f203dc6148c8b1406061488f903729f2079c27285552aa61ccc39580cf234a1b1c36488de857f261c7ac88e9208240f439388e707fa27044e28a1511e6432c80f819d2c0633e407b8c210332554c8bb917480db32641868c2500da2f82124c3e5234a45fca1c843909fd07de64d81f712ca0afc5fa8c4d030a14b42c2960319f203dc67585af19d216c48cb871511e60edc124881d0cba12e49248136857f197c1b48c4d030a14b42a585852c0633e407b8ceb0b6223dc8cb88e711d21c941db88c7203e1e1488f8f5d0aaa469412441f795220ff453241318566019c000805d03ee33e40f085852c0603dc18481311eb2239c47488f3118e407c820881d057e30342868a76857f40f43f680f7008e06742c28a6f12aa4804b088065011e29ac8d291cf0aaa55e2098d60301ee011c0f0819d14e627d46048c8724020344b088065011e04c46398813102a231c80f90c5234907deb0180f70612326c0fb8a78856752c4033424999ca310c1fe8ce283f301cc97541b3a1be079a033c0010fc600043ef806681bb031c260406780ba00040d981f90dce09240338ae11eb223a48208585202a1c9c50a8789203e239c442852d0b3e1354563896112ba075c1c6837324ee22dc3c5904f0596113c06e406780ba00040d981f904922b8410d85851eb223a432582bb0bfe0edc1d6901f205a05f482088e7118e23cc2968a152066079c2288555018e1a1c37389d718a6130423e8a67095212e4068806718aa314448693950d8e1a5a124c05d036607e45698f1918b107e61dc8ad88367000447c8395061e056407b870d061206cc5698ab90a1a29020d9c529031e145c0fc8c99043606cc93541f98a52063c28b83930e4a1e141a883e883671c94a86418388be03c209ac1d70f1e0e348a340938c5a3e72000c00500021f840c1805d0366024c0fc81350b0a1f5c5e085850fae0e341c48f5911d2407c0ce85851832061488f9109039e15541079305025231520fcc1f9026908260eb878f071a21ea0fccc5903ae0e3415983a4826b326c7ac88e9203e18da049c1b30306024c000805d026a08240fc8f5911d2407c12485850fae0e241c78f771742073c88f42498b0a1f5c1c78b9d174203440c28f808413152c0ce94652c0603dc09482091eb223cc15f881d06d243fa104cc251812321c0c280d10d8a079caa98834826b18e4a32960301ee04d40fbc50d181d04d660b8c4901a2061447d81348367060c049805d0b0a06cc104837704920d9c0fb43778b0a326c124cbc10fad08260d9818306ce00042a5809300ba16140ce820906ee0efc7ac88f3103a1d1c98f85850fae0e241c689d913ba09249558c53101a471c7b143bf8e8e4c7c62c89f513f2075c1c6824922524aac0698c7c86ef01740008093030606cc104819d0b0a0ddc7ac88e911e6407c86591772c0e2ff21bbcc0918b203440eb9460841306741b3854b0412326c3a3931f18be283c50581d7049220349558c8284931d1c2b58795069e092c89e909d2bc508260ce8c9b1eb223a4479901f219645dc60741b383060d9c0008747012601742c283bf03660824adc824906ee04b41df821f03c20d9c53e87d71d1e265c4cd8ce707123e3c8db437786ce0efc0fbc12d043e07da104c12d043e0d9c3a3858503ee3d6447988ed2196207448d84e7041204b40788a7d173e373a104c3670e8e152c2cb8f6d0d0e4e6431a87850dde14948f9843f0d7a50c425141f794fa2ed20d9c3bf0e8e16145dd8c9b03a23d6440688e91906407cadc9425181d060e00087e1012601740fb81b30412060c2968585243a1884a9e838f231e2a9c55181851f020c140688aa48307017455786210306))) (q (ReplayFast.packedGroup 6 0x23a482081a70a7a23e40c78c271852539439290830b26307ca39830717ed136602e8bf909b118862bb8be489b3044c47990cb00ba1efc3a681a70a7a23e429483a906a24d5a22cc74d18d61f92084c001021e116402e8c2506aa04220e9d49103a5042629e90ad19321e2426c81088b9f1efc3f244d98ebe136222cc001021e01743a6853d060e30248438c7d17f2035c64c878928f64a2434a8555127e231427989af076e116202ec05d294113fe0bd835503a7411c1d1850b09f6441202ec5cf00ba13fc647953f15a2044c47990cb15a227c40ef839511f2145c29481d30aee2f7a27fc4ff00ba173e0ef837315a101760d38c8f00ba308a27fc4ff18f607c46fd8c93191e2b4408988e928e6256a27fc44b03ed0dce10892a0821f043c1b987e30fc21f2410a87dd1906573c6948ca10b12317c56e800489fb247400244ef89ae51fc7e744e780020dde3ee8c9486e700041b9837717f232521bbc30f06ed0ee6022842c86ef043c4d7837300020ee464d8c830a7a0ddc25a443b887616ca02ec35500b912d656c8ca1000a044c21dc8e9117a410425743b999e6046467785b311d251cc1838c1286e71f543ed83b9021e0dcc21d822b0ec638e41cd87f10fa6011c2738ad3000a12d4277897320cd13be71c87630fe22b3402384b52476259c83344e78a7a139c277811311d222f48208005095e22ec61444ef8ec608ac3e98c990d7a30946438c590f1a21ba273cc7d183e19bc629443b9c721d3421d8ad3000a12d64d78acd0a7a16cc47488bd2082125c56b443b8ec61fc41cd843b000a12d408988e9208222f480f874d0a7a125c62e946921f912d66408005022623cc86588e92082407c47388850e9a04b42bb8c5317b654ac4b483652112300a21dcc7d000a32643a6853d135e1d8c34783e9112e15dc62c8c8717c2075c51783650cb2400494684cb1ae90fa645e9041092d0ee61b9810f07d210ec1dc44afa7961c9424b43b9a17e1d8c84586bd0f3a077c1cc95d30a7a26bc3f880470616419c1b587850c6a0ee427384b5095e2c3225ac4b50de1139e57f897115f50ee60988b09160e0ee457e443b88761d8c84586bd0f3a077c1cc95d3217e14f43f880470616419c1b587850c6a001408988ed09cb246c37844c1893a011a21dcc7d0ec6422c35e830b077f0c1c1df43e9935e10ec1f444b5a60616ca24bc68f11fa41a221dc74d27021d8c84586bd0f3a077c1cc95d3217e22643f880af0876125c2578b0d181a2c0c34995ac895f001434793010b65125e55d8b0115f6212c57f443b8a7a044c47990cb075213cc1a886090f090fa685f874d27021d8c84586bd0f3a077c1cc95d30a7a22640578c7d0cb22b4c1dfc3cd077e33d45f98c0d0aee1a4c9e743cd86b22f821dfc3b9182a51cca4a43b98d1e4f3c1d44393879a13ca1b9c10f0626077c2cc90bf0f9623e428e8682821f114c1878001021e0ddc71c844b06e50dde71c87e4821f0004087844b0faa0dce5fc811883f315fc08985b10a662be2087c10f03f22b6408781f90002112c08c8c9b0afe044c474901f06e605ec07c8c2a86e741dc62f42cf86aa30aa0fcc44b00020b3c0fc85930a7a0e6ca7e80470ec60dcc2b987d3066a420a1b9c53d022e164c1cd94fd008e03e41159083247e0cd64af9066859f000418382ce86270004a5042cfa9420f4c29e94fd008e0e6c3b182cf0afe044c474901f0626073c2b981dd03d607b43e9817b018e1b6c07c88d529e6268c35982c320ce377c4da4313822e0b3c29a859307a6135c1cd87630b5242ac10582b3031e0cd42c984d707a60acc29e87cd0aea030c07c9083281e054449c8ddf17ed0b3e18985930a7a045c1cd8f6729fa011c3b18573059e1f4a189c59307a6135c08b839b1ece53f402387630b52082c1598313066b1f4c2b7815d02a211fa189c5930a7a0b3e07c832121061ddca0790672802272a087c001021d0ace3f486b283f3040c582410f821e1f9208cc10319dd043e47c85270232011c0d081a3072a043c08b81df08961e743cd95d30046078c0fbc103191d078e1ea906709e906ce826919083331e2481d40678b3a483202ece5d11f1000600087e303660174000806703321f7c0f18823071e25b45628c9883c7078c3ef8bb883c71e9421d419980021f8c0cc81b300ce00040f181f70fbe2b920fbc7ef0365078e0338199036600040f187df15622efa0f1c1b300ce01740cc8bc1231a2ed20ccc0010fc606cc00080670332078c1c785850fde1b0c3ef8c9883c7078c5da8f5911d2410480f87df17722ebc8d981f683c716145da8f5911d24104187821f0fbe0d9c2a5899b132e2ee481e95010e4a1a1c0f192070f0907de1848b9c83c7195432686f70eda3e6c93281e28367017400080670fbe1f8c6508bbb0b0a326c29681b30612303a0d9d2d911d2407c4c1830f14f1066600087df0002019c02e8199036607dc7ac88f321960afc5548577173106ce0fc8bbb0fc606ca0ccc05d0002019c159819903ee16ac7ac88e9203e0afc554817d03ce0c1406882ce857f22240728ad6856707dc00080670b560c4c19a41f98b5618820fbc05d0002019c0cc800100ce1f8c0fb8bb5092e2b4a0fbc38f176906cea0f8bcd19ee554458541998fc61882033c0010fbe019a0bac0d3036504c65f08353184902ce1c68c5880ff) (q (ReplayFast.packedGroup 6 0x407c8659177295d04665fc822314e2323c08194652752058c603410f80ba0004086810f026204641cc8a772c0603dc0ce857f0a7a404222cd5490dee23a41db9041109213ca1ccc3992c0603dc0ce853d2c110f3e8438725207a57d449f4399ac0603dc29e8955079e29b41cc952f11d251cc1848a5c879f164c1e9960301ee33e4023819d0a7a135c0ef85a90d2e1a2c5374131821a000402e8119021e04c41118ad714ee23e40c783cf070f309c614413180ba088c08680010232043c1ca88f92752063c07b8131070e08cc286929f136d0e1e02e8001021a043c08c822311f2063c09893a90252011c07b83952562047429e81df232600941e78387184e25844ae8acf2a5e143447388e92aa6478482086c70d9240f450a87290b5e3f4a1c3c789157e308429a811329b6239c474850d118e22f48208bf7207a0adc39285f92106157c2c98387183e0c949c5882f2b4253e21e7d3a901ee15fc29e874d0a0a03e428691132c1504c629e8a410226309c4748a5f0e9a141452e80f928e629b208cc10f02323264b0180f719f229cc1e78459061a04c41d488971136410440c903d1ec61c9436e445988b23094643800517c2478444a951888b347c4643800500ca4784a1543cf833a077cb1481e113f227d4b08803f1ed50466087822314e627e44fa8ad3023230940bd835503a60e240ac8f5f023a03dc0c79193032a55ec6d18be100ca31cc33183cf2569046611187bf14e61d34569853d11f24ea4282845901ee302408c8be08a0b0e54a1e908282330344a65410f991e040caa488e9192651cc3758108821b0174000810d021e04643ea8505261a0edc3a2853d14f21bdc8438c828a0b1f5464d411994e21f5408c8cef1966075c9c6410f821a017408785050a9e14f453c871503ae4e346508c83210e1c949ef8533201a31e238ac10d021e141462f4557aa924e3437b88e90aae0edc82094770f551bde06990c72a91153e086810f1936141602e854f0afe1bdc3b1819d062608ac282853d0fb60e6c3e986bd000a54f42d9835111d223b4820891b0de218d43c2872520ce281482f89d88def088c3b187db0fe24b34747454f80ba153c3b1819d062608ac28287db07361f4c4fa86ed20ce1b76a798c7c8d871d9c057454f8fb6088c62c854f0ec60e6c11587d325620c84178890e8a9f14f43a686ed28b90c4e29e874d2c520d9c18944559b561e12189c0f91d55043e189810d80ba00040868bf900020174086810f0a9e1b0c36e80d30afe14f4aa488e9203e22f482092950aaa155c22a83b709e61c943d58ca08dbb043c53c46c3821e1b0cb0180f7033a077c2d4853d09ae283c6508a0b19060f4c2c9864d0d2e3234345c68b0a551b0e087853d03be16a41118a0f19422b645058c830226164c47388e9118e1a0c3f286a12752323407b848b234a0f8c3618c788a9f04340878c9a892b135c1e985931f3656d2087c53d296e1f6c07b86dd021e0e662bf80050b6623a447988bd208220742578f6314ed043e36e857f0ec6422c35e879d03be0e64ae994b701ee14f426b85a9021e0674282852b07c612647e8862d03c640442a7410f8ec652dc84587db0446043c24a8e8e8dbb1f6c36e86ed8b120014539808919311b763b1908b0f3a077c1cc95d3296e14f426b85a90dba0674282852b1fa218b40f18c7c8dbb088c0878c7c8d170f8c34546c38cba12e4459468b8afe16cc473868b11d11a5e3b2909d1f364672345c8c709161a0e26b8435202e15d233fcf951f3a18b4295464da1c61e847cd909d296918de1e784f2821f0e647af81df0f3a574c3b1908b13aa043a2a7ca8d24ce16ca0f1c5931f09043e2c988250886078c8c9410d92a225bc084ca71000a324c647858b0206022606992270a9d0176087805d0a861f8c3f084532b9e022410a94490f9204b40f8800502120432044c001021e017422987c90fc21f8c044410d98ba322c6408c77071a4b4c25e41098b162b7c602408998f616240028c93286a321202ec10f000201740848bf900ba18dc33f8683033a0844345857f011231743268d76811315fc0ce821101121e2433089dd13b204343268389125d1a2e10889cf0a7a309494787770c724a82341cad700ba2b4c31b8661158d19fe02e86372a7e2b4c336cac715ae19863c4857f071a25d4b0a95ed104e251a31bcbf90c6d19361a890da8c6f193431b853d0f7e52c447c8abf15ae19841b58ab306a619b439290ef207919b629493568cc32b5c3c4857f0f7e16cc4749041207a1c9456b85270a7a420c2c98acd0fca1984565853329b61a5432fc30515711936a9f874d0c6e15fc29e8ad7210e0c1c3c48acd15724564a3d86951e6118dea588ad282130004087810900ba2fe431b864d039f044c474901f0afe19b40bd835503d641e40e7865e8cdb30644e289c128ce30a232fc1a707123dc44e490aa8c9b017429e863702261d3431c88f32196239c8268535034e19349d1857717ad19363df845909b242ac3ac83890f86413c3c78c5c8c731584841463780ba2fe431b84ff81663164612878f09fd18de02e8501993202cc2cf858b0f1231640eb8135079a0e8c8238895112e1404449901f208203e49398a15089e31f209ac74d0f7e0d9426c8759232204d44a344d986ca1d3429e936282130004087810900ba2fe426c805d0226) (ReplayFast.packedGroup 6 0x320a00fc05d02e601ac0008197003e1d8c3a6853d02da510c88e8ad682db04b40b68005039a13b456681d3a4762b1a0e6cac715960e2c0bcc975261105b60e8857f0a6a064c089911d1d6a466447488ed07120e2c00289d713b6407c45e904112361f4c3718497229a07b435e8c5502f205b49b6890a803f06bc56b81af263e044c47990cb003e18820d7c005035e1d8c3a695110dc61af44af8acf02c654841e986ef0d1e2b3200fc365003d06be3b1874d0a7a044c00288e911e622f482090cb092e15dc843908317b619640ca419797722aa43a6853d022623a445e9041032e125c002419781f22eba00fc53d0ec61d343c295110dc61b6c3b493312702135c32c91011226065400a800d003e41f40d283f5083505ce03580ff02e61f943a6955501f226bcb1483670a7a04b43b187850c12065464c8959000906562b0855f072e574c0b141738fca05cc64c81818e9a14f45698c59071641cc80c8843079a421c27983510a1244047e441738ec61d3429e89f52a22058c35e83d30cb22b4c1df8c7c82c74e0408cc0af2a2103fe02e8bb480d7017400080ff000201ac02e80b3a942323c649858b17660464568854b0b6623cc865817302c602ca0b9c36917be546461141638ec6040c649858b2a221af4002868f0b6623a4476904112362af49e541198326309c611406b80ba0004035410f99e23044606406ba94201ac07fc7db191e02ce8618bb280d700143f287632a221b8c02386bd00d60d9c2a580b280d71f943b18ad12a2201ac371804680d71f943b195110d7a07dc10e800501fe01ac8388e8306b20c2c5ef40ff800a1f943b195110dc61af422584cb0a8e01ac1d483510167323c4f68c852a422232035c89b113a246c83d86ef02261a3c676405d81661f84059805d000203fc109806b0fba1f8c0f8810f19423174002838d1d16550c36286c105f20bcc1768e011ce239e4058804f0216494c132410f821e01ac3ee87e30a8607c408c81630302001460082d282c7058caa7889721a9058e3ee8c5e823329e438c817314cd043e6498a7100d61f8c3ee8213033a150c64a8c57071a525c002819718f612f4a258c8481ff000402e80b300d603fc08787dd1942317456b838d1b820464614410f816603fc000805d00d6043c3f187dd00d6058c56c8181158d058e3ee806b02c61e240028c010302082460c817b039906061c68173aa9e41ba0b1cdc118be553c44b839f185504d61828be6821f02cc3f180b30fba01742c58a7914ce1c6427e40ff8002324c05987e301fd04363b187f081ff0434094800100ba29c4059806b01fe1e2407d8c5718f60e34a6f86bd16650436000805d016601ac07f878918ae001471e8c8481ff139c05940fb8b160224002406ba12604340358dc12c5a29dc56b80fb190230a4069817b06aa1d5207dc1df0b522814614813506aa4f8cabd406b8fc601ac08681631b82043c4af800518022b342d481df2c5a04d43c4858b157e25844ae8acb20061c9439f903d126e125449a893d06a6186c48d8ab3032a05cc0c080fb159e04a41f88fa281f7413446386c507ca478424491bf0dde03fc07d84390eb619420cac7fd0cbd058e035810d021e00146008dc102c605ec8fc9003183e0edc1e38725183a40f40388537127e22d440d83ff026e0f8c1f280f71f4630820b1c06b021a043c0028dc10f121ff40ca858b20061c9449b835517a20c145fb410f9b82162cb16858d09ae077c5208a5f000a25540bd835503a60e240878a6d286a1a3c5379501025225048d78f6702c6432c29389a50a6e15dc478873f14d62964805925e821f290452f817b12aa58b42c681df0a8616a409a81d514d614dc0b180f7025229bc1f2810e82c716348d7818f134a06bc39290f31055043e3c4848f2aa623244148683035e142c8e9410da1261f8c538806b021a31ec6498c01000904366498a7100d6058c0029269021a2b443c48c2302f606543fe810e821b1e24023858b15a227b464286c52882301c086830512822f7c865857682c7058c0e7c4a7087e0e540948bcb0939058e0028a710f12112c56889eb13de31c464280fd0d8a0d64a20810f97be0c14603406ba12601ac3ee8ad880d70ddc6e0810f0fc658b40ef87dd0b5201ac51d8c4d02f60d541d4957b112e01c480f8ce503ce04d40698ce880d71f7403580050b160224641406b8fba403422582cf02c60b3c035807118f1058e0bd89d313a2312c07e8c42826b150c25b83c709da1cfc3b995150929043e3ee8a78821b077c1ca8e99056e4a7c3c3856f06361eb446c8687111d02ce000810f01662fe4a5040b3821e043402e8001016615fc09a960718b904d6a50853d02c604d40d383cf0731058e09a81a702c504d609a81cf0cd904d6a50853d026a069cb1480f9076e058c1cc86f719010e6622c866118a5058e533866114ed04d6a508163026a31740eb938d01f2320209ac53d0afe1164104838d1aee198409a835901f22f6a104c0f918a5058e53b8a410e32254c4ab887c82330d540bd81d28167043c000805d021a528408c819d02c602cc62c8c9904123092156c32f111508262c581d70412513ca35910682c703e418980b314e6316464c8c7d0eb2075c98e9190826314f4156411995a6140427f8ad2821f0174000810f17f204640ce8a71191e040caa488e911e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39600f87e1003e000407287dd19261fbc64a40e580ba00045d9401f80ba007c0008bf901ca1f542418bb281cb2fe464740b386aa192447a406b830229c200fc01f00ba000403580b302da03fc072821f0fb615fc0e8854b032a0424352938d02f23284640838f1256545c1d18c8b06a21b6425491810a4e071a0bcc8891416283c62f8c830b2605e40cb8c8d0da612a4a9991811fd6149c9e841978afe54bc47388e9299a4104a4187aa82f31af436c81f3191905b607f8c990fb60e1a07fc0e5176a2ecc2bf854b0fb629545dc8bbb08b22ebca9788e92082520c80a40b38002017400f806b01ca087c05980ff02da05e43f2419594f2222453b417984561d8c2bf854b0d4a00143eb85b32a7a0e2447488ed06a21f4c80f891b0d7a4534378863520ba1e140cd873f0e924c440bc832f1cf905e61cc8c1882db017400f806b0002039405980ff079e01ac11587630b4e017400f800101ca02cc07f81d109ae152c10f8c990b1629cc00289f50dda31f42c9816d0fa60e24aa083a52252514ca26818f1136031c6048c87060a14ac0e293d1123646ac86b416d93f2419c84340ff8fca2ed42bf854b0ec608ac002899b132e1f5c2d9953d071223b41a887d312361af4833863a81cb039407f87db03a503fe0728bb50afe1f6c5548ba117722eec90a872502f1039605980ff01ca1efc0e940e58a7a03fc0e8816d0afe00140728763045625fc2d9953d071223b41a887d312361af437886350f0a1cfc3a48195066a121a0cac76306aa0e641df416d81fe32641698195193503fe5da857f15522e841aa953c80d7017400f821f000203fc035816d14e22ecc647810983a20602035c109035e065c15f87bf00d506be0848bb30e9a2ee40bccbb30a7a1efc5da857f1552266c4cc8995132e295443e845917822ebc31c84ed09ea1a845d683b718162ec2084c109032e07e43ed8ca10e9a07440bc84ed14f24e34641419783a229c46478181a71a040a084c7db177503fe2e7805d003e087c00080ff021205b61b3854b0e9a03e4b1481c3240e115207fc05d003e000407f8109030205b40d7819703aa2c3a0d7d46d03a2510c83641978ec615fc3ce95110dc629dc8f28c8a82db04240c0816d035e0d440cb41af821206043a6853d0ec606bc3c28197039a198c4bd8359090d07363b1853d039a44742bf838907164eac5638c5103263ad44a294ef0fa5065e2bf953c830332643a689f500d606043b1816307a61bb463e40ff80ba007c0008209032e03fa104ca71192607dc4c28bc883f31f6c64d41d381ca082200fc30f003d05e63a6853d111207e44748ad9223a03e484183892676320ca1e9473181d01ae0bc81d3283e074480d806a83a70f34569417989b21d64035cc9919362b4c3c49102803f1f94002800100ba01ac00f81d306ee0b3c2bf830b02f230a42018be482f315fc29e843902f20fa4201900d17b50fa68068c1e82f315fc0d3843b24e205e41a9951922660fa4628443b8a7a10e43b1857f2a221b8c023843b0b6623cc24a90cb20ce54644d8449591e6432ca8c94f317b510ee3b195110dc61af460e8bd1184218fc4b84179a87630640bc8c1c859f0b3c3f244398afe10ea167c005059e2ee21f4d05126110b3e1f4857f059e0c2c9388403aa32483c44e42cf8a7a0c2c2018777059e421c5d744038ec6544437180470d7a0e5c1f48403290e419a201c53d0f0a18d420195191731100e272889a87d31d8c2bf812d07d254445d18e4d12390fa64c889930a7a419c1679087174d0dde02e8377176a0f3e64c83878fde326a1bbc00500ba01ac00f8bb506ee32642c5812d12b10dde64c87632a221b8c023853d184a27d4833830b17c2546444b88bd208253cc24b8c7c83a7074c3f240e586ee039415f8b0e81cb03940c98c2718990dde4448ad91112064c6138c2a84132b4c0c9820919ee311c156c38f29150826612941f22c1074e02e801f00d608241bb838703a62b5c0c9911d184e0e2c61841d3803e0174035820906ee0e1c0e8857f03a60f3c5618ae3071644cc9fd9077067a0ab21e7c193223a309c61741d380ba01ac00f800104120ddc1c383bf039a074c8068acc877f064c88e8c2728750e1e1df8ad703260e1a1dfc005077e0f3c19ac7630b4e14f499883352a210f3e1df83ce859f15fc16743cf8afe14f42d988e9117a410424b94f315990efe3b1853d0326044c61388e9117a41042578c1f07a653cc39f8399938604621bbc20917720ddc5548ba924aa2e821bbc0050a7a1d8c2d393312a220ddc4cb906686ef14f42bf83770b6623a445e9041092e53cc55643778a7a044c47488bd2082125ca798bae84132ed410482d395a63094a948c58841332640ca8bb483eb0d5429b92a2832b07443b185a70a7a2b4c99889f50326544483386e30d7a309464388f506aa43b441a84f90a6e231c63984ed080505ce39f87490231007e035805d02e6007c3f2874d2aaa58a41b3857f0a7a1d8c1898785031e182410481d105a60654a2181f51f625422169c2092c5214f41b3874d0ec61e1430486352aaa03e42bf812d032a00142748c530d1e4e62167c5b307d223a2104cbb9000a1d3407c96292aaa0d9c29e87630f0a08245d4923b175d082630487630329007e0b9806b00ba007c0cb816d15ae07560728ca082db222429e84b501f2) (ReplayFast.packedGroup 6 0x188c773465987ee0f720c3c1a9030d194601d814d205507060e0865081b7009c09780da8ca3109431091410145036e9958fab01b5051602881448bd310942f4429580aa0a54310464d8376088a324c02b25160aea31dc15505ca03c22f4c6f90bd118e637a91dc8c4f1c3c21285e0884740ac04f84232825188601d814f269d186e50c885a8bf318441718eba8be700cc7df83c0828b051404f45e98c4a0a7c8a445e182b6134a2ebc60f23a9173e5248a9300e22c8a2d7c7712b290366054812f01b103be16280ee8b3f00ec7434577a9662dc22a7cb4f0a1b4e945a64509858a0c52283ca4315ce01cc55a45058b0e5402280c501166e2df434a8b928a031404adb869316fd1406348923489ff17cc76a44fd81a2035c54744fb8baa178c35944e9800216242c58cc6890701c429b9137105a120a244c59f116e23244a385070911139e2d088b710862324a5c44e58b923a4a26ccde31d6e0b1c77c406d9d2601b473244979bc63adc1668f2083eb51fc15941b380022f6209acec7065a3c5207fc0ff0d221a4c66340ff99be1a54662409d9d9237c41638f04811302740448001087231a407f80010fc231b207fc1d10002306c25488f518ce20fc2c68941207a1c944d24089890e1f8404440b380023182044c09d039e000463684390fc610ec04480b3026a03fa059c001000a262c0d98a69262602cc63187a718c903fe07f8089800202244c58c4f03664dfcaa6413580021f8c3bb843b011231b40e880010b161e2453480052626318c34787ad127e20f4000911f2006319a07fc1d10002162c3c48a69000a4c4c631868f0f5a24fc41e82172626000488f8c67289204d2044c1d1000227844f18c6d000a162c0448c63091a319407f8c670e62587c88f40ffa44a129c2c785430b46135c0fa83d301fe3fac3268f9b0a4e549a246c48d0d8a48dc8f3850b119a25248df409d892e027225ec4bd14b601d453f44bd80e201bc5f443bf9f360efa241d1ad216511560be8174813b120c2438455013a073e0008c1a813b02740008c6d08721e2481d81a38002319a04ec49108721634000809d0fc6068c00281cf2ad229a20e7c001039e29fc65b87c90f4e32e20e7c001039e1f2453441cf80023194000902718c5068e00089ab14d102762c580010fc60274002808918c5027621c87e3077a0274a44817b00023914627409d87a640340e7800118c205ec0008c6500e2077c09681a70d8a02742df93a9212e03dc0c791e12a8d0276b16858d09ae150c2d18e5f1f3a36c42f08ff70cfe068c04e44b5894e460a257c00118c512a629893908907120c24bc7e1090d12560008c4e8907120c243c00118d1120e2418001087611540ce82130872124424384950712551409487e3000a306c000849718ce319459d898e892f00046548ca70e6248b449a903c892b000460d81b38002313c0d98c66890f1254109819d0b1a121c9e883892a8a4c64a2c449580022782248c00118d9121e3f18005042606742c693d109ae15142d18001189e55344f189e1209a48b48c88c650eb204a4917852b040e0fcc85844838876424c22ac001175506ce92b898f09f606cc49a443b80022b2221cc00118dd100e0ef8f6a87d300dc39c43e781e2164c72443cfa10e3f221e6c8ff10c50f0e8ec91f8877f49e41c143af806e22ba1d1d34925910e663a586588323169c0c8438782524dc21bbc597227d0cd6073924a85a717d41e14197865e065a0bcc60902f10b3e28e8a28803f0ecc00f42bf8f3a1a2215dc02b21410ab622890c884231e7c93242098ec21cf20fcc585057507d629f88d483e7010c8f141d5a6d60c8a0e9c3af07cd07362e88626835f1d9436741ab8a4642e20cbc27710e906562fb8c9082f31c3c90f416d80ca36fa09aca130385042689691f881fb36fc6d840e586aa06aa03fc19d0422415c715401f8bae17a403f4001803e1f8c000405d8b7e3cf2000c01f01ca017400080fd000a04243ee81d10b1a150c3f08ca1071e569c83683a5273a1af4362818f0a16225407b8c8b200641347b98b5b0eee2eda084c7dd0b1607442c694bb09ae150c084816d01121fbc5078c2b1416320c09a944d074a44a46468897018e129c21f954f202e11ec62f83d501fd04d62c580890fba1fbc64183d31416283c0e8858d09ae150c2d1933b026a323421f922511aa03fc7f58f9b202e1934370884327ad04d63ee87ef18ea303c8018725026a04042c583532a3224dc8f6889482db1fbc53c41098fba074498980b30fde320c646868f139a0c1c60740ffa44a3faca0340fd800a03f43f08bb881fb1634a5d8ba10fba2eec2c5878901fa29540448baf20061c9480a8937127e24f44a084911036246c86580ff0a861af43628bb129be02fc07b8527299d03fe9b6816c81fb085c07f86ba8167085ca114001803e039400081790fc200143ee80b328da328461482ad15ad02ce0e880b320061c948178c2b15b2320c46d88f48167074407e8725205e30ac0598ad881fb13b43f78c2b15b207d463c4001803e1f84002805d02f2039400f800101fa1aec10c810917722aa45d0878906aa20da0c0c097202503f60848bb9133226545548ba10b160d5407f8a55011203f45d7900d175903fe25984c5097e03fa0bcc01f1b8203920b6c305173904263ee8bba81ff2eb45d89027175d)) (q (ReplayFast.packedGroup 6 0x74e29a8001129251a46678cbf03a6331a328c00115b60c2c4aa45598ab243da18ac3150002335c4a48ca8862b044c4749041203e00040be895b22125264657421b862a19443cb81df0b5623e4294818f0a2e352c5fc8747087606cc00281df072a1e8408988eb105a44dc00089e318ce086c935896506a231844c887848ca30c542acc43b00022ffc000897b189d0c560008c6d00022ffc2d58315118a19442ac48c591f214a43f2951105e222822acc57f0b3600045788ab515b61a44a6a81d70f1a254ca85893f09ee14b457388c50ab22bb421a874d234e4c1c4a68aea8ca300040028949189d0dd67a992ed25d5032629a857f03ae1e3478593df022651d439288e711d203440648349110a410418b87ad1f6e0dd22d7c725069d108e2c5893a85230a442114293852616ba1f4c33707d10ece1d992ca830f00040c3459f8002251a06cc02701b104ee09d859e8bdb0a8432842cf8a460b3a2ebc4750bad007e2f6801e84131e4c104457b8af647aa34bc51b0d2d1dee195877a933309ec9564997a14a3a7203bc04d00ed26562c59424932708444898784808f04a402392008f431e8491c49918c9e44c24c5c0f70afe0344ab2497b82263e0ca348bf912b925cea34895c92ab140c521492f98d61c943a6895e8f1725cc634472d963200045e34727925e2ffa0f3cbff01a206742be8955199203e466c8f5911d223cc80f881d2c2201941ca961883a70f944ac40dd82fa07e40f383b701b902b62a5836703ae02b407c8a69271a318a056c1d70afa166c035897109aa3d649ef897b11ce23a447587270e5a138449d901f208244dc0e481ed2a021e2c03289df18c202b422781d307fd25fe296897e930f1584870498389222d724bfc17d12f7558c96c4975a9622a2a4b9c00116b125c6296933c82c71d8c08c874102c50afe1198231057e28424b7c54b0f0a25b639293de92d3136c05749678afa40a24b2c0750c7e42d24a9caf312a62bc24b1c0f918c50d2e119822d0695258611188ca92bf044c10d88e919ae51cc081495d8206256e0eb903292b314f484c84f4905f14fc75e9087076e20bc6524955a8e646a24a9c57d137a54aa31bc53b0c6d25462c38a2e929b035c21b89a0872714ec1c94949aa5a044a49dc78d03ae224a2e7c93b0b9e01cc54b4187928e2a52014c029030d251e1aa8b3c9277069c03785ce83b307645b0419383a2064c49d45778aee2dba4a2c58328b515462a887ac8dc31b84967405780a6015c7d2493d897e11f2458c6c51162448249dc531224605f483a49399b82336249bd393037924be0008b3092571f74448c89118dd249e2c694ba923b24fc486c81b0271242e4568c6691ff29ec0008a4c914f229c5d548fd94ae000452348fb949623d60008a6891e328fc6e948dfa08a11f246dc63f116250ca46bc1d1177907d626b81f491a316ac3ee8088919b01cc6c648cba5624cda464c367038522ee0008b509173000459e48b78d8a2a6a445c001111522ce00094928a0b1a3c282450d8002143208bc11702bd22be0c9893a915b00045ab48a780022c4a448c00116bd22360008a9491170e3c5894889a8e6318a440c8811c15221e0008b1c910304bc6ec487d9c0e0d6a31dc46f0c7503c67b080f090f70d041b548779c220b1c7044843908635e2169c02d05a521d60008a5a90e70ce478e486f8c5a10c2425cefd1c8e138478348499e7a36c41fd8f32908736941638d92906f3c041638ec4905700f412b44c1814645942a3805708510ed60d0909a87670ecc1da84c09053002c19048278172433a412cdcb1bd213846f948239a9a412468540f180363d9407848159d8a37b41638f0090273afc77d82c71bcd20365228dce8fdb1fb46c540eb800e004407548098a52531a0a5c14b254d0b7605c82dd24c1201e0388d8a8ffb3bfc97c8dea8ff70b8493047f987ee134a3f7c15d1d251fb66e7812f1c011f5e0298f988fa300f49f547cb858a03aa3e4ca8900e632fa3e2c5612a6d19fe026867e828b00f42f4842509a2027c0a293e88f87376c6f182771af11f0629e85471f8d1ec62af89268f57157c8e647a98ac234d23d3c21f0f470674107478399b600045c747718446082a3b4c21f20091d9e6d28db5059635e23afcd1d1aa51d7677c8f2105923ada3adc34f06451d563aa93211db51d563aa82732b7a3ada3aacd9304e236a2398c15120091bae37587311e3e09c476247499d920b2478247158e2a3d1239fc14d01451cf66c98db50592369239cc7391d660cbc7204739865a0ce472547318e621baa36cc6d91e7d1cce3998ec51b260a0c75b47338e6609f413f8db28e673c7c1408da88e6309e413a8eb68deb1bd4468472b9c42371c1668e088e333afc79782cd1bcd1b4e3698ee88e2b3b141648f008deb1bd413a827b1b251be670482c91c211bd67628db304e63b9a376c4d71f991bae7738ea704fe3b6a36ecf3f1d860b346f546db9d820b2477e46d99dfe0b2476146d39d4e0b2476c410f821e31ea0dec1bd036a14aa050c01100120282367c66309a11b062d489fe8d4b464c107468b914e26ea344c37b0e420ca206dc0a901b51a0e02080450901016609580591fb919fe013807a80b30164095466d9ade35742708d1e8007219c00145af8c561e0c2d7442380aa00ec0a784228cc30fdc266465f8c3a) (q (ReplayFast.packedGroup 6 0xfdc32e900d08b2330450e8a21098e16cc36486c711d24104a8094e50e4a1cbc3948637072623847e98901058a190412c8fac823b15fc00085b311ce23a4463901f20825404a7287250e5213cc84383b70dee330450e8a21023a32da0d6c0c92c0603dc67c854b0afe000461c85b311ce23a447988c7203e20740d6865d201a30dc099c0d3026601942bd41ad819233e40008c392c0603dc61a91a50aaa265405941038002040c61f8cd7030a3d64474901f036202ca081c0c92c0603dc67c83950a9606742bf8001035a332c081954901a6239c47488f3118e407c45e881d2716586465d80650cba3dfa0d6c00107fa306a08ed1a5049215544ca40ad803e43dc03580c9000202b44ba8cb0815b032400080a52962298c54483fd14e202b467c8a82815b03243c4960301ee52c42a5857f000202b453f900d150216cc4749473016502b629990af12ce239c39288c7210e4e2c540401f815a000487b801f19c20c2403580011962079c064401f81920d9c2a5819d0b5215fc00f84d706261d34b1494bb01f2062c0bd9611072653443ac8761069e0ec47dd855d0abe158434c8419213a06bc08e83bf057a0e2434286bd0f8e483c4a5411d80d603240008ca5194e55249bc882e803f03240ce857f000202940f09603003e100c07b961100ca023c4b892450b6102b600080c92a7e29a2052c001189e01ae03581ad015a075c9c6800103d501ae0d680a5023a075c2bf800100d63d64474901f257602ce1848bfe815b032408e80ad11ea14fc059853317f200040eb938d18c6421c39293df18d902b6056811d069506b608e88f483170d9c3a6962901f23f241a740ad815a1f6c05240ad800202943ef8c6f00020474064819d0159047618780a58316086c3ea811d014a1d8c0eb8001035a4e340e7806b03d7403463141cf83ae02943b1811d035a4e3411580c9033a000429681cf187e30dc281878d27be2ffca6d93750e4a1a1c06395af07364a643e941ad83ae03240ce800114c62a1c54481cf00d640349f38a81035a2a0a08ec0a50ec61f542bf80010b6623a4820901f0192152c0eb85ab03d623d49c6811d06d207b461e8cdf039e417c18a806a83db075c9c6857f000216cc474901f03d623ac89b90410b5607b418a916b197e331c5f78533138e18fc3e492d4862b1c94a7984f3186e134c7e4833f1d8507b62bf85b311d2407c0eb81eb11d644dc820800112e201ac0c28c3f186a2f4c82f863f00e6488a08ec57f0b6623ac89b88e9208203242a5819d0b5200040e48065023a1bb41f181ed0e4a45ac65f8cc70a660ffc1db89c683db53cc3bd8c36823b15fc2d988e9203e075c0f588eb226e0324000897100d6061461f8c3527be25bc270915e814b07b4064819d2c22023c032836724de4f4c9c487d50ec60c4c2a581d7000201ac2968f5911e620741cd8909014a03dc08e84dd0d82104c4b78137151107b6064819d0ec60c4c3ea83670a960db42d4961127a6547418a87250e961d04000857f12e216c4474904122d6192c80f81d70b5601ac0f680c709c628e4663839b0fe202bc3e984d128890c56b0883670a960d3c3c2829f0629086e0c5821b21ee2fe41a5c1d70002306c0e7806a8437062c10d90f6814b16a49e1804718b6083c2b680a4843703241b3874722360dcc2a5836d033a16a4b08834f0692535c0bd84390e8e0d2c1b687850ec20ca401081d70afe00040358f5911d2407c53492bb271a2ffc631824b043510e63b6915686e703241b3836d033a16a400090f70e8e29a42818bff069e090418ac3670a9658441a78349007a027c009832909b61d84ae540ad815a31b20c5c00113c203240c5854b01920dcc0ed807e831700044f1417b8eca45b2064c43b02f603240c580010fb61f54534800518da12a42268c6682f70c54064818b000210ec0bd811311d629a422787df18da177c39294f90871113e0008c6709521f7c636444d822623ac0bd80010bbe2614392843998c613d427683b70906318218ac001019210ec08988e9203e16ac0c5817b14d206c45ff866f189e51943f2421ba27a4aaa0e7c185128506b64a884f70bc9062e21d85ab000203243378c4f11f2063c93a892d06164162064c1cf0192062ca3280c903162264064830921ed062e0648001035a10ec0c58c4e83a70d941208747069d062e3a387d517f2075c08988e90c96407c473857f0b3600040c5843909aa443c0fc878f1126031c1db844d23fe318a0d6c0010876313c08988e92082239c2bf800109221e34a3a897f0f5a062c07c8c630b56166c22784231a52357c0ae822281bb0d941a740c983a603240008bff0b5623e428b818f0a521f7c21d8113125e23a406e81ad11f2145c1ca9487003e086a06ec11311d203740d6c001111231b206ec00112be1c9408988eb105a23a4325901f0a6a112c081817d24d606b41a8878522de1bfc06e84bc84372354187896083a710ec0008bff092a044c474901f000251a44b18972819316ac10d80c9072a23e4a4385170a52074c515831d073204620e9c0c9043616ac47c85290a2e0e54a4381df0f4200044f1836513261d1c3f240c9843600045ff855900021f541b287630fe219440e98cdf195a03241858a8683a7044c475913711d2407c29a876306ca000418a874d2202074c6578ca7194651cc1f289591949) (ReplayFast.packedGroup 6 0x1044d3c04508f526961a09178933317d41fd899893470ae406249a18ec21d944cec66f0bca1ef24cdd1e909ed073e29e874d039e0d241a786630265265618180c105b50b161629030905f0b144174993858a39d24c8c2c518fd05fe162817e821f0b14087498b858a3fb22d8c2c50b61233e16290ea8e4f233c39343ff87fe1c9a3c8c7910e4d1efe3df8726839f0b140e741af835e1c9a4bfc2c523a1074e0e9872683eb0b140fa401b858a006a075c2c501d5209e162882692fb0b149af497b858a4d0a0c1c2c5030513ee16284fa8c730b1431c4501858a14021f3c2c507cd04261628108877f0efc393488f911e1c9a3c1c7830e4d1dee3bd872685670b1415949799d321c9a4bbc2c5295925d616292e892e70b1481f496f858a4bba4b5c2c524c10cd619a872692cf0b1497840c1858a03024b2c2c520fd258e162897892c30b14728495f858a50124a7c2c5129d227e162889e92b70b14ad4425f858a097a4acc2c523b904f6162813c92ab0b1475d4953858a41aa4a8c2c522a92536162918892970b1489641d5858a07524a3d1ff0e4d250e16295ba8cb70b1432d4681858a1a0249dc2c5250d24c6a2f8726925f0b149f8492d858a4a42489c2c52811242616293ee92030b149b048f9858a4d52470c2c526c9237e162921a91b30b1475841ef858a07ba46ac2c51f75030e16280c291970b147dc48c59eee1c9a2f2c5e50e4d1a7e34f87268d3b1a7439342e785ce1c9a171c2e30e4d090e121872684b30b1412c42e185c21c9a172c2e50e4d03a6074872685bf0b7c39342d785ae1c9a16dc2db0e4d0b6616c872685730ae439340e381c61c9a120c2410e4d094e162825284ab0b1412a4251858a0942184c3090e4d1a9e35387268d6f0b1435b46b9858a1ae2079c2c501e50b0e16282c28d5b1ab439346ab8d561c9a122c2450e4d093612687268497092c39346b3858a1aca188c3110e4d22f695587268d5f1abc39348999712000466a40e781ce1c9a449d4650e4d2226ae1802290671cbc3c2482f829a442a414cee11b5a3ca479686451e5d203e4988b488fe7172473540039fae000a3f8c16906f24ec41904373a6b608fa007c00f06e51f2600793e4857b003c15e47bf801e568a0d7c00f035d1e3e00788ca81e3003c07846a5801e1a921dfc00f077d01fe007807e8f07003c407477b801e236234bc00f0d2d1d66007949c8e9f003c822472f801e4272394c00f2405100e00784028def003c8c941ab801e06aa36ac00f24151b26007957c8d8f003c48946c1801e4702350c00f1fd51a660078f968ca7003c329466f801e44f232ec00f20c5194600790228c83003c8664637801e4242316c00f1f3517be00789088bcf003c7b245e5801e3d822efc00f0bdd008e00780228b6317642f341cb8a1e14740e545af8502398a2cdc59b04fe4f622cdcea704f23ada124c00f0491160600788de856f0adc393457b865602222acc2f105d1155e002947d18d90d5e82c835306ae2b222aacbc300022c5a2a9c3f70cc902960528553067239b22a9ce89067e398a052c0a51c7506ce0d98b1c8a2b1834a91411982321f92281cb4f06a62c7227bc54b0f0913d61708fba89e70b84144934289db1454292842f08ce10c2263d179008d12a6007817b204512662e48e9e892343d42da448f891e2782182c3050e4d123e000897c891756e439343078abe4ae20bfc34f0692570412a40e588de2032010c3070e4d00763c486d4802f05fc072400f801e008400e801713c600043f94483aae216ca174c2e91bbe1c9a22cc163089f1d2c4c6834e889b103420e852a887b1e0c3498439998600045bd43ff8b2a1d3a1f1c0e108863fca1e9cb9b00022c421e7c15d0b7e339a052c0a51c6104ce1a1813287631a44a8543938a6a14cc54b437f8efa44ba1b9c56b0aca4a0c89e434b9696007c62443158a7e3f5496e93eb22210afe2d78580810f021c9f942bd857a149c1f98908857b3df425185710d4905ee2a3817a84d310e489742498f3a3fac1c1421b8a6a01bc4198f5483db20a495f41eb803e02220f3cb81172a1a3c5cb41e38baa0c920e7cbe3069d06bea4393ec82670f3c2794103a9064f7a064c6750dc902ce0098268815b070c01e834e814b0cec717406b800202cc637401f8166000403587db14461f7c00f406b814a077c056812d0192152c0ce806b0b5216ac0008133035e4e243ea8763296e0afc84586ed01ee1af41f18fd1093218b40f181cf19be040c66241cf800225dc47388c7091e333c4c28cc0835f04cc5fc90f6826704cc05285ab015a04b421e41ad8e960d3a099c0b30002336429690f7014a02b4064800128ca580c4c58bfe823b01cc4b540b3815a0004059857f0b6623cc40e80a501925194b018bff01ee0dfa059c0a50f7e007c1ca9486815b02940648001296229a200fc01f21ee03242a5806b033a16a42bf8001015a02cc6588a2519c231040ef83fd19b2040c66486a10b260f4c66886970dda16cc1f188e711d2580c463904101ee122c84385532049040e2bf8556816702b400f90f70192152c2bf8001014a580c67c80f70206047466785b311ce23a447988c7203e2074059865d201a04cc66340b3819233e40008ccf2c0603dc2bf8cbf234a1554a1280b2823b03240529603020603dc67c86e70a9615fc00081ad023a)))) (q (q (ReplayFast.packedGroup 6 0x135c74e85190a3a143c21884bb096e0a5c7ea961113a50b9e28c850f097650620d7c119035e135c28c850f132e35a20d7c1190a3606bc80088d4835f1a1c0d742ad860a3f520d7c1190a36143c1708e2d0f0904660d78119068a14741568f910a1e146421589d51a550ab62fc81190c2a255408c861507ee35746b482e12c1a342c6a682ad0156381208cc11905ce146428789ad05c210bc0a68c88823335bc33684d70ab606bc287851913b610ac217870f11320b9c63d860b0c6a0cac1fb822d0ad6136c28d89d70e761ef4695815d14e2034c5c58f8d16c616fc08c473ba7ee1e9468f873b1ab9275e6838d0f13ae4fdc3d2873a93af275c68949dd9716000466b49db8bf2276a4ebc4d713ae19b463d49db85ce276626b866d18f635a44ebcf231a1506be17385190a1e06bc217842b0e1e34ac0ae89d513ae16fc10f49d78ada15a428e941d099e04a46b8930e93ab05748e541af8a32143cab0842902b606bc8e58d2a835f00f42b688d905ae15a44ea822d09ba021401180c505fa15ac28d82f9008e06bc3e98d271ab5275628c850f135a0b8446c842e85cf275417384b9097615a428c855b0a1e275c24089d90bf210ba4ecc29b0a11275e4ea915105ce275425c84bb0a32143c21782990a1127562b4855b05c20b8c24049d3844634aa173c5690a32156c287847908f610ac214890105cd274657680011539266672382c71c8113f64cc84fd16fd273e35080bd0d7207924e6cd631ac21fa245bc8b715412716a018774934f0d3478b8774925f24bc4d345db8bb617444e249cb869e272651e877488ef1eec23b86b690fb3c841658de2838321f40e0465b8cb61cd24e2c53d065d270e3eb809a93833c8413c8ee8937b0b0c2e985e302fd26e6adf8e7e936f144c28b80629367423c64446f98df238824d5c5c91d4521de43b8dc693371ed4159499989fa03545284825904a0b2c42548ef91722d0246dc54311de14220f1c25104a6002c0f148338076070a0c3c187184920b645c808916811dd645c8c1a8d2f19ec35a43cd879a09922f5c5eb0ee90cbe2478832853f00b44cc41c184f245c2014c32f0051016e117805a829f053c0e04145853e05121dfd487077d14862908696901f46f470145cf825a12f400085ce8e671c1c174459b9e9e25aa283ceb70e1a1c1c3998f1f1e42166c166924d1bc512f625e85068fa335346b482c91a75065668a8d45032a35923c8cb65149e555c59047758cba08423a7c59b1b311ae60b483488c931abc23e45b5803e2c822d6c67101620ad202dc0b500b6008a2bccc69003e2d3a2a6c7d1039105ce3b1817289c70da44cd44a986d213da235c6370fa50f96000864887c711ac81a439f867e38d21c9c00116a90d2e3f4860f0d710cd60008aa0848f1d8c90c42398c7e1bca0d8c17d054e3e1c0d84207857253a20c3c01f1679054e0158238827f2cfc0008c2c826318443594117830e2d3a070c2c303be1a92035c4bf0b1e01aa04bc611131501fe2d689a9227501ae23e847b0c2211043594017812e010401e8017042a12fc08b4017845a025c005830f00fe04fc0988045008216b40028017000201ac5778cdd197a333436280e111b62fb2070c001048e15ec61d4017969e0f8c31a830f0262025c02280410b5a4c3409f8005072608b4005807f01c2054c00b8747066a239c47988c7209a432c10385170a521e141a88341074e0e242a781df2539081e5a8863f164e2cbc1f286c522fe28c496b80f723622c7a03fc54b00fd005e1a585ad040e2a8454d8a9d0d8a005a1a5cb430c7e2c6a103c20711e6432c1cf4153808a01042d6830f000a273c123834b168e2a740a9839e86973d6447990cb002e0d2c3628a9b073e2d121a5c34b073e2a8200bcf5911d620b4474864b11ce231c2cb86ef0d0e12043d584350f7a1c9494084e3002e521454b4017a72a0fec54d8017168903861878131012e01149868597000a0f8c02085ad027e0e4c5c38b7501c218fc3778b2b0d0e273c12387ab153e203c5a487bd06aa1ddc72743e3861e04c404b8045008216b4986813f000a0e4c005822d0262165c002930d0b5a1bcc378868701c21eac3de87250e8e1dd403f83e30d8a2d1454d904b17050f8e1a58aa120962e321c9c78b123e41ec48a88c71eb22e345c18b730d8a42bc2a69394866b091ca9f8207153a3d6454f4207840e2e145ba8b2b01c2236a0c0c6f3260616d209fc30f0262025c022930d008216b401e800b0012001c2cb822d097655a419a89ab0b021d3c21686870c2210d431a864f0cc6179c12986bf0302153c09f418180d61e2a09fc00507260e949cb889a81c32e443628b84812f0c3c09880e10976151c1f181810e8e04fc46a809706ca428a09fc4bb03021d1c116813f23fa114e30882548303252c0c0825087c712ec2cb822d0b521abc073879107c61ec42b484410dee12a445e413188a61f92070c131045a165c07086af01ce04fc3d587bd06224faa1c9c005136a2d845b68b7116d215e49c24207872616d20a9c39329d90386098822d136604fc49d859701c104fe2cb874701c31ef489c83070f5604fc0a980e10dee081a4dacb6b00d6334a4d9c61106160952098cfc70b26185c098894b0622095a4d8c01f0f1526be31985de934f252c23c474f8b524aa411680230e9e269a4d5c56f0abe) (ReplayFast.packedGroup 6 0xc240bd86110c2a182c18787490bda1c440ce854b03b600dc46a85a90ba617443ba88cf03c625d412881eb039210b400380090f221dbc0df826d110e0fd4321838705864ef419b8f108bdb45140edc30d061205ec3a4860b0c2a18442ec85d303b613f428b85290f0a0dac127878f05da139227ed09724520b0c27241db861a0c24187817b0fbe1d2430586150c2223542f885d90ba61b9c2a5819d212a1d7c91482c30e2211f4a38856103b644443d3820d05e61f3c8f78195007a17b436484fd25ce37aa27ecb530d2a13f45bb8de88f9f152c1b3897503891e9e84a819d0a960be40e392f706ce07ac2a7475f808225ac09e95908e931f8c18787110da3087c747467f81662712321cf491b7209ec77645ed9dd238843218f448a0f1f3c181419590fa3be20bdc17b0cfe05ec0ca42538752227483d8be11eb22f7a0cac001061a2c720bdc7110e920c2411a825302f60c3c186819506ce1c1c38684970eba1d7c17586d1104e1d3a260c28104ea36820cac749046a05ec18485070e0e1c343d3876f0e1a1c1c3a48253263e0c3c184830d0dce028c3f387f107ee13044a985ed032a11323f8c30f0e0e1f8c3a4823512bd1f9e175924d26f51e9e37a82eb0e7a0a0438a47498fc61d223b4c2ed05de1a923a4c253061e0c2418683e912fa1e9c39dc367238a584238cc27b1cc1094e184830d0eea094c38c823707d11c6618681b28c670bbc17443e98e223b0a1e9c7491e9505ee186830902f61dd43ed82530e0e0c3c3f183e907a60d5c1a88f9f0a0620cc0f5821e87d30c34184817b0eea1f8c3ed82530e0e0c3c28181eb0ed10f4e38886dc82f71f8c1a883d3061e088c1a8870702f60bb41f4863305d105ee1a8870706121cec4aa8633068e0ba438c87db0fe20bbc3d1817b1a4d1cee1a883d3061e470cb08463386a21cea0bdc351091e152c1e987e7263e1c1c1878309061a1e8439786fd0e221c343c2865d0c6625540da817b104e1b720bdc7d10e661f5c0bd93b28c670d44383830923f618cc17586d907d30c24186897d07a60c3c1f4854b039206743f1821e87d30f4c18787e304450f4e3f38707061e0c2418688f112f60fa4186830912fa25ec17682ef05d61f6c745830d12c226e41e988b317b1258618793a90a9e1fb4000801f0fc62a12478c707061201b439dc73b0fcf1c1c18787e311e21b443d3c2230e223a3a368c7e70fc60c24186897b0e820c3c00d86d10f4e1da4184830f0f4e1f4407589670a964c7c186819d28261dac2958961072a4ec24b0c30312a647ea3d3c2ed05de3e7c41983470fe21e9a3f3c7e3061e0c243f382e905da0bbc4b089910f461c443d44991843e01b24b0c7e3061e257e1848903844601b23f3c309061a1f9a478c8f10e221c1c184830d08fa23544e548f1861a1d7c18447e791aa1c4423e475f92f6272a39fcd271d151cee1878c8906111ce61ca92d08cff0c345ec466d9b0a0a0c73445e1843e16d62da8bec8a1f028c25e8db087d317244784381843e48221b1d15b050209d46ce42e78c3e191c1fd8903120e2294402937d01aa19fa169c21909c907be7a28a1b1e6d072e72b8ee51c3a3d0c7618d911e8106be7628f351e9239646e8958682cb055464440698e723c2201bc11902ca00dc14c814d2b1e1fea01bc0371bfa05944d68069006e135c08c8fc71aba34043af8d6507f62bda0b2c16500d200dc26b81191f8e15a42ad848118f606bc0f781cb11320b4c6fe89d10b7e38dc34787e113b90b4e2ad84d702323f1c01b806902ca15a42408c7b035e0a640ad80a3079e4ee20e5c11909ae3f1c0b280690ad2156c2408c7b035e00dc0f784d302ba17840e589d11c6e34bc2288d0883df135c2b4855b090231ec38881af996a34420b2c70702ca00dc6a941658bf201a426b81191f8e05940d7828303de06a469183fb05a62fc445182891fae325c67e41ef806e17e46fe806909ae27420d7c5f91a0105962fc8d011aca00dc2fc8dfd05c601a426b81191f8e15a42ad829b135a3f2c284897313a211ec0d4815d1a3101a6034816505c6135c08c8fc70ad2156c0d7847b193a19b20d7cd2b006e05942fc8dfd13a906264b782e082cb35a42b4855b09ae04647e3806909023574685845101af12bc5a9407595320004574406985c226b4020803709ae04647e3866d1aba35949fc941112763d6c680875f07f62b2a01bc069052e0b8402089a9027a35a403482e1052e010412a85d3119e0d0403a89911a9a4fe44d684d702323f1c3368d6f1aa2347c6b28d1502ca35741f48037034e1cfc6804037875a00dc16987e7114501d62b6856b19fd01a63bb829700d206bc0f782e280d30a5c26b81191f8e0cac1a08345035e0b8c0c48d4d00d200046b78d5d0cda342c6a88d1f12c217fc5f580d702ca32ec03a958a831318441718255001215b42b5895f05da0e02034c61104aa009426b81191f8e08a46ae866d1a16354468f8961075a2dcc59480ab02ca01a403a8188835f156c26b81191f8e15a424089d8823306bc3b985190a1e0b9c21881190c2e255408c899705cf06bc08c84190eee14747c8811909ae3a7425b84bb13a506be0d7877f023206bc26b8e9d0a32143c39d894b11aa0d8c14e82e7086234ac25b82228e7704640d7873b0832265e26b8e9d0ad214642ad850f132e0b8423f473b8232)) (q (ReplayFast.packedGroup 6 0x12f203bcec71e8a17dc6f7803105d23c8413f87171b6a17b40978ec71e4217dc03b8e5a8e2f3c8476385b9007e10649ea866b9dd24cfc32dc3391cb517b61758ee88b731fbc79f45afa6563ba22d6c5ed1cb516067e48e9d0d463fba27ec3f707f60f7479b435b845a08c440642c38a36173a128cd3b1aba34546b693411a89065e0a8819705120e8a0cbc197035239620cbc2511dce0134195886904b900a60d48197103e21fc014800106b50946020927f12de094427e8259129609bc7a485d50be223641448db303aa0b0c46f8e1e875f0cf445442c39e6a0754773804d005a0eb47cf8ee7044e3d14780866b01620b0c17d8f470cbe4cac42d88790fd6230c2d681610e2e0db41938f1285873c040588f450cd6089c994885b10f21fac15a816106da0c9c35841d582a23a420e7c19f0fae07220c0c36709ed05fe1b483a282f70d941d141638652178c161411583d60ba414d83a31202250c0bd81630faa1dfc08a810e82c705ec174860b1286058c3bf810e82c70ba411681630fc905ee174829b0746235449e85431f8a182c12a800712864c7c480877f0fc2043c0ca95cf269a03fc0bf8181042e0ba446a93bd0ece37bc7a68ee9035205ec13b8ab68303002c0038037015a3e9c0d292831f9505fe2dc85b728de4b4208ac7e51eda1ce439a821d03025842087c1eb0536227c1a4860b021e1cec0ea410f8536227c0e7860b04aa2354480822d021e0fdc1958009137a05fc3898825075d043e00580070746160463d810f0fc21f5444c86930cb6057408a91fb0b5d196e0568e3713a1160625d8580821f0fdc195810f02fe1c4c1d7ce5b1e9a0ebc79b45af843a22b44da45239d0a16bc6c442ff829a0e8a14ec29d1055093e18082ff041908de2ee85d50cde22f2084c46900862422035c1090b561f743f087e3011223bc0358237049e12ce3b982d38efe28f211bc4b3097e001407f8ec7046e0c2c5928b27165a56cc597424f85e20b4a035c7e10fc604244a5806b12860bac46c80ff1dd236d46f78f371e8a09ec1734109849e0e8c178829b052e04242df82d38fc60f0a127c6dd033316fc0364117a71e0862084c7e10332042408b824f0d761f8c1c0880c849f045c08487e30fc21f742d584fb2a0e28f441641178212066480241098fba16ac04485430332042432d898d0a52045c46c91f2822f045c169875f0329042608487e10fba16ac3f184fb250a022492d88ee83331f843ee85ab011206644778a3d07460bac477824f03d601b41c7c60d036d093e05c882f05521dcc51e41998fc216ac3ee81eb05da022417782eb0212279c46c8943129623bc16e87ed105229c45348a5114a60e340cc838f11fe290480788fc83c703446f741b78cf61aca0c0c1eb049e05740da81b70a52149c291851d0a2e00841859597030210ac46a81e28303093c28e85230a52145c1859597036a06dc0c081e3947a0d3c45c875517a506060ae824f0042085c1858943091e3f2c002832b11aa3f1431a819b033e069c3a4844b0b021a1c0c0800103c50606634897103011d2600289731e7e1a4c06b424f836e093a39dc5d50bba1992399c4410d051ca669389b10a9d1c2e01c9584818751e406146c98e16134234ac51f085d1a067518e9b1b1e286c73b467f9d3a423c7e346558ae6159c2b6856106f20302321c79d0d0117b619f8ec689834bf46cd86e9098239aa1cfcea1073e399a173c5f505cd173e28c84db135d0d2e7f0834a8b3700dc2cd45b585420e8a287c44b1435142609683a28a073b443748ed283b307640eb88d683b3076458a45018e1a0a8c28444fd8082182c12c444d8c1224a2201c021043d0fd626895df09a50f5e3ea839c8787571400243b985e21b5a173c3fb05cd0e8e0f58508854f0a9c7c3910e870f3c1c1638df2870311bc35b4363921a247a07fc0ff00021402187c2c300410c362c480d30fee22fc1e14309807a0ee20f1cf431cae22a4799417b89c2212c1658f3681d71f241d140478e0e1c4402386d90611011e18681e305de0bc407587e3061e05ec02385d311ba1e6c1c09510861b0c340f143578f2e1a02186c0b9105e0c22075c7e303c60c3c184830d0e221c1c38680eb00ca088c80282eb1f3e010c21684bd0b9e000437a8a4881d71f8c0f1830f06120c34075433787361ca2075c0eb044645946c542538e221c1c36e41eb8fb6011a0f1c30f06121c1c39982ed05de1f8c4818991033a580c10781dd0586174c0bd41db8ae603020d0c21f1019011e3f181e30e9205ec2e9830f06121c1c023822309f9011e0bd85d50e92076c0f5874b0342011c19489a6808f05ec2e8830d0bb21d240ed81eb0e1a1d2c3838619069e0b3c0d083510e221bf40f1830f008e00fc1e883d70a1e1bd4129404783be0e5402394810d49093e28b938283d7078c186877506d60d5c3888f1c83c7076c3a485a902f617542e8830f06120c340ce81e3049e1dd40f58503046e34ec75b87070e1a1dbc3bb87811d8a565430c8363089a19fa127c30d061e1d240f18309033a076c0bd85d1049e03ac136870d01d61bd43758963007627a2127c17b03b61d24383830d03c60ba4175865506ce1baa0f1c8870b69076e186830902f61854305830f0e9217b4388819d0a9623542ec85d503b6093c1b3873b069213dc29284290166100c19441db861a) (q (ReplayFast.packedGroup 6 0x228c433927b10f64f12059c6cd1e9a26ec72d402f80063d2c2f48f450c3e3c0c01e80a9009e089c2e38fe904c621fc49185c50b9a172c42d886110f249ec9e290d11cb63d3401787f501663c840dd887a81670cf439b817106c102c600185591e9501e601880031e9616e41d180791b6a0a642ac4079806237bc0018f4b025e01de17e8e20806316e40188db500ee02c41d180b3053601e2059c5b9006236d403b80b10746009c7748f2104ee000c7a58ec7055200ac17e8e2126523cfc42d81f3109e3cdc301865b2b0502c60138ee91e4209dc02682e11d8e097442d884f0cb6054a03bc0311b6a000c7a582f11e06009c77485b900923b1c03b827305460e8c17e87791c423d342d6826080ef00c46da85b900923b1c0138ee91e8a01dc03ccc89006236d40138ee9089607bc2348f3e80ef515c15d4049852e053a018c0031e961bf403280c7000604e440e89210dde0012013c00305ee3d2a001cf3f000616e401882d7004e36d401dc2990745009e001803105d63ba416b85b907460a6c7a2803b1e6e042402286171bde009c27e8048804f000c01882d70b7200ec79b81091bde0bac774802708960bbc710812f11ea036a024c2ef1fe204bc710403b800600c416b85b907460a6c7a282eb1dd2143c001803105ae16e41d1829b1e8a0bac7748027286e0b9c6f74031804e000c7818049052e0a6414d82891e4236d47a28ee90cbe013499a886110c62014471803100ee3cdc2fa803a80ef009c00180450c2e13f48dc8e5a8063000c7818049053236d41448ee900620a6c14b844b03de252c1958027266a217c4418f211cb606a41b040499d2619c401380030b720e8c1708def015616fc158886d101601dc024844b01be00042f040499d2616e40248db50ce2000c1d182e11bde02ac158886b120a16fc013931519ce189c79b83f71e8a17d46bd4077805e396a024c671000616e41d182e11bde02ac158886d1016009c0188ee905ea3884097887501b100c6013800305c228d40558dee804f000c13785b9004e00f40188e21045a3a4c03b80790092013c04d8ee9036a0bcc2f7407980623884001826f004e04d46f78f3f1d2616e41d182d71e06170c4368811015201dc0f8810b090a484c0f5803d045a16e4111864d099e13440da8145010a17bc7a282f3138101de74985b90165009e001823b004e0b5c7814027800609bc0188e21044a08ec6da8def004e04bc02585b90162170c083886b10da1214401880b10223cfc6eb8105089607c40f584cd07ee01e40d38076847709bc2dc83a2806b48cc12a4031800600c411d826f0b720e8c6da82f51dd2013401a8def05de3c0c33880ab0562346c435423b84de08962dc814f87460b82018c26f000600c409ac2ff05c100c679f8def04de000c2dc83a305ae3c0c05582f5000609bc2dc83a305ae3c0c028803d013e106479b84251e8a0fdc4e0932f0d9a21ac7a6868b1cb5000e76380311e7e000c0a78db500a218cc1378d691ad618847a2827504fe04d4774414f84e60a4a077c95b12ce0c641bd8fbc806b188c14940039d8e000c6da802b1e7e00c42dc82f505de3ba4174933510b6213c11280351e6e180c11f823d1d8e000c6da803105ea3ba499a885b109e16e479f82ef05d2089401a886311c6188c79b85b90a023d142fb803b87f6191a01ac469008625fa001c03100a23cfc0018f45054a18843194003806200d479082911e7e3b1c2dc8003058a0a341778ee905d203d405a803b01de216c234884f0e163cda001cec70bee00c401a8f21052208ec42682f505de3ba40018f02806b3cfc0188ec70b7235a46b582a10b6a396c01a82f505de3ba478182e90006053c426917b1e890a4e17a8ee88523196c7634265909a3f5c07a423d8cb63c82112c2bb047a3d140f98f36826b0a4479040b3a426087a018c0311c423b1c2dc8d691ad602cc6da803b026a0b6478185c310d6214442e8f3f04ca0894774829527aa0a447a284191e4217dc79b827f0072365a132c26f051a16ba112cd691ad64cac13882751e42053c7a241359e7e02cc6da80311c423b1c2dc894d05fe16d479b826f051a3c8401c86030cd502ce0188e211d8e16e4015813507463224137844b1e7e02cc4a68f451e6e17dc30e83fb298a4df20b7c9070c8d02ce0598e5a826b0b6478185c310d6214415d8f45026a08f479b81f31e7d04d616c8f030b8621ac42882bb1e8a09f479082731dd235a46b58292816709bc151828f03e63c847748f3706724ce2018ce211d8e37bc1748f3f006236d4025812f015216e41758ee904e64cac43088051022285c08281a703e201de10c8e92806300c438782e91d8e16e421282a505d6028c059873b1dd2069c47c804f0c460adc194826510be220c3bf8f21026a09c41b0403185d23b1c7a2803104ea17b2018c0771e6e3d146f782e9006236d41fd955d0ffe3f5c99585ec80630ba417580771e6e0eb47638f450bee37bc01880a9044a16e4774804f26564cfc42d832b109e1fac8bd81610b6a3c849bb9311026901de7a285b900ee05bc6da841905423bd4749416f9d8e16e4140816f0ffe20047eb884f26560aec774828b074505be2dc8def025e255c7638281009617dc01880a900f6285c1fb81a71cb605bc774828b07460f920b7c03101520894995933f10b605bc3f543e587ca) (ReplayFast.packedGroup 6 0x7f4753812b086601342568861044220140d3807c828f057473240c18d6e4dbc42188150c720fdc2fb82810182372c0a3812d029221dc3dc804b070e0cfc1b94147a6de205442182810d6a19e435b863902460bd46ed843310b6213c3dc9587070d048e47d948f022f16fc3f640c1813a205430e88430d6e0fdc4cc82c701821ee478340c1850217dcac390bd10ad025e6868d4f058e34f2008c1eb01e2183c1f08471097200442878097036603041758d030bc23f82060c50f0bae01dc9a84097861611c430781eb0972118428880f107463a3c98d85d71fc208c433d847480230f841e5846108e207ac078860f0022025c060810985de4652060ce8f074612e408485670ada01dc11880c10d42099c08b40978022159c2b6860f03d60f8423884b901e2025c0af812300ee08c406082930eb20bac1f793b70fc20872091c0f10c1e07ac0088109836e465204bc4b905de051c03b8fa713161f9402cc2f90dad004630781eb07c211c425c83cb01e2095412c829b09da004404b81b7242e042418580bd0ace15b43078e8f03fa133402c4109812e0a6c14b8289061623ec3f6830303fe08648fd8fc0810f04bc6f54011853613b414b8289045a1ee435c810909fa179c1088011004602f40ee830b0ace15b447d87ed132a087c3ec839c80230044043831d024626da084c69b0212194c0434109804602f40ee830b11f61fb410f87d90211194e17e89b6897315ac2b284b88baf143c4118fe088eb146426d865308610f860f580f10c1e4dbc74e919481e311d41f080f10e121c0c48840f18d6e25cc49689130bda03c21f0c3e109ae175c23a80430c1e147c1f681eb0d6e244c3dd866f12ed10be21782ba863b1ee42f38349063a4bca370c563263e24ba36dc66f0db5190e32183570fc91b6e2cb87bc81ff1f8407f466592e6199234cc9cf04b112e62b9899a88ef181438084bb0d690cce2cb83570f790b7625c82ba835f04b464440e58c7625340b2844b01ca0bc4001846d08be05544b38f9f004a06bc34b80b2835f1bd46b38db31aca3b9c7a38ec51cb206bc99a85fd10b6213c11f832b06663c4c8728fbc81cb1c54072873c832f05540f5803700920b840208477000625343fd82dd016e1a6417d86971b663c7c0cb89aa8d33237c27285bf064a087a23bc29108de11dc97a87b523691a5e3748db71dd6191479c468b9b163a441fd8e8c8cd713fc6f6429f9bd20a7c6f6465f868a52aa32dce1f07f6386a326c7050fc9191e36b87e48c4f1d8c3f246218dfe181434b45ed82a2055474744e19cb23cd42708f488bd30014574868f15e5178669d8d0104e635122e6c77f0ea9172e6db8f3907f63d1a2e3cd9d1dc60fec77343b5876a22222e2c6bb0cfd07562e283a303aa37b22e2c2e11bd90c863c383208b870b8c23e45b987d60aea2a0c541057508ce1198231290e243c4c045af9e4e09c477745ad829a0ba22bdc213288d156697e82810e31143e4a58119263e3f8227ed3691ff513362a395c68233135c08c8fc6897b3a5c732833f1c65125604a82ba88b31c6c390834888a3212421cc42d05750f9604c82ba87af423c15d439f8b1e490a1c8c63f1d210e3e2df8db0870318fc79e437ba1b21282192c7a30ee10c8634387bc85cf0c140d942c58d0e0ba215dc8bb18c100768eb839100390ace31f94bc852b11441fd8dec852715840ef80c085231c141c0428d8432399206ec24101b909863b18458847b066c192423b96ce007c21c422783360722112c7b9071d07ce2e9959883df15d43db82b282ff1b1c39784a882f71a4c5a941538d22000a058c6e9000901de06c8747069e02c406c8077020a05ea058c0b108de03643a38077069e05ec0a7c1511d1d05163bf834e827f087440640b180ee02c406c8077020f1d1c0bd834e81bf151c3278ffa81b3036403b80df020b46540ae880c81bf036403b873101b205442378e8e81b301dc08287d50eea036406f87b90b6a14040838475027e16ac2bd842d10922d4209fc17f04460e7a084d4f50a8221bc372410780ee03648ca410581be1ee44e440df80ee1b6406cc07701b216fc06f900481cb000c3698a1b0db5037e03b80d90b7e039206cc77500ee036423787d1200a117c10f896704464e3c0bf832100d103663ba807705d21ee406c822302fe28f206dc3f10dc10366406807681631cc417440778faa01da03cc4951699016e958822f00b61a6203bc07701621abc17480e9091e03643c7807881b30364357807701620ba4073961b0fc222f43c986af2272039c111848f0ef645e43ad8367064503663a386af05d2039c03b80b10fc21ddcaaf8069027e061c10f890e816707ac002407781b202cc05886af05d2039c3f08747069e0d3445e83670f26088c03b832881b302c41eb40b381621abc17480b301ce1f843ea821f01b222e409f8ba5188243a461d40b381621f840c380b300d2557c51e40b3891e1ddc0598f1681b3123c96292b30eee02ce11b832281631c9c24580b30eee02c2059c6af05d2224c3f0936681634b143ba4079873a1cfa03bc3b505f24ac2018c5f704ea3fe2017d30b01f236aa013cddb05963b62001c0030b7223ea001c0031e9601dc03c80311bde009c77480031e9616e40978f3f1d2636d405882d7053217a47818f4505f600bc4e081bb1dea0fdc20c8f370166))))) (q (q (q (ReplayFast.packedGroup 6 0xad41b686b1119639641d78f48821f004447d868b07460a5c065807307ee11441fd861f086605dc70d8f1b10b6217c4318efd05fa0be443c888311ca172c7948671056a0db41b785bf1e1e134446584851caa3cec334833d071a0d72056c0ad07460a5c1d1826f11f603540878ee31c1a3b9c2fa82fd26fa3bac455861d02dd043e1d1826f009a043c70f8f1f05fa3d1c99a8861100a46e472c410f809a0e8c13788fb01aa10cc50d88611e3620148dc8e54815b04b40a48e1b1c3e4d2c7064017805200d4008812f11f6005c228815d015a39c40978ff11d2102b60b888fa802f00a409788fb021e03dc01380350536001c0e081b2800f0574308829b04aa002c0038943263e00dc05681f30cca04c43ea80170efe0dfc0e181a4815b0574308829b04aa002c0038943263e00dc23b84bb0cea1adc3dc876d0efe0c0c3dd80ad08421fa410281a4838300a401a81339dca09dc3bf8f1c821f009c3088687046a0044155936f05a221c448b830b0366001402784510c6a1bca027c4bb04720aea013c035005200440018027009e11440f5810f03e208a409981c0845300a401a8011009e000c013845103d6043c0f88de9026605da0f8c1f11bd23b8c79a8177025a3fc20f8c1c1025a05740f88e91269639c20f8cded0c8a376a0e0c3a305e20bbc0e08df11b8e37b46ed86e900960cfa0e0c2ef11f602ac09786451c19043e008804f08a2009c08782bb032b131409e410f809e009c0148011021e37a40b8817791f604bc1778e1a82e30044228813382ba1a2a087c0350022013c2e391f9004e000c01483fb052a37b4055893d18f60c2c03e82771e3e264c27040ab91f604bc1778e1e809f1c3414d83a300060044027893d01fd013e013829b05de0bb4305825500120bc44a18035045a00a432186d70ee61dfc3f28a33021e157416086d50366193c314804f0666544c265404f87f23c72013c0270ffa0a6c08583a2804f0044001804f006a009c01486450155013e6f482cb1df900d614482eb0746013c01a810b82ba1392055cf01059637b201ac289002211443058034809f0a243088255000e004402782890c22095400381eb02160e8c0ae81b3000a12ec05582ba821725cc13640ab8c7e2494748404fa69a1142014c1331af200a46d280ab108600446d788fb07460354137829b051236cc6ce861f009e35f417e82f91b6e19c47e1885b10f2229415a836d0216369a027c02910860e8c14d8db30512367430f80111b5e17d414b8da904de35e447d80d51b4a02ac11483ad00663ed4027885b10be22943f58883078a360c0b8817706c1042e4658d831fca36e2014c0111b5e35e401982ef1afa00a417882eb1b6e367409983a304de0a6c1518d931b52180c078d33f0672360a014c01108a203c4185826f002236bc6d985f5032a35e41778d7d015200cc47d80d50fda0bac6ce802910b622941e083f7002211443848db304de0bac6ce802910c220441778d7d009e16fc2688485021607c410f41959af2004400182eb1b3a06546d981c104de0bc417786971afa013c27f41c1802235e4001819508a203c607883a2832b0b346c9829b074604ce6d880f182ba362a014c2ef264635f2008c029026600446f585bf1b9d00460088029026603c409ec8fb05de1fb42df80968023004400182cb005204cc73d85bf0ff900a609980f1074609bc0088003027a0ba43b3894b05120a5c0f5832b004e06541338343277a00a477b82cb1bc104f60f5813301e20e8c13788fb0022000c17582f105de025c09e81c1025e012c6f88ddb067e1a343748ded05360a8c6ea849700564cfc1a5c3391b950cfe333826f0d96121426886630cd5070609980f107460044001872b1c460a6c0588e1e827b04cc07883a30022000c6bc8db7059a364c14d80b11b6504ce09980f1067e11a402180111f3e1b62099c33f08d211cc0f5804301e200444d6804912961b8409986a3027a26cc2de8ffb0b3608b43c2865d0cfa0f0a09ec133067e11a430b894b135a08b40f5801104ce1f043a387411ff61f9432e8637015e1b5c17695248267252c0f58fc702661d3413341339f8e0aec4a5832b067e11a402184730dc2185c27980f1009226b40f583a304de23ec00885c50b7a04cc7cf83e7027a0d2c00290bb2b8a4f1c6d88f3d1dca387417d804b06fa3cac28681c086971f34283433f81e23222133c0110526099a18ed5c505e21b62078c5ed01e10a4e46a80450c2e0a5c14d92ff0f7a1e54266832e84cf235414b829b0f820962078c0f100221b74110c15d00d9062e6f882cd1d910046110801082bf14ec3dc908281e30c2c46a40118022057c0f580f10d6e119c185818a84b33ffc3f2418b91aa4652008c01103d6088435b83c701e223ec2338e8f0c1e1acc33b83d508e2057c26b931b0696099c0fe91950432062c12c426788ce025a110cbf9002108462df880c82bf07ac078860f05de4dbc233815f012e23ea0afc2eb06162354060401181e2183c0088fc707b2119c0a3d19505de0bac04b88fb061603060d980c10de9025e04b8db0818317340d94097810e387203ec30b0365009676c82c71bb500460f580f10c1e0fdc0088467082e1adc4b989130d6a4dbca548e9d102a1eec33786791046210c0038009004a025c2ba80c11baa051c47d83a3025e09bc43b8e6505ea) (ReplayFast.packedGroup 6 0x9bc0cb4017802e0bdc003801705e2009437d802709ca0544003801705e21bec01383a30db2139464480770b7e1f9437186ce804f181401a4025800e00440134017804a0bac00b4025800e0044012802781ca1142012c017002200b41d1826f05460a3c0128daf1b2636dc6d48d9d0072180c17780f11af9009601683a3051e0a8c1378017000e004417780250c76009c7648f391c463b5c775802b00963a5412e80311a09009e1d1826f05460a3c17780250c76000c33380271d8234f469d8e091d6e3a9c1d685fb0096188c99a8e6510be0f3444187131c8206a41b0832b1d9a00a40344027874609bc151828f05de009431d8003004e39c499a885b109e4b14a524027874609bc151828f05de009431d80030bfa00ac013803104a24cfc1d182a300620a3c6a383a3054632240c1846d009a0d1c3ba404d92ce02e4872816280630cac51e80690e3a00c419c8d211a3e00a2018c71d1aa63554014c96701de0de419340278056386c7068e171bfe180c99a83391a0900962138f331d863b947a08e1d1cae180c439933e802f001c0138017004a054474a4025991211bc7a04017804e005c0038011005200940088daf0072180c01883a304de0a8c1478da91b3a360c19c8265047d00c600381511b1500a600b801100521144018802d00560e8c13782a3051e3c7419c8f331dca180c02693271ffa560a018c0291cad00b62f680068053009c31d8006804f005c003801100061cf41e982c900563bf401381550e2200b401480b11e0100a637c8155074609bc00182c90bfa0f4c280828f0eba1b4c014933e805b0e8c137802b00060b242fe82f50da6013432293270e2a216c280884f0eba08fc014c3391c8d009e00182c91dfd005e7648017004e001c6c986d912a20a3c369826f009a4c9c42d8861100a2294151875d00620fdc3f9800702aa00447608e410b7e339c2258fe50ee63b2a013c01700061c5437483e90009005e00b8006804b18ec22840178c763b0a003c007002e46540358007002e009c01480251c1204bc01688fa802f07ac0138029004a001c0358e09025e23ec00b807b000a1a1c15582d110e2245c33d830b05d606cc37a804f04bd01ee003814680d701ec0d9830b00fa01ec00b806b0cf6009401381eb0052004400389bf11f60e8c0bb812f05d60bc430180971c1a345468b8e171c460aa407a860512ca097c42d87bb08ba213c4f2823f1c4a0cb40f786551c2901f60358025004e00a4008807d11f60e8c0bb812f01aa0a8c1458e0d1436387a03ec07d00f701ac00382eb0eaa1dfc37a406b804e00a4012800710ee04bc47d9195005b05745224025804e005c0148011000e26fc17782f505fa0be404e8813005a052447d83a301aa09bc03582c7004a3bf450d93350c0620dc42d82a3109e229426c89e5047e26241c3832b065a137c97d87b90a2901ae13780d501a2032c75289bf1d823abc75383ad0ce201343118a1b266a20dc42d885f10c20a8c41088790fd6220c40284d9056a05841b6836f1d6600c4038806b11861c4c193832b06c101ae2ff83bb1d963ef4195818d133100c68dc8e40805b001c0844027804e371c17a80271b8e00446f480071baa00a46ed8273006237b41fd82fd1be200b499a40318052001c6ea8ddb04e601340138dc7002237a430189bf05fa37c4311826310b6213c11f803107460a8c1a58de2806305246f54027802237a40038dd50c06005c0f58029137e009c09683a304de00c415d83fb1bda181449282a31bb6378c1a5933f1be20bc401ac95900ee262a018c027025a0e8c1fb8663004e04b41d1826f005200446f480071baa180c6f68031114622ac7eb89070866376c17b8d7b1be100c600b80290022001c4df81eb1bd23754013812d074637b40188df30c1a021c07b937d08961ad431c8679024500c61378603006208fc42a88ab26fa112c35b87a50c0100c6137833b1bc60a2c6ed9323005b218c4718030804f23ec01688fb0052001c6ea801108a20c2c0d9827d0efe378a00bc0070dba001c014801704420ba447d812f05de1caa00bc0270022001c001801703d600a44df803500d60fdc03d812d02921cac0258dd505d2000c17582f11bb6062c1398859266901ee6ea82e900060e8c137828f05e20bbc6ed818b0e56013419f861b266901ae0f58035004e001c1748011005a23ec3648a3705da0bc4177837b0ac21fb4293820f043d00d60018011000e005c2fd8029137e00d40a4872b1baa0ba400182eb05e2376c0c58273267e0cac0354035800e04f417440278022001c001801705d200a4a1f83fb057606540088007287e00a4001801707f60ba40f58026805b05746e7402785d607c200bcde9059a3b02003c011004e001c384870308a1001e01a8011002e00b4003845100f61dfc3e1407b853606ca016c017005200d46ed80111bd20e8c137829b1bda10cc1fd861f0bea2de2003c235004e1a1c00b82d510e2245c01480351bb601340088de9005a04b40a48dc7000e37b414f83fb04f601ec3ff8fd726561bba003c1490c221a1c14d800726de06cc0278004802f00a401a801701560a6c1d180ad026606ca056c14902ba3802055c01108a202b42e380ab0292196a055c01111f60e8c03980710196034406a8297021e3cd40558e1f1e3e3c0417e82f90b9619c499a885b10f2)) (q (ReplayFast.packedGroup 6 0x28615c85ac80d701ac24792a705d2028411184bd0ee9028689c85910b821da410c407d809e012c01f801b00fa0f748d183ff0f2e0c1401f83dd0ba60284051830f0b5901f6025803f083a01f42ad92ff0ea20d3c150931f0036029203ec41d263e013c025803f00363f8c7ed87510f7a15ac03e81d3014b1dbc01089c2811b140c13a8ef10dd23bca03ec751069d01ee2d78ece80d7006c010404f993e00fc00d86ab25fe057c6fc404b80360b8c7e4803f0c2e4bfc74e8dab0e8a14ec3de879500960a74197404b8cbe0cba024c7b50f6101060fd808c803707ac027806b00f6006c03b81650db1006e03d803b1ac6001c0a6806b008200ec01b822d00f6006c0258c890ff601242cd80bb016e0c1c30b8fc701c2176c360407b80d6013c052404180d6013c05580a5135a01dc0b2401b80d6013c03e83a300360a6c03b8c8905d1006e03e806b009e010400d807b015a133c2df8734815b01f41d1804f00d601ec17482970532006c25b80ad0a924722056c2230e6901ee00d807d074601ac027804b02ca25342258077096e0a64144807b2636088c2cd8f5d0f6612a203dc5c90d01006e03e83a300d6013c02587fd0db201ec184801b19121f2c01b82990c2e1b8423180b701be1b0203ec06b009e02b403e87fc815b01ac027810a81571ff44d686d880d7013c035809d00ed01ae035809d8bf2001a046c1fd03fe17ba035c04f00821f84035808d0c76053a046c041009e1f84082806b9912133c8ca404f811a01ac1d1804f0cf60bbc17682eb05e208c402087e1013a134426786a90e5e173c9ee82310cf61aa439784670a8e179c328866f0412400432a82a10d2a0f8a04ec04b0da216a40ac832503b6024628e81e8811b01ac04e407f80fe3aa413b877f1d7101fe13e82730efe3b72035c00700d6055c747406b82b6001a027c06b009e01ac1788005061601fcae2804b0c1609540048357145901fe01d806b85d6013436e806b0616056c060406b809a1b7402083a3033213440358902809b02e4417800680830244026830b03660234004807f029a055402080ad05d602ac06580fc815b0234020804d02aa0c2c0d9800500fe1b644b980ad211a0aec31f80c281230134185807f012202944b980ad211a0134002830b03660244052807f015a0aec31f808d01ca2052056c11b096202b2048c08d0122039601e8006812301fc0468009009a0c2c08d82f12836032c00281b3057618fc1758f3d02b60242065c357009607cc12f8a2c8123057497e404d811a0e8c03f87e1009a0244003404d99120e8c26980cb009a4652065c2f105da0bbc96386d081630174748409d87460a94003408d80fe023404e80b11912032c8ca87e109a5032e04e807f011a013c058c2bb000a0c2c0d9863f016225cc84680c308a62052061c63b1e7902c605280c702aa1b6407781d4814b1ff401d82e8813b023403f809d023612c408880ad01e61ff204ec08d00fe32240528913013a465441184ad0342047c3dc86f722c6041c3b78a3d030d027603f80a512260e8c1f585a5009600dc04e8611052e18e435a87e92aea04a409387b90d31029603f8c890746023402682e8811b01fc2d2804b04620bc417682ef057a02342b4856f018625dc05287bd01621b7406584b11ee62642065c04b12ee1ef405886dd079e01b2058c34312750296046856f00fe15a41768445088e15c417782f105d6367ca06936f0be2183c06584a1009616944bb800702b60e8c2da80e504de001c11882bd0162026414680a51ce2380474a8dcd267d03963f083f4819701fc9b7860f0be20234310940d1b3e012c2d2856f0ad225dc17782f105d6124c1f582bb000a372479e863f0395023617782ed05d60bc411885a50096128c28c83f3011a1ed40878574811b01fc078816505de0bc4046822100fe05940cc930e811b00ec078407f8b4a012c065843f29ea01fc25384ab01ea0bc417582ed05de54cc25185250a320fc40468f9f057a042408a80e5146d045606586a90cde1b04087c6a11329042606589910d5219bc08486c0811b12ac1d184a7087e012c00483572bbe1f4c08781090f7a28cc3bb82a9129e0234481410981960422087c00906ae032c02586830213179c32a956e81eb01fc01d807680ff10fc02580f100ee03d418588d500fd03d621f80f1009e01da078c2f105de127a077c8e112861d1c08a40e5852603867e3875312950356178935c819708b411880768163024404c80e1043102b61f58fa112b2151ca1440ab85de0bc47d0409d87d616941d1807b05320a6c2c08517208501ee1d18299053610b2025c5910b2e157402580c7013a1eec05582e904421c4403d40ab813a00ee003815b007502763dd804b018e1ff436e80071202021e0f5800505e2571203ec1510931012e3dd85970b2a164402587df000a000c21e8693047615545b38c7b03a24dd2035c099000d012e3dd8597009632242c8855d00d6094c36e82e900f7133c17782f1261d01ae025804f8746013614c8006809717b43ef80050002012c2cb87bb02f6374a025c15d1bd500e67b782ba806b12b415d4031842e23ea016c39b2c062284180824680570e4c63240298a920aea013c0010e5a2bd4a178cc8804b18a431284a0802f1dcc0a2401187560aea003c1eb000a005c0038011135a11440aa83a30512) (q (ReplayFast.packedGroup 6 0x8c1af80a7057221fc73c8867268e0ac43d68673084624d200fc48701723d64476891b11e620744759137003e14bc0448983030607ac0818005043e05cc74781b30476491c07b829e830b13742b4856d1346008a0bdc0731b1505ce044898303d60c14002869101a2000c6e781d51d1d03b60ce91a081131f5424380890e8e03b406b8197030903b605c84870b0a02240c18367091e1f7c00287470a96064c35f80ed0d0e05ec0b981a1065e045431a939a81db022424380b91eb2239c82688e90c9616140c18367091e1f7c00280a103a21afc00d82b70f2e1d1c4638fb1000244e406681a5071248ac076905b0a1603dc63787c705561af401586850186128c2ef85b904960afa0c9c487030b01e444880b90b0a48f4050400f8e8e006c0c5834f0f2a092c007832e819b15742b787bc811302e40008089030a306a044c089003602e47ac88f711d21c9480f80cd00f2065c06b819303a202820c9c0b90a5a49b401040b98172060e06780ee82a3067c12f4135832a01e205cc487000202e429f8c66820708140f58021036600140038263045102e600080b90002319c0f5810317f2260a081c1030f1a15fc09a92110f5904d63d281138002155a05cc0790172319a081c0b900f2040c2998147138d033e0d38487003e08740a881b3022623a482081eb000a033c00d85091306001c4a4949904c61f9417f80790f0e022c040839706b607f43508382819f069c243801f043a05440d98021022623cc40e81350272033c74792e306ea069c6c582370292041c7468e910bea0f04451886703060db415b927b1cf1060e08988e9203e14d403c895d17f2260c4b68fc482a30c14243811311d2006c003898300ca51cc0a88079017207dc0c980a082a3044c474901f0afe4aec102413580de008205dc2a1069d01360a8804d0fba088c9b3839b000e20bc4a980b70f450136026801b01761f943888707000e04d436c40bb8176001a06fc0f302c502ee0a881af0fc600142de85bf0b1e168c2d5804d0a12006c09a882f054a0a8405d80b70332022418e88ef0306037ca838a3c833306640f7876b069d07be00d8983000a1a441cc878503de000a0ccc51b0fa20e644e68198859b18440db82de8597401c09542c988ce1962163c5170a4e0582160c6250aa50af61cf87e4857703d43eb8162856b1f5c04f8020838f066c0e342b3921e0df403c42ab8d8a42da154c11504a90a7e373863f056605c4a6486f0853b0d549e3429582c200640b142938a8202642e0412d887e04b2148c5b9025205840b1803f07650a3e41888b508090a360c680028517015404f428980e60e3a13dc3e5000d09de3eb852b013e04c20d6ce9d035a3f6a018c03104424b82133c01b01ce06a2132c6a70009098e2be83b084c3184c0b7425f81ea14aa12ec24b023e186212ac0f302c1094e00d802084a316e4250424982c64ed40af412d8b72127204fc12d013d08fe0968660847704b43fc4171825a05c204dc12d013508e609684ce825704b40954237825a370a10fc12d043d088e0968222843304b410c413d827a23ea045c08b11f5020604088fa8453125447d40e781ce23ea110c4bf11f505760ae88fa82a3054447d415582aa23ea0abc15711f5085e26488fa82b7056c47d414d829a23ea10ac21511f5082618888fa840b0c2c47d4141828223ea0a1c14311f501fe03f816c83ff123c13041fd85da0ee2049c51f012507ee032855882ff123c0bf41f5859657520f9c7e311b507c60bb86da83d31d842f541dba90e09220eac01b0521074e00d8236836f006c0db41cb803619220e0c01b128d06a60bb8ff2834b006c46241a1803617920ccc01b0d6504d614c8134832f006c24541958036224a0c6c01b0d6d062e00d88bc830f006c2d84183803613ea0bdc01b0d3905de00d86ae82e7006c355409f87ee027a0b8c3f709a105be1fb83de82cb0fdc1ed416388620aea0b0c4290575057e21582ba82b3129415d414f882e0aea0a4c4190575051e1e382ba828b0f2c15d413d89760aea045c08b057504ce20882ba8263103415d412788160aea091c4090575047e1e482ba82370f4415d41158c9e0aea088c4130575043e32b82ba8217103c15d4109883e0aea083c4250575041620a82ba8103020415d4085810a0aea047c08f057503d61f782ba81e70fb415d40f18a8e0aea077c88d1591039657580011535038619a8af481bf006c0fa40cb80362682061c3f12a25030615b8384817302cc5fc80b90dce43da05cc57f0f3a0e5c36b86bd290e05cc3ea89830a7a16cc476891b26da24c484140ad8a325052055c38f0fd9029615d84c511f5028e26182ba814300042bc88a6813312dc15d4021804223ea04ace271bea04bc6dd408785e20af203ec01b1339012e5fc8e9c803300fc02580190c2e3a747e492ff2236026418a406ba10a395a00cc03f0032184c5fc8fda809f0adcaaf40198096006488d8df9009e156c2b587bc809f012c00c804f03720d3a027c04b007e006488d83db013210740428edf1b5606cc98f9413069e06ec7394019809600642788df88033012c6d5804f003201ac04a92a7010e0ba2035c04b09e2468a027c04b08323b7c2ca9184803300fc00c804b09e23f6c2ea89c4809700fc00d804b009e01f45fc8fdb07b63b7c309841d00d60284ac682a11391) (ReplayFast.packedGroup 6 0x65c19140899f5a3d2200fc0d90036013a000c00111a2007a000c01f0112000400d800713061f8c00286910006034439285090bf202ea033c08f019d009e29381b502c50096a098061010a058a000c027004a019c00f80010fba1f846328983095e03945e3807183d656cc0024027804e007c05c85410112019c2d1858f0526026408f821900e204c40da848f01a600dc17182e10a5611fc06ec4410e5d034e04480670172007c2c78293043201c40da81bb004e042418281b3028a02642a085a3069e1dac13b8d3f1aae09fc6b940718112019c05c801f0b1e0a4c10c8367060a009c06984f505b2038c17281b30112019c05c801f0b1e0a4c10c8145023e026401285410b4600041138071133e36c43df807f01ea067c17b826b02c635043b6841a81a7022403380b9003e163c1498219004e051408f80990a82168c06e822701a608b401b82e308fe110422180230e5e054206ec08900ce02e400f858f05260d9c10c40d381ba022405c801f060a06cc04c802500e3000463281011b6235fc17a807e804b007c05c80bf004e034c74e80b90b72007c01a87e30a8201c40b98163001a010c08d8103093a0944012844505e2177c17487e127e9040e00f87e305fa0bbc24d807585d21f849ff40719d3a37e403892df0c6501c62dc801f006a150424e82510aba111c17885c102960ba2013c01f0172150401385a3000201c408180350b72057c0b080bf00ea287c047812d093a15742b494470eda06f2096c5a30f9213740cd8fde817f16e401a812d05fa02fa081c1eb000a0004081898318ca05d403881eb000a000403380b9003e040c4c184af0b1e31942a0809905521f742c580d3133e2f145e384d50f121b140be82e50f8a11e421a8441091219740d281d882fb02e400f854101320aa42c78067000211f423d869f0d5a10d436a81d9091105d604481d1091a05d207dc2d905c201da038c0dd003e02e42a0808901ca00d42dc815f02c20194975881d1242007c3f18635000a1bcc347807081cb022495e802a81a702e4013808900ce007c000858d01a6589c756821915561d4c35d83d703d617a401a8075274e2baa069c0b9004e0224033801f0002051c0698219155601d435d830d006a0392069c927003d02e605c80dd003e01c4182817501f6022406980d681f7022400f87e301f5034e0d9807303a2007c3f1858f000a123401584a7244a034a0bac92b003d034e6d8809f01d205d2013c089000205f401384550172319a013c08902fa034c2c4844b00ce069c10c801f0002064c63287dd0fc210dc4c18e8f0146001401392590f12575c45f4193806a3a3a0bec08900ce069c10c801f0002150c0c984af0fc6512c0028c6501ba007c04487e113061f7400081d1108a12340be89388327019c00f8089034e08641eb80d682eb10fc8b386ad08f600fc0b740898226055c04441738a8216e412440dd80ce229a044c01f01ba088410b80890041044e003802081ff0e5c0ed40dd81fe007c06e802081ff0e7c00f40718fc2260a033c0670042007c03880dd8fc6022600f80ff051901c600f821504420e7a033c01f01121b9c038806701fe06340d781e280cf019c0d180b99b82007a033c07101ae05cc06980890b0a135400f80b90a8201c400080dd00f2075c729910f054e260c41a883b0e4a1644460891b00ce319409480350b720a54250849d0c6a1af4a6180cc80cf10dc033832108ad03760448195130a260a05cc08902261c940c980710172068c06e817501ad0376000817d01ba2ba415781b28327044c3929003003d044e0388089032601e400f87e103ae260c274878d02261ebc49f883d252a035a089c6e70225064e182808900e202e4373801f036608dc0398db1047e16fc59c4071817201c40c981b10112040c4c18199060a034600380d12586019448e4199817201c40c9872503320c140d8c01f0366068611b82888333001c11b836505320d3a0c9c01f0332068404c85410206260c05c80890b461f740d181d503620edc08f81e903be0e544bc87a1290e1e7c316872f022a064a0f4c00103d220e446981f9159107a603c81d70002448c56441b18112040c4c1801f0fba06640d081a303aa135400081b100f250840eb81e9224605ca0f4c01f0b1e02642c58001106a20fc4a087ad0d0e450c23c8c65086a167421141d583aa1e2444841d5800e0194068891d293106c60ef801f01321504154858f034a1a7c35681e9072a0efa0d2c30708f2352c22086d5021e09720d0c1471d5906660cc80010e9a319a0ccc725003e02642a08103130602e42d1874b0e821dac3b9817302fa06c472280790327077c1ca8979077e15ac15480f30576051418281838136058a0b9c0b90875040e3f0801e80e3007c3f0801f073e129c0158103003e163c1498983011202e421d80710c7e06cc44887890d8a51041824071912214dc03888b082071f7400f40cf810a008a05cd0f1003d028615b807881130ef400fc0010af2007c044898301720004067401f8142060c00f802901120d9c0ff80a783d61f92050c0790142001c05384031192060a053c089130602e40008c1b126631a2050c0a10b4202244c1801f030602e40008229011e0f94042821f0a12029c067cc1b07fa31a2053c08913061e340c1800113c202e42c284d5019e0cac1b395db1cfe)))) (q (q (ReplayFast.packedGroup 6 0x4c42bd81bb037a1d9401884590f06051a018d31f045a1dac1a4871f0f06177c220857508fe038c979400f81ba03140078049008a185c0ca8617008a033c0188119045a0264a0e931f0fba0d9cb088103073a089c0cf81ab012a3ea4011404985c2003c30b8045032a02640c9400f8282065c30b8045019e08b400783450e36089c0e181c9033e06743df821f027a1ec401381150f05003e0a085730ade065c0f580dd045a003c294819f03361efc30b822d024e01240a78180824f1f941b384f7022a18da007c617008a033c08c800f01b60d9c0938258801f185c02280cf045a0d9c007414185c2065c06e8617008a033c08c83670282067c0e44141a63e08b41138023088615d405e81dd0282087c3f64141827a05020a3c2e10f6103760f585970b1e11cc2b0855f01ba0b5ca7482f905fa191a06ec0dd06ce185c022859302de08a42cb858f019e4c7c08c822d044e051a06ec24106ce03720a3c0230c4e054206ec617008a164c0b7858f0ac2033c11680e7043e06740e480672c1a05ac2c98617008a033c2c780e7043e06740e4930b000a11c423280dd05fa571206ec58f01ce087c2b08045045a037435240e78c2e011406781c7034903762388617008a164c0b7855f019e4c7c08c822d05f60bcca9280dd063e059c11385df0eca09da06ec1470045031612080e70042063c0f082e105ae03742ae85610b1e4b444bc82f9043e03140d2414780ce20240e740dd831e078498f80e70232445411680450c2e03740ca806681bb09040c781e1263e039c08c9115034a00844bc821f045a011401182d705c60b8430b80cf028e05bc44780dd02a1069630b8045019e08b4011819f038a019c0b7818321b5068e39787d6831f039c0108241031e06cc4bc82191b16066603780ee831f00840738241046e052408482e105c60b5c3d4838303d6001417d95c48307390c8434147808a185c067819f2aaa0d140e4414185c61ea2073c241263e011430b8119045a157c3c385730f3a18b40cb814701e6060c07381eb027a1ec4166819907ae150401881b30a42045429581630576063c032814129d23e8c011831b06fa0e240d180fb034a0d6407741a595aa038407285312231068e0028173025a0d6488c88410a6203920ccc7970f3a029a0c1c1eb0332185c116862d032e03cc2b9855f04824c7c022811903460f5c2a08521022a0aec29580270305068e3cb8f568333065c3cb879d05ba02643f241978c2e01140cac0f902dd064e17187b083131c44002417f80aa026a000c001046505f6000949e82eb00040fa4173800222da0a5c00103cd04b60008576823700042f941038002153a080c001253503fe0008b8281f700045a740e580022e3206fc239003e189a06dc7e501e23dea06ac5410a7205ba034c069003e07ac00280d3060901a600081eb000a02ec23e8fd505d223bc0d9876500d2036c044863f01e6035206dc0690eca06cc00f81eb0176036423e8fd505d217742e893c90eae13ac2c983d5028e11fc2b182eb056a1bd2034c0010c521d9447780bb08fa3f542ee85d1003e036c23f856305a61d5c3bc86ed22a601a206dc5dd0ba2007c2c9875705a50366002801f01a502ee0f58005003e02ec069c153130502ee00080e911de174412b84b300021d9407481eb05b206cc00f88ef0ba2095c00285dd070203cc07882a902c6051c3ab87851e2e0dac04281bb064603fc15e4083843e3a3a00fc7df003d013e00d80fa803f007c3f0801b009e020c06582088107000402780bb0e862fe4477801f0fc21f542cb8177091e0da4041854b01a615bc2208a330ca20364035801b048605bc17081ca81b30f9406f40d397f2165c0bb801b035211e407487bf02de066c1f291f481770004477801f0fc205dc00d848f03a6065c0c580cd0f2a099c36380cb09c602ea065c2231d1d02ee1b4817f048a0cc2027c00111de007c0bb801b0176032c0e581a91faa013c06640cb803e05dc06594171faa0c1c0c540cb80360b6406c40bb803e05dc00d80bb01961ddc0c58f171faa0c1a065c2e100d102ee00f8177039606a47ea80d10199007e00d80bb05ae032c00f800111de03463bb8068819f00a429f816e819702ec00f801b000223bc16b8f168177165c00d848f00ee033c05d81d303161e54068824501a61f843ef848f00fa05c406586c701b503462cb817700ee02ec06680d08177033c03b859702ee006c07294171faa1204388843f0fc202ea072c0770c2a0394067801b048605bc069859702ee1f843ef8171087e062424040e58a7a01dc00d8745055a583a069c01b0411033e078807702ee006c24780cf03a6062c066879501a609143638297065d034e2cb817700ee0346341801b04ae3f541708376819f01dc2cb81770036123c06786510e660392067c77300ee03cc0678045007a10ba067c0770036039205cc0f32c45007e06880f1019e007c05c404f809e0362067c101019e034c05c861501a204f438e848f0ac6116c22085df01e61c743b587730a5610bc11e803d00a60a6404d41018172165c0bb801b0d06039618293ea81a7165c0bb856902321202067c0b90f66034409e87e101a6033c18c84dd2621034605c80d101a705a498840d1817203443cb955e81a353fc3ef87e12bbe05c412940cf8b52087c69640bb82e2008205cc48f03a6) (q (ReplayFast.packedGroup 6 0x36c47478213046e026c2a081090366168c04b4069860a00240d985a300aa010c010800f1c1637640978db11d1e084c11b809b0a82042403f405780aa07ac002830500420024007805706060b6c16c82e72b8a01a46d880b704e6220205bce0f025e3772034c609005e04246d580690aa5015e02b81eb004200243ee8c65025a34cc5d5405785ce0e2402b4097816e16bc6b98096816f09fc13a8d491dba025e3b787d680ff3b3c69f8ea904f21f5c3b78eb880af00240078ec3001200841828043001e015403f8db103d6001402b95c50d0e025c13a8ee4812f3bbc37982710741015e084930b0eda015c04f4055808607ac00283050042002402a82e5012e0a2c08495c4812f002402a830503d60b946d88005001e06ccae28ec30efe09f478e40898c12571202ac043060a008400480550516025a02ac2f50012003c17582e9045e010c1828021011211c4230809700aa04c40c280b70aca159c9998d30816f05fc02a826d0c5e06f474740898012025c00782eb05d207ac182806300aa022204bc2f5012e0082044d3fd04d9010e00480210112010c01f82f5012d029600780a3810e06ca044c00f00120c140d9803f010f01fc6d8406382ee006202fc7731395016e320846a80130b9c004814f0292003c02d82f70de9016e0048063014600142df8089029e052400784c100c616fc69580630b7e0bcc007808905d60ba4021805b04de021c00485a3029e048c0a48105014a3654740836b0eee1dbc295805f0699029603185bf05e6003c04482eb05d2010c02d8009010e168c0a78123029204140528d2706fa017c295876f1b16148c13e866c814b1f740314089860a06cc0048063014a053c0a4800f05ca1bd417a811680bf017c9ac40459d220114001408780c600240a4808903861f843bb80890012052408281c500c6028c04c93bb014a00d42d1800f00960d9c78b85b72ae608f415b879f0bc64fd404382e8811316fc031408780864cb405b844880c70b9c0318009029e052400780870042087c02340638012053c0a4800f010e011c00780210012053c0a480870e22022467d874f0246018c17d80910ede06fc111408985de04a411c846708d20ba2031c009029e0524007808700421c4467d874f0246041403182ed0736080c3f2876f00ee14ac056823880c700240a78149001e021c01087110e9e048c1818f6704620b6c15c80890472051401186f700c50226251810d0fca1ddc066408780420024091800f045e07ac17a82f705d60bcc0438089044602ae3d185710ae6128c11c80770c8d0226091820b0f1e15c40a284a30471021e0078009020a05240a7802105e60bac10f82b3010e02ac04481991b1902ae10f81991b0902261408d8a810f09bc0e181c5059e17741b3823c80bb0bd4179809080970d9c3ba4047a5fa07ec6c3400980120574004804b001e087c043805d015605940b784690bb2011c174405d80ba0024025821f0446003c021808908ce116c17482b703d60bb417782f1060a00140b891f70366043406191fb0c7e01cc0bc87291b79022602580c4810f012c04383d50189021e02580c501560024025821f001e11a41748231008f07ac177804680bb00240258223001e00fc0dd80ab1396184c42982e905de00fc007804b0012088c0dd89cb0c2602ac42982e9091e087c0f5804782e20bb404340098012003c023805d01560ba40aa84692659011e15b804703d6001400580ab09ba004c025800f05d60bbc1788021060a08ec0b881b3013e116c8fb85a50186130429385250899011e023805d807e0084182817b0365011e02581eb00ba011c22d80d480bb012c00481eb0462008c0f286f7049e008411d8171024a4fa2023c00f008e01740c4400980120082023c0890eea011c30491730ee653cc0b74089a63e02541a694d70d120ca42ba85d508ca1962023c32b01123ef40684009808e0024055804b001e08ec23482b905d1035611d8020808f003c02340c583d608ea055c60f0591012e02583bc812b1d34130405d8c7e0b9a025c021001e012c18286e7036618fc039805d012a36cc30485530c56173204ac1b30c7e36ac748405d871e36ac02e404b801e119c23482e9060a06cc03982ef015616fc01f809f046e067c2a281b30c7e1b9c2d18e911a56182413440458dd23a52018c21f0b5201042ba401da0121f92007c2ad001e012c4c180d703d6001434782e30005003e0188617008a090406a80e7030605bc04c867f001e031498f81190fc21f743b7877f057600741a0822d0432269402084c700461efc103401d80f202544c1801d114e27f445780e0803b1f8c5648bab18de037400e85b90969039e007803101f609040d980ef06b24f1a06ecac9175604b400e8c6e812b088410a85c480630084007822305ae0b8c120800f05c24c7c01880450c2e133408c822d046e026c0a487d70f621d9439787632a4a1dac0f886fd057900c60d980450c2e00c41598341068653cc0b78e8f029e4b92018c2f90fd9003e170822d008a03740078197010a08a40a48617019e090498f81190062067413b95ab0e5e010434f84410f6215d2018c00f032e04241148031043e02541b39207030102560078197048203740a486cd01ce110c171847e8093100427c84068063185c0228195001e037430b80c5263e0464116814907ae) (ReplayFast.packedGroup 6 0x1fc25382231b1501fe05285bf00c608dc03f40af80760022036c6e700d902ae37380c881531b9c055401d8dce0072052c6e702e1028e3738238813b1b9c06d40938dce191a03cc0c100f1001616e8004811b1b9c112408b8dce024a044c97900f1021e373818c80f72ce403c40558dce015203ac6e70295016e373812c80b30db40814057ac0601e2025c19100f101168498078807b544403c4033a90e01e2016c6e727f9007e0f08078802f1b9c3f2400b8b4e4e1a001c1eb000600ec0058005002e1ab401782ef05d20c14305824d036601cc31f807b1b65005e00182fd0076002404c805b0006002c35687ab00b1000e00b81eb005a00ec00586ad00060ba400487ab0066186403a8751003d00ce303818b00e900b601d800b0d5a000c1748009130e1eac017858f094e120421a802d0c0e062c756898300660bb415b820b00f21f749d08f248067319463384d50b060bb415b820b00f207645d5878d09cd00b601d800b0d5a001400182e905e20112001c003002f1c442df803b0012002c3568987005e088c10f80ed00b5000e005803b00121ab416b844b1d1a373c0018e79006605d2009c983113623b4a9783a518d1002e01d800900ae00b401e803b001200bc0f583050366012c17c82ef05ea0bf404382470566191c3d5822b0f320b8c19480130016005caed809b008d021e0f5803d0fc9012e0f5803d005e00b401d8305009605c40d98005005a00bc04381070fd9021e016803b0012112c7008e8d1b9e3a44054863d0235012e0d9800502b210fc061863f0aa63a42016c1eb007a00bc111821f033a16a401d800900b60e6c08681710052012c247801f0456037c01686d7015e136c29581330216021c3bb83690d8606cc03081ed0de9021e10f8223033a09641158305277e06cc2a6874e809700f40178223043e00ec004805b021a05c4014839b033a16a43ea876306ce012c247801d024e042c36b89690a55012e01e802f04460d9c01d800900b61f543b98741060a00ec01e802f0446087c0ce800900b60e6c0868171005206cc02580af05ee08b4375404b8076002401e805b0c8e1eac247804a80b71f9402bc057003d012e0bb869f0c8e1cbc05c805a807b020401787e3013200f4253804b0b7e1f740d98073010e0b040028db7100e05ca043c00500ff06cc31f88cc8097151401787e3000a06cc04c863f007a129c2c785a30076002402586f30d0e261c24092210ad211042df87ed28e201fa025c02f0fc6026401e891910ca00140d9863f00e616fc0e1835100961dfc3bb82871f5e371201ec03d0076021c18285a30fc600ec34f85bb002a1a1c00284a70132163c01781b30c7e1bcc48f88b500560474297809f1fee242a00ac0150345021e2df8d2a807b00bc2d187e30132163c01d8009090215a40438081007a16fc044403d80aa1dfc3b9819f139600f404f4089800a0e440d94087813200bc11b808180760c1203fc12b05960054397406da506154a01dc03b03d601fc237806d005e142400d80810c9a021c13d8171021a087c406408784462032040c07f08de01b4108407f80da0ba4026900480db01b40f58225005e142400380778542272a036c1eb000a006c06940578e8e0702017c02f02b6044a02ac77d04d1014e00785c2805f008402b8021000e0814010802f11aa07ac0ab805500d900be10281b303d60014010801b005e11f4a228187000e055c0a185f903e60e040298081058e08a41da813f00eb0bc4176864680d3156c2b4847a805f0084017809d00c500be010802f00af0534003402f88fa07ac06c802f000d015630788d5036e4652029c08b028a10e2028c6f50365010e18281b300ea00840f5804300aa014c177805700ee047c1eb8541001e168c02882e90d3e01a40848e03036a123c39782c304ed014602b807500420c140f5805500a601dc05f83d7001e002417280b5010e01444078213025501ee028809e80ef001407b83b70366491c40b80730c7e44dc024407580ae010c03a865902ca184c801407580ae014c1778055008607ac18280210012003c03a85410b4606cc03b80fd00a2026c00c92df05d252a435d858d09de084c05e812a80ef06cc084808680eb015c02982ef008607ac0108009001e04842dc849b265a01d202bc00f00ae018e3bf805e80af0024029802100ae018c6b0807700aa010c182800f0b4e06cc10f822301fa0804067876304ed01de0f580050012183c044405783d61f9402982ef060a003c02a800900ee006405140538042002402b80530105018e0048e8e80a70084182804300d2014c0f5807f00ae0154004800f1d1e01ec4f4848f036617bc1cd806280f7003c0048021060a010c02a805700d207ac03f8e8f014a0012031c00500f6023403187e4814b06cc11181bb010a025e31f807a80a7014c0ce809a80ff16a430481092616154c11b84d7033a0732034c00900aa0c14052405780aa010c0f583050042002400785a300ae02b425083f10a26149c292844d04ee03f40d94057801e002418280550366021c02b8069060a00240f5800505ca571430481091b564c2c2a980f9017501a61828009036601540108069016e01fc707827304e209d46d88e19012e38a205bcddd04e609c413a8db11bca37dc04bc1091b564c2c3bc90d3046d01fe0348305001201540218021025e))) (q (ReplayFast.packedGroup 6 0x14940128161001e3aa200ac54b033a0c4c3c2805300aa018c392874711d205844c180a70046410482f8046801700a411180110366152c1a9877506a2087c0ce85a90f160034033806500160054189844f00a6015447488f32082207409b80f7005e06f402f87850e4a1d1c02b905f1305017e0358110805f017c6b940158a4a1d8c44880052a9223cc476881d123604dc00a80f70d7a00bc250802a801701942a5806100020024099962900aa23cc476881d123604dc00a801301ee1af434384a3015a15742b781bd0016029c3b587bc80cf00a4111854b06a2087c0ce81c8807b00a42a5822280533a3c03080010b7201b4014819d025251c410685711b0100a6002878b114e123c747800100da00a403085b92a92239c03b93af00ea019c3c58e8f00c2229caa488e700ee23b448d8fb1000201b401485b9001a0024217863500261a1c013898300f6128c07b951b2a6a2244904803c80f71dcc066407589ba01d203bc6bd0dc6211c4484075aa9223cc865819b2bd2002c1a888b3074d01b600881b300da03bc3c583590202086a036c78b03663a3c030807b021a016407783592919017e01b805e8037182c30389ca80230c14006c01b001a260a003c001000e018400485b9002101ae03680b280d302ac059401d803a02ca000c0010189018e00081ac80c302cc00080a28033000400c405b800205f202ac0010905014e000957080a30154059404f800201d4059404d80022512025c5050165011e000804a807f3e34059402d81660004016403ba31602ca018d39f016500be36280b2804f1a3c05940238002166200bc63f0165005637880b280271bcc059400d800202cc0438152800b035c000c001009a011c029802f001a001400092e1002a004c1f280230a8a009c2d18047002e01a4012402f801a0014009801507ca06cc00092e10376008c3754017800a003400092e1002a06ec24789cb0026021404783e50046151401385a3008e01340178061030a1dac13b40158026013401180010872010c18282f700a1004e006800500024b84026802f00260a241734013802a0034000800525c206ec4e5806b0eea004c01f809480270054006800500024b840dd89cb00d61dd41a3871d091e06d42a285a3008e013423e80690f060c143188013036500560008047009a014a002c0050075004e05980230002025a006c0050002020c0174005816601340118005000200bc2d4800d001e010c17e830505ee0bec0d980910026005c3b1810d0dbe1bd406589371d1d004e026800d001e010c18281b305ee008c37a800d00020e7c02683050366084c00a81450b7a003c023804305e20ba434f86ad05fa0bec04885a9006200ba006c001001a00bc065800d000a00040239445009a11f413280170736024c17e801301d900360268001008e5114011858f073e084c23d8571060a06cc00a804f058e0034292839b0fa60bf41074015834200ba006c04d0002011c23e8265000a0c140d9858f08f610fc2b8839f0b7a260c109944501121a7c356868700d216a4011802f0872013c12a80150a4a022c04d800d1fee1e0c02d80630eea546444b9041131e03fc71f80e480c71e3432e872300b20c5c1d28895112e2214820855106e1016e000805b1e81011e02682e5008e0ef403b804d05c2011c031800105ee0c140d992e1004601fc0dd86ea80ff008c37a4063809a000402383bd05ca008cae2803b05f6018a01dc001007600ba031c04d00c60b840118091060a0bdc0d986f5008e168c02682e101d2008c000802f013608dc2a082bb0ede1dac4e540778002008cae2406385ea0134170802300020c140d9813b01f9018617e8042808f02cc02682e505c2000401783050366020c023822300c200a40ce804d004600140008017073657146b082f705fa002c07e87a30262004e2b0801280c3008c0008380809b0184026804680c3000403080b3005e14240038299232a023403b4061800200bc2848007053202cc011831c809f008c00080f102c1011e0008e8e8077086474740238efe008c02f4031802a026a011c001005e26b414d850900a5004e00085710f8a0b9423d400582ee000402781cb0036014c17482f10085000e2a0816080030184001803b010206cc074802f000202641de80730b7e001404f8d8a800b06cc0398d8b036618fc2a285a31d2234acaf94001816600c40408003007603a40178001013e01940d980c70c7e0294a9986bd06c61bc2000c031000600ec02782e105b20184040845f08da03a4071802f000a02140998001045e0bcc0238023043e13740cd807f056500060998085020e01940d980c70026018c73780011a4a0acc0dc802300ff05a404e40638366041c04289e90dd5004e1c481391032004a018c0030076013c1708061010211bc22f846d01d202bc017806300620012023c2f305ea0bdc0544031805206cc00b935300fe10bc07980f500621ddc136874e806300a421780f501e614643b181b3091e186431b80312b2a011a03fc7630052042c08a810f0efe123c31b81ab1ed214ac10f84dd0ada0cda031c1b300e602cc0528017021a087c6c5406180fe03c4001803b005e0264111808103660b8402780b301d202bc00b93530ec6018c030924d013634943eb4061808e0184217407f800600ec04081b305c202cc0178073046e) (q (ReplayFast.packedGroup 4 0xac4458035052100560078983000a009c2c395a50749002e018838d2799001e000800f01de1f7400a80131242432c00c83a707122464432891f1036001c006800b060a06cc03790a7051e0a14143813901ee096c11a80c701420ba4181802d007201a200cc0ef001a0d64173400b801a0c1400540159306009c002400b800203bc0058007036601bc1ac85710ade000400683a9278e226c40c891b014201e409c80130682031c162400b8eea167c14e800b06d5003e3f0800080174f1c15180b0801324ac000400780021f844c1803f000900063c58029043e16a4111819d0022002400081bb000e002c00e900900324c3409a805500b2414a005c029043e00440d98009044600040dd878b0b520674003800b0ed606f42488f1d0a6604ca005cd59006e017469c82751a85001e00d877300a200dc4e54001801a00a410f8223002200f40058001000e045408780610b7206742d487730eda123c295855b09b601f408680a6801706cc0ce85a91b6201cc005877f0391002e0d9843902c6003c28c80f5282605b2004c0110366002c31a82830012001c6d84009802206cc005827f04f20a0c00b86350052088c1a98775091e0d4410f819d0f160034047808500820054004962900aa23cc865881d2c0a04da00ac54b033a16a400680150a36) (ReplayFast.packedGroup 3 0x40068020800303ec00881b3001e000c4c18001000e005c004877500e60012004c35300110016493805b000a012401391371232004a001c001001e260c003800300160114453400b9256002c0024003801e260c0008007036600541a98775124e01343ee800313fa1e341c5804f1e19000e00381b3002a123c1a987750002003c4c187dd0a8a003400f8005112201c401580350b72000c48a8077008603ac047815e8007009c01d80130d7a18d40218002802b003c4c1800980021f741d48897208200140258890800f002400789830002150c0038635000a01c40058015071200cc00881b3002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37146 : (runProg 6 (evenMask 217) (s37146,get4 s37146 0) p37146).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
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
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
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
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 53] [40] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  intro h16 h27 h30 h40 h64 h74 h78 h87 h88 h91 h94 h96 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u24 := (R u88 Z1201 88)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s37146 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3352,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z755,(R (R Z4500 u27 27) u91 91),Z755,Z755⟩,⟨(R Z1860 u40 40),(R (R Z5445 u27 27) u91 91),(R Z1860 u40 40),(R Z1860 u40 40)⟩,⟨(R u49 Z2531 49),(R (R (R Z7059 u16 16) u30 30) u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z174,Z3582,Z174,Z174⟩,⟨Z1005,(R Z4860 u96 96),Z1005,Z1005⟩,⟨Z1994,(R (R Z5685 u27 27) u91 91),Z1994,Z1994⟩,⟨(R u113 Z2725 113),(R Z7354 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z309,Z3793,Z309,Z309⟩,⟨(R u87 Z1190 87),Z5034,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u43 Z2217 43),(R (R Z5994 u30 30) u94 94),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2878,(R (R Z7600 u30 30) u94 94),Z2878,Z2878⟩⟩,⟨⟨Z476,(R Z4146 u78 78),Z476,Z476⟩,⟨(R Z1515 u94 94),(R Z5171 u78 78),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2334 45),(R (R Z6748 u16 16) u74 74),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u128 (R u124 Z3097 124) 128)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3413,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z828 u96 96),(R Z4559 u96 96),(R Z828 u96 96),(R Z828 u96 96)⟩,⟨Z1880,(R (R Z5591 u27 27) u91 91),Z1880,Z1880⟩,⟨(R u49 Z2586 49),(R (R Z7141 u30 30) u94 94),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z191,Z3620,Z191,Z191⟩,⟨(R u88 Z1032 88),(R Z4920 u78 78),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z2047,(R (R Z5707 u27 27) u91 91),Z2047,Z2047⟩,⟨Z2772,(R (R Z7386 u16 16) u40 40),Z2772,Z2772⟩⟩,⟨⟨(R u87 Z342 87),Z3832,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R Z1301 u91 91),(R (R Z5078 u78 78) u96 96),(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨(R u107 Z2236 107),(R (R (R Z6200 u30 30) u74 74) u94 94),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u113 Z2937 113),(R (R Z7737 u30 30) u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u107 Z551 107),Z4220,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R (R Z1647 u24 24) u30 30) u64 64),(R (R Z5235 u27 27) u91 91),(R (R (R Z1647 u24 24) u30 30) u64 64),(R (R (R Z1647 u24 24) u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6802,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R u109 Z3151 109)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3460,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z920,(R (R Z4739 u27 27) u91 91),Z920,Z920⟩,⟨(R u109 Z1924 109),(R Z5616 u96 96),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2649 u60 60),(R (R (R Z7193 u30 30) u74 74) u94 94),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u65 Z237 65),Z3672,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u87 Z1083 87),Z4986,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2091,(R Z5761 u96 96),Z2091,Z2091⟩,⟨Z2792,(R (R Z7454 u30 30) u94 94),Z2792,Z2792⟩⟩,⟨⟨Z384,Z3879,Z384,Z384⟩,⟨Z1335,(R (R Z5117 u78 78) u96 96),Z1335,Z1335⟩,⟨(R u107 Z2273 107),Z6332,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u124 Z2976 124),(R (R (R Z7784 u30 30) u40 40) u94 94),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z611,(R (R Z4421 u27 27) u91 91),Z611,Z611⟩,⟨Z1754,Z5267,Z1754,Z1754⟩,⟨Z2483,(R Z6872 u40 40),Z2483,Z2483⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3505,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z959 u23 23),Z4827,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1975,(R (R (R Z5663 u27 27) u91 91) u96 96),Z1975,Z1975⟩,⟨Z2673,(R Z7293 u16 16),Z2673,Z2673⟩⟩,⟨⟨Z277,Z3735,Z277,Z277⟩,⟨(R u88 Z1133 88),Z5005,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z2175,(R Z5788 u96 96),Z2175,Z2175⟩,⟨(R u87 Z2832 87),(R (R Z7531 u30 30) u94 94),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z406,(R (R Z4075 u27 27) u91 91),Z406,Z406⟩,⟨(R (R Z1437 u27 27) u60 60),(R (R Z5138 u78 78) u96 96),(R (R Z1437 u27 27) u60 60),(R (R Z1437 u27 27) u60 60)⟩,⟨(R u109 Z2317 109),(R (R (R Z6578 u30 30) u40 40) u94 94),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u124 (R u107 Z3028 107) 124)⟩,⟨⟨(R u109 Z663 109),(R (R (R Z4474 u27 27) u91 91) u96 96),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1782,(R (R Z5358 u27 27) u91 91),Z1782,Z1782⟩,⟨(R u113 Z2514 113),(R (R Z6983 u30 30) u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩,(R u128 (R u124 Z3302 124) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3375,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z773,(R (R Z4509 u27 27) u91 91),Z773,Z773⟩,⟨Z1864,(R (R Z5449 u27 27) u91 91),Z1864,Z1864⟩,⟨(R u113 Z2551 113),(R (R Z7073 u30 30) u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z178,Z3595,Z178,Z178⟩,⟨(R u88 Z1016 88),(R Z4866 u96 96),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R Z2017 u40 40),(R (R Z5689 u27 27) u91 91),(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨Z2736,(R Z7360 u16 16),Z2736,Z2736⟩⟩,⟨⟨(R Z324 u23 23),Z3800,(R Z324 u23 23),(R Z324 u23 23)⟩,⟨(R u88 (R u87 Z1231 87) 88),Z5049,(R u88 (R u87 Z1231 87) 88),(R u88 (R u87 Z1231 87) 88)⟩,⟨(R u43 Z2223 43),(R Z6038 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u88 Z2882 88),(R (R Z7688 u30 30) u94 94),(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨Z481,(R Z4172 u78 78),Z481,Z481⟩,⟨Z1572,(R Z5179 u78 78),Z1572,Z1572⟩,⟨(R u45 Z2338 45),(R Z6769 u16 16),(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R u45 Z3108 45)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3432,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4636,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1884,(R (R Z5596 u27 27) u91 91),Z1884,Z1884⟩,⟨(R u113 Z2604 113),(R Z7158 u40 40),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3637,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1039,(R (R Z4925 u27 27) u91 91),Z1039,Z1039⟩,⟨Z2078,(R Z5711 u96 96),Z2078,Z2078⟩,⟨Z2777,(R Z7405 u40 40),Z2777,Z2777⟩⟩,⟨⟨(R u87 Z346 87),Z3849,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R Z1306 u91 91),(R Z5082 u78 78),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R u107 Z2240 107),(R (R (R Z6257 u16 16) u30 30) u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2953,(R (R Z7769 u30 30) u94 94),Z2953,Z2953⟩⟩,⟨⟨Z579,Z4240,Z579,Z579⟩,⟨(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R (R Z5247 u27 27) u91 91),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z6839 u30 30) u94 94),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨⟨Z88,Z3465,Z88,Z88⟩,⟨Z926,(R Z4752 u78 78),Z926,Z926⟩,⟨Z1939,Z5646,Z1939,Z1939⟩,⟨(R Z2653 u60 60),(R Z7238 u74 74),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z249,Z3682,Z249,Z249⟩,⟨Z1102,(R (R (R Z4992 u27 27) u91 91) u96 96),Z1102,Z1102⟩,⟨Z2095,(R Z5767 u96 96),Z2095,Z2095⟩,⟨Z2804,(R (R Z7458 u30 30) u94 94),Z2804,Z2804⟩⟩,⟨⟨(R u88 Z389 88),Z3884,(R u88 Z389 88),(R u88 Z389 88)⟩,⟨(R (R Z1356 u74 74) u94 94),(R Z5122 u78 78),(R (R Z1356 u74 74) u94 94),(R (R Z1356 u74 74) u94 94)⟩,⟨(R u107 Z2277 107),(R Z6378 u40 40),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u124 Z2986 124),(R (R Z7789 u30 30) u94 94),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R Z615 u74 74),Z4438,(R Z615 u74 74),(R Z615 u74 74)⟩,⟨Z1769,Z5299,Z1769,Z1769⟩,⟨(R u49 Z2496 49),(R Z6902 u74 74),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3237⟩⟩,⟨⟨⟨Z151,Z3519,Z151,Z151⟩,⟨(R u87 Z969 87),(R (R (R Z4839 u27 27) u91 91) u96 96),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1982,(R (R (R Z5667 u27 27) u91 91) u96 96),Z1982,Z1982⟩,⟨(R u49 Z2687 49),(R Z7302 u16 16),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z292,Z3759,Z292,Z292⟩,⟨(R Z1146 u94 94),(R Z5013 u96 96),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2180,Z5837,Z2180,Z2180⟩,⟨Z2841,(R (R Z7535 u30 30) u94 94),Z2841,Z2841⟩⟩,⟨⟨(R u65 Z449 65),Z4079,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u124 Z1459 124),(R (R Z5150 u78 78) u96 96),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u109 Z2322 109),(R (R Z6586 u30 30) u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u107 Z3042 107)⟩,⟨⟨(R Z693 u16 16),(R (R Z4488 u27 27) u91 91),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u43 Z1802 43),(R Z5373 u96 96),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2518 113),(R (R Z7002 u30 30) u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3388,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z808,(R Z4514 u96 96),Z808,Z808⟩,⟨Z1870,Z5495,Z1870,Z1870⟩,⟨(R u113 Z2555 113),(R (R Z7098 u30 30) u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z183,Z3611,Z183,Z183⟩,⟨Z1023,Z4903,Z1023,Z1023⟩,⟨Z2022,(R (R Z5694 u27 27) u91 91),Z2022,Z2022⟩,⟨Z2749,(R (R (R Z7365 u16 16) u30 30) u94 94),Z2749,Z2749⟩⟩,⟨⟨Z330,Z3823,Z330,Z330⟩,⟨(R u88 Z1239 88),(R Z5057 u78 78),(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨(R u107 Z2227 107),(R Z6078 u40 40),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u128 (R u88 Z2886 88) 128),(R (R (R Z7699 u30 30) u40 40) u94 94),(R u128 (R u88 Z2886 88) 128),(R u128 (R u88 Z2886 88) 128)⟩⟩,⟨⟨(R u43 Z516 43),Z4202,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1588,(R Z5186 u78 78),Z1588,Z1588⟩,⟨(R u109 Z2358 109),(R Z6776 u16 16),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u109 Z3134 109)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3437,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4680,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1888,Z5606,Z1888,Z1888⟩,⟨(R u113 Z2617 113),(R (R Z7178 u16 16) u74 74),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3654,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1065 u23 23),Z4935,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2082,(R Z5716 u96 96),Z2082,Z2082⟩,⟨Z2781,Z7434,Z2781,Z2781⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3866,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1311,(R (R (R Z5090 u27 27) u78 78) u91 91),Z1311,Z1311⟩,⟨(R u43 Z2246 43),(R (R Z6270 u16 16) u40 40),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2965,(R (R Z7774 u30 30) u94 94),Z2965,Z2965⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4266 u27 27) u91 91),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5251 u27 27) u91 91),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R (R Z6850 u30 30) u40 40) u94 94),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3491,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z930,(R Z4766 u78 78),Z930,Z930⟩,⟨Z1962,(R (R Z5654 u27 27) u91 91),Z1962,Z1962⟩,⟨(R u124 Z2663 124),(R Z7255 u74 74),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z261,Z3708,Z261,Z261⟩,⟨(R (R Z1117 u24 24) u30 30),(R (R Z4996 u27 27) u91 91),(R (R Z1117 u24 24) u30 30),(R (R Z1117 u24 24) u30 30)⟩,⟨Z2100,(R Z5773 u96 96),Z2100,Z2100⟩,⟨(R u87 Z2817 87),(R Z7475 u40 40),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u88 Z393 88),Z3976,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1413,(R (R (R Z5129 u27 27) u78 78) u91 91),Z1413,Z1413⟩,⟨(R u45 Z2301 45),(R (R Z6498 u30 30) u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z2990⟩,⟨⟨(R u45 Z622 45),Z4465,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1773,(R (R Z5340 u27 27) u91 91),Z1773,Z1773⟩,⟨(R u113 Z2506 113),(R (R Z6926 u16 16) u40 40),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3255⟩⟩,⟨⟨⟨Z159,Z3528,Z159,Z159⟩,⟨Z991,(R (R Z4843 u27 27) u91 91),Z991,Z991⟩,⟨Z1986,(R (R Z5674 u27 27) u91 91),Z1986,Z1986⟩,⟨(R u49 Z2694 49),(R (R (R Z7311 u16 16) u30 30) u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z297 u78 78),Z3763,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u88 (R u87 Z1178 87) 88),(R Z5017 u96 96),(R u88 (R u87 Z1178 87) 88),(R u88 (R u87 Z1178 87) 88)⟩,⟨(R Z2204 u74 74),Z5858,(R Z2204 u74 74),(R Z2204 u74 74)⟩,⟨(R (R (R Z2865 u24 24) u40 40) u64 64),(R Z7553 u40 40),(R (R (R Z2865 u24 24) u40 40) u64 64),(R (R (R Z2865 u24 24) u40 40) u64 64)⟩⟩,⟨⟨Z463,Z4108,Z463,Z463⟩,⟨(R Z1489 u30 30),(R (R Z5156 u78 78) u96 96),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u109 Z2326 109),(R Z6630 u40 40),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u124 Z3087 124)⟩,⟨⟨Z724,(R (R Z4492 u27 27) u91 91),Z724,Z724⟩,⟨(R u107 Z1827 107),Z5384,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2522,(R (R Z7006 u30 30) u94 94),Z2522,Z2522⟩,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3395,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z824 u78 78) u96 96),Z4548,(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨Z1876,(R (R Z5587 u27 27) u91 91),Z1876,Z1876⟩,⟨Z2574,(R Z7131 u40 40),Z2574,Z2574⟩⟩,⟨⟨Z187,Z3616,Z187,Z187⟩,⟨(R u88 Z1027 88),(R Z4913 u78 78),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z2041,(R (R Z5700 u27 27) u91 91),Z2041,Z2041⟩,⟨Z2764,(R (R Z7377 u16 16) u40 40),Z2764,Z2764⟩⟩,⟨⟨Z335,Z3828,Z335,Z335⟩,⟨(R Z1278 u27 27),(R Z5072 u78 78),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u107 Z2232 107),(R (R Z6170 u16 16) u74 74),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u49 Z2908 49),(R (R Z7733 u30 30) u94 94),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u43 Z530 43),(R (R Z4207 u27 27) u91 91),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1614,(R (R Z5196 u27 27) u91 91),Z1614,Z1614⟩,⟨(R Z2381 u78 78),Z6788,(R Z2381 u78 78),(R Z2381 u78 78)⟩,(R u109 Z3143 109)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3454,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z904,Z4716,Z904,Z904⟩,⟨(R u45 Z1904 45),(R Z5610 u96 96),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2635,(R (R Z7185 u16 16) u74 74),Z2635,Z2635⟩⟩,⟨⟨(R u65 Z226 65),Z3665,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1071 87),(R (R Z4954 u27 27) u91 91),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2087,(R Z5754 u96 96),Z2087,Z2087⟩,⟨Z2785,(R Z7447 u40 40),Z2785,Z2785⟩⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z3875,(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨Z1321,(R Z5100 u78 78),Z1321,Z1321⟩,⟨(R u107 Z2269 107),Z6310,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2971,(R (R Z7779 u30 30) u94 94),Z2971,Z2971⟩⟩,⟨⟨Z599,(R (R Z4324 u27 27) u91 91),Z599,Z599⟩,⟨Z1742,(R (R Z5256 u27 27) u91 91),Z1742,Z1742⟩,⟨(R u128 Z2477 128),(R (R Z6854 u30 30) u94 94),(R u128 Z2477 128),(R u128 Z2477 128)⟩,(R u128 Z3195 128)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3498,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z934,(R (R Z4787 u27 27) u91 91),Z934,Z934⟩,⟨Z1968,(R (R Z5658 u27 27) u91 91),Z1968,Z1968⟩,⟨(R u124 Z2669 124),(R (R (R Z7260 u30 30) u74 74) u94 94),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z268,Z3715,Z268,Z268⟩,⟨(R u88 Z1124 88),(R (R Z5001 u27 27) u91 91),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5778 u96 96),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u87 Z2823 87),(R (R Z7492 u30 30) u94 94),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z397,(R (R Z4004 u27 27) u91 91),Z397,Z397⟩,⟨Z1430,(R (R (R Z5133 u27 27) u78 78) u91 91),Z1430,Z1430⟩,⟨(R u45 Z2312 45),Z6550,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z2999⟩,⟨⟨(R u45 Z634 45),(R (R Z4470 u27 27) u91 91),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1778,(R (R (R Z5353 u27 27) u91 91) u96 96),Z1778,Z1778⟩,⟨(R u113 Z2510 113),(R Z6940 u40 40),(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R u128 Z3293 128)⟩⟩,⟨⟨⟨Z163,Z3559,Z163,Z163⟩,⟨Z998,(R (R Z4848 u27 27) u91 91),Z998,Z998⟩,⟨Z1990,(R (R Z5679 u27 27) u91 91),Z1990,Z1990⟩,⟨(R u113 Z2713 113),(R (R (R Z7323 u16 16) u30 30) u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z302,Z3769,Z302,Z302⟩,⟨(R u88 (R u87 Z1182 87) 88),Z5028,(R u88 (R u87 Z1182 87) 88),(R u88 (R u87 Z1182 87) 88)⟩,⟨(R u43 Z2212 43),Z5871,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2872,(R (R Z7588 u30 30) u94 94),Z2872,Z2872⟩⟩,⟨⟨Z470,(R Z4124 u78 78),Z470,Z470⟩,⟨Z1509,(R Z5166 u78 78),Z1509,Z1509⟩,⟨(R u45 Z2330 45),(R (R Z6722 u30 30) u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u124 Z3093 124)⟩,⟨⟨(R Z749 u16 16),(R (R Z4496 u27 27) u91 91),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1841,Z5437,Z1841,Z1841⟩,⟨(R u49 Z2527 49),(R Z7024 u40 40),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3353,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z756,(R (R Z4505 u27 27) u91 91),Z756,Z756⟩,⟨Z1861,(R (R Z5446 u27 27) u91 91),Z1861,Z1861⟩,⟨(R u49 Z2532 49),(R Z7061 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z175,Z3585,Z175,Z175⟩,⟨Z1009,(R Z4861 u96 96),Z1009,Z1009⟩,⟨Z1995,(R (R Z5686 u27 27) u91 91),Z1995,Z1995⟩,⟨(R u113 Z2726 113),(R (R Z7356 u16 16) u40 40),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z318,Z3794,Z318,Z318⟩,⟨(R u87 Z1200 87),Z5040,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u43 Z2218 43),(R (R Z5996 u30 30) u94 94),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u88 Z2879 88),(R (R Z7601 u30 30) u94 94),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨Z477,(R Z4156 u78 78),Z477,Z477⟩,⟨(R Z1516 u94 94),(R Z5172 u78 78),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2335 45),(R (R (R Z6755 u30 30) u74 74) u94 94),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u124 Z3098 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3415,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z829 u78 78) u96 96),(R Z4586 u96 96),(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨Z1881,(R (R Z5592 u27 27) u91 91),Z1881,Z1881⟩,⟨(R u49 Z2588 49),(R (R Z7142 u30 30) u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z192,Z3632,Z192,Z192⟩,⟨(R u88 Z1033 88),Z4921,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z2048,(R Z5708 u96 96),Z2048,Z2048⟩,⟨Z2773,(R Z7388 u16 16),Z2773,Z2773⟩⟩,⟨⟨(R u87 Z343 87),Z3842,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R Z1302 u91 91),(R Z5079 u78 78),(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨(R u107 Z2237 107),(R Z6206 u74 74),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2942,(R (R Z7739 u30 30) u94 94),Z2942,Z2942⟩⟩,⟨⟨(R u107 Z556 107),Z4224,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5236,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6803,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3153⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3462,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z921,(R Z4741 u96 96),Z921,Z921⟩,⟨(R u109 Z1925 109),Z5624,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R Z2650 u60 60),(R Z7195 u74 74),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u65 Z239 65),Z3675,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1093,Z4987,Z1093,Z1093⟩,⟨Z2092,(R Z5763 u96 96),Z2092,Z2092⟩,⟨Z2793,(R (R (R Z7455 u30 30) u40 40) u94 94),Z2793,Z2793⟩⟩,⟨⟨(R u88 Z385 88),Z3880,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1342,(R Z5118 u78 78),Z1342,Z1342⟩,⟨(R u124 (R u107 Z2274 107) 124),Z6362,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u124 Z2983 124),(R (R (R Z7785 u30 30) u40 40) u94 94),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R Z612 u74 74),(R (R Z4422 u27 27) u91 91),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1755,(R Z5269 u96 96),Z1755,Z1755⟩,⟨(R u49 Z2490 49),Z6875,(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨Z139,Z3506,Z139,Z139⟩,⟨(R Z960 u27 27),(R Z4828 u96 96),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1976,(R (R (R Z5664 u27 27) u91 91) u96 96),Z1976,Z1976⟩,⟨(R u124 Z2674 124),(R Z7297 u16 16),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z283,Z3739,Z283,Z283⟩,⟨(R u88 Z1134 88),Z5008,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z2176,Z5810,Z2176,Z2176⟩,⟨(R u87 Z2833 87),(R (R Z7532 u30 30) u94 94),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4076 u27 27) u91 91),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1453,(R Z5142 u78 78),Z1453,Z1453⟩,⟨(R u109 Z2319 109),(R (R (R Z6580 u30 30) u40 40) u94 94),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u124 (R u107 Z3031 107) 124)⟩,⟨⟨(R u109 Z664 109),(R (R (R Z4476 u27 27) u91 91) u96 96),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1784,(R (R Z5359 u27 27) u91 91),Z1784,Z1784⟩,⟨(R u113 Z2515 113),(R (R Z6992 u30 30) u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R u128 (R u124 Z3307 124) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3378,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z774,(R (R Z4510 u27 27) u91 91),Z774,Z774⟩,⟨Z1866,(R (R Z5450 u27 27) u91 91),Z1866,Z1866⟩,⟨(R u113 Z2552 113),(R Z7076 u40 40),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z180,Z3596,Z180,Z180⟩,⟨(R u88 Z1020 88),(R Z4867 u96 96),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R Z2018 u40 40),(R (R Z5691 u27 27) u91 91),(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨Z2745,(R (R (R Z7362 u16 16) u30 30) u94 94),Z2745,Z2745⟩⟩,⟨⟨(R Z326 u23 23),Z3810,(R Z326 u23 23),(R Z326 u23 23)⟩,⟨(R u88 (R u87 Z1233 87) 88),Z5050,(R u88 (R u87 Z1233 87) 88),(R u88 (R u87 Z1233 87) 88)⟩,⟨(R u43 Z2224 43),(R (R Z6066 u30 30) u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u128 Z2883 128),Z7695,(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨Z483,(R Z4176 u78 78),Z483,Z483⟩,⟨Z1575,(R Z5181 u78 78),Z1575,Z1575⟩,⟨(R u45 Z2339 45),(R (R (R Z6770 u16 16) u30 30) u94 94),(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R u45 Z3113 45)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3433,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4644,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1885,(R (R Z5597 u27 27) u91 91),Z1885,Z1885⟩,⟨(R u113 Z2605 113),(R Z7159 u40 40),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3639,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1042,(R Z4927 u96 96),Z1042,Z1042⟩,⟨Z2079,(R Z5712 u96 96),Z2079,Z2079⟩,⟨Z2778,Z7406,Z2778,Z2778⟩⟩,⟨⟨Z348,Z3854,Z348,Z348⟩,⟨Z1307,(R Z5083 u78 78),Z1307,Z1307⟩,⟨(R u107 Z2241 107),(R (R (R Z6258 u16 16) u30 30) u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2956,(R (R (R Z7770 u30 30) u40 40) u94 94),Z2956,Z2956⟩⟩,⟨⟨(R Z586 u16 16),Z4246,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1678,(R (R (R Z5248 u27 27) u91 91) u96 96),Z1678,Z1678⟩,⟨Z2435,Z6843,Z2435,Z2435⟩,(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3467,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z927,(R (R (R Z4756 u27 27) u78 78) u91 91),Z927,Z927⟩,⟨Z1943,Z5649,Z1943,Z1943⟩,⟨(R Z2654 u60 60),(R (R (R Z7239 u30 30) u74 74) u94 94),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z250,Z3683,Z250,Z250⟩,⟨Z1105,(R (R Z4993 u27 27) u91 91),Z1105,Z1105⟩,⟨Z2096,(R Z5768 u96 96),Z2096,Z2096⟩,⟨(R Z2810 u23 23),(R (R Z7459 u30 30) u94 94),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z390,Z3885,Z390,Z390⟩,⟨(R Z1357 u74 74),(R Z5126 u78 78),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u124 (R u107 Z2278 107) 124),Z6384,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨(R u124 Z2987 124),(R (R Z7791 u30 30) u94 94),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z616,Z4450,Z616,Z616⟩,⟨Z1770,Z5302,Z1770,Z1770⟩,⟨(R u49 Z2499 49),(R (R (R Z6908 u30 30) u74 74) u94 94),(R u49 Z2499 49),(R u49 Z2499 49)⟩,(R u128 Z3238 128)⟩⟩,⟨⟨⟨Z152,Z3521,Z152,Z152⟩,⟨(R u87 Z981 87),(R (R Z4840 u27 27) u91 91),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1983,(R (R (R Z5668 u27 27) u91 91) u96 96),Z1983,Z1983⟩,⟨(R u49 Z2688 49),(R Z7303 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z294 u78 78),Z3760,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u88 (R u87 Z1175 87) 88),(R Z5014 u96 96),(R u88 (R u87 Z1175 87) 88),(R u88 (R u87 Z1175 87) 88)⟩,⟨Z2195,Z5852,Z2195,Z2195⟩,⟨(R (R Z2861 u40 40) u64 64),(R (R Z7536 u30 30) u94 94),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨(R Z455 u74 74),Z4092,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R (R Z1460 u91 91) u96 96),(R (R Z5151 u78 78) u96 96),(R (R Z1460 u91 91) u96 96),(R (R Z1460 u91 91) u96 96)⟩,⟨(R u109 Z2323 109),(R (R Z6588 u30 30) u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u128 (R u124 Z3079 124) 128)⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R Z4489 u27 27) u91 91),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u107 Z1815 107),(R Z5376 u96 96),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2519 113),(R (R (R Z7003 u30 30) u40 40) u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3392,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z810,Z4524,Z810,Z810⟩,⟨Z1873,Z5498,Z1873,Z1873⟩,⟨(R u113 Z2556 113),Z7099,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z184,Z3613,Z184,Z184⟩,⟨Z1024,(R Z4905 u78 78),Z1024,Z1024⟩,⟨Z2023,(R (R Z5696 u27 27) u91 91),Z2023,Z2023⟩,⟨Z2750,(R (R (R Z7366 u16 16) u30 30) u94 94),Z2750,Z2750⟩⟩,⟨⟨Z331,Z3825,Z331,Z331⟩,⟨(R u88 Z1246 88),(R (R (R Z5061 u27 27) u78 78) u91 91),(R u88 Z1246 88),(R u88 Z1246 88)⟩,⟨(R u107 Z2228 107),Z6086,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2893,(R (R Z7700 u30 30) u94 94),Z2893,Z2893⟩⟩,⟨⟨(R u43 Z519 43),Z4204,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R Z1598 u23 23) u27 27),(R Z5188 u78 78),(R (R Z1598 u23 23) u27 27),(R (R Z1598 u23 23) u27 27)⟩,⟨(R u109 Z2360 109),(R (R Z6784 u30 30) u94 94),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u109 Z3137 109)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3439,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4692,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1889,Z5607,Z1889,Z1889⟩,⟨Z2626,(R (R (R (R Z7179 u16 16) u30 30) u74 74) u94 94),Z2626,Z2626⟩⟩,⟨⟨(R u1 Z213 1),Z3656,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1067,(R (R Z4940 u27 27) u91 91),Z1067,Z1067⟩,⟨Z2084,Z5742,Z2084,Z2084⟩,⟨Z2782,(R (R Z7435 u30 30) u94 94),Z2782,Z2782⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z3868,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1315,(R Z5094 u78 78),Z1315,Z1315⟩,⟨(R u43 Z2247 43),(R (R Z6272 u16 16) u40 40),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2966,(R (R (R Z7776 u30 30) u40 40) u94 94),Z2966,Z2966⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4268 u27 27) u91 91),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5252 u27 27) u91 91),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R Z6851 u30 30) u94 94),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,(R u128 Z3185 128)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3493,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z931,(R Z4767 u78 78),Z931,Z931⟩,⟨(R Z1964 u40 40),(R (R Z5655 u27 27) u91 91),(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨Z2664,(R (R (R Z7257 u30 30) u74 74) u94 94),Z2664,Z2664⟩⟩,⟨⟨Z262,Z3710,Z262,Z262⟩,⟨(R (R Z1119 u24 24) u30 30),(R (R Z4997 u27 27) u91 91),(R (R Z1119 u24 24) u30 30),(R (R Z1119 u24 24) u30 30)⟩,⟨Z2101,(R Z5774 u96 96),Z2101,Z2101⟩,⟨Z2819,(R Z7476 u40 40),Z2819,Z2819⟩⟩,⟨⟨Z394,(R (R Z4001 u27 27) u91 91),Z394,Z394⟩,⟨Z1424,(R (R (R Z5130 u27 27) u78 78) u91 91),Z1424,Z1424⟩,⟨(R u45 Z2309 45),(R (R Z6534 u30 30) u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z2991⟩,⟨⟨(R u45 Z625 45),Z4467,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1774,(R Z5342 u96 96),Z1774,Z1774⟩,⟨(R u113 Z2507 113),(R Z6928 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3263⟩⟩,⟨⟨⟨Z160,Z3531,Z160,Z160⟩,⟨Z992,(R (R Z4844 u27 27) u91 91),Z992,Z992⟩,⟨Z1987,(R (R Z5675 u27 27) u91 91),Z1987,Z1987⟩,⟨(R u49 Z2700 49),(R (R Z7314 u16 16) u40 40),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R Z298 u78 78),Z3764,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u88 (R u87 Z1179 87) 88),(R Z5019 u96 96),(R u88 (R u87 Z1179 87) 88),(R u88 (R u87 Z1179 87) 88)⟩,⟨(R Z2205 u74 74),Z5862,(R Z2205 u74 74),(R Z2205 u74 74)⟩,⟨(R (R (R Z2866 u24 24) u40 40) u64 64),(R Z7554 u40 40),(R (R (R Z2866 u24 24) u40 40) u64 64),(R (R (R Z2866 u24 24) u40 40) u64 64)⟩⟩,⟨⟨Z465,Z4114,Z465,Z465⟩,⟨(R Z1490 u30 30),(R Z5159 u78 78),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u109 Z2327 109),(R Z6654 u40 40),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u128 (R u124 Z3089 124) 128)⟩,⟨⟨(R Z746 u16 16),(R (R Z4493 u27 27) u91 91),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u107 Z1828 107),Z5410,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2523 49),(R (R Z7007 u30 30) u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3324⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3397,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z825 u78 78),Z4552,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1877,(R (R (R Z5588 u27 27) u91 91) u96 96),Z1877,Z1877⟩,⟨Z2575,(R (R Z7138 u30 30) u94 94),Z2575,Z2575⟩⟩,⟨⟨Z188,Z3617,Z188,Z188⟩,⟨(R u88 Z1028 88),(R Z4914 u78 78),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z2043,(R (R Z5701 u27 27) u91 91),Z2043,Z2043⟩,⟨Z2768,(R Z7379 u16 16),Z2768,Z2768⟩⟩,⟨⟨(R u87 Z336 87),Z3829,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1286,(R Z5075 u78 78),Z1286,Z1286⟩,⟨(R u107 Z2233 107),(R (R Z6172 u16 16) u74 74),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u113 Z2924 113),(R (R Z7734 u30 30) u94 94),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4208 u27 27) u91 91),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u87 Z1618 87),(R Z5198 u96 96),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6790,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R u109 Z3145 109)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3455,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z905,Z4730,Z905,Z905⟩,⟨(R u45 Z1905 45),(R Z5612 u96 96),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2640,(R (R Z7186 u16 16) u74 74),Z2640,Z2640⟩⟩,⟨⟨(R u65 Z227 65),Z3668,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1076,Z4958,Z1076,Z1076⟩,⟨Z2088,(R Z5755 u96 96),Z2088,Z2088⟩,⟨Z2786,Z7448,Z2786,Z2786⟩⟩,⟨⟨Z380,Z3876,Z380,Z380⟩,⟨Z1322,(R Z5101 u78 78),Z1322,Z1322⟩,⟨(R u107 Z2270 107),(R (R Z6314 u30 30) u94 94),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z2972 u60 60),(R (R Z7780 u30 30) u94 94),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z608,Z4340,Z608,Z608⟩,⟨Z1745,(R (R Z5257 u27 27) u91 91),Z1745,Z1745⟩,⟨(R u128 Z2478 128),(R Z6857 u40 40),(R u128 Z2478 128),(R u128 Z2478 128)⟩,(R u128 Z3198 128)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3500,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z936,(R Z4789 u96 96),Z936,Z936⟩,⟨Z1970,(R (R Z5659 u27 27) u91 91),Z1970,Z1970⟩,⟨Z2670,(R (R (R Z7261 u30 30) u74 74) u94 94),Z2670,Z2670⟩⟩,⟨⟨Z269,Z3716,Z269,Z269⟩,⟨(R u88 Z1125 88),(R Z5002 u96 96),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5779 u96 96),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u87 Z2828 87),(R (R Z7522 u30 30) u94 94),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u88 Z398 88),(R Z4052 u78 78),(R u88 Z398 88),(R u88 Z398 88)⟩,⟨(R Z1434 u27 27),(R (R (R Z5134 u27 27) u78 78) u91 91),(R Z1434 u27 27),(R Z1434 u27 27)⟩,⟨(R u109 Z2314 109),(R (R Z6570 u30 30) u94 94),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u43 Z3011 43)⟩,⟨⟨(R u109 Z657 109),(R (R Z4471 u27 27) u91 91),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1779,(R (R Z5355 u27 27) u91 91),Z1779,Z1779⟩,⟨(R u113 Z2511 113),(R (R Z6950 u30 30) u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R u128 (R u124 Z3295 124) 128)⟩⟩,⟨⟨⟨Z164,Z3560,Z164,Z164⟩,⟨Z999,(R Z4849 u96 96),Z999,Z999⟩,⟨Z1991,(R (R Z5681 u27 27) u91 91),Z1991,Z1991⟩,⟨(R u113 Z2714 113),(R Z7328 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z304,Z3771,Z304,Z304⟩,⟨(R u88 (R u87 Z1183 87) 88),Z5029,(R u88 (R u87 Z1183 87) 88),(R u88 (R u87 Z1183 87) 88)⟩,⟨(R u43 Z2213 43),Z5972,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u88 Z2873 88),(R (R Z7597 u30 30) u94 94),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨Z471,(R Z4132 u78 78),Z471,Z471⟩,⟨Z1510,(R Z5167 u78 78),Z1510,Z1510⟩,⟨(R u45 Z2331 45),Z6724,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u124 Z3094 124)⟩,⟨⟨Z751,(R (R Z4497 u27 27) u91 91),Z751,Z751⟩,⟨Z1853,Z5442,Z1853,Z1853⟩,⟨(R u49 Z2528 49),(R Z7025 u40 40),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3357,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z762,(R (R Z4506 u27 27) u91 91),Z762,Z762⟩,⟨(R Z1862 u40 40),(R (R Z5447 u27 27) u91 91),(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨(R u113 Z2549 113),(R (R Z7062 u16 16) u40 40),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z176,Z3589,Z176,Z176⟩,⟨(R Z1014 u24 24),(R Z4863 u96 96),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1996,(R (R Z5687 u27 27) u91 91),Z1996,Z1996⟩,⟨Z2731,(R Z7357 u16 16),Z2731,Z2731⟩⟩,⟨⟨(R Z321 u23 23),Z3795,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u88 (R u87 Z1228 87) 88),Z5042,(R u88 (R u87 Z1228 87) 88),(R u88 (R u87 Z1228 87) 88)⟩,⟨(R u43 Z2221 43),Z6012,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u128 Z2880 128),(R (R Z7602 u30 30) u94 94),(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨Z478,(R Z4166 u78 78),Z478,Z478⟩,⟨(R Z1517 u94 94),(R Z5173 u78 78),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2336 45),(R Z6764 u16 16),(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R u124 Z3102 124)⟩⟩,⟨⟨⟨Z35,Z3417,Z35,Z35⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4588 u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1882,(R (R Z5593 u27 27) u91 91),Z1882,Z1882⟩,⟨(R u113 Z2602 113),(R (R Z7143 u30 30) u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z193,Z3633,Z193,Z193⟩,⟨(R u88 Z1034 88),Z4922,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z2076,(R Z5709 u96 96),Z2076,Z2076⟩,⟨Z2774,Z7398,Z2774,Z2774⟩⟩,⟨⟨Z344,Z3847,Z344,Z344⟩,⟨(R Z1304 u91 91),(R Z5080 u78 78),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u107 Z2238 107),(R Z6234 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2946,(R Z7742 u40 40),Z2946,Z2946⟩⟩,⟨⟨(R Z559 u91 91),Z4232,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R Z5237 u96 96),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z6809 u30 30) u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3158⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3463,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z922,Z4743,Z922,Z922⟩,⟨(R u109 Z1930 109),Z5631,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2651,(R Z7200 u74 74),Z2651,Z2651⟩⟩,⟨⟨Z244,Z3677,Z244,Z244⟩,⟨Z1095,Z4989,Z1095,Z1095⟩,⟨Z2093,(R Z5764 u96 96),Z2093,Z2093⟩,⟨Z2795,(R (R Z7456 u30 30) u94 94),Z2795,Z2795⟩⟩,⟨⟨Z386,Z3881,Z386,Z386⟩,⟨Z1348,(R Z5120 u78 78),Z1348,Z1348⟩,⟨(R u107 Z2275 107),(R (R Z6366 u30 30) u94 94),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u124 Z2984 124),(R (R Z7787 u30 30) u94 94),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R Z613 u74 74),(R (R Z4423 u27 27) u91 91),(R Z613 u74 74),(R Z613 u74 74)⟩,⟨Z1756,(R Z5271 u96 96),Z1756,Z1756⟩,⟨(R u49 Z2491 49),Z6876,(R u49 Z2491 49),(R u49 Z2491 49)⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨Z141,Z3510,Z141,Z141⟩,⟨(R (R Z962 u23 23) u27 27),Z4837,(R (R Z962 u23 23) u27 27),(R (R Z962 u23 23) u27 27)⟩,⟨Z1980,(R (R (R Z5665 u27 27) u91 91) u96 96),Z1980,Z1980⟩,⟨Z2677,(R (R (R Z7298 u16 16) u30 30) u94 94),Z2677,Z2677⟩⟩,⟨⟨Z286,Z3756,Z286,Z286⟩,⟨(R u88 Z1137 88),Z5010,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z2177,Z5816,Z2177,Z2177⟩,⟨Z2834,(R (R (R Z7533 u30 30) u40 40) u94 94),Z2834,Z2834⟩⟩,⟨⟨(R u1 Z414 1),Z4077,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u124 Z1454 124),(R (R Z5148 u78 78) u96 96),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u109 Z2320 109),(R (R Z6582 u30 30) u94 94),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u124 (R u107 Z3033 107) 124)⟩,⟨⟨(R Z665 u78 78),(R (R Z4480 u27 27) u91 91),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u43 Z1789 43),(R (R Z5361 u27 27) u91 91),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2516 113),(R Z6995 u40 40),(R u113 Z2516 113),(R u113 Z2516 113)⟩,(R u128 (R Z3314 u96 96) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3382,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z775,(R (R Z4511 u27 27) u91 91),Z775,Z775⟩,⟨Z1867,(R (R Z5452 u27 27) u91 91),Z1867,Z1867⟩,⟨(R u113 Z2553 113),(R (R Z7086 u30 30) u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z181,Z3606,Z181,Z181⟩,⟨(R u88 Z1021 88),Z4876,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R Z2020 u40 40),(R (R Z5692 u27 27) u91 91),(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨Z2747,(R (R (R Z7363 u16 16) u30 30) u94 94),Z2747,Z2747⟩⟩,⟨⟨Z328,Z3816,Z328,Z328⟩,⟨(R u88 (R u87 Z1234 87) 88),Z5052,(R u88 (R u87 Z1234 87) 88),(R u88 (R u87 Z1234 87) 88)⟩,⟨(R u43 Z2225 43),(R (R Z6068 u30 30) u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u128 (R u88 Z2884 88) 128),(R (R Z7697 u30 30) u94 94),(R u128 (R u88 Z2884 88) 128),(R u128 (R u88 Z2884 88) 128)⟩⟩,⟨⟨Z485,(R Z4184 u78 78),Z485,Z485⟩,⟨Z1576,(R Z5182 u78 78),Z1576,Z1576⟩,⟨(R u109 Z2356 109),(R Z6774 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u45 Z3115 45)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3434,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4648,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1886,(R Z5598 u96 96),Z1886,Z1886⟩,⟨(R u113 Z2613 113),(R Z7160 u40 40),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3641,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1063 u23 23),Z4929,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z2080,(R Z5713 u96 96),Z2080,Z2080⟩,⟨Z2779,Z7408,Z2779,Z2779⟩⟩,⟨⟨Z353,Z3855,Z353,Z353⟩,⟨Z1309,(R Z5086 u78 78),Z1309,Z1309⟩,⟨(R u43 Z2243 43),(R (R (R Z6260 u16 16) u30 30) u94 94),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2963,(R (R Z7771 u30 30) u94 94),Z2963,Z2963⟩⟩,⟨⟨(R Z587 u16 16),Z4248,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5249 u27 27) u91 91),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R (R Z2456 u40 40) u64 64),(R (R Z6848 u30 30) u94 94),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3488,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z928,(R Z4757 u78 78),Z928,Z928⟩,⟨Z1950,Z5652,Z1950,Z1950⟩,⟨(R u124 Z2659 124),(R Z7246 u74 74),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z255,Z3684,Z255,Z255⟩,⟨Z1114,(R (R Z4994 u27 27) u91 91),Z1114,Z1114⟩,⟨Z2098,(R Z5769 u96 96),Z2098,Z2098⟩,⟨(R Z2813 u23 23),Z7463,(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R u88 Z391 88),Z3886,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R (R Z1358 u74 74) u94 94),(R (R (R Z5127 u27 27) u78 78) u91 91),(R (R Z1358 u74 74) u94 94),(R (R Z1358 u74 74) u94 94)⟩,⟨(R u45 Z2299 45),(R (R Z6414 u30 30) u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z2988 124),(R (R Z7792 u30 30) u94 94),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R Z617 u74 74),Z4452,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨Z1771,Z5306,Z1771,Z1771⟩,⟨(R u49 Z2500 49),(R Z6910 u74 74),(R u49 Z2500 49),(R u49 Z2500 49)⟩,(R u128 Z3239 128)⟩⟩,⟨⟨⟨Z153,Z3524,Z153,Z153⟩,⟨(R Z986 u91 91),(R (R Z4841 u27 27) u91 91),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1984,(R (R (R Z5670 u27 27) u91 91) u96 96),Z1984,Z1984⟩,⟨(R u49 Z2692 49),(R Z7305 u16 16),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨(R Z295 u78 78),Z3761,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u88 (R u87 Z1176 87) 88),(R Z5015 u96 96),(R u88 (R u87 Z1176 87) 88),(R u88 (R u87 Z1176 87) 88)⟩,⟨Z2202,Z5855,Z2202,Z2202⟩,⟨(R (R Z2862 u24 24) u64 64),(R (R Z7537 u30 30) u94 94),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z460,Z4100,Z460,Z460⟩,⟨Z1466,(R (R Z5152 u78 78) u96 96),Z1466,Z1466⟩,⟨(R u109 Z2324 109),(R (R Z6590 u30 30) u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u128 (R u124 Z3083 124) 128)⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R Z4490 u27 27) u91 91),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u107 Z1818 107),(R Z5377 u96 96),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2520 113),(R (R Z7004 u30 30) u94 94),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3393,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z812,Z4536,Z812,Z812⟩,⟨Z1874,Z5499,Z1874,Z1874⟩,⟨(R u113 Z2557 113),(R (R Z7119 u30 30) u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z185,Z3614,Z185,Z185⟩,⟨Z1025,(R (R (R Z4909 u27 27) u78 78) u91 91),Z1025,Z1025⟩,⟨Z2032,(R (R Z5697 u27 27) u91 91),Z2032,Z2032⟩,⟨Z2754,(R (R (R Z7367 u16 16) u30 30) u94 94),Z2754,Z2754⟩⟩,⟨⟨Z333,Z3826,Z333,Z333⟩,⟨(R (R u88 Z1253 88) u96 96),(R (R Z5063 u78 78) u96 96),(R (R u88 Z1253 88) u96 96),(R (R u88 Z1253 88) u96 96)⟩,⟨(R u107 Z2229 107),(R (R Z6134 u30 30) u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u49 Z2898 49),(R (R Z7701 u30 30) u94 94),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R u43 Z521 43),(R (R Z4205 u27 27) u91 91),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u87 Z1612 87),(R Z5189 u78 78),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 Z2361 109),Z6785,(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u109 Z3139 109)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3451,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z883,Z4704,Z883,Z883⟩,⟨Z1890,(R Z5608 u96 96),Z1890,Z1890⟩,⟨Z2628,(R (R (R Z7182 u16 16) u40 40) u74 74),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z221 65),Z3658,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1068 u23 23),(R Z4942 u96 96),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z2085,Z5746,Z2085,Z2085⟩,⟨Z2783,Z7442,Z2783,Z2783⟩⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z3873,(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨Z1316,(R Z5095 u78 78),Z1316,Z1316⟩,⟨(R u43 Z2249 43),(R Z6274 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R Z2968 u60 60),(R (R Z7777 u30 30) u94 94),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z596,Z4318,Z596,Z596⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5253 u27 27) u91 91),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R Z6852 u30 30) u94 94),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,(R u128 Z3186 128)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3495,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z932,(R (R Z4772 u27 27) u91 91),Z932,Z932⟩,⟨(R Z1965 u40 40),(R (R Z5656 u27 27) u91 91),(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨(R u124 Z2665 124),(R (R (R Z7258 u30 30) u74 74) u94 94),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z263,Z3712,Z263,Z263⟩,⟨(R (R Z1121 u24 24) u30 30),(R (R Z4998 u27 27) u91 91),(R (R Z1121 u24 24) u30 30),(R (R Z1121 u24 24) u30 30)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5775 u96 96),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u87 Z2820 87),Z7480,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u88 Z395 88),(R (R Z4002 u27 27) u91 91),(R u88 Z395 88),(R u88 Z395 88)⟩,⟨Z1425,(R (R (R Z5131 u27 27) u78 78) u91 91),Z1425,Z1425⟩,⟨(R u45 Z2310 45),(R (R Z6536 u30 30) u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z2992⟩,⟨⟨(R u45 Z627 45),Z4468,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1775,Z5351,Z1775,Z1775⟩,⟨(R u113 Z2508 113),(R (R Z6937 u30 30) u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R u128 (R u124 Z3291 124) 128)⟩⟩,⟨⟨⟨Z161,Z3553,Z161,Z161⟩,⟨Z993,(R (R Z4845 u27 27) u91 91),Z993,Z993⟩,⟨Z1988,(R (R Z5676 u27 27) u91 91),Z1988,Z1988⟩,⟨(R u113 Z2708 113),(R Z7315 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3765,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u88 (R u87 Z1180 87) 88),(R Z5020 u96 96),(R u88 (R u87 Z1180 87) 88),(R u88 (R u87 Z1180 87) 88)⟩,⟨(R Z2206 u74 74),Z5864,(R Z2206 u74 74),(R Z2206 u74 74)⟩,⟨Z2869,Z7558,Z2869,Z2869⟩⟩,⟨⟨Z466,Z4116,Z466,Z466⟩,⟨(R Z1491 u30 30),(R Z5160 u78 78),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u109 Z2328 109),(R Z6657 u40 40),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u128 (R u124 Z3090 124) 128)⟩,⟨⟨(R Z747 u16 16),(R (R Z4494 u27 27) u91 91),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1833,Z5417,Z1833,Z1833⟩,⟨(R u49 Z2525 49),(R Z7010 u40 40),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3399,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z826 u78 78) u96 96),(R Z4557 u96 96),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨Z1878,(R (R Z5589 u27 27) u91 91),Z1878,Z1878⟩,⟨(R u49 Z2576 49),(R (R (R Z7139 u30 30) u40 40) u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z189,Z3618,Z189,Z189⟩,⟨Z1029,(R Z4915 u78 78),Z1029,Z1029⟩,⟨Z2044,(R (R Z5703 u27 27) u91 91),Z2044,Z2044⟩,⟨Z2769,(R (R Z7383 u16 16) u40 40),Z2769,Z2769⟩⟩,⟨⟨(R u87 Z340 87),Z3830,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1287,(R (R (R Z5076 u27 27) u78 78) u91 91),Z1287,Z1287⟩,⟨(R u107 Z2234 107),(R Z6178 u74 74),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u113 Z2928 113),(R (R (R Z7735 u30 30) u40 40) u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u107 Z545 107),Z4212,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R Z1621 u91 91) u96 96),(R (R Z5210 u27 27) u91 91),(R (R Z1621 u91 91) u96 96),(R (R Z1621 u91 91) u96 96)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z6797 u30 30) u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R u109 Z3147 109)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3456,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z906,Z4732,Z906,Z906⟩,⟨Z1913,(R Z5613 u96 96),Z1913,Z1913⟩,⟨Z2641,(R Z7191 u74 74),Z2641,Z2641⟩⟩,⟨⟨(R u65 Z231 65),Z3670,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1077,Z4959,Z1077,Z1077⟩,⟨Z2089,(R Z5756 u96 96),Z2089,Z2089⟩,⟨Z2787,Z7451,Z2787,Z2787⟩⟩,⟨⟨(R u88 Z382 88),Z3877,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1323,(R (R (R Z5115 u27 27) u78 78) u91 91),Z1323,Z1323⟩,⟨(R u124 (R u107 Z2271 107) 124),(R (R Z6316 u30 30) u94 94),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u124 Z2973 124),(R (R (R Z7782 u30 30) u40 40) u94 94),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z609,Z4356,Z609,Z609⟩,⟨Z1746,(R Z5258 u96 96),Z1746,Z1746⟩,⟨(R u128 Z2480 128),Z6858,(R u128 Z2480 128),(R u128 Z2480 128)⟩,(R Z3209 u94 94)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3501,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z957 u23 23) u27 27),(R (R Z4801 u27 27) u91 91),(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨Z1972,(R (R Z5661 u27 27) u91 91),Z1972,Z1972⟩,⟨(R u124 Z2671 124),(R (R (R Z7263 u30 30) u74 74) u94 94),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z270,Z3719,Z270,Z270⟩,⟨Z1127,Z5003,Z1127,Z1127⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5782 u96 96),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u87 Z2829 87),(R Z7525 u40 40),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u88 Z399 88),(R (R Z4073 u27 27) u91 91),(R u88 Z399 88),(R u88 Z399 88)⟩,⟨(R (R Z1435 u27 27) u60 60),(R (R (R Z5136 u27 27) u78 78) u91 91),(R (R Z1435 u27 27) u60 60),(R (R Z1435 u27 27) u60 60)⟩,⟨(R u109 Z2315 109),(R (R Z6574 u30 30) u94 94),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u43 Z3016 43)⟩,⟨⟨(R u109 Z659 109),(R (R Z4472 u27 27) u91 91),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1780,(R (R Z5356 u27 27) u91 91),Z1780,Z1780⟩,⟨(R u113 Z2512 113),(R Z6953 u40 40),(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R u128 (R u124 Z3296 124) 128)⟩⟩,⟨⟨⟨Z165,Z3561,Z165,Z165⟩,⟨Z1003,Z4857,Z1003,Z1003⟩,⟨Z1992,(R (R Z5682 u27 27) u91 91),Z1992,Z1992⟩,⟨(R u113 Z2718 113),(R (R (R Z7344 u16 16) u30 30) u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z305,Z3773,Z305,Z305⟩,⟨(R u88 (R u87 Z1184 87) 88),Z5031,(R u88 (R u87 Z1184 87) 88),(R u88 (R u87 Z1184 87) 88)⟩,⟨(R u43 Z2214 43),Z5974,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u128 (R u88 Z2875 88) 128),(R (R Z7598 u30 30) u94 94),(R u128 (R u88 Z2875 88) 128),(R u128 (R u88 Z2875 88) 128)⟩⟩,⟨⟨Z472,(R (R (R Z4142 u27 27) u78 78) u91 91),Z472,Z472⟩,⟨(R Z1513 u94 94),(R Z5168 u78 78),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 Z2332 45),(R (R Z6739 u30 30) u94 94),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u128 (R u124 Z3095 124) 128)⟩,⟨⟨Z752,(R (R Z4498 u27 27) u91 91),Z752,Z752⟩,⟨(R Z1858 u40 40),(R (R Z5443 u27 27) u91 91),(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨(R u49 Z2529 49),(R (R Z7037 u16 16) u74 74),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3372,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z772,(R (R Z4508 u27 27) u91 91),Z772,Z772⟩,⟨(R Z1863 u40 40),(R (R Z5448 u27 27) u91 91),(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨(R u113 Z2550 113),(R Z7066 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z177,Z3591,Z177,Z177⟩,⟨(R Z1015 u24 24),(R Z4864 u96 96),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z2008,(R (R Z5688 u27 27) u91 91),Z2008,Z2008⟩,⟨Z2734,(R Z7358 u16 16),Z2734,Z2734⟩⟩,⟨⟨(R Z323 u23 23),Z3799,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u88 (R u87 Z1230 87) 88),Z5047,(R u88 (R u87 Z1230 87) 88),(R u88 (R u87 Z1230 87) 88)⟩,⟨(R u43 Z2222 43),(R Z6034 u74 74),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u128 (R u88 Z2881 88) 128),(R (R Z7603 u30 30) u94 94),(R u128 (R u88 Z2881 88) 128),(R u128 (R u88 Z2881 88) 128)⟩⟩,⟨⟨Z480,(R Z4168 u78 78),Z480,Z480⟩,⟨Z1518,(R Z5178 u78 78),Z1518,Z1518⟩,⟨(R u45 Z2337 45),(R Z6765 u16 16),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3105⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3418,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4616,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1883,(R (R Z5594 u27 27) u91 91),Z1883,Z1883⟩,⟨(R u113 Z2603 113),(R Z7146 u40 40),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z194,Z3635,Z194,Z194⟩,⟨Z1035,Z4924,Z1035,Z1035⟩,⟨Z2077,(R Z5710 u96 96),Z2077,Z2077⟩,⟨Z2776,(R (R Z7402 u30 30) u94 94),Z2776,Z2776⟩⟩,⟨⟨(R u87 Z345 87),Z3848,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1305,(R Z5081 u78 78),Z1305,Z1305⟩,⟨(R u107 Z2239 107),(R Z6238 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2952,(R Z7754 u40 40),Z2952,Z2952⟩⟩,⟨⟨Z565,Z4236,Z565,Z565⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),Z5239,(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z6830 u30 30) u94 94),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R Z3179 u64 64)⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3464,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z923,(R Z4751 u78 78),Z923,Z923⟩,⟨(R u109 Z1931 109),Z5645,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2652 u60 60),(R (R (R Z7218 u30 30) u74 74) u94 94),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z247,Z3680,Z247,Z247⟩,⟨Z1101,(R (R Z4991 u27 27) u91 91),Z1101,Z1101⟩,⟨Z2094,(R Z5766 u96 96),Z2094,Z2094⟩,⟨Z2801,(R (R Z7457 u30 30) u94 94),Z2801,Z2801⟩⟩,⟨⟨(R u88 Z387 88),Z3882,(R u88 Z387 88),(R u88 Z387 88)⟩,⟨(R (R Z1354 u74 74) u94 94),(R Z5121 u78 78),(R (R Z1354 u74 74) u94 94),(R (R Z1354 u74 74) u94 94)⟩,⟨(R u124 (R u107 Z2276 107) 124),(R (R Z6368 u30 30) u94 94),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u124 Z2985 124),(R (R Z7788 u30 30) u94 94),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R Z614 u74 74),(R (R Z4424 u27 27) u91 91),(R Z614 u74 74),(R Z614 u74 74)⟩,⟨Z1768,(R Z5276 u96 96),Z1768,Z1768⟩,⟨(R u49 Z2495 49),(R (R Z6892 u30 30) u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩,(R Z3236 u64 64)⟩⟩,⟨⟨⟨Z146,Z3517,Z146,Z146⟩,⟨(R u87 Z968 87),(R (R Z4838 u27 27) u91 91),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1981,(R (R (R Z5666 u27 27) u91 91) u96 96),Z1981,Z1981⟩,⟨(R u49 Z2682 49),(R (R Z7301 u16 16) u40 40),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z289,Z3758,Z289,Z289⟩,⟨Z1140,(R Z5012 u96 96),Z1140,Z1140⟩,⟨Z2178,Z5830,Z2178,Z2178⟩,⟨Z2840,(R (R Z7534 u30 30) u94 94),Z2840,Z2840⟩⟩,⟨⟨(R u65 Z446 65),Z4078,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u124 Z1455 124),(R (R Z5149 u78 78) u96 96),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2321 109),(R (R Z6584 u30 30) u94 94),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u107 Z3037 107)⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R Z4484 u27 27) u91 91),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u43 Z1792 43),(R (R Z5362 u27 27) u91 91),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2517 113),(R (R Z7001 u30 30) u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3385,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z776,(R (R Z4512 u27 27) u91 91),Z776,Z776⟩,⟨Z1869,(R (R Z5453 u27 27) u91 91),Z1869,Z1869⟩,⟨(R u113 Z2554 113),(R Z7089 u40 40),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z182,Z3609,Z182,Z182⟩,⟨(R u88 Z1022 88),Z4881,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R Z2021 u40 40),(R (R Z5693 u27 27) u91 91),(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨Z2748,(R (R (R (R Z7364 u16 16) u30 30) u40 40) u94 94),Z2748,Z2748⟩⟩,⟨⟨(R u87 Z329 87),Z3817,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u88 (R u87 Z1237 87) 88),Z5056,(R u88 (R u87 Z1237 87) 88),(R u88 (R u87 Z1237 87) 88)⟩,⟨(R u107 Z2226 107),Z6074,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u88 Z2885 88),(R (R Z7698 u30 30) u94 94),(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨Z512,(R Z4188 u78 78),Z512,Z512⟩,⟨Z1582,(R Z5183 u78 78),Z1582,Z1582⟩,⟨(R u109 Z2357 109),(R Z6775 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u45 Z3121 45)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3436,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4676,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1887,Z5604,Z1887,Z1887⟩,⟨(R u113 Z2616 113),(R (R Z7173 u16 16) u74 74),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u1 Z205 1),Z3653,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R Z1064 u23 23),Z4932,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z2081,(R Z5715 u96 96),Z2081,Z2081⟩,⟨Z2780,(R (R Z7414 u30 30) u94 94),Z2780,Z2780⟩⟩,⟨⟨Z354,Z3861,Z354,Z354⟩,⟨Z1310,(R Z5087 u78 78),Z1310,Z1310⟩,⟨(R u43 Z2244 43),(R Z6266 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2964,(R (R Z7772 u30 30) u94 94),Z2964,Z2964⟩⟩,⟨⟨(R Z588 u16 16),Z4252,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z5250 u27 27) u91 91),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R (R Z2457 u16 16) u40 40),(R (R Z6849 u30 30) u94 94),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,(R Z3183 u30 30)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3489,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z929,(R (R Z4758 u78 78) u96 96),Z929,Z929⟩,⟨Z1953,(R (R (R Z5653 u27 27) u91 91) u96 96),Z1953,Z1953⟩,⟨(R u124 Z2662 124),(R (R (R Z7248 u30 30) u74 74) u94 94),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z258,Z3688,Z258,Z258⟩,⟨(R (R Z1116 u24 24) u30 30),(R (R Z4995 u27 27) u91 91),(R (R Z1116 u24 24) u30 30),(R (R Z1116 u24 24) u30 30)⟩,⟨Z2099,(R Z5772 u96 96),Z2099,Z2099⟩,⟨Z2816,(R Z7474 u40 40),Z2816,Z2816⟩⟩,⟨⟨Z392,(R (R Z3926 u27 27) u91 91),Z392,Z392⟩,⟨(R (R Z1359 u74 74) u94 94),(R (R (R (R Z5128 u27 27) u78 78) u91 91) u96 96),(R (R Z1359 u74 74) u94 94),(R (R Z1359 u74 74) u94 94)⟩,⟨(R u45 Z2300 45),(R (R Z6416 u30 30) u94 94),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z2989⟩,⟨⟨Z618,Z4464,Z618,Z618⟩,⟨Z1772,(R (R Z5315 u27 27) u91 91),Z1772,Z1772⟩,⟨(R u49 Z2505 49),(R (R (R Z6923 u16 16) u30 30) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R u128 Z3241 128)⟩⟩,⟨⟨⟨Z158,Z3525,Z158,Z158⟩,⟨Z989,(R (R Z4842 u27 27) u91 91),Z989,Z989⟩,⟨Z1985,(R (R (R Z5671 u27 27) u91 91) u96 96),Z1985,Z1985⟩,⟨(R u49 Z2693 49),(R Z7310 u16 16),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z296,Z3762,Z296,Z296⟩,⟨(R u88 (R u87 Z1177 87) 88),(R Z5016 u96 96),(R u88 (R u87 Z1177 87) 88),(R u88 (R u87 Z1177 87) 88)⟩,⟨(R Z2203 u74 74),Z5856,(R Z2203 u74 74),(R Z2203 u74 74)⟩,⟨(R (R (R Z2864 u24 24) u40 40) u64 64),(R Z7552 u40 40),(R (R (R Z2864 u24 24) u40 40) u64 64),(R (R (R Z2864 u24 24) u40 40) u64 64)⟩⟩,⟨⟨Z462,Z4104,Z462,Z462⟩,⟨Z1477,(R (R Z5153 u78 78) u96 96),Z1477,Z1477⟩,⟨(R u109 Z2325 109),(R (R Z6594 u30 30) u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u128 (R u124 Z3085 124) 128)⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R Z4491 u27 27) u91 91),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u107 Z1819 107),(R Z5380 u96 96),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2521 113),(R (R Z7005 u30 30) u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3394,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z821,Z4540,Z821,Z821⟩,⟨Z1875,Z5502,Z1875,Z1875⟩,⟨(R u113 Z2558 113),(R (R Z7128 u30 30) u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z186,Z3615,Z186,Z186⟩,⟨(R u88 Z1026 88),(R Z4912 u78 78),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z2038,(R (R Z5698 u27 27) u91 91),Z2038,Z2038⟩,⟨Z2757,(R (R (R Z7368 u16 16) u30 30) u94 94),Z2757,Z2757⟩⟩,⟨⟨(R u87 Z334 87),Z3827,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1254,(R Z5065 u78 78),Z1254,Z1254⟩,⟨(R u107 Z2230 107),(R (R Z6136 u30 30) u94 94),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u49 Z2902 49),(R (R Z7703 u30 30) u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4206 u27 27) u91 91),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u87 Z1613 87),(R Z5192 u78 78),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 Z2363 109),Z6786,(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u109 Z3141 109)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3452,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z894,Z4708,Z894,Z894⟩,⟨(R u45 Z1892 45),(R Z5609 u96 96),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2634,(R (R Z7184 u16 16) u74 74),Z2634,Z2634⟩⟩,⟨⟨(R u65 Z225 65),Z3661,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u87 Z1070 87),Z4946,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z2086,(R Z5753 u96 96),Z2086,Z2086⟩,⟨Z2784,(R (R Z7444 u30 30) u94 94),Z2784,Z2784⟩⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z3874,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨Z1317,(R Z5098 u78 78),Z1317,Z1317⟩,⟨(R u43 Z2251 43),Z6296,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R Z2970 u60 60),(R (R Z7778 u30 30) u94 94),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z597,(R (R Z4322 u27 27) u91 91),Z597,Z597⟩,⟨Z1731,(R (R Z5254 u27 27) u91 91),Z1731,Z1731⟩,⟨(R u128 Z2475 128),(R (R Z6853 u30 30) u94 94),(R u128 Z2475 128),(R u128 Z2475 128)⟩,Z3189⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3496,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z933,(R Z4774 u96 96),Z933,Z933⟩,⟨(R Z1967 u40 40),(R (R Z5657 u27 27) u91 91),(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨(R u124 Z2668 124),(R (R (R (R Z7259 u30 30) u40 40) u74 74) u94 94),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z267,Z3713,Z267,Z267⟩,⟨(R u88 Z1122 88),(R (R Z5000 u27 27) u91 91),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5777 u96 96),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u87 Z2822 87),Z7483,(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u88 Z396 88),(R (R Z4003 u27 27) u91 91),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1427,(R (R (R Z5132 u27 27) u78 78) u91 91),Z1427,Z1427⟩,⟨(R u45 Z2311 45),(R Z6546 u40 40),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z2997⟩,⟨⟨(R u45 Z628 45),(R (R Z4469 u27 27) u91 91),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1777,(R (R Z5352 u27 27) u91 91),Z1777,Z1777⟩,⟨(R u113 Z2509 113),Z6939,(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R u128 Z3292 128)⟩⟩,⟨⟨⟨Z162,Z3557,Z162,Z162⟩,⟨Z997,(R (R Z4847 u27 27) u91 91),Z997,Z997⟩,⟨Z1989,(R (R Z5678 u27 27) u91 91),Z1989,Z1989⟩,⟨(R u113 Z2712 113),(R Z7316 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z300,Z3767,Z300,Z300⟩,⟨(R u88 (R u87 Z1181 87) 88),Z5023,(R u88 (R u87 Z1181 87) 88),(R u88 (R u87 Z1181 87) 88)⟩,⟨(R u43 Z2210 43),Z5868,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u128 Z2871 128),(R (R Z7579 u30 30) u94 94),(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨Z469,Z4120,Z469,Z469⟩,⟨Z1492,(R Z5163 u78 78),Z1492,Z1492⟩,⟨Z2329,(R Z6658 u40 40),Z2329,Z2329⟩,(R u128 (R u124 Z3091 124) 128)⟩,⟨⟨(R Z748 u16 16),(R (R Z4495 u27 27) u91 91),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1837,(R (R Z5431 u27 27) u91 91),Z1837,Z1837⟩,⟨(R u49 Z2526 49),(R Z7022 u40 40),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3326⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3412,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z827 u78 78) u96 96),(R Z4558 u96 96),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨Z1879,(R (R Z5590 u27 27) u91 91),Z1879,Z1879⟩,⟨(R u49 Z2579 49),(R (R Z7140 u30 30) u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z190,Z3619,Z190,Z190⟩,⟨Z1031,(R Z4916 u78 78),Z1031,Z1031⟩,⟨Z2046,(R (R Z5704 u27 27) u91 91),Z2046,Z2046⟩,⟨Z2770,(R (R Z7384 u16 16) u40 40),Z2770,Z2770⟩⟩,⟨⟨Z341,Z3831,Z341,Z341⟩,⟨Z1290,(R Z5077 u78 78),Z1290,Z1290⟩,⟨(R u107 Z2235 107),(R (R (R Z6198 u30 30) u74 74) u94 94),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u113 Z2934 113),(R (R Z7736 u30 30) u94 94),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4214 u96 96),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R (R Z1646 u16 16) u24 24) u30 30),Z5214,(R (R (R Z1646 u16 16) u24 24) u30 30),(R (R (R Z1646 u16 16) u24 24) u30 30)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6801,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R u109 Z3150 109)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3458,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z907,(R Z4733 u78 78),Z907,Z907⟩,⟨(R u109 Z1918 109),(R Z5615 u96 96),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2647,(R Z7192 u74 74),Z2647,Z2647⟩⟩,⟨⟨(R u65 Z233 65),Z3671,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u87 Z1082 87),(R (R Z4979 u27 27) u91 91),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2090,(R Z5759 u96 96),Z2090,Z2090⟩,⟨Z2789,(R (R Z7453 u30 30) u94 94),Z2789,Z2789⟩⟩,⟨⟨Z383,Z3878,Z383,Z383⟩,⟨Z1327,(R Z5116 u78 78),Z1327,Z1327⟩,⟨(R u107 Z2272 107),(R Z6326 u40 40),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u124 Z2975 124),(R (R (R Z7783 u30 30) u40 40) u94 94),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z610,Z4364,Z610,Z610⟩,⟨Z1749,Z5266,Z1749,Z1749⟩,⟨(R u128 Z2481 128),(R Z6869 u40 40),(R u128 Z2481 128),(R u128 Z2481 128)⟩,Z3211⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3503,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z958 u23 23) u27 27),(R (R Z4826 u27 27) u91 91),(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨Z1973,(R (R Z5662 u27 27) u91 91),Z1973,Z1973⟩,⟨(R u124 Z2672 124),(R (R Z7280 u40 40) u74 74),(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨Z272,Z3733,Z272,Z272⟩,⟨Z1128,Z5004,Z1128,Z1128⟩,⟨Z2155,(R Z5784 u96 96),Z2155,Z2155⟩,⟨(R u87 Z2831 87),Z7526,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z401,(R (R Z4074 u27 27) u91 91),Z401,Z401⟩,⟨(R (R Z1436 u27 27) u60 60),(R (R (R Z5137 u27 27) u78 78) u91 91),(R (R Z1436 u27 27) u60 60),(R (R Z1436 u27 27) u60 60)⟩,⟨(R u109 Z2316 109),(R (R (R Z6577 u30 30) u40 40) u94 94),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R (R Z3021 u27 27) u60 60)⟩,⟨⟨(R u109 Z660 109),(R (R (R Z4473 u27 27) u91 91) u96 96),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1781,(R (R Z5357 u27 27) u91 91),Z1781,Z1781⟩,⟨(R u113 Z2513 113),(R (R Z6962 u30 30) u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R u128 (R u124 Z3301 124) 128)⟩⟩,⟨⟨⟨Z172,Z3581,Z172,Z172⟩,⟨Z1004,(R Z4859 u96 96),Z1004,Z1004⟩,⟨Z1993,(R (R Z5683 u27 27) u91 91),Z1993,Z1993⟩,⟨(R u113 Z2719 113),(R (R (R Z7353 u16 16) u30 30) u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z307,Z3774,Z307,Z307⟩,⟨(R u87 Z1189 87),Z5032,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u43 Z2216 43),Z5976,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u128 Z2877 128),(R (R (R Z7599 u30 30) u40 40) u94 94),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨Z475,(R (R (R Z4144 u27 27) u78 78) u91 91),Z475,Z475⟩,⟨(R Z1514 u94 94),(R Z5170 u78 78),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 Z2333 45),(R Z6742 u40 40),(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R u128 (R u124 Z3096 124) 128)⟩,⟨⟨Z753,(R (R Z4499 u27 27) u91 91),Z753,Z753⟩,⟨(R Z1859 u40 40),(R (R (R Z5444 u27 27) u91 91) u96 96),(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨(R u49 Z2530 49),(R (R (R Z7044 u30 30) u74 74) u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3351⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37146 ok37146)
