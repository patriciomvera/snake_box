import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s31669 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3547567) (lf 1153025970023153712) (lf 57349)) (node (lf 774711505958748292) (lf 864774699795087384) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 9224227824150620029082) (lf 14161412144) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956932425629850) (lf 1153051256509267982) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 110510650499207) (lf 3441023) (lf 1153049060707205182) (lf 110510650499207)) (node (lf 15772000427) (lf 123155906297886) (lf 15772000427) (lf 15772000427)) (node (lf 1153027620096901296) (lf 93467615510536) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 16577781927) (lf 104465013653546) (lf 16577781927) (lf 16577781927))) (node (node (lf 7600770206283894702214) (lf 622627) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16040468623) (lf 1080980470345105452) (lf 16040468623) (lf 16040468623)) (node (lf 59928820162573) (lf 8707502790911056789516) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129856913489) (lf 8781397866791225835556) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10330573011789929414664) (lf 837748700628860944) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4094058533) (lf 113262583201856) (lf 4094058533) (lf 4094058533)) (node (lf 119311307415701) (lf 7010609501709550452748) (lf 119311307415701) (lf 119311307415701)) (node (lf 3187075) (lf 1062950678270148646) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335443) (lf 3490127) (lf 140749837844530) (lf 1335443)) (node (lf 12282290311) (lf 7379454321087469649950) (lf 12282290311) (lf 12282290311)) (node (lf 12685107373) (lf 2097375) (lf 12685107373) (lf 12685107373)) (node (lf 12986944728738600517712) (lf 6493992585651732906004) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 7379454317793767399558) (lf 819744752580083736) (lf 1153052362060709992) (lf 7379454317793767399558)) (node (lf 59927477723179) (lf 954868685393625128) (lf 59927477723179) (lf 59927477723179)) (node (lf 1630279) (lf 7231862342004387381256) (lf 1630279) (lf 1630279)) (node (lf 1049465172316979368) (lf 17181311024) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 79724190736521) (lf 16107724912) (lf 79724190736521) (lf 79724190736521)) (node (lf 1071961176328683662) (lf 864791192469504054) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 113813078204559) (lf 107761535320076) (lf 113813078204559) (lf 113813078204559)) (node (lf 141303419363537) (lf 8560081973902582349860) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 2080595979) (lf 8855337954478412857360) (lf 2080595979) (lf 2080595979)) (node (lf 101717107957927) (lf 113263120072776) (lf 101717107957927) (lf 101717107957927)) (node (lf 974871) (lf 1153051256375050252) (lf 974871) (lf 974871)) (node (lf 3162383) (lf 6936768498711723900970) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13221568645) (lf 3309923) (lf 140750240546878) (lf 13221568645)) (node (lf 101716168335525) (lf 7084387480700872769566) (lf 101716168335525) (lf 101716168335525)) (node (lf 106115691405471) (lf 1044957720908464176) (lf 106115691405471) (lf 106115691405471)) (node (lf 1925349) (lf 1153024868632461332) (lf 1925349) (lf 1925349))) (node (node (lf 1155085) (lf 89620801896478) (lf 1155085) (lf 1155085)) (node (lf 130304007577771) (lf 954876381975134248) (lf 130304007577771) (lf 130304007577771)) (node (lf 128106595147973) (lf 6936768480020026228744) (lf 128106595147973) (lf 128106595147973)) (node (lf 1941613) (lf 15973417070) (lf 1941613) (lf 1941613))) (node (node (lf 10134659219) (lf 6198817656675055681552) (lf 10134659219) (lf 10134659219)) (node (lf 11879686313) (lf 105565599039546) (lf 11879686313) (lf 11879686313)) (node (lf 53331750412305) (lf 8781388846397831544844) (lf 53331750412305) (lf 53331750412305)) (node (lf 9445818464106941382832) (lf 8560136017098110894116) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 14832279693) (lf 131951059927056) (lf 14832279693) (lf 14832279693)) (node (lf 9076653868811560468630) (lf 16107044940) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288969) (lf 6125057700878335901710) (lf 6510288969) (lf 6510288969)) (node (lf 3490079) (lf 7674692304856976687146) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10134610055) (lf 3457393) (lf 1153029269363392572) (lf 10134610055)) (node (lf 128105521225897) (lf 8265042151815214858270) (lf 128105521225897) (lf 128105521225897)) (node (lf 175926223011888) (lf 7231754255613330292744) (lf 175926223011888) (lf 175926223011888)) (node (lf 15638241445) (lf 130852890460196) (lf 15638241445) (lf 15638241445))) (node (node (lf 43432789794827) (lf 116560716128314) (lf 43432789794827) (lf 43432789794827)) (node (lf 130304812884109) (lf 837764097147093036) (lf 130304812884109) (lf 130304812884109)) (node (lf 7969930299079227113608) (lf 1153024867827154952) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 69826438324303) (lf 127557308317776) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 2080579607) (lf 756683910691487760) (lf 2080579607) (lf 2080579607)) (node (lf 106114751733905) (lf 131953878499386) (lf 106114751733905) (lf 106114751733905)) (node (lf 132506252353743) (lf 7231916387398939181068) (lf 132506252353743) (lf 132506252353743)) (node (lf 138004951548090) (lf 1153049058962374692) (lf 138004951548090) (lf 138004951548090))) (node (node (lf 999903581552459926) (lf 6715389545532692463640) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 94902964506261946789871642) (lf 1004392885984198664) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1007691) (lf 6936768483318561112078) (lf 1007691) (lf 1007691)) (node (lf 3326251) (lf 846777896827060272) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1106053) (lf 3293509) (lf 1153029268558086192) (lf 1106053)) (node (lf 1026915284114751620) (lf 900803496814116888) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 4362575931) (lf 1728696) (lf 4362575931) (lf 4362575931)) (node (lf 761933) (lf 96766955749396) (lf 761933) (lf 761933))) (node (node (lf 84122371432581) (lf 734170311808974864) (lf 1153035866970128452) (lf 84122371432581)) (node (lf 15772115115) (lf 94569274638376) (lf 15772115115) (lf 15772115115)) (node (lf 1663171) (lf 103363220307976) (lf 1663171) (lf 1663171)) (node (lf 62129453998121) (lf 129753781469226) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 44531361898509) (lf 1080977167783411779) (lf 44531361898509) (lf 44531361898509)) (node (lf 12819193999) (lf 131952938975276) (lf 12819193999) (lf 12819193999)) (node (lf 100344827885064449117683724) (lf 6493920523659648335884) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 62129722695729) (lf 828755800930730020) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 101715094446217) (lf 102264245534736) (lf 101715094446217) (lf 101715094446217)) (node (lf 417829) (lf 14228652096) (lf 417829) (lf 417829)) (node (lf 972894631594852500) (lf 8707709956493916209164) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3350935) (lf 7674692302657953431590) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409359877) (lf 3490135) (lf 8707718984583891894322) (lf 1409359877)) (node (lf 1384489) (lf 8855193846986918133790) (lf 1384489) (lf 1384489)) (node (lf 35738356244535) (lf 950357388916310052) (lf 35738356244535) (lf 35738356244535)) (node (lf 1585320401457315920) (lf 828753600833699860) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 2885787659) (lf 10939990040) (lf 2885787659) (lf 2885787659)) (node (lf 59926672416805) (lf 864783495888109608) (lf 59926672416805) (lf 59926672416805)) (node (lf 13490512007) (lf 1153011673687425032) (lf 13490512007) (lf 13490512007)) (node (lf 7449976939) (lf 107764085456946) (lf 7449976939) (lf 7449976939))) (node (node (lf 114908697059465) (lf 1597566) (lf 114908697059465) (lf 114908697059465)) (node (lf 62125695672361) (lf 12214435894) (lf 62125695672361) (lf 62125695672361)) (node (lf 8781650092566125297806) (lf 130851279847436) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507057856721) (lf 828760198977306660) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1269907) (lf 1008885487811264528) (lf 1269907) (lf 1269907)) (node (lf 105015777091735) (lf 123158724870216) (lf 105015777091735) (lf 105015777091735)) (node (lf 1777863) (lf 91268994875406) (lf 1777863) (lf 1777863)) (node (lf 3457297) (lf 8707655929791062081578) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11074183301) (lf 3228009) (lf 1062977067757174888) (lf 11074183301)) (node (lf 97318121824393) (lf 8264979101420431556638) (lf 97318121824393) (lf 97318121824393)) (node (lf 12819325111) (lf 127558315606120) (lf 12819325111) (lf 12819325111)) (node (lf 1925351) (lf 1153051256911921172) (lf 1925351) (lf 1925351))) (node (node (lf 9887797105876965343236) (lf 92369916510248) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 103915460059277) (lf 1008922876038610984) (lf 103915460059277) (lf 103915460059277)) (node (lf 128106595147913) (lf 8707655911099364409352) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315497005) (lf 114361826410556) (lf 7315497005) (lf 7315497005))) (node (node (lf 7748434236364146507923) (lf 7379409277394614468624) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953460905) (lf 900822188511789114) (lf 12953460905) (lf 12953460905)) (node (lf 44535388905489) (lf 6936723446222775697420) (lf 44535388905489) (lf 44535388905489)) (node (lf 1126035163082014898) (lf 8707718976887310499876) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 120956615032972) (lf 6346391613663047041048) (lf 120956615032972) (lf 120956615032972)) (node (lf 106115288604825) (lf 123159127523406) (lf 106115288604825) (lf 106115288604825)) (node (lf 14564368585) (lf 7231862345302922264590) (lf 14564368585) (lf 14564368585)) (node (lf 3227941) (lf 8707718980185845383210) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13356032135) (lf 3449251) (lf 1153035866433257532) (lf 13356032135)) (node (lf 8560118009301034123428) (lf 927828389892030494) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 106115691389105) (lf 78074452492296) (lf 106115691389105) (lf 106115691389105)) (node (lf 1062977070777794724) (lf 97867675353126) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 87420906365063) (lf 13087752250) (lf 87420906365063) (lf 87420906365063)) (node (lf 8707709976289488486540) (lf 8265042159511796252716) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8560262142083443753096) (lf 8560226073697495678984) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 132507192090831) (lf 129757942218856) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10671562903) (lf 774698305845559312) (lf 10671562903) (lf 10671562903)) (node (lf 8855301943827363070096) (lf 7600959383852160712768) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 123709085524113) (lf 8781442889593360089100) (lf 123709085524113) (lf 123709085524113)) (node (lf 14093884496544902529118) (lf 1153014974235623462) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 303139) (lf 94568200896536) (lf 303139) (lf 303139)) (node (lf 105016045559987) (lf 1044957718224109576) (lf 105016045559987) (lf 105016045559987)) (node (lf 1810643) (lf 7231970431693979353102) (lf 1810643) (lf 1810643)) (node (lf 3359031) (lf 1062950678941237296) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1597573) (lf 3457353) (lf 1153035865627951152) (lf 1597573)) (node (lf 10847144904496058220550) (lf 8855364980474223640600) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 499771) (lf 14966816828) (lf 499771) (lf 499771)) (node (lf 794719) (lf 104463537258516) (lf 794719) (lf 794719))) (node (node (lf 92919001391241) (lf 9663963152) (lf 8707908152260916215888) (lf 92919001391241)) (node (lf 26941055131685) (lf 819747499614322728) (lf 26941055131685) (lf 26941055131685)) (node (lf 1459208065340948484) (lf 127552476479496) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 1621353597059530792) (lf 12349472816) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 26939175837705) (lf 1736739) (lf 26939175837705) (lf 26939175837705)) (node (lf 16040583335) (lf 8264979114614571089974) (lf 16040583335) (lf 16040583335)) (node (lf 61028331806735) (lf 90169349013516) (lf 61028331806735) (lf 61028331806735)) (node (lf 13577312605488510795824) (lf 8707628904894762926116) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 828746454143238280) (lf 8265006115321614434320) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 499733) (lf 131954281152576) (lf 499733) (lf 499733)) (node (lf 974937) (lf 1153025967607234572) (lf 974937) (lf 974937)) (node (lf 3211529) (lf 8707718977986822127654) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483134469) (lf 3375457) (lf 882808893406216252) (lf 2483134469)) (node (lf 26940786663433) (lf 7600833264370896437278) (lf 26940786663433) (lf 26940786663433)) (node (lf 69823350956087) (lf 140751649669156) (lf 69823350956087) (lf 69823350956087)) (node (lf 9445746397716005191888) (lf 1153014973027663892) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 11476770955) (lf 756694358199435294) (lf 11476770955) (lf 11476770955)) (node (lf 33538124849165) (lf 8265042157312772997160) (lf 33538124849165) (lf 33538124849165)) (node (lf 1646665) (lf 8707610875103090622472) (lf 1646665) (lf 1646665)) (node (lf 16846266603) (lf 130853829984306) (lf 16846266603) (lf 16846266603))) (node (node (lf 114910844559501) (lf 6862873421732043227152) (lf 114910844559501) (lf 114910844559501)) (node (lf 35737416572945) (lf 123157516910646) (lf 35737416572945) (lf 35737416572945)) (node (lf 44535523156041) (lf 6493992581253686394892) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507057660081) (lf 846777896021753892) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10671579275) (lf 8265069165716397735952) (lf 10671579275) (lf 10671579275)) (node (lf 105015642841255) (lf 1008919572671742028) (lf 105015642841255) (lf 105015642841255)) (node (lf 1728663) (lf 12349194254) (lf 1728663) (lf 1728663)) (node (lf 3424537) (lf 8707664936990316838954) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1105927) (lf 3195245) (lf 140753461772398) (lf 1105927)) (node (lf 128104447402121) (lf 7600923336363444011038) (lf 128104447402121) (lf 128104447402121)) (node (lf 864796144299327646) (lf 140752455172156) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1990891) (lf 97867541135396) (lf 1990891) (lf 1990891))) (node (node (lf 95117487743115) (lf 1080958476085649452) (lf 95117487743115) (lf 95117487743115)) (node (lf 97318390243469) (lf 1008898683964227624) (lf 97318390243469) (lf 97318390243469)) (node (lf 128107668906181) (lf 855785093397463048) (lf 128107668906181) (lf 128107668906181)) (node (lf 131957302051044) (lf 17181409340) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 10268876947) (lf 86871082516496) (lf 10268876947) (lf 10268876947)) (node (lf 16174817457) (lf 12482871354) (lf 16174817457) (lf 16174817457)) (node (lf 62128917192777) (lf 828755799320117260) (lf 62128917192777) (lf 62128917192777)) (node (lf 16577880247) (lf 8781532974780047196196) (lf 16577880247) (lf 16577880247))) (node (node (lf 120958896734348) (lf 7600770210677578252312) (lf 120958896734348) (lf 120958896734348)) (node (lf 101717040758936) (lf 15034122336) (lf 101717040758936) (lf 101717040758936)) (node (lf 14564270233) (lf 1153011674090078222) (lf 14564270233) (lf 14564270233)) (node (lf 3211559) (lf 8781695107665167712298) (lf 3211559) (lf 3211559)))) (node (node (node (lf 22541666230281) (lf 3391869) (lf 8781713131959281877052) (lf 22541666230281)) (node (lf 1400875) (lf 86869874933790) (lf 1400875) (lf 1400875)) (node (lf 141300197728441) (lf 6936615357632695353352) (lf 141300197728441) (lf 141300197728441)) (node (lf 7449927719) (lf 127554489745446) (lf 7449927719) (lf 7449927719))) (node (node (lf 13892722831) (lf 109964249628744) (lf 13892722831) (lf 13892722831)) (node (lf 12819243179) (lf 1008900880974053420) (lf 12819243179) (lf 12819243179)) (node (lf 7181295691) (lf 1153049057083326472) (lf 7181295691) (lf 7181295691)) (node (lf 16175194319) (lf 17181802604) (lf 16175194319) (lf 16175194319))) (node (node (lf 12282159251) (lf 6863008529720864587792) (lf 12282159251) (lf 12282159251)) (node (lf 133603213631667) (lf 109964048269376) (lf 133603213631667) (lf 133603213631667)) (node (lf 1008921229322158224) (lf 846777894411141132) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 115457101795695841518534718) (lf 7674638259462424887334) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1368227) (lf 7084387477402337886232) (lf 1368227) (lf 1368227)) (node (lf 138001394393267) (lf 14966489108) (lf 138001394393267) (lf 138001394393267)) (node (lf 2056415) (lf 1153024868229808142) (lf 2056415) (lf 2056415)) (node (lf 3391803) (lf 7674692308155511570480) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1597575) (lf 3539277) (lf 8781713125362212110384) (lf 1597575)) (node (lf 11342766215) (lf 131951596797976) (lf 11342766215) (lf 11342766215)) (node (lf 4362575917) (lf 15571083368) (lf 4362575917) (lf 4362575917)) (node (lf 1843423) (lf 129752305074196) (lf 1843423) (lf 1843423))) (node (node (lf 6198790635083801870468) (lf 89619862372368) (lf 1153051260938453072) (lf 6198790635083801870468)) (node (lf 33538124898341) (lf 837761898123837480) (lf 33538124898341) (lf 33538124898341)) (node (lf 1026937276696404162) (lf 6125057697579801018376) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 132506789159081) (lf 114361021104176) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 10035244958226898321416) (lf 14228414590) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 1071961176731369638) (lf 7600923349557583544374) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 100949364644900102929432590) (lf 97865930522636) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507192107185) (lf 6936768495413189017636) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 972878684850667656) (lf 900799095412162576) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 11437512784544503578646) (lf 1080973869248512072) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 679959) (lf 1153035863212032012) (lf 679959) (lf 679959)) (node (lf 3178765) (lf 8781695105466144456742) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630814725) (lf 3490145) (lf 140750106329148) (lf 4630814725)) (node (lf 57727649128485) (lf 6863008537417445982238) (lf 57727649128485) (lf 57727649128485)) (node (lf 69823216705567) (lf 122607895887910) (lf 69823216705567) (lf 69823216705567)) (node (lf 1153045214564909264) (lf 828760197903564820) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 13624270987) (lf 116559172583454) (lf 13624270987) (lf 13624270987)) (node (lf 90673421238059478307602444) (lf 1008898681950797864) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 57729796874249) (lf 828755799051681800) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040943787) (lf 13154844740) (lf 16040943787) (lf 16040943787))) (node (node (lf 7674638247921714299016) (lf 7600743184681767469072) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 11216124835161333661736) (lf 864793388137316410) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 53331750412361) (lf 7231862344203410636812) (lf 53331750412361) (lf 53331750412361)) (node (lf 141303419117745) (lf 1062950678135930916) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10403094669) (lf 14228258832) (lf 10403094669) (lf 10403094669)) (node (lf 9076653869361651925158) (lf 1736780) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1630359) (lf 127552879132686) (lf 1630359) (lf 1630359)) (node (lf 3359007) (lf 1044936280029069354) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9597689991) (lf 3244399) (lf 1153025970828460092) (lf 9597689991)) (node (lf 101716168319113) (lf 105563719991326) (lf 101716168319113) (lf 101716168319113)) (node (lf 1441187619047702576) (lf 6124949611188743929864) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1990819) (lf 107763145932836) (lf 1990819) (lf 1990819))) (node (node (lf 11610988677) (lf 13087637548) (lf 11610988677) (lf 11610988677)) (node (lf 130304007577741) (lf 100067101294636) (lf 130304007577741) (lf 130304007577741)) (node (lf 119311039013001) (lf 7231970428395444469768) (lf 119311039013001) (lf 119311039013001)) (node (lf 130307833233580) (lf 17181425726) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 117108257235077) (lf 7600815242275805528080) (lf 117108257235077) (lf 117108257235077)) (node (lf 132503030833321) (lf 927843786276061242) (lf 132503030833321) (lf 132503030833321)) (node (lf 101553901283135817486237712) (lf 1153014972490792972) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1007675) (lf 8781587017975575740452) (lf 1007675) (lf 1007675))) (node (node (lf 10551960982613777399822) (lf 7084306412609045069848) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 34638710399027) (lf 131956428636256) (lf 34638710399027) (lf 34638710399027)) (node (lf 761883) (lf 6936741461720796839950) (lf 761883) (lf 761883)) (node (lf 3162411) (lf 828760199782613040) (lf 3162411) (lf 3162411)))) (node (node (node (lf 79791760533807327459983364) (lf 3539325) (lf 8707800055974254477374) (lf 79791760533807327459983364)) (node (lf 90068884532266470469812234) (lf 927828393113272350) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 9445602264933595545776) (lf 6936642379230459625480) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15638257831) (lf 96768432144426) (lf 15638257831) (lf 15638257831))) (node (node (lf 10671480967) (lf 13422362691) (lf 10671480967) (lf 10671480967)) (node (lf 11879637135) (lf 8265069181109560524844) (lf 11879637135) (lf 11879637135)) (node (lf 44535388921925) (lf 6051171644292049518604) (lf 44535388921925) (lf 44535388921925)) (node (lf 1974385) (lf 6936723459416915230756) (lf 1974385) (lf 1974385))) (node (node (lf 1253401) (lf 8264961079325340647440) (lf 1253401) (lf 1253401)) (node (lf 1089973376620322978) (lf 12885524544) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1745107) (lf 1044936278015803404) (lf 1745107) (lf 1745107)) (node (lf 17248813248) (lf 828760199111524390) (lf 17248813248) (lf 17248813248))) (node (node (lf 3020234789) (lf 864774696439644184) (lf 3020234789) (lf 3020234789)) (node (lf 138001528610987) (lf 14161313828) (lf 138001528610987) (lf 138001528610987)) (node (lf 1728667) (lf 1153035863346249742) (lf 1728667) (lf 1728667)) (node (lf 3408193) (lf 1153024870511509552) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 90117) (lf 3178821) (lf 7674728336952530599984) (lf 90117)) (node (lf 1026915284316102818) (lf 954873082366459928) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 9224227824150619963546) (lf 14966718512) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1810525) (lf 90169885884436) (lf 1810525) (lf 1810525))) (node (node (lf 92919001325703) (lf 3473791) (lf 8781713133058793504830) (lf 92919001325703)) (node (lf 102815948431499) (lf 1008893186406088734) (lf 102815948431499) (lf 102815948431499)) (node (lf 565315) (lf 96766150443016) (lf 565315) (lf 565315)) (node (lf 15503777959) (lf 107763548586026) (lf 15503777959) (lf 15503777959))) (node (node (lf 1187857) (lf 622659) (lf 1187857) (lf 1187857)) (node (lf 12819194023) (lf 14228488236) (lf 12819194023) (lf 12819194023)) (node (lf 51132458639373) (lf 1152999579327774732) (lf 51132458639373) (lf 51132458639373)) (node (lf 62129856913457) (lf 1153012775078117412) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1261056275853262856) (lf 7600896307069098344464) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 4094058517) (lf 927847084810944576) (lf 4094058517) (lf 4094058517)) (node (lf 990910679573217476) (lf 7231970430594467725324) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 3195139) (lf 140749837746214) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597587) (lf 3539279) (lf 7010609522600271380530) (lf 1597587)) (node (lf 15503646887) (lf 756691603917439006) (lf 15503646887) (lf 15503646887)) (node (lf 12953559213) (lf 1004393987374891044) (lf 12953559213) (lf 12953559213)) (node (lf 12986944728738600517712) (lf 828752501322055700) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 7379454317793767399556) (lf 837759151089598488) (lf 1153052362329145452) (lf 7379454317793767399556)) (node (lf 59926403964941) (lf 8265006128515753967656) (lf 59926403964941) (lf 59926403964941)) (node (lf 5302198343) (lf 8560027915313891016712) (lf 5302198343) (lf 5302198343)) (node (lf 1080992019110232232) (lf 12349489202) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 97316511015053) (lf 1032227) (lf 97316511015053) (lf 97316511015053)) (node (lf 1450033) (lf 8265042165009354391606) (lf 1450033) (lf 1450033)) (node (lf 131405532684431) (lf 114358605185036) (lf 131405532684431) (lf 131405532684431)) (node (lf 141303419363505) (lf 8707655926492527198244) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 3959676955) (lf 109960827043856) (lf 3959676955) (lf 3959676955)) (node (lf 101717107957911) (lf 927851482857455688) (lf 101717107957911) (lf 101717107957911)) (node (lf 103367511432038938879508502) (lf 1153052355886694412) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 3211535) (lf 7010555475006696325162) (lf 3211535) (lf 3211535)))) (node (node (node (lf 10000375941) (lf 3342691) (lf 1062957276547874884) (lf 10000375941)) (node (lf 92919941079177) (lf 7379535385880762466334) (lf 92919941079177) (lf 92919941079177)) (node (lf 12953575607) (lf 1071972721602969648) (lf 12953575607) (lf 12953575607)) (node (lf 1990885) (lf 1153025968144105492) (lf 1990885) (lf 1990885))) (node (node (lf 42332338626571) (lf 837761900606865448) (lf 42332338626571) (lf 42332338626571)) (node (lf 103915460059301) (lf 8855364989270316662824) (lf 103915460059301) (lf 103915460059301)) (node (lf 110514274869385) (lf 7010555456314998652936) (lf 110514274869385) (lf 110514274869385)) (node (lf 7584194637) (lf 2097336) (lf 7584194637) (lf 7584194637))) (node (node (lf 10403094675) (lf 6346391609265000529936) (lf 10403094675) (lf 10403094675)) (node (lf 12953460909) (lf 864793391492759610) (lf 12953460909) (lf 12953460909)) (node (lf 62127843434513) (lf 1153011673955860492) (lf 62127843434513) (lf 62127843434513)) (node (lf 9445818463007429755056) (lf 8707709969688055742500) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 14832607381) (lf 1080943083862753296) (lf 14832607381) (lf 14832607381)) (node (lf 106115288719529) (lf 1032268) (lf 106115288719529) (lf 106115288719529)) (node (lf 6510288921) (lf 6272631653468280750094) (lf 6510288921) (lf 6510288921)) (node (lf 3522847) (lf 8560136020396645777450) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11208351879) (lf 3482023) (lf 8560226102284798001212) (lf 11208351879)) (node (lf 128104984289417) (lf 8855337962174994251806) (lf 128104984289417) (lf 128104984289417)) (node (lf 106115691421881) (lf 8559919828922833928200) (lf 106115691421881) (lf 106115691421881)) (node (lf 15906676933) (lf 17181212708) (lf 15906676933) (lf 15906676933))) (node (node (lf 9961593089371192508422) (lf 12482723875) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 6936768500368374268044) (lf 105564659515436) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8560226109437932765320) (lf 8707718961494147710984) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 69826438291535) (lf 129756331606096) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 3691192343) (lf 6715389541134645952528) (lf 3691192343) (lf 3691192343)) (node (lf 132504104607913) (lf 1080966173606936634) (lf 132504104607913) (lf 132504104607913)) (node (lf 123709085573265) (lf 7674638245168773726220) (lf 123709085573265) (lf 123709085573265)) (node (lf 892989) (lf 1153051257985663012) (lf 892989) (lf 892989))) (node (node (lf 999903581552459918) (lf 6862963498122637312024) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 94905178124558541550665770) (lf 1004393985495842824) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 614427) (lf 1153018271159943182) (lf 614427) (lf 614427)) (node (lf 3391789) (lf 855785096081817648) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1138821) (lf 3342661) (lf 8560226095687728234544) (lf 1138821)) (node (lf 1368103) (lf 1008889885857775640) (lf 1368103) (lf 1368103)) (node (lf 35738222026797) (lf 1827000) (lf 35738222026797) (lf 35738222026797)) (node (lf 15101305045) (lf 97866467393556) (lf 15101305045) (lf 15101305045))) (node (node (lf 92918464454789) (lf 734173610343907344) (lf 1153049061109858372) (lf 92918464454789)) (node (lf 15771984011) (lf 7084369471799921393704) (lf 15771984011) (lf 15771984011)) (node (lf 1613893) (lf 104462731952136) (lf 1613893) (lf 1613893)) (node (lf 1621357445551800392) (lf 130853293113386) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 26939175854089) (lf 13825064995) (lf 26939175854089) (lf 26939175854089)) (node (lf 16040583339) (lf 1080958477025542188) (lf 16040583339) (lf 16040583339)) (node (lf 100344827939109294114947084) (lf 828743704692031500) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129722499121) (lf 6936741473815424745508) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 119307280490633) (lf 7379562399781945344016) (lf 119307280490633) (lf 119307280490633)) (node (lf 417813) (lf 116561118478400) (lf 417813) (lf 417813)) (node (lf 990909030104334484) (lf 8781496932788888633356) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3514795) (lf 8560136018197622521894) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483101701) (lf 3359067) (lf 1153025970157371442) (lf 2483101701)) (node (lf 26940786663461) (lf 92369580261406) (lf 26940786663461) (lf 26940786663461)) (node (lf 35738356244511) (lf 1004400584444756004) (lf 35738356244511) (lf 35738356244511)) (node (lf 123709890961617) (lf 6494019607249497178132) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 2885804043) (lf 10201096216) (lf 2885804043) (lf 2885804043)) (node (lf 33538393350157) (lf 900812289551695912) (lf 33538393350157) (lf 33538393350157)) (node (lf 15503843527) (lf 6494001586253917896712) (lf 15503843527) (lf 15503843527)) (node (lf 7315742763) (lf 114361155321906) (lf 7315742763) (lf 7315742763))) (node (node (lf 114910844559503) (lf 5829855753602429288464) (lf 114910844559503) (lf 114910844559503)) (node (lf 35737416605713) (lf 113261912113206) (lf 35737416605713) (lf 35737416605713)) (node (lf 8781650092566125265038) (lf 17181016076) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507057856689) (lf 6936777502612443775012) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1269899) (lf 1080943082922934288) (lf 1269899) (lf 1269899)) (node (lf 135802505339063) (lf 1008916276150272072) (lf 135802505339063) (lf 135802505339063)) (node (lf 2023641) (lf 93468018163726) (lf 2023641) (lf 2023641)) (node (lf 3490065) (lf 1153018273038991402) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13221666949) (lf 3309929) (lf 140753059119208) (lf 13221666949)) (node (lf 128104984289447) (lf 102265185058846) (lf 128104984289447) (lf 128104984289447)) (node (lf 105015911309471) (lf 129757338861676) (lf 105015911309471) (lf 105015911309471)) (node (lf 1990887) (lf 91270471270436) (lf 1990887) (lf 1990887))) (node (node (lf 9887797121270329483274) (lf 819749701120606252) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 130304812884139) (lf 1080980470076669992) (lf 130304812884139) (lf 130304812884139)) (node (lf 119311039013061) (lf 1153018270757289992) (lf 119311039013061) (lf 119311039013061)) (node (lf 13429734148749316948012) (lf 127555966140476) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 1220629) (lf 711647911062257680) (lf 1220629) (lf 1220629)) (node (lf 11879653521) (lf 927843783054819386) (lf 11879653521) (lf 11879653521)) (node (lf 62128917192781) (lf 8560036924712169029644) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023543) (lf 1153025969217847332) (lf 2023543) (lf 2023543))) (node (node (lf 120958896783508) (lf 7084261376612771282968) (lf 120958896783508) (lf 120958896783508)) (node (lf 864792845495894168) (lf 1008919574685155406) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 14564368537) (lf 8560027918612425900046) (lf 14564368537) (lf 14564368537)) (node (lf 3309861) (lf 1153025969620500522) (lf 3309861) (lf 3309861)))) (node (node (node (lf 7305658333200028598407) (lf 3187075) (lf 8707908141265799938108) (lf 7305658333200028598407)) (node (lf 8560081976655523119240) (lf 1008893184392658974) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 141300197744825) (lf 6051171642093026263048) (lf 141300197744825) (lf 141300197744825)) (node (lf 1892455) (lf 12349390886) (lf 1892455) (lf 1892455))) (node (node (lf 9731956871) (lf 105564055633984) (lf 9731956871) (lf 9731956871)) (node (lf 8707709974640019669132) (lf 8855337969871575646252) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5302231115) (lf 1153035862943596552) (lf 5302231115) (lf 5302231115)) (node (lf 16175194347) (lf 130857453863016) (lf 16175194347) (lf 16175194347))) (node (node (lf 10268893319) (lf 8855211853688846254096) (lf 10268893319) (lf 10268893319)) (node (lf 1466419) (lf 954873085050814528) (lf 1466419) (lf 1466419)) (node (lf 132505178546321) (lf 1153018271025725452) (lf 132505178546321) (lf 132505178546321)) (node (lf 14093884496544902398014) (lf 828759099599880230) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 319523) (lf 7084369463003828371480) (lf 319523) (lf 319523)) (node (lf 105016045559979) (lf 140752454746120) (lf 105016045559979) (lf 105016045559979)) (node (lf 1810635) (lf 7674692289463813898254) (lf 1810635) (lf 1810635)) (node (lf 3424567) (lf 140749837828144) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1138823) (lf 3375437) (lf 8707908134668730171440) (lf 1138823)) (node (lf 88859811120682653817520134) (lf 113259898847256) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4094124077) (lf 14161674320) (lf 4094124077) (lf 4094124077)) (node (lf 778319) (lf 107762072190996) (lf 778319) (lf 778319))) (node (node (lf 110511187435657) (lf 10939924496) (lf 8781695128555888640080) (lf 110511187435657)) (node (lf 33538393350187) (lf 7084387486198430908456) (lf 33538393350187) (lf 33538393350187)) (node (lf 125908377215173) (lf 129751499767816) (lf 125908377215173) (lf 125908377215173)) (node (lf 132506789404873) (lf 103365904662576) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 44531361882121) (lf 1736867) (lf 44531361882121) (lf 44531361882121)) (node (lf 16040386703) (lf 102266795671606) (lf 16040386703) (lf 16040386703)) (node (lf 100949364644900102929465414) (lf 91268860657676) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507192107241) (lf 1153014974101405732) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 972861642219094152) (lf 8855301925681393827856) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 303125) (lf 12885934144) (lf 303125) (lf 303125)) (node (lf 729111) (lf 8707745985290935238668) (lf 729111) (lf 729111)) (node (lf 3227913) (lf 1153025969352065062) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630618117) (lf 3408225) (lf 1044938479991849020) (lf 4630618117)) (node (lf 57727649128487) (lf 8855211861385427648542) (lf 57727649128487) (lf 57727649128487)) (node (lf 69823350956063) (lf 140752454975524) (lf 69823350956063) (lf 69823350956063)) (node (lf 1013431976714764496) (lf 828759098391920660) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 13624254603) (lf 819744752982736926) (lf 13624254603) (lf 13624254603)) (node (lf 59927477723173) (lf 109962437656616) (lf 59927477723173) (lf 59927477723173)) (node (lf 57729796874309) (lf 8781397851398063046664) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906726091) (lf 17181327410) (lf 15906726091) (lf 15906726091))) (node (node (lf 114910844559497) (lf 7084234350616960499728) (lf 114910844559497) (lf 114910844559497)) (node (lf 62126769446953) (lf 1008906380545622070) (lf 62126769446953) (lf 62126769446953)) (node (lf 53331750412365) (lf 828752500785184780) (lf 53331750412365) (lf 53331750412365)) (node (lf 141303419314385) (lf 855785095276511268) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 12550660251) (lf 8855364976076177129488) (lf 12550660251) (lf 12550660251)) (node (lf 105015642841239) (lf 1080977167783411788) (lf 105015642841239) (lf 105015642841239)) (node (lf 1827015) (lf 103363622961166) (lf 1827015) (lf 1827015)) (node (lf 3473689) (lf 1153019372550635562) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1006706695) (lf 3309933) (lf 7231979464182001549372) (lf 1006706695)) (node (lf 101716705222821) (lf 954868684722536478) (lf 101716705222821) (lf 101716705222821)) (node (lf 1581121) (lf 140753327775852) (lf 1581121) (lf 1581121)) (node (lf 1925315) (lf 12349374500) (lf 1925315) (lf 1925315))) (node (node (lf 11610988683) (lf 11543085091) (lf 11610988683) (lf 11610988683)) (node (lf 130304007577765) (lf 131952670539816) (lf 130304007577765) (lf 130304007577765)) (node (lf 119310502109321) (lf 1062950676256882696) (lf 119310502109321) (lf 119310502109321)) (node (lf 1080994218402152620) (lf 107764890763326) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 14295408787) (lf 711647914417700880) (lf 14295408787) (lf 14295408787)) (node (lf 16174686353) (lf 102263037722682) (lf 16174686353) (lf 16174686353)) (node (lf 53331750363153) (lf 6936741460621285212172) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577781943) (lf 1153029267752779812) (lf 16577781943) (lf 16577781943))) (node (node (lf 1302559) (lf 86871619387416) (lf 1302559) (lf 1302559)) (node (lf 864792845495894168) (lf 123159530422368) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1008925627771322520) (lf 6936723447322287325198) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3227943) (lf 1153049059365027882) (lf 3227943) (lf 3227943)))) (node (node (node (lf 40133852274697) (lf 3416479) (lf 1153051259596275772) (lf 40133852274697)) (node (lf 10994520700901422022666) (lf 8265069173412979130398) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 141300197728433) (lf 8559928836122088685576) (lf 141300197728433) (lf 141300197728433)) (node (lf 16040927463) (lf 129753513033766) (lf 16040927463) (lf 16040927463))) (node (node (lf 10671480971) (lf 927851487487967304) (lf 10671480971) (lf 10671480971)) (node (lf 11879669903) (lf 1080958476085723180) (lf 11879669903) (lf 11879669903)) (node (lf 15772278987) (lf 1153051256106614792) (lf 15772278987) (lf 15772278987)) (node (lf 16040943823) (lf 17181818990) (lf 16040943823) (lf 16040943823))) (node (node (lf 10671546503) (lf 7084369458605781860368) (lf 10671546503) (lf 10671546503)) (node (lf 133602945163411) (lf 927847081589702720) (lf 133602945163411) (lf 133602945163411)) (node (lf 1080978823360086160) (lf 855785093665898508) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 141303419248833) (lf 8560081975002093977638) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 1400995) (lf 102264782405656) (lf 1400995) (lf 1400995)) (node (lf 138001394393259) (lf 950349691261059092) (lf 138001394393259) (lf 138001394393259)) (node (lf 1826971) (lf 8707718964792682594318) (lf 1826971) (lf 1826971)) (node (lf 3506491) (lf 8560136023695180660784) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1204363) (lf 3359055) (lf 1153051258790969392) (lf 1204363)) (node (lf 15503532199) (lf 10201579544) (lf 15503532199) (lf 15503532199)) (node (lf 499757) (lf 15839420524) (lf 499757) (lf 499757)) (node (lf 1827023) (lf 130851816718356) (lf 1827023) (lf 1827023))) (node (node (lf 7379382255801213173892) (lf 734173610880778264) (lf 1153052360450097232) (lf 7379382255801213173892)) (node (lf 24741897609229) (lf 7379562412976084877352) (lf 24741897609229) (lf 24741897609229)) (node (lf 954873085387358340) (lf 6272631650169745866760) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1080992019110461640) (lf 127555160834096) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 10035389073414974177288) (lf 15033720928) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1071953479747289230) (lf 954868686333149238) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 100949364644899552838074382) (lf 12349177868) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 141303419363561) (lf 7010555471708161441828) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 972878684850651272) (lf 7600959357463881646096) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 11437512780695877238806) (lf 13422395464) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 778263) (lf 8707908114877520871436) (lf 778263) (lf 778263)) (node (lf 3195149) (lf 1153051258119880742) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9463472261) (lf 3514795) (lf 882809992917844030) (lf 9463472261)) (node (lf 57727112224777) (lf 7084369466302363254814) (lf 57727112224777) (lf 57727112224777)) (node (lf 69823216672799) (lf 1044957720237375526) (lf 69823216672799) (lf 69823216672799)) (node (lf 876647) (lf 846777894948012052) (lf 876647) (lf 876647))) (node (node (lf 11476885643) (lf 1080953531370700830) (lf 11476885643) (lf 11476885643)) (node (lf 97318390292645) (lf 1080956277062467624) (lf 97318390292645) (lf 97318390292645)) (node (lf 99135164195684672269221896) (lf 6936741458422261956616) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16846250155) (lf 13960151120) (lf 16846250155) (lf 16846250155))) (node (node (lf 936845489248256140) (lf 954846693550129168) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 11216124826914660876304) (lf 7600923351756606799930) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 62127843434569) (lf 7674584201973245181964) (lf 62127843434569) (lf 62127843434569)) (node (lf 9445818464107210014896) (lf 140749837729828) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 12684845205) (lf 8855446040869469945872) (lf 12684845205) (lf 12684845205)) (node (lf 9076653869361651925142) (lf 1080987063388209228) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2023575) (lf 129751902421006) (lf 2023575) (lf 2023575)) (node (lf 3408159) (lf 1062950678538584106) (lf 3408159) (lf 3408159)))) (node (node (node (lf 10134560903) (lf 3342703) (lf 7674728343549600366652) (lf 10134560903)) (node (lf 128105521160357) (lf 864777998329970718) (lf 128105521160357) (lf 128105521160357)) (node (lf 175926223028284) (lf 6493884492663606050824) (lf 175926223028284) (lf 175926223028284)) (node (lf 8929278100447367282850) (lf 114360215797796) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 774698310208405636) (lf 837769597188259894) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 103915460010125) (lf 7600896322462261133356) (lf 103915460010125) (lf 103915460010125)) (node (lf 128107132035209) (lf 7674692286165279014920) (lf 128107132035209) (lf 128107132035209)) (node (lf 131957302001836) (lf 114362363281476) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 14295408773) (lf 954855489643282448) (lf 14295408773) (lf 14295408773)) (node (lf 106114751766673) (lf 14228602938) (lf 106114751766673) (lf 106114751766673)) (node (lf 123709085573321) (lf 828759097855049740) (lf 123709085573321) (lf 123709085573321)) (node (lf 8523833403) (lf 1153035864822644772) (lf 8523833403) (lf 8523833403))) (node (node (lf 10551960982613777367054) (lf 954855490180153368) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 34638710399019) (lf 15033417824) (lf 34638710399019) (lf 34638710399019)) (node (lf 680011) (lf 8560054940210190172174) (lf 680011) (lf 680011)) (node (lf 3195179) (lf 6936777509209513541680) (lf 3195179) (lf 3195179)))) (node (node (node (lf 79791760605864921497911300) (lf 3359103) (lf 1153035866567475262) (lf 79791760605864921497911300)) (node (lf 10994736881380117200906) (lf 1008922875367522334) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1153027620231151800) (lf 1153002877594271752) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16577847527) (lf 97867943788586) (lf 16577847527) (lf 16577847527))) (node (node (lf 113810124955783) (lf 13423370312) (lf 113810124955783) (lf 113810124955783)) (node (lf 16040468647) (lf 8855364991469339918380) (lf 16040468647) (lf 16040468647)) (node (lf 42336231399437) (lf 828740406157099020) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856946281) (lf 7674593222366639472676) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1261021641035644936) (lf 100065222246416) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1089971177395601554) (lf 105561572606016) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1728707) (lf 1062950676525318156) (lf 1728707) (lf 1728707)) (node (lf 141303352131776) (lf 846777896155971622) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 10773096719422698307588) (lf 954868684319883288) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 138001260109995) (lf 14966620196) (lf 138001260109995) (lf 138001260109995)) (node (lf 2056395) (lf 8707908115977032499214) (lf 2056395) (lf 2056395)) (node (lf 3440961) (lf 8560145030894435418160) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 90119) (lf 3195205) (lf 8560172052492199690288) (lf 90119)) (node (lf 8412490009117514285188) (lf 8265042148516679974936) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 9224218816401005428890) (lf 14161428530) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6510321741) (lf 91269397528596) (lf 6510321741) (lf 6510321741))) (node (node (lf 110511187370119) (lf 3506559) (lf 1153051259730493502) (lf 110511187370119)) (node (lf 129205167038635) (lf 131951999451166) (lf 129205167038635) (lf 129205167038635)) (node (lf 1614019) (lf 97865662087176) (lf 1614019) (lf 1614019)) (node (lf 9076870068535266164902) (lf 114360618450986) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9346855575561) (lf 1597516) (lf 9346855575561) (lf 9346855575561)) (node (lf 11476983951) (lf 8855446056262632734764) (lf 11476983951) (lf 11476983951)) (node (lf 59928551661581) (lf 81373255860236) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129856716849) (lf 6494019616045590200356) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1261056275853246472) (lf 8264979093723850162192) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 499763) (lf 1008922877649223744) (lf 499763) (lf 499763)) (node (lf 8117540287063797563540) (lf 7674692288364302270476) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 3252619) (lf 7010609516003201613862) (lf 3252619) (lf 3252619)))) (node (node (node (lf 7158066364012550996100) (lf 3244369) (lf 8707709977384637136946) (lf 7158066364012550996100)) (node (lf 15503515783) (lf 954855490582806558) (lf 15503515783) (lf 15503515783)) (node (lf 105565801365676) (lf 950356289404665892) (lf 105565801365676) (lf 105565801365676)) (node (lf 1585320401457348696) (lf 8707601874500905631764) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 1138699) (lf 864780748853870616) (lf 1138699) (lf 1138699)) (node (lf 33538393350181) (lf 8855301938875533361192) (lf 33538393350181) (lf 33538393350181)) (node (lf 13893181639) (lf 8707601867903835865096) (lf 13893181639) (lf 13893181639)) (node (lf 1080992018976014504) (lf 103366038880306) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 114908697059469) (lf 1335422) (lf 114908697059469) (lf 114908697059469)) (node (lf 35737416605737) (lf 109963377180726) (lf 35737416605737) (lf 35737416605737)) (node (lf 8781650092566125297862) (lf 127552744914956) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507191877809) (lf 8781442902787499622436) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3959644171) (lf 900799098767605776) (lf 3959644171) (lf 3959644171)) (node (lf 135802102669491) (lf 14228717640) (lf 135802102669491) (lf 135802102669491)) (node (lf 1777875) (lf 81373390077966) (lf 1777875) (lf 1777875)) (node (lf 3293455) (lf 7674638261661448142890) (lf 3293455) (lf 3293455)))) (node (node (node (lf 11074117765) (lf 3178857) (lf 140750643200068) (lf 11074117765)) (node (lf 128104447402149) (lf 837756397210255390) (lf 128104447402149) (lf 128104447402149)) (node (lf 106115691372703) (lf 140752455073840) (lf 106115691372703) (lf 106115691372703)) (node (lf 1876163) (lf 1153029266679037972) (lf 1876163) (lf 1876163))) (node (node (lf 42334217707533) (lf 864783498371137576) (lf 42334217707533) (lf 42334217707533)) (node (lf 95119232770189) (lf 113260972589096) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107132035271) (lf 7231916385199915925512) (lf 128107132035271) (lf 128107132035271)) (node (lf 7584194605) (lf 104466221613116) (lf 7584194605) (lf 7584194605))) (node (node (lf 12013707411) (lf 6862900443329807499280) (lf 12013707411) (lf 12013707411)) (node (lf 11879686289) (lf 8265042167208377647162) (lf 11879686289) (lf 11879686289)) (node (lf 53331750395977) (lf 6494001588452941152268) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577880243) (lf 8781496945983028166692) (lf 16577880243) (lf 16577880243))) (node (node (lf 14832607373) (lf 9664708624) (lf 14832607373) (lf 14832607373)) (node (lf 106115288719513) (lf 14228766798) (lf 106115288719513) (lf 106115288719513)) (node (lf 5973286937) (lf 828752500919402510) (lf 5973286937) (lf 5973286937)) (node (lf 3178789) (lf 8707709972986590625834) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13355835527) (lf 3506545) (lf 8707800054874742849596) (lf 13355835527)) (node (lf 128105521160329) (lf 109961766567966) (lf 128105521160329) (lf 128105521160329)) (node (lf 106115691421873) (lf 8707493781512778776584) (lf 106115691421873) (lf 106115691421873)) (node (lf 15906676901) (lf 93469628776486) (lf 15906676901) (lf 15906676901))) (node (node (lf 87420906365067) (lf 12483584058) (lf 87420906365067) (lf 87420906365067)) (node (lf 8707709976289488486564) (lf 900814488574951468) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8560262138234951729288) (lf 1153025967338799112) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 13503584177088541573222) (lf 130855843250256) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 3691241495) (lf 6862963493724590800912) (lf 3691241495) (lf 3691241495)) (node (lf 132503030800529) (lf 12483280954) (lf 132503030800529) (lf 132503030800529)) (node (lf 132505178595473) (lf 8560081960708442816524) (lf 132505178595473) (lf 132505178595473)) (node (lf 1711434935858593852) (lf 1153052357497307172) (lf 1711434935858593852) (lf 1711434935858593852))) (node (node (lf 999903581552427150) (lf 7379472332187444281368) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 94905178124558541550665754) (lf 950356287525617672) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1007643) (lf 1062950676659535886) (lf 1007643) (lf 1007643)) (node (lf 3178801) (lf 936849889374634032) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1204357) (lf 3375433) (lf 8707800048277673082928) (lf 1204357)) (node (lf 10846928731713944436742) (lf 1080947480969445400) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 4362575931) (lf 12617146428) (lf 4362575931) (lf 4362575931)) (node (lf 1843421) (lf 12349243412) (lf 1843421) (lf 1843421))) (node (node (lf 110510650499205) (lf 774708755769425936) (lf 1153051260133146692) (lf 110510650499205)) (node (lf 8633913990596238000266) (lf 8264961092519480180776) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 11953832472922519257092) (lf 107761266884616) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1621357445551800360) (lf 17181261866) (lf 1621357445551800360) (lf 1621357445551800360))) (node (node (lf 44531361898505) (lf 13825065027) (lf 44531361898505) (lf 44531361898505)) (node (lf 16040419471) (lf 11543756844) (lf 16040419471) (lf 16040419471)) (node (lf 100344827939109294114897932) (lf 8707529812508821061644) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129454063665) (lf 7674611236765148987428) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 119309428007061) (lf 864770298393133072) (lf 119309428007061) (lf 119309428007061)) (node (lf 4093943829) (lf 123158187999296) (lf 4093943829) (lf 4093943829)) (node (lf 729171) (lf 1153024868095590412) (lf 729171) (lf 729171)) (node (lf 3547567) (lf 8707709970787567370278) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630585349) (lf 3391835) (lf 1153051258925187122) (lf 4630585349)) (node (lf 22542605918217) (lf 756691607272882206) (lf 22542605918217) (lf 22542605918217)) (node (lf 69823350956091) (lf 122607895871524) (lf 69823350956091) (lf 69823350956091)) (node (lf 141302345474257) (lf 828755799856988180) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 9597722763) (lf 13087473688) (lf 9597722763) (lf 9597722763)) (node (lf 59927477755949) (lf 7600959370658021179432) (lf 59927477755949) (lf 59927477755949)) (node (lf 13893165191) (lf 6936723444023752441864) (lf 13893165191) (lf 13893165191)) (node (lf 7449960491) (lf 127555295051826) (lf 7449960491) (lf 7449960491))) (node (node (lf 97316510998665) (lf 6346364587667236257808) (lf 97316510998665) (lf 97316510998665)) (node (lf 62126769446957) (lf 1008922876978135094) (lf 62126769446957) (lf 62126769446957)) (node (lf 8781650092016033906830) (lf 6125057699778824273932) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 141303419347153) (lf 8707664933691781955620) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1532059) (lf 9664299024) (lf 1532059) (lf 1532059)) (node (lf 101717107859607) (lf 131954818023496) (lf 101717107859607) (lf 101717107859607)) (node (lf 1777815) (lf 96766553096206) (lf 1777815) (lf 1777815)) (node (lf 3522833) (lf 828760199379959850) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13221798021) (lf 3342697) (lf 1071986466035187820) (lf 13221798021)) (node (lf 101716168335497) (lf 837756400565698590) (lf 101716168335497) (lf 101716168335497)) (node (lf 12819325087) (lf 17181696184) (lf 12819325087) (lf 12819325087)) (node (lf 1892547) (lf 93469494558756) (lf 1892547) (lf 1892547))) (node (node (lf 9887797121270329483268) (lf 837764099630121004) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 130303739125901) (lf 14228455464) (lf 130303739125901) (lf 130303739125901)) (node (lf 128107132035269) (lf 8707664918298619166728) (lf 128107132035269) (lf 128107132035269)) (node (lf 132507057873069) (lf 129754989428796) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1677893651) (lf 7600770206279531741200) (lf 1677893651) (lf 1677893651)) (node (lf 16174686377) (lf 1008908577555447866) (lf 16174686377) (lf 16174686377)) (node (lf 53331750395921) (lf 1153012773467504652) (lf 53331750395921) (lf 53331750395921)) (node (lf 8523800679) (lf 7674728330355460833316) (lf 8523800679) (lf 8523800679))) (node (node (lf 120958896783500) (lf 7379409281792660979736) (lf 120958896783500) (lf 120958896783500)) (node (lf 105565532897448) (lf 131955220676686) (lf 105565532897448) (lf 105565532897448)) (node (lf 15101272265) (lf 8707601871202370748430) (lf 15101272265) (lf 15101272265)) (node (lf 3326245) (lf 8560226092389193351210) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1122313) (lf 3219847) (lf 8781695117560772362300) (lf 1122313)) (node (lf 8560118009301034123400) (lf 1080950779504328734) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 141300197744817) (lf 6124958618387998687240) (lf 141300197744817) (lf 141300197744817)) (node (lf 7449944167) (lf 103365233573926) (lf 7449944167) (lf 7449944167))) (node (node (lf 10671497359) (lf 12886237248) (lf 10671497359) (lf 10671497359)) (node (lf 8707709976289488437388) (lf 109962706092076) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7181279307) (lf 8707908112678497615880) (lf 7181279307) (lf 7181279307)) (node (lf 132507192058063) (lf 17181769832) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 12282175639) (lf 94567664025616) (lf 12282175639) (lf 12282175639)) (node (lf 3959873587) (lf 8265042170506912530496) (lf 3959873587) (lf 3959873587)) (node (lf 132506252353681) (lf 828760197366693900) (lf 132506252353681) (lf 132506252353681)) (node (lf 14093884496544365527102) (lf 6936768496512700645414) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 352291) (lf 8264961083723387158552) (lf 352291) (lf 352291)) (node (lf 138001528627387) (lf 122607895674892) (lf 138001528627387) (lf 138001528627387)) (node (lf 2056413) (lf 8560136005003482988558) (lf 2056413) (lf 2056413)) (node (lf 3506487) (lf 7010609521500759752752) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1204359) (lf 3391821) (lf 8781695110963702595632) (lf 1204359)) (node (lf 10847144912192639614982) (lf 14228324376) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 4362575917) (lf 14966980688) (lf 4362575917) (lf 4362575917)) (node (lf 1040479) (lf 114359142055956) (lf 1040479) (lf 1040479))) (node (node (lf 110512261177481) (lf 9664225296) (lf 1153049061915164752) (lf 110512261177481)) (node (lf 26941055131661) (lf 8855274917277769089064) (lf 26941055131661) (lf 26941055131661)) (node (lf 117111478853765) (lf 130851011411976) (lf 117111478853765) (lf 117111478853765)) (node (lf 132506789404841) (lf 104465416306736) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 44533509398541) (lf 1736771) (lf 44533509398541) (lf 44533509398541)) (node (lf 16040583311) (lf 837769594705231926) (lf 16040583311) (lf 16040583311)) (node (lf 100948774286038799349235726) (lf 93467883945996) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 141303419363565) (lf 6567833613938326896676) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 972878684850667668) (lf 105562780467216) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1499191) (lf 927851479636213832) (lf 1499191) (lf 1499191)) (node (lf 680007) (lf 1153029266142167052) (lf 680007) (lf 680007)) (node (lf 3293449) (lf 8560226090190170095654) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483200005) (lf 3440993) (lf 1062952878501363772) (lf 2483200005)) (node (lf 57727112241161) (lf 94568603549726) (lf 57727112241161) (lf 57727112241161)) (node (lf 34638576148511) (lf 950356289538883622) (lf 34638576148511) (lf 34638576148511)) (node (lf 1153045214564942040) (lf 8707655917696434176020) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 10403045515) (lf 878301993499017246) (lf 10403045515) (lf 10403045515)) (node (lf 59926403915789) (lf 900812292907139112) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535120437257) (lf 1153012773199069192) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906726059) (lf 12617973820) (lf 15906726059) (lf 15906726059))) (node (node (lf 792713258540826760) (lf 7379382255796850196496) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 62125695639569) (lf 131953610063926) (lf 62125695639569) (lf 62125695639569)) (node (lf 62127843434573) (lf 6936714439023520940044) (lf 62127843434573) (lf 62127843434573)) (node (lf 141303419314353) (lf 936849888569327652) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 12550627475) (lf 113259361976336) (lf 12550627475) (lf 12550627475)) (node (lf 135802505322675) (lf 13825065036) (lf 135802505322675) (lf 135802505322675)) (node (lf 1826967) (lf 104463134605326) (lf 1826967) (lf 1826967)) (node (lf 3490073) (lf 846777896424407082) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2617319431) (lf 3342701) (lf 8560145037491505184828) (lf 2617319431)) (node (lf 97318121808009) (lf 8265006123018195828766) (lf 97318121808009) (lf 97318121808009)) (node (lf 35738356260913) (lf 76974940848136) (lf 35738356260913) (lf 35738356260913)) (node (lf 1925283) (lf 103365099356196) (lf 1925283) (lf 1925283))) (node (node (lf 9731940485) (lf 11544059948) (lf 9731940485) (lf 9731940485)) (node (lf 103915728511117) (lf 11275321384) (lf 103915728511117) (lf 103915728511117)) (node (lf 128106595131529) (lf 140749837500424) (lf 128106595131529) (lf 128106595131529)) (node (lf 1080994218402152620) (lf 114361960628286) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 10268876933) (lf 7084306408210998558736) (lf 10268876933) (lf 10268876933)) (node (lf 106114751766697) (lf 8265069188806141919290) (lf 106114751766697) (lf 106114751766697)) (node (lf 62127843385361) (lf 7010528436916257636364) (lf 62127843385361) (lf 62127843385361)) (node (lf 135805928259766) (lf 8560226089090658467876) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 10551960965571011592206) (lf 711652312464211992) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 105565532782744) (lf 16107864176) (lf 105565532782744) (lf 105565532782744)) (node (lf 761931) (lf 8560036925811680657422) (lf 761931) (lf 761931)) (node (lf 3309863) (lf 1153051258388316202) (lf 3309863) (lf 3309863)))) (node (node (node (lf 40134926016521) (lf 3473789) (lf 1153052359107919932) (lf 40134926016521)) (node (lf 10994736881380184383522) (lf 8855364983772758523934) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 141300197695665) (lf 1152999579059339272) (lf 141300197695665) (lf 141300197695665)) (node (lf 16577798375) (lf 130853024677926) (lf 16577798375) (lf 16577798375))) (node (node (lf 113810124955787) (lf 13422362659) (lf 113810124955787) (lf 113810124955787)) (node (lf 16040468651) (lf 11543347244) (lf 16040468651) (lf 16040468651)) (node (lf 13893197963) (lf 1153052355618258952) (lf 13893197963) (lf 13893197963)) (node (lf 16040911055) (lf 6494001601647080685604) (lf 16040911055) (lf 16040911055))) (node (node (lf 12282224791) (lf 819734302119346192) (lf 12282224791) (lf 12282224791)) (node (lf 133603213598867) (lf 1008911876090331200) (lf 133603213598867) (lf 133603213598867)) (node (lf 1080987069898670224) (lf 882806691430170636) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 17248944352) (lf 8707655927592038826022) (lf 17248944352) (lf 17248944352))) (node (node (lf 1466531) (lf 837753102030815256) (lf 1466531) (lf 1466531)) (node (lf 105015911276715) (lf 1004392886789505044) (lf 105015911276715) (lf 105015911276715)) (node (lf 1728715) (lf 1153025967741452302) (lf 1728715) (lf 1728715)) (node (lf 3350935) (lf 8707709976285125509168) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335435) (lf 3440975) (lf 1153052358302613552) (lf 1335435)) (node (lf 100616656707719) (lf 6862945487022662680606) (lf 100616656707719) (lf 100616656707719)) (node (lf 106115557187757) (lf 15839518828) (lf 106115557187757) (lf 106115557187757)) (node (lf 1826975) (lf 17181081620) (lf 1826975) (lf 1826975))) (node (node (lf 7379454313395251101828) (lf 774708756306296856) (lf 8781713156148537688168) (lf 7379454313395251101828)) (node (lf 59926403964965) (lf 864783492532666408) (lf 59926403964965) (lf 59926403964965)) (node (lf 1026930679425286276) (lf 6493992579054663139336) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1080992019110461608) (lf 129754184122416) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 10035389090457605750796) (lf 15033983072) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1071961176731369614) (lf 8265006136212335362102) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 131405666967755) (lf 103363488743436) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507192074449) (lf 7231916400593078714404) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1269787) (lf 954873081829589008) (lf 1269787) (lf 1269787)) (node (lf 11437512784544503480342) (lf 8265069196502723313736) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 974919) (lf 1153049057351761932) (lf 974919) (lf 974919)) (node (lf 3244301) (lf 6567833617236861780010) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10000343173) (lf 3539297) (lf 936853188446388286) (lf 10000343173)) (node (lf 57727649128457) (lf 100066161770526) (lf 57727649128457) (lf 57727649128457)) (node (lf 106115691405495) (lf 140752454991910) (lf 106115691405495) (lf 106115691405495)) (node (lf 1594332549051072546) (lf 1062950677062189076) (lf 1594332549051072546) (lf 1594332549051072546))) (node (node (lf 13624500363) (lf 10940039198) (lf 13624500363) (lf 13624500363)) (node (lf 103915728511147) (lf 11274911784) (lf 103915728511147) (lf 103915728511147)) (node (lf 99135754527527676485877768) (lf 8707628889501600137224) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15772246187) (lf 15570763880) (lf 15772246187) (lf 15772246187))) (node (node (lf 936845489248256136) (lf 8264825971336519286800) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 11216124835161333661712) (lf 954868686601584698) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 44535523123217) (lf 8560027917512914272268) (lf 44535523123217) (lf 44535523123217)) (node (lf 8892402629997261095088) (lf 7010609514903689986084) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12684845197) (lf 123154966773776) (lf 12684845197) (lf 12684845197)) (node (lf 9076626847213796245654) (lf 15033172044) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798002143725928598) (lf 130851414065166) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 3440927) (lf 140749837778986) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11208302727) (lf 3375473) (lf 8560172059089269456956) (lf 11208302727)) (node (lf 128104447385737) (lf 900806791993557022) (lf 128104447385737) (lf 128104447385737)) (node (lf 1441187619047702576) (lf 828739306377019400) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15906709733) (lf 127554355527716) (lf 15906709733) (lf 15906709733))) (node (node (lf 1171471) (lf 13087719478) (lf 1171471) (lf 1171471)) (node (lf 130304812884133) (lf 8855274919476792344620) (lf 130304812884133) (lf 130304812884133)) (node (lf 128107668906121) (lf 8560136001704948105224) (lf 128107668906121) (lf 128107668906121)) (node (lf 1957999) (lf 129755526299716) (lf 1957999) (lf 1957999))) (node (node (lf 954846693886673028) (lf 8855193839290336739344) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 132504104607917) (lf 123157785346106) (lf 132504104607917) (lf 132504104607917)) (node (lf 132505178595529) (lf 6936768482219049484300) (lf 132505178595529) (lf 132505178595529)) (node (lf 16846315707) (lf 8707908128071660404772) (lf 16846315707) (lf 16846315707))) (node (node (lf 86441664369572064459407374) (lf 92369177608216) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 33539064487979) (lf 16107159664) (lf 33539064487979) (lf 33539064487979)) (node (lf 1007699) (lf 8707628892800135020558) (lf 1007699) (lf 1007699)) (node (lf 3244331) (lf 8707664940288851722288) (lf 3244331) (lf 3244331)))) (node (node (node (lf 84122371432583) (lf 3383707) (lf 8707908142365311565886) (lf 84122371432583)) (node (lf 12550774955) (lf 14228373534) (lf 12550774955) (lf 12550774955)) (node (lf 1153027620231151792) (lf 90169080578056) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 16040911047) (lf 12349423658) (lf 16040911047) (lf 16040911047))) (node (node (lf 13892706439) (lf 113262784528460) (lf 13892706439) (lf 13892706439)) (node (lf 12819243151) (lf 113261241024556) (lf 12819243151) (lf 12819243151)) (node (lf 59928820162629) (lf 6936615359831718608908) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129856946257) (lf 8560036937906308562980) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10330573011789929414664) (lf 7084387473004291375120) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1089973376418857106) (lf 8265069192104676802624) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1990867) (lf 1071957875780075532) (lf 1990867) (lf 1990867)) (node (lf 141303352131776) (lf 936849888703545382) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 95119098552453) (lf 8265006119719660945432) (lf 95119098552453) (lf 95119098552453)) (node (lf 7010609527555859234970) (lf 14161362986) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1663131) (lf 1153049057485979662) (lf 1663131) (lf 1663131)) (node (lf 3506497) (lf 8707718983484380266544) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3227973) (lf 8707746005082144538672) (lf 77978150488493595035746308)) (node (lf 1026913085091496068) (lf 109961363914776) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1548349) (lf 14966734898) (lf 1548349) (lf 1548349)) (node (lf 794717) (lf 93468420816916) (lf 794717) (lf 794717))) (node (node (lf 110512261111943) (lf 3539327) (lf 1153052359242137662) (lf 110512261111943)) (node (lf 12550758539) (lf 10604232734) (lf 12550758539) (lf 12550758539)) (node (lf 1630403) (lf 12349145096) (lf 1630403) (lf 1630403)) (node (lf 1908841) (lf 127554758180906) (lf 1908841) (lf 1908841))) (node (node (lf 26939175854093) (lf 1080977167783411747) (lf 26939175854093) (lf 26939175854093)) (node (lf 16040419495) (lf 123156845821996) (lf 16040419495) (lf 16040419495)) (node (lf 100344827939109294114947140) (lf 6051198665889813790732) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129722695761) (lf 6567806592340562624548) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 101715094462601) (lf 8855274904083629555728) (lf 101715094462601) (lf 101715094462601)) (node (lf 3422855189) (lf 1080980471687282752) (lf 3422855189) (lf 3422855189)) (node (lf 990910679573217428) (lf 8560136003903971360780) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 3293443) (lf 7231970444888118886438) (lf 3293443) (lf 3293443)))) (node (node (node (lf 872488965) (lf 3424599) (lf 1153024870645727282) (lf 872488965)) (node (lf 8486322021408760414342) (lf 8264898036627138740254) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1564735) (lf 1004399484933111844) (lf 1564735) (lf 1564735)) (node (lf 1585320401457348688) (lf 1153011674492731412) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 1006739467) (lf 10200834072) (lf 1006739467) (lf 1006739467)) (node (lf 26941055082509) (lf 105564391079976) (lf 26941055082509) (lf 26941055082509)) (node (lf 15503794375) (lf 8781388844198808289288) (lf 15503794375) (lf 15503794375)) (node (lf 1925227) (lf 104465550524466) (lf 1925227) (lf 1925227))) (node (node (lf 97316511015049) (lf 1032259) (lf 97316511015049) (lf 97316511015049)) (node (lf 26941055115281) (lf 1008906378532192310) (lf 26941055115281) (lf 26941055115281)) (node (lf 8191291231262545068174) (lf 129751768203276) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 141303419347177) (lf 1153018272636338212) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1302683) (lf 927820693310636048) (lf 1302683) (lf 1302683)) (node (lf 105015777091751) (lf 8855446071655795523656) (lf 105015777091751) (lf 105015777091751)) (node (lf 1827033) (lf 90169483231246) (lf 1827033) (lf 1827033)) (node (lf 3326223) (lf 8560081977201117233194) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13221601413) (lf 3211625) (lf 140751448506448) (lf 13221601413)) (node (lf 101716705222823) (lf 7600896314765679738910) (lf 101716705222823) (lf 101716705222823)) (node (lf 12953575583) (lf 140751649783858) (lf 12953575583) (lf 12953575583)) (node (lf 1876131) (lf 1153035863748902932) (lf 1876131) (lf 1876131))) (node (node (lf 9887652990688889487364) (lf 13087604776) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 130303739125925) (lf 927833890671411240) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912455614601) (lf 8560081958509419560968) (lf 114912455614601) (lf 114912455614601)) (node (lf 62129722466349) (lf 107764756545596) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 12013723795) (lf 7084261372214724771856) (lf 12013723795) (lf 12013723795)) (node (lf 16174686381) (lf 109963645616186) (lf 16174686381) (lf 16174686381)) (node (lf 62127843418185) (lf 828753600296828940) (lf 62127843418185) (lf 62127843418185)) (node (lf 16846315699) (lf 1153024869706203172) (lf 16846315699) (lf 16846315699))) (node (node (lf 103364428988556) (lf 6198817661073102192664) (lf 103364428988556) (lf 103364428988556)) (node (lf 101717107875993) (lf 8855446074954330406990) (lf 101717107875993) (lf 101717107875993)) (node (lf 15101272277) (lf 6936714440123032567822) (lf 15101272277) (lf 15101272277)) (node (lf 3195173) (lf 1153024870108856362) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11208417415) (lf 3252619) (lf 8781587031169715273788) (lf 11208417415)) (node (lf 6789194545579406164104) (lf 900806795349000222) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 141300197744829) (lf 1152998479547695112) (lf 141300197744829) (lf 141300197744829)) (node (lf 15369543845) (lf 96768163708966) (lf 15369543845) (lf 15369543845))) (node (node (lf 9731956875) (lf 12482797626) (lf 9731956875) (lf 9731956875)) (node (lf 8707655931444491223180) (lf 7600959372857044434988) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8560262142083443769480) (lf 1153029265873731592) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 13503521126143666995278) (lf 17181573200) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 10268893331) (lf 7379472327789397770256) (lf 10268893331) (lf 10268893331)) (node (lf 132504104607889) (lf 900825483691229248) (lf 132504104607889) (lf 132504104607889)) (node (lf 132506252353737) (lf 8707655913298387664908) (lf 132506252353737) (lf 132506252353737)) (node (lf 69826975227967) (lf 828755801064947750) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 8191210140077751713934) (lf 8855211858086892765208) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 94905178124558541550600218) (lf 1004399483054063624) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 104576584825608356753915930) (lf 140749837549582) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3211569) (lf 1044936280431722544) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1335429) (lf 3424585) (lf 8781587024572645507120) (lf 1335429)) (node (lf 10847144912192706764834) (lf 10201169944) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 4094124077) (lf 14161510460) (lf 4094124077) (lf 4094124077)) (node (lf 1810645) (lf 103364025614356) (lf 1810645) (lf 1810645))) (node (node (lf 92919001325701) (lf 837759150552727568) (lf 1153052359644790852) (lf 92919001325701)) (node (lf 1417261) (lf 100066832859176) (lf 1417261) (lf 1417261)) (node (lf 1459205866317692932) (lf 114358336749576) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 13282160193960348811304) (lf 97868346441776) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 44533509398543) (lf 13826023502) (lf 44533509398543) (lf 44533509398543)) (node (lf 12819161231) (lf 7084387493895012302902) (lf 12819161231) (lf 12819161231)) (node (lf 1695823) (lf 1153002877862707212) (lf 1695823) (lf 1695823)) (node (lf 13577312605488510992464) (lf 8560054952304818077732) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 119309428007049) (lf 7600923328666862616592) (lf 119309428007049) (lf 119309428007049)) (node (lf 499749) (lf 1008911878103760960) (lf 499749) (lf 499749)) (node (lf 729159) (lf 8707718963693170966540) (lf 729159) (lf 729159)) (node (lf 3178761) (lf 1153024869840420902) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1409392645) (lf 3318163) (lf 855787295641944124) (lf 1409392645)) (node (lf 57727112241189) (lf 774706002426953758) (lf 57727112241189) (lf 57727112241189)) (node (lf 35738356211743) (lf 1044957720103157796) (lf 35738356211743) (lf 35738356211743)) (node (lf 141302345441489) (lf 8707628896098669903892) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 10403029131) (lf 89620399243288) (lf 10403029131) (lf 10403029131)) (node (lf 59926672416781) (lf 954873083440201768) (lf 59926672416781) (lf 59926672416781)) (node (lf 8486430125394151096454) (lf 8560036922513145774088) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040960235) (lf 129754318340146) (lf 16040960235) (lf 16040960235))) (node (node (lf 114908697043081) (lf 6715299469142098378768) (lf 114908697043081) (lf 114908697043081)) (node (lf 62125695672337) (lf 14228570166) (lf 62125695672337) (lf 62125695672337)) (node (lf 1712209) (lf 6272631652368769122316) (lf 1712209) (lf 1712209)) (node (lf 141303419347121) (lf 1153019372147982372) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10671579283) (lf 79173293539344) (lf 10671579283) (lf 10671579283)) (node (lf 135802102669479) (lf 13422805064) (lf 135802102669479) (lf 135802102669479)) (node (lf 1728711) (lf 97866064740366) (lf 1728711) (lf 1728711)) (node (lf 3375385) (lf 6936777505910978658346) (lf 3375385) (lf 3375385)))) (node (node (node (lf 7231862348606289805445) (lf 3178861) (lf 140753327554668) (lf 7231862348606289805445)) (node (lf 128105521160359) (lf 864777994974527518) (lf 128105521160359) (lf 128105521160359)) (node (lf 12819292319) (lf 140751649865788) (lf 12819292319) (lf 12819292319)) (node (lf 1892515) (lf 96768029491236) (lf 1892515) (lf 1892515))) (node (node (lf 9731940491) (lf 1080958476085461027) (lf 9731940491) (lf 9731940491)) (node (lf 103915728511141) (lf 123156577386536) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912455598217) (lf 846777894142705672) (lf 114912455598217) (lf 114912455598217)) (node (lf 132507057823917) (lf 130854501072956) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1677893637) (lf 8264852992934283558928) (lf 1677893637) (lf 1677893637)) (node (lf 12953460881) (lf 1080966172667117626) (lf 12953460881) (lf 12953460881)) (node (lf 62127843418129) (lf 6494019602851450667020) (lf 62127843418129) (lf 62127843418129)) (node (lf 8523800631) (lf 8560172045895129923620) (lf 8523800631) (lf 8523800631))) (node (node (lf 990895282450497676) (lf 711652309108768792) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 105565532897432) (lf 13825458254) (lf 105565532897432) (lf 105565532897432)) (node (lf 15101272217) (lf 8781388847497343172622) (lf 15101272217) (lf 15101272217)) (node (lf 3162407) (lf 8707908131370195288106) (lf 3162407) (lf 3162407)))) (node (node (node (lf 40133852209159) (lf 3375485) (lf 1153049060572987452) (lf 40133852209159)) (node (lf 8560118009301034107016) (lf 10603823134) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 106115557171377) (lf 6493893499862860808200) (lf 106115557171377) (lf 106115557171377)) (node (lf 7047274535) (lf 114360350015526) (lf 7047274535) (lf 7047274535))) (node (node (lf 113810124972175) (lf 13087801408) (lf 113810124972175) (lf 113810124972175)) (node (lf 11879669927) (lf 927836086473424940) (lf 11879669927) (lf 11879669927)) (node (lf 5167996939) (lf 8781695088973470040072) (lf 5167996939) (lf 5167996939)) (node (lf 16175194343) (lf 130857722298476) (lf 16175194343) (lf 16175194343))) (node (node (lf 10671546515) (lf 774698309201002512) (lf 10671546515) (lf 10671546515)) (node (lf 102816619585683) (lf 8855337980866691924032) (lf 102816619585683) (lf 102816619585683)) (node (lf 1080987069898670280) (lf 1153019370537369612) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 14093884494345342271550) (lf 7231916401692590342182) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1351843) (lf 100065759117336) (lf 1351843) (lf 1351843)) (node (lf 103916399648939) (lf 14161182740) (lf 103916399648939) (lf 103916399648939)) (node (lf 1810587) (lf 8707709957593427836942) (lf 1810587) (lf 1810587)) (node (lf 3359035) (lf 7231970450385677025328) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1335431) (lf 3490125) (lf 1153049059767681072) (lf 1335431)) (node (lf 12282306727) (lf 123155503644696) (lf 12282306727) (lf 12282306727)) (node (lf 532541) (lf 15570985064) (lf 532541) (lf 532541)) (node (lf 778271) (lf 127553281785876) (lf 778271) (lf 778271))) (node (node (lf 110512261243017) (lf 13087408144) (lf 8781713142954398154832) (lf 110512261243017)) (node (lf 59926672416811) (lf 102265856147496) (lf 59926672416811) (lf 59926672416811)) (node (lf 125907571875973) (lf 17180983304) (lf 125907571875973) (lf 125907571875973)) (node (lf 132506789388457) (lf 107763951239216) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 44533509398537) (lf 1736899) (lf 44533509398537) (lf 44533509398537)) (node (lf 855780697633505422) (lf 864791189114060854) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 100949364644900102929465358) (lf 96766418878476) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507192107217) (lf 828759099465662500) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 7969822186296669536392) (lf 864770301748576272) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 34638307680295) (lf 1008916274136842312) (lf 34638307680295) (lf 34638307680295)) (node (lf 974931) (lf 8707800028486463782924) (lf 974931) (lf 974931)) (node (lf 3326217) (lf 8707908129171172032550) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630683653) (lf 3473761) (lf 1071960077756121148) (lf 4630683653)) (node (lf 26940786647049) (lf 774706005782396958) (lf 26940786647049) (lf 26940786647049)) (node (lf 69823216705591) (lf 1004399485067329574) (lf 69823216705591) (lf 69823216705591)) (node (lf 1153045214564942032) (lf 1153018271562596372) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 11476787339) (lf 837759151492251678) (lf 11476787339) (lf 11476787339)) (node (lf 59927477723149) (lf 927833887450169384) (lf 59927477723149) (lf 59927477723149)) (node (lf 57729259970569) (lf 6494019600652427411464) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943819) (lf 12752191550) (lf 16040943819) (lf 16040943819))) (node (node (lf 936828446616682632) (lf 684626313297985552) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 62126769446929) (lf 12214845494) (lf 62126769446929) (lf 62126769446929)) (node (lf 44535523155985) (lf 7010501415318493364236) (lf 44535523155985) (lf 44535523155985)) (node (lf 132506789224625) (lf 1044936279626416164) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12550627467) (lf 927820696531877904) (lf 12550627467) (lf 12550627467)) (node (lf 7010591510958326464662) (lf 113258154016844) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2023623) (lf 114358739402766) (lf 2023623) (lf 2023623)) (node (lf 3522841) (lf 882806693443436586) (lf 3522841) (lf 3522841)))) (node (node (node (lf 2617368583) (lf 3162479) (lf 8707718990081450033212) (lf 2617368583)) (node (lf 128104984289445) (lf 8855301933377975222302) (lf 128104984289445) (lf 128104984289445)) (node (lf 1441187619047702576) (lf 6051162634893771505672) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1990851) (lf 104464611000356) (lf 1990851) (lf 1990851))) (node (node (lf 11611021453) (lf 11543273516) (lf 11611021453) (lf 11611021453)) (node (lf 130304812916909) (lf 819749695282135084) (lf 130304812916909) (lf 130304812916909)) (node (lf 128107668971721) (lf 7010609499510527197192) (lf 128107668971721) (lf 128107668971721)) (node (lf 131957302050988) (lf 127556100358206) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 14295441557) (lf 7379454313390888255504) (lf 14295441557) (lf 14295441557)) (node (lf 97318390276241) (lf 113262180548666) (lf 97318390276241) (lf 97318390276241)) (node (lf 62128917192721) (lf 8707628891700623392780) (lf 62128917192721) (lf 62128917192721)) (node (lf 1040507) (lf 8707800041680603316260) (lf 1040507) (lf 1040507))) (node (node (lf 10551960982613777399830) (lf 6862945483724127797272) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1531963) (lf 1736830) (lf 1531963) (lf 1531963)) (node (lf 1007709) (lf 828755799454334990) (lf 1007709) (lf 1007709)) (node (lf 3326247) (lf 1153052357899960362) (lf 3326247) (lf 3326247)))) (node (node (node (lf 40134926082057) (lf 3506557) (lf 1153029269497610302) (lf 40134926082057)) (node (lf 10994736873683535806474) (lf 113260301500446) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 869299194305118384) (lf 81372987424776) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15638257863) (lf 17181229094) (lf 15638257863) (lf 15638257863))) (node (node (lf 13892706443) (lf 13423108168) (lf 13892706443) (lf 13892706443)) (node (lf 12819243175) (lf 94566456328236) (lf 12819243175) (lf 12819243175)) (node (lf 1053955576127045770) (lf 78074720927756) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1080995317913796814) (lf 828753601907441700) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 12282159239) (lf 7600878292670588829712) (lf 12282159239) (lf 12282159239)) (node (lf 837769598262853778) (lf 1080969471202000960) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1080987069898621072) (lf 936849886958714892) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 17248944320) (lf 1153018272770555942) (lf 17248944320) (lf 17248944320))) (node (node (lf 1351717) (lf 7379562404179991855128) (lf 1351717) (lf 1351717)) (node (lf 105015911211163) (lf 122607895740436) (lf 105015911211163) (lf 105015911211163)) (node (lf 2056403) (lf 1153029266276384782) (lf 2056403) (lf 2056403)) (node (lf 3375425) (lf 8781496952580097933360) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1597579) (lf 3457359) (lf 1062950679075455026) (lf 1597579)) (node (lf 127005875314855) (lf 7084306415907579953182) (lf 127005875314855) (lf 127005875314855)) (node (lf 12953559227) (lf 2097235) (lf 12953559227) (lf 12953559227)) (node (lf 1843297) (lf 6272631656766815633428) (lf 1843297) (lf 1843297))) (node (node (lf 7379454317793297612932) (lf 878296495538143256) (lf 1153051262549065832) (lf 7379454317793297612932)) (node (lf 33538124898317) (lf 7600923341861002149928) (lf 33538124898317) (lf 33538124898317)) (node (lf 1026937276495052932) (lf 6936714436824497684488) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8855486620552901755048) (lf 130853695766576) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10035389090457605750792) (lf 16107462768) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1071961176731336846) (lf 105565330604086) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 131405666967695) (lf 104463000387596) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507192074417) (lf 7674638258362913259556) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 2080595987) (lf 8265042144118633463824) (lf 2080595987) (lf 2080595987)) (node (lf 105015777091763) (lf 8855365006862502707272) (lf 105015777091763) (lf 105015777091763)) (node (lf 581655) (lf 8781713105571002810380) (lf 581655) (lf 581655)) (node (lf 3293453) (lf 828759099868315690) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11074084997) (lf 3162467) (lf 1062953978012991550) (lf 11074084997)) (node (lf 97318121824421) (lf 819742002056183838) (lf 97318121824421) (lf 97318121824421)) (node (lf 12953575611) (lf 122607895969840) (lf 12953575611) (lf 12953575611)) (node (lf 1892581) (lf 140749837598740) (lf 1892581) (lf 1892581))) (node (node (lf 7453250302387237781643) (lf 13087522846) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318390292621) (lf 92367433072680) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912455614661) (lf 1153014972222357512) (lf 114912455614661) (lf 114912455614661)) (node (lf 9224444023324234301610) (lf 15839199340) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 936845489248239752) (lf 83572547584016) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 11216124835161333628944) (lf 8265006138411358617658) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 62128917192783) (lf 8707601870102859120652) (lf 62128917192783) (lf 62128917192783)) (node (lf 9445818464107209818288) (lf 7674692301558441803812) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 12684796045) (lf 1008885489824694288) (lf 12684796045) (lf 12684796045)) (node (lf 9076653869361651826838) (lf 123153758814284) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777753) (lf 17181032462) (lf 1777753) (lf 1777753)) (node (lf 3473695) (lf 7010609518202224869418) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13355786375) (lf 3408241) (lf 8707746011679214305340) (lf 13355786375)) (node (lf 101716705222793) (lf 7600959365160463040542) (lf 101716705222793) (lf 101716705222793)) (node (lf 175926223028272) (lf 6936606350433440595976) (lf 175926223028272) (lf 175926223028272)) (node (lf 15638241477) (lf 129753378816036) (lf 15638241477) (lf 15638241477))) (node (node (lf 43432789811215) (lf 100066497904694) (lf 43432789811215) (lf 43432789811215)) (node (lf 130303739076749) (lf 102266124582956) (lf 130303739076749) (lf 130303739076749)) (node (lf 8560262142083443769540) (lf 8707709954294892953608) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 69826572574799) (lf 17181474884) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1237015) (lf 92368640737296) (lf 1237015) (lf 1237015)) (node (lf 132503030833297) (lf 1008908579568877626) (lf 132503030833297) (lf 132503030833297)) (node (lf 114912858284177) (lf 7010555458514021908492) (lf 114912858284177) (lf 114912858284177)) (node (lf 16846250171) (lf 8781695104366632828964) (lf 16846250171) (lf 16846250171))) (node (node (lf 999886538786652302) (lf 756688308737998872) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 34638576115755) (lf 9127485448) (lf 34638576115755) (lf 34638576115755)) (node (lf 679963) (lf 1153014972625010702) (lf 679963) (lf 679963)) (node (lf 3309867) (lf 1153019372953288752) (lf 3309867) (lf 3309867)))) (node (node (node (lf 92918464454791) (lf 3408255) (lf 8781695118660283990078) (lf 92918464454791)) (node (lf 11611234443) (lf 116558836776990) (lf 11611234443) (lf 11611234443)) (node (lf 1153027620231119024) (lf 91268592222216) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16040911015) (lf 103365502009386) (lf 16040911015) (lf 16040911015))) (node (node (lf 13892837519) (lf 123156241842252) (lf 13892837519) (lf 13892837519)) (node (lf 16040583345) (lf 927836089694666796) (lf 16040583345) (lf 16040583345)) (node (lf 44535388872717) (lf 7674485122781442850828) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856946225) (lf 8707610890496253411364) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1261056275853262868) (lf 7379535378184181071888) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 8929061901273685835922) (lf 8855365002464456196160) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1728659) (lf 140749837533196) (lf 1728659) (lf 1728659)) (node (lf 141303352131776) (lf 1044936279760633894) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 125905692598437) (lf 105563317338136) (lf 125905692598437) (lf 125905692598437)) (node (lf 9224227824150620029098) (lf 14966669354) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 2056347) (lf 8781713106670514438158) (lf 2056347) (lf 2056347)) (node (lf 3522881) (lf 8781505959779352690736) (lf 3522881) (lf 3522881)))))))
set_option maxRecDepth 524288 in
private def p31669 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45f28eac61d02ea06cc0f343b98c22181c3ab91d4876f0edc2dd83b887ff0ffc0eb51eb82ae05b42e58194a3d317b42f78400a30318748c051e781d604f28f2d15b08b9478e04990caa3c318643b991d2a3bf022403e8024a1ff15e487f47f190e61fc28d3c03b01b51fa643e87e8a30f183c8c347b9885e1ee48d350fd8af243f28eec5e5230945e630c85670b9a18c23dcc7b9081a45e28edc3811ca546463bc8ec28fff20043ff4839907210348c851d99106207e431881ea3af01cc0c151b18c2e10ec8d851d58ed6463c31251d38ada18da8e8c6192389460e8689182a39f10f420f8476a39b069c22251cb8afa18028c1c4490802100c1b89182a39342ac01251c7807a01f48669171019e07328e2c175089e42ba8e1c073190547060798024a37f159429551bd8eae46128ddc07302f942ce30e90b2a3631d5c8d890aca1671104859519f8fee1ff443e883b0f7220e48cf81d6a2ff45fc0b0883d03ae1f0e40087c2a3730e3c79751b787321fae43487eaa36b20d43d8c8690f6146ce3068586a2cb116c3ad81a30fee21f48b251b1833646128d7c15b01e603e40a98024a2bf457c0eb5191a322116a438c87310e21d928d6c7f70ffa21f441d87b91072075c2ec8624a2f710c48bd918aa2b7456c43d51ab8fee11628d4c61d089a42ca8acc61d089a4562051c163086a028a8ced19d0f71028e2e186110346028c0eb47c18f82464422e45878af2161a8d3c16522d5160e2bc8582a34b20ec41c51a38d5e1c4c8a951a1828a0dda051d0b902fd028605080090145467e2c98624a33718548cd519d90fa20c28b2c61522c9111630e844502ea07828cdc625106221f48b2c7b910f6459286fc17321bd46660d880e503bd465e30681caa32b116c8c9c839232320ec3fe518f9062463643e887aa31718543a784310ed546260d9861d216610040b7817506f5461e0ab81caa30b18543a7843b0ed5460e144865aa303112c0ba90b2a2ff170c312517d8ed645ee43d917990fa45de3fb845aa2eb068c3ac861702ca0db421a83e50fe221cc3dd81d6a2e71134212517182aa0544012516f894a139a8b6c87310e145ae30b842b0346075a8b4c36d07c9459e438887310fd45960eb85a10ed5458e0b48194a1934324438516190761f028afc45b22bb1ee48adc87d0fed45660b490b28db7186436d41fb807207ea8abc5c90c1e16123e7c07b0f9e21ac3c746838d061a042de406983e21a0c03447b590761ed28aac65d0d39435632f90d50d41454e32e86d4a2a307cc05882c9051944860f483df053a44828a7c6b501620b34146514d81761802125c72b0cba19e4125869ca2971ab48a4c0ab04ed451e0ae860f0399451633b84e0a28744143e2514183ea1d1c1bd4809905e202289fd1230f8944f60fa864306f544ee33a865a891f120c247513983ea00541bd5137814e041c06351358df21b42899c5c90b7901a603482269093219c4245131836e06d4012512f887e0ff2896c7150da51e6e436879aa257198410447838f06001a853c66d0d1b1c0c346433fa22e0cfa248c48309211ede0f790a68f1b060c3c687b6840f07bc3308206a2531994893c1ef040d449603285bc893f121424f420183de011416d8200a1e31aac3c0c1ed0f01080e0f7820290ab1e640634781815214143c047d983de43c23c0c6cb109e1e043ec82768f131e2442a512390d61f3a421c1ef009a199c10347d3909e1b2a3c2c7850fa519f631e87891085148e24380650a4619f425751218d5609d288fc6d1223b1ac43598600a237070c30051198672445e3e7886b0fc94456054829504e5444e3e887db90da1f6a888c72f0da5443e0d68400a21b07bc886420983de0822886c0450411442e8828798a213121402686670939083e0f5820ea20f07bc3308202a20b21ac3ec51038b5a0efa880d0cd039d214e429879f905e1e7a87fc5c921fb183c2c350fb8f3a201e4338806a1f3094c87bc1ef040143d60f7804d0cce08123e4c8670f9143ce35e80bd051943c61bb8379001a190c10446db8c16171c31946d78dae190436d50ef83da015c10850ed90fa1ee2874c65f0d352e7e2d187bd10d2209a5caca851382037c5e6453b972a43a429d85470a6226ca5cacb950a76268429a899a972b2e545cc8537173d2e562a78543172943ae0fa81a9035a0df2874c5550a9214f45d9453b934e26ac29d899898f30e3c1c98c78a1cf01543378210a1cb169c2d281ab017a1802871c35f01ae04ea408c8631021438630c85cd0ad218ca86fc0e921b11a9639986a38d4a18fc35150dd8c3215e42e385bca1b708cc1158ca2a1b3069c0ef50d78c3642fa86ac4d1098216f2869c40521a31d7c3ae865a89d306c401244e389d216a427150cf83de199c10450cd835206ac01250cb8ba20662864c8731065431e27a852ca18b39641298e96904334441298d168f171e2c41050c3889a2a622cdc5a10b361daa860c6190ab642fe252852aa17b129430c855b0a4d42ee0c190b98f7221f43d743ff8ed6066e3e0883b110906460cd85ad03210ff61ff85ff07f942de33686ad0dcd42d6204845aa16706cc0f050b188520db41cc50af834e0782856c16503ad18862e18620a15702bc0598600a153195432090a780920822852c14506f534e60f481fa98c334e4018802b18c134e669c80271941) (ReplayFast.packedGroup 6 0x68c21c875b23354bbe332910ca5db0d24975c21704d14ba610c8266905720ac404848ca5cf0c0429252e5a1f6123294fc0df253e145a971c28908054b8606f811aa5bf037c0ea529183464a4296ec2371fd54b6e0b08620a44f01c491352d990161f3296bc66309394b5625785bca497059492552d381be498a968c81711094b3e8d28624a59b30842de52cb8b9643f2964c60f0b96055c2c352c7a51e073a962c16d03314b0e1c78e52a583129429252bf810605ac0c952bd8bc2142a95dd1a50c4d4ae6023849aa56f16ec0ca52b581be0762959c4a3233d4ac60f387d381e603e4012463d8c7a1f4a42bc6f110ad4abe0488190a55b0dc43a452ab8e9e4952954c6990ad60d94271826f00964a9e333849ea54b05a486c52a3903e20da950c4352483068c920523582d648d294fc5e303a94a768c6881b25371d5c36f87690b3a146294cc05d04d14a5e0239274a52b207c441876ea5271b743b452918872484a947c04709394a363a390a4905318540b1874f105222143b4528b8a2647643b4528982c2037c0be92878f621ef2942c0ad01b54a0e30681cca4d305d422781e08d0b49a425d421f843e1d4c342528187ae1092925c1a3249549fe02c809aa4fb207c3df527b871e3d8a93cc5e10ed149de2f2876aa4eb42ac06d5273a1da46348eed1dd215921f62e3887ca4e3196c937c4f30dd21492936c03d01351ef63de881d10d949ae21d9261230949a62cf8182a4cf00ec06d8013013549960b18182a4c7128c28a50e18c1a4382923d0ed248d21ce0bb8872a4c322148b081daa4bf03c4294525d81e204f292dd18f0c491e2e289870f0f16219292cc0d503a1495e0b78024a4ab1d5c3b552538d861c42928c5c30c51493e2d690d8a49b1834319524b8eb610d41ff52498bc61452923c0dd03a949160b78148800f001c41552438cbe1272915c217063d485e10b826ca37f46fc0c150cf809a433a8dfc7b1106a18a28d6d0ed106218a28cfc4eb0a254526025849ca22b03b48ea50f18dbe144a873c65f0931436e01e80410b0927960bb805f80be16f243ec60b0c6121ce0b8802490db184c91546118c2246b2435c611233d21a615190f090cf011486748638722485a42dc32513c9215e30d91be90a307ac8a4484d8462436a420c23521cd20ee0f6911483b3185c0ec420d83d60832314c6110c5108460f58210842b07ac10a427783da09da139c1ed04e509e60f6827884eb07b413a427b83da09ea246c4830919145630985148c4f1844313476b8c2a1daa0eec61703b9075630b81d483b7185c0ed476d8c2a1db23b4c6150ed11dc630a87708a37184c28d45198c261462289c6130a25145e3098516905320ec41447ab90761eaa3c9c8670f251e0e4368782900b21b440247c790da1f1a41fc86d10a11ea643187a88b4721a42d1482790e6209a40ac87310291f8e43987e28bcf21f42f347ef90fa1fba3fac7f510b520be3fa884c90171fd440547a5905e1e923cac82f0f2918f6435863c905b21ac42b47a190d61e8231ec83f0c7920ae420863c8bcf20ac2f34827905a179a2d1c8270b4520a641485a2a3db1d6c0d191ec842707ac109524182ca075e30b81d6a47f170c311c6110c4548f600d837ca477069c91cc16903c11dbe30a876ea41b157490651a183ea46828abc57922ad124601b8490a29707b48a550df8c3a437a86cc61d21b1431e30d90c68933121424c47498afa1d220a4c57f029108160f78204844f07c411346378c3218da31ac6190c6918ce30c86328c631864318458b8af2162a2c2c5790b0916262bc858889ef122427b449b890a126a24ec4850939149e30d85268c73186431c44af890e12ba146c1f3051914a630d85288a4b186c292452b8c3614aa296c61b0a590df60fa837c86ff07d41bf437b83ea0dea1bbc1f506ed0de60fa8378a14b07d485241e58c3a07920efc61d03bd078630e81e0a3ab112c8ea514f83e6453a879c1f321e548de06a80cf246b00948b881670325474e30691d2a467183430c85cd0ace18ca918c1a7245f05d422781e78c3a079a8e2c61d238942be30e90ae894f129c2de522d8c3a437c0678121004a05bc86c522b83aa178c28a5229802a0572913c1630c41203640684ba8c43170c3088183236a18823c6c78d107948960769223836611340f1c61d03c548861118684a43f00ec04c521d8c1e03540ad81c8a437183c0e581cd02b6054c90cc0cf0049485e1c98f30a33318748cc521590ee205e41d881681d3198434f40e581ca03a401246258c221892909c61702c2075a908c7b10305203e434880e82f746d40bd520f8b2245f2906c6f1217d482e076813ca41314c4578487b90fa185443d876aa40f1d6c30a84370e9e1daa8cdd19b0b2616441ff51d38c32474a902c0c10a15203640d880ca17f187407f90be8f0f128c25e4007800e20bc3c3517f8c2e45fa901c16102fd48061158e90a3ff024c2b5813ca15b185c21d90ac900306440c9816d07991eb640087ac996733bc653822f1965206e43e881a93cb0ccc198896a92cf01c403a89e4830b259c03b892c82f706142c9817aa3fb05fc8fdc7b10ff547e641e87ff08c121864318860a3ef3b6422a8ed0a3eb1fdc22f51f38aba435a8afc61722bd47c6215816108b645748b551efa2da1fe28f6c43907ff18541ff517d8c2a)) (q (ReplayFast.packedGroup 6 0x350a7d3cfa71f863d041488ff29f4f3e9c14982a51e1d3e9e79082991f4d4f8e6488e71045a39729f0c03d013d4f3e9e78f131ab20ac47e353cfa79e0a7c14c8d42a79f4f3c7a353df828a0dfa9eecd2b0562398a9e5d3dd2796354c14e8d34a7970a8c9e553dd9b123d0c14d8fc4a7b74f6c14f82b11e214f6e6ab82991a7d4f6609181310a4d4f5e8378fd305323d827dfc71322a935567df8d551f920a7c6c74d5585420adc6aa4fbfa0ae3efc1518d80a7ab4f549eb8f49055a3cf29ebc2a50552415a9eacf1b1ffa0acc7f653d38cca08127e5c3dd1f954f463d6883ca79f363414d8fc6a79b345414c8d10a7970ad478553c9808a43da9e3c74b07a14f1635c91509c530e2c71453c385220a5c14a8f29203e07446b64fdd9e4e350c1578f629f3b08d477a4f2f84aa43da796cb5d06da2cc278acfdf1e5e0aa48164f079e0e3c547ee82911e593c5614b829d1e293c1e7d88f9d05523c1a71cce3907263ca29e0c66504054efe30585c70c694ef60258024a777145c9dcc5d50c454ede3028622a76b18142a5862281f703ec07a8024a767042c6df53b183e207bc13553af8092162a9d6c60f0b054bee97d8624a75706b40e753a982964e9e3079358a74b06b40e652d189d61b7c28592d10ed147069bc938d215e069c0f1815b02e647029d1c5ed0bde100a9d0c27d05c94e7e27a8024a73b1acc27b539b8b92139a9ccc043008e161292cc60f02b649629cbc07f272b03ac09a5393834e0732072d37901c94a36201928d07f94e4632e826aa437433490d40e581ca13a69bc81e503c605cc274538f81ce03ac012538d8c1e42bc9bc81a70b5a05cc0f181c90b0a02b40238024a67306ac0d4808b00fe00920e8c0452671071e0e385ef03a14c162a793048c43154c310538ba19e09aa9c4c5c30c4948b609d813d01aa48b29c3c68f270b20bc3e653819d1e3a4c1ee8e78a6af06cc0f147a3900a1e8a9a8cd39227e08423f6c09526a10e0e3f69357070e0e0c72a47ed9c163a941c68e508e970f0c3a58b2f0fda4e045ad841106da4e14213846326754e169bc83771d4a11c47595381834e244c48b841f26b242cc220937b038e17b40b9840103c6100c1bd8bb9016e190c328802501b22c0c36c841b0d923b323f6c3c307921fb499e8b2f270229f49c2843b17ad4e165eb83b98e9e0ee28bac41122e9486606a921887331d3c1cc5383870a0e629c0c7ed17a14dfe96c848ca6fb15ac09f5245835e49127edc2911fb54dee0b790b2a6f305bc8575377834e072a9bac2a7056a38d29b9c68f26e301ec9b7c79510954db628f8574a6d714cc9b4c4eb0a2d4d9e13e83fca66f058c99b525782e6495a878c54709d6128c878536581da078a9b1c6c30eb21d929b0c5cd0ace18e29afc0ff03c54d6e0d484f70c014c8e1b684350822408a3f6c3c90e961834991935b26b22d6c5eb8a7d086a068c1b68a1509ae1d3c1cc87ed22c2484a980d30103b94d760d481caa6b70f0c59753238c1a069c0e5847126454d660d6841f03954d5e70783811c054d5606b82eca513128c94453538f921e7298ec6c90ec91d2e3a5931ca6a31a642b584e2a6974d2c9a993511f420ac46a7535385220a9c1528d52a6a30a6414d8d5ca6974d2c78c8d31053e3c129a5d34b1a5e0aac785534f85220aa41528fc4a69b0a6414e8ff4a6970a541498d34a453002491453498016006c0ae53478096127a310c0730c414d163a789eea51301cc94453438bae189226bc16502c6274a262c4d7098a16f29a0c6770cea16f299fc6f706354cf650a85c317a14cd614c82a51f5546e699a91b9204d4cd61c283891e8d21ee43d8622a63f4c7c1c29334a673199416f8208a65320d40b19328a5ef058c0bf5189828a05723a5c3c30792462420f81ad0e960734021815d028a4ce421f92f6a6732cbc5eb843b14f94bde99d83851d4d1d2e1e485ed25ee05143a5815ca5ef107c0d692f68e970044007860d07861d2c85251898792107c0d6844103c205bc0ae800f0022010c0e685ed0c1a46243a5d3390c86192c0a5874aa6773b142358ed08e972f442e1874aa6730f2450a47458e8a429299bc16114794cd61c78e50a63f4c7c75253338ac218da98fc3891ca91d2e3a5931b8c122ee23a5c3c907864c7c98d874b17ad4cae3068634a64f09f4201474b879228543ab83c9083e0f0c5979327051e0d54999874b028a0574024827d05c51d2e5978163083e06b4995874aa667107c0d6804302ba0514998c27d08094c9e581841b0eae4c9c9988764a64f058c9938876a6631b245dc474b880a1004213876b0e961d3c3a48ad9265f0a1432d531ba6362852996c04302b94cae44093298f6205fa993c7b502fd4c962e68634a64718d423185ad03c14c8625b8edea63f434498ec3c9142a0f0c98dcb5b165e2f5c98cd207086e058c1b691b78e9e46dc44047db8fb61f9a98bccf718d204446d653158aae189a989c42f02ca4c46308845aa61f025c1e3816d2195455e24a815b22ad4c3697a84dea6171e24365487b90f620c2984c00b0135485e1a49216a60f02dc01253058d86142a981c5610de21d02980d27d0a314bfe2f58630a5fb42ec94852fba4e620c297cc05d243d4bde21f8400a5eb010424f52f38912180223cc41f06a210fc23c52f18b5214928eec7ed0fd6458444091dca337) (ReplayFast.packedGroup 6 0x10541958460a9a710cc8af85e522f94af62eb92bca9a3054c0ad802490cb205c432533f8ac21bc431985a90a554cb60e5932d03994c9e79192f91f5140a60d68421264d37766f78dcd05323772812c64f03e6195499f4fc98356034c0e64fb19f623f2481483dd20ad3ec68128fc507b23ec2812c3df07b64092a67c28d0c8208229adc01b0afe4d6aa66c6c70e2148d62d69234a997411482785051afd53262d285b10325531e32086490d4153160b38148a98716942d88194a56f16ac95b54c1a81a089aa5fc5ed0bfe0722686c3530aca4972684c1ab09ea02fa683cd0d1a0e0aa46845491895201aaa44c0932922522251fc42b147d52f627384e10cbe127aa5dc05900760272a5cc5d10326065404b83cca96f153c2a5853513610f9643f87f107c952d631a86330ace1ddaa59c6f1258152c636f876f23b24da2a57c16d01220f1c0cc48b581ee431a459c8b3116a0092143c28704fa036aa56c6f121ad102e205832d08b152ae2e6855b0c6552a62b186330b5216b429385fd03bd514e0b9814100494e5e32781f103e6195437b8318947f10a42168a3e984f0d2c9cb4be197c2309a9b1c60926c549ae0b2926aa81b07c4a294a41886229029a6c6b528194be6148934ca4a718349294fbf8eae462a124c24925f13cbe3398fbe83f700fc79741e983d207eaa53c16921650f8e2e383e2a94b0f140b693fea73f14ac29484ad273d44ce2bc9132a94743b430b875922d6068c2cc85e6a33305a40cc919923bd528624293aca93f13aca00549786b6525aa4ec40d26c5526e75b84551d21526681a8d710a0a40c29b2c1a726c950160d39404a92f108c06b82e88adf04ec09a80950add52561a7813ea6ab0d6c9aa5493883e10fc23b54918c9a19143508caf0d39523e0dd81b92795523624293e9122d4b4629a92d0a7d3183c9f4548b8b8e182c2c14f018912121c2b180f10a4d33be24284870c9a19142e6856909be138404a869c996733bc659823504763c02849c7610c013e66848900b0dfe424a790c255040933be6778f99045a3d7a657c56b28f521366558f21109a3bf411b8caea913121424385d109c9521e21c94858ed6520e2d081d6a90307dc9e582b327b50fde1fb8600a8ff51f47dd82a91f3d51f6148829d1fd14ad6221847c9fb730f423e48fd9fb63caa479c439256923c647885330a8a23ca478c8fd0a7223c29f4c5cb27d151ee24284870126174427054799ab635ec14b8d50a8ef15ac04c4f219956331c790822d1ee551d612b946aa8e7382c1c48e02a4a7158c31b45858a9e494a1f1c60b0b090f861f185e507c146b6306941098a346b40ed4c458bae17948bf4c3d887e453a61dc0090026036a545caa9143e10ec5454c33808e30be331849e984715245b64beb986631441528c448dd71bbc375865a97d3186c30c857497c707d40f984049083300c60882a517f507ae0f5884097c32f8439a8c3d186608b45f54be197c6308c617823517c12f8e61d8be3045e2fa261dc22d047630ea97cc12d25f151c6308845ea8df07cc146865300494f4e02293d2a8db2fec601829117fd51ae3309469808a0812625cbfb183a0aa46014c3f987e0abc625546789624e1aa32c1a32425518e330825d289b00fc102425184a25132a30c433085a2912a2fc6490da9501e14a9406a8bb17cc2f89326a87f0a0413f9453287e089aa2dc67928ad516633f8226a8af1c9c8aa545589b60272a29c64d044a0092a28c679044d513e02e80590635511630e9445289e2904a1dd43b14b5513ea22861d14762c84587c439161d30e661f8c39045630b2a26c679289701741134c378d5609da613d44b186e2f9c1168c26a897512c115823117c1512e5f182371845512635486ca8fb7144485b433d8fb60cf2620cc412892308c11c8c3aa89308cc1158c2e9883309c620822f186d492e3a7924aa88f12c42b754458c3a511451cc433086210b451c54458c3a511458a842b147d511630e8429085e2932a21d353018d4cc62f985f10c3a4cc4228543f8032196aa14c61d28521874a1f8a1f288310e4554543f8c3a10aca1ec42d1459290621d84371481509e02a9426a87710d45a154398f8e1f9c19d5437815609daa1ac0550425504e30d861d282550ce092936ca82702b4a0954318d5a09daa09c121282550be381942d8cda1a3aa15c057284d50a65498a1d153310cc54c54278ce20842a12c6f927f5508e0568100a843015ca0fc66f042150768c6876ca8372a8c54f85331539506610894178d1e505641787d6a82701640805143a28609da624cc49187e08e461654118b9e18d2064c033091a43ec064540f805634e2a06c665058e1b629c3c66d270d501e0549406a70f4e1ca05c0311a7150262679108a80f1ab419d87db04ed50162239364a807035c0e35401894614e428a53ff8b9e06529fec34f08ed4fee35786d08ddb1bb42558524a5c314dc97053f98b8214e431153f78b8218a294ac6df21e21d3c94a41598b9602240ac8192a7eb465431253f39aba3c6415a8ff4a7e3010432f84d509394fbe35a8665058e1b529f6ceef1d3e1c2477553eb858e4f029f4c1570b094f9e1b3847c9f3b12c434d4cab995608e4119823d193132ae7ce823b045e32aa9f2d3e527ce3fe27cecf9d19394f9e79382b11ad54f969f28f47054e36329f2c2a50556))) (q (q (ReplayFast.packedGroup 6 0x3dca805631a072413c1598f3aac5f16dc035562d84460c7aa66c68f091a2014423529f81be4a7a9dcc32f29994a7e94f859f0a3114563df90ed103e20c49dc8514a397196c86891ca83ab075494f85d9103620c491f53bb8f7e43b440f8831277558ae2528856ac531a4c2714ce999d23d541168f94a3cf0d2c8f356278696579ab12c5fd039147262d8816b23914e861a293a096ff152c5bf562387ba3a1a915c0dd24552f8e0d68be2ac430a7473f40a38296028ab0fd0f71086056c2c5561d9cc608ac73b5587842e561a10ec21d00d5586e3be8ed0ac330ad474e56178b52149ab0ac3cf1d6d584e19d9117041958463fa87d6953310ac54c550b8892542ab07d2cf0ff9583602490f6ac170f5475b5609992e398c1168e76ac0f09f418b560583ea07c41e04a3f886628fa5a4c42b08662d22b01c7051d7558061189426abff534487f55fd83ea07cc1fe485781e2215aafdc5cf0ada493225dc4a30a6212eaafcc31d2bef018c11355f58cc6160aaf9c8230f860752af8c56b09cd57be11d8e62abdb10d48bf55eb81220d9409f55e98bfa0732af3d38f02695796360947905460abc7cf55e388de11cc761517f8c0e45faa6ec60729b9536e02c8024a17b17ac85e54d78c8a0092585c6c31615257619b845c90b7216ca6d94d712b923ce0d188f2abc31064195845ca15742ac27b487190e21fe23e0d5950a0d075e3e081d6a56714c495955df86621182aeec24d0781491e9238316abb711241e755d9a3265742aebc5690db5575612c8200aba7099477055d18c0e1892ae7c6c9018a4af498e45e18c121d942f08506ab9b3a8464b82371cc5572e3ab917ca96b173ca5a55c98eee46b2587c43b161d56b627595acab8f10840e555c59ad6332c0828de2ab87112410b834d063d129e3a984a6a4fb037c275927cab830b14a8c55bf8842073aadec6630931456e1af89da8817456c20555bb889240a298ec60908324c72adcc7850f3956de10b826aab6b03540e355b38b9a156c318520585ca0b8c360920490331ffc40c527d83b649f4ad646bd8d7a13daad8c33708c145768ae81da8b33037c27586090c2e068c215875903b253643dd8599104d56be2b086daab5b14dc28a52d38a9213ac96955ab8c1a47b2ad4c3a30b79569e2e684a50ab61382ad2c32d082a1182a5ed4bd008e1382a5ac60d29694c362ad84a50b9a4c348b755a384c20f52ad0c79b0f214cfe078933eab3f034c439559d869a1584acdc6f10e7956662a780c50d8e142aa6cc61709d6037c29b94d903aa1654acbc8270f755656245948aab270d1c2b386990e7956461488f4696871d5c3ac8b42a9eb1824a7a47cf83d601543e755838bda560aac7c32508c1563630484190d92562e22d915f2b131fe42f28870ab0f112418f5585842e0d2c18b4b5fab0a2cfc2198b5eab0b10ac21c8b8eab0717fc0e75399a9424e6486655818d06089aaa3c63f2a8d40960f89024a127195c329848921251a6e9a0869aaaff07e4799537d877e0edc3a8837c93b7024c9be493b93b601d449d52a7809a4a9aabec43b27a955ee24d92b90096071aabcc073192d55de0508c96aaeb01248935573871e3c5aab8c4db0d450dfe0d4837eaadf0124a8f556d8c82190c3b0556b828a0df2963c60f0b1643fca9392c6aad33cec7de82992071559e307858b21fe071ca93928eaacb4424a4551b38b8e46caab1c4391d6d55860dc8600aabf0cbc0628d66a9270d3ca49555d895244caaadc2a51ec5556635a828c966707bc0f982e28a1b108c36b45098a1217542864b11962210e421a8b3296232d7c21d8b10aaaf086418d55558eea1202aa7d54f0cc618043af86d0a4871334921555384420f02aa8c3490901553e33186b30da155366138024aa971ad436855498cba1a6caa3c6490da15516024815caa87325c9d9d3b31d4155063b9835d090154fe3b1909e96171b2458554f7868653da1ddc5ab0b5a0eeaa9ec21904d554ee03b8180aa73016404c553785a61b5aa9acfe920921c0c8265533857e5462a98c047093d4b7e0b092de96c71d643ab8b6287670ed41d985bcaa5f1d643ab8b5ea0a33fac8288703209554b616c86d6aa57169c3005529842e0c5aa93c6630b15549632186510da1548e02c80e729a1548629993b6a5530254954551f8cca0822a8ec27d2519546e07890d6aa3302c406d551781e204eaa8ac46f1d85544e30794e7a1fe539aa88cfc71f560a94789550f895a14b2a86c60f0c01542e13e831caa130d9c23b525f8aca1bc492f55078c361294899550584fa0c62a81c6f10a55540607e8024a9ff183c2c554fd8a8a153449a5299a53209baa01c42328054d562119354a95b1574a5654f58eb253d2a7dc1f305c953e6366865aa20716ac8815299a532026aa7bc44308ed53d6209931ca9e70d4423e54f18d92031428554b38aba52ca5bfc53316fd514e0d390af03c602b4a2954ef8cc64d1aa76c0f1063d53ae1fe83a1063153a6294852d094a15daa73d1090b1526862a289a0a9cb110c9fe52178786485aa71c4a9297953863029388a9bf0f0c1b091cea9bb480c8da9388a3db06b406b842103992c56196845e949b05848f64a3f885e10ac58a4a39947228fc526516f8b9a156c8b754db90b60cac54454d989d6037c0ea927d0a29535e199832d151147c620491f0a9ab) (ReplayFast.packedGroup 6 0x1bf42958c7d06a20d3c08689b28f471e8c5f74bf18b9e18e23d1d6e52dcd00d65f796e5006a392c739945f071a39b236ac28f0da9092e60283a12cc500d617c86790496397c7578c1b183a36ec01a83a100ce0944a2884c521aa324c17782fb00a23b8c76e8e891dde12d408680ab0a22038c3d1848e97df5b947018e0b1c0a0e846d28bee8f135b84b6a967d2dca0e2c7018e050f122fbe1258e188ab31bf42ac47899b4a0e9c7088bef17e219e403382ef05f6381c70d829d22421f843c48bef17e2131486a8e151c2613f4a244da585f236945f78bf10cf2019c128945118ee0bbc17d80511c0e386c262829d1c2a043428887a48ab314442ac44c58e6e131435140678b5a0eb403356eb9d023b141ec83df1cfd5aceb598e62a8bf0b5c32e872b28be5b8ab3fd67f224d5ba61a382029d030f641ee8e80adcb19848938203008a0b3c0e3567dadc2399cb7296e9074259f474756e98cf219841138009224d59f6330967d224d019e034822700ce16f2b72ce4f07263822b6ad6e10b5616ecb7283af2daa064c1e856e5adc2381473396e50cea1a7433096e78726392ab72c7351ced5b8e3959154adc309841278e6689ab1354b654c2398462642b6fcb6d0a7a2df2b6ec01300160272b6dce93045639b2b6cc1091a2d4f6e7508dbf020e34aa9e5d3cb27b60adc1508d2eadaf0eac13284690799512637e9448adab0ebc12856d3831e137405047a58156452c07187a50fbd5b463eb87e12d9f08440028276ad9b3b4476c84651d415b2e32f86a0ad9317148eb5577820601ccabb56c78ee64cca9afc44726bd5b1621d9294ad8710b43b6519982d206648cc8129035f06bc0ef56c19c1a468475156bf82ea03fc0f245ef8ac617bab5ec44f24755aee0ab93a6a96314d4a5856b988c60f3ab5bce3f070e4082b5ac22d046e3ddab59ce1d070e3acab58cce1096e4182b57c01f0022036ab56c01d001e036ab55c4f30a595aa6381870921455a9e00596a6a95310fca5456a7816e59b2b52c53f0a9629a2b51c41d27415a860f781f10792099a9e8c54d018a4a7c9e8811cace759cc729569f84e6444c107569d803e0074009921aad3744a417490f6a9af07bca6b9126ad335a6480b870120215a663828703212910d60d18165086a0772b4bc1eb091a20143e856959caa0a4473f53f3a7e60c2417153f3809244a418482e89a6b4fcc69a569380ea152464756918d760a32b21c191033205542d885b502d6590ab47cc13182a1802979c61d034e4bcaadac1552b69145e40d918d0a2d066e21987570eda066c90951eb878a47aab46c60d24f1458e91d937708c6458ab45c1a727264a140ef56898d6a1ac4201568785860fbcb3d837d0036533ab42c03f040d5a0e01780c6ad0308e4a054f379e2e3cdc1198ef69c470e2c71141e3834e078a9f9d68127e60a941538d88a7e75a046b382b127e55a0615982b50552357269ad6811a6a34c415b93f29a6b0ab469a56819e4634fc1558f42ace73a4411c8ebcabb71a0c96a54bb887e576a1cec74f073952a61a1841d08ed4a7e302854d0c4d49e60d3844126f6107c9ac932d2726056ca2945178a32145c2ce92788bdf03bca5485eb0bde149c8ecc5b903bd2e7e32e86a08ee30f148f145dd8bba1dac44088850b4645842ef81dc8bbb17942ee8b9f03b9167e2a0929f106259cca5d41d983b607642cf85a10bc6179428d91d90ee159fe006800906f6192c113567d80920e2c704567b801a002c1f782c3051a59e6328837cace306b48a35645804e1414b1dc4b7091957ce7618e9108e63ad271dce3b071e388a98ac43123ca3efa85ac429216947e619b91f926294eee20b964496b310cc8c690ed2ce12cee59d843908562e0a59dcb3b08662d6294fc81b21da4a7a2c7c7bf2776207c2c78518a977189c31485d52be54f1e3038626947f4f1c1e74a39947e28e20dac1b52c754ab63a892aca93b0484a5d543f83e250fa90dd25924354a4e304949ca2d310d48b444bd8b3a1dc2250c3350d12047c25e80dd09421674949852cacef181c2e188350f6220cc8b687650722480aa43c1a3231a43b43ad9486aceb10cc36f876eacbb0594b2e55f38b2657cab39c5d90c4d57ce06f95f30a2d59ae939966aace307640ed85e50b3521b62a993f68a2b20c428a881b10d91dbe876918d0eda1dbc2f294828c2310cc3fb87fd0c2246348d293430b3559be3ab841722f559b6174912905c5596e20d965a9a6b0abc69a566b9062189aaa2c02300220572557c1452a89256e4ad8073155d59a633087b6a36b46d40be56678eae1d92b32c95f00e62acab31c57f0afa0dea989c5c326254bee3d787b121da20d497d56618f5e060ab2fd1a522c24bee9c485d924250ffe2e1816108761d3c97d8c450bb20ffab2ec74f07fd596e3628764a9bb170ca6e52bba5762212b2cc0df24d5492640d90ed01be076c0ec859f2491595e0b081daacab170cae85653829643fab28d1930c5158b6224962d2305593e1528f5a8eab531c39e467b8cf61d52ae0c0452b8159360828ce4ac9716b41e0450b8d92142a979c57b25e5592614f8faaac8f181c3b256458866116ab21d0cd0c0159064c5963f8a822da2b1ec5530a72263ab1dc36f298956fe0d695beac731d64b1bc6072ba258d68648764a37f154c03991beac6741a43b19098aa03)) (q (ReplayFast.packedGroup 6 0xa3cb2296ef1d0d591660e8e4d051e5834bb38c81183a393414790f51d06381c9e48d152c8a200c89190f7001a080c3218e7d1ccb0e2c73d837b072a0e84732821380aa19bc11a8212aed3307472686c1051e5d1cba2804521ee1b04ba397451cf20ab473f81bf183a3934bb38c811c0e44ac8848e82a25730747268e792256202442597691cf95dae330910caed308a4120825b1cca3a1c33784b70e121a3a895c029051e307472686c12e8e5d14022848f096e44ac7435767983a3934bb282591cf95d961479763807e43dab6bc71f2dad5d8602d81870131132638f84c9006a16f410596d7adae0c82a0cc22f0cde015ca0c575f89624a3a60ec29d056a34543608c1d2c415d76729829d1cf95d6e402882f091a1b1c34743f187e2347468a82a11a4d5d667268e5f05423952babc047093a43fc24f5621aeae0accb1057579d120a64766575584be06241ea5753837e381a790c03f1e415d4627f811313315d3eba78e4d056239faba7c29f05363952a93c78f28db448c0f54bff9d0e0a7c7654b8784a639f21f8c3f11d120a7c76643f1856e0a8c73f40b5851e0fc45ff80b52e921994a9387b7007e2e1c14a8c810222544c4dc4b8797fe02d4ba49527007e315414783f127825d344dc832b065e045c691946d170e1d2c68d574d8cca1edca895749ae9234541488d10ae930a9c14a8e4cae230a5473f56959a3a0a4c68a5527851e547c1f8546d8e5a34aa05acbff07e239e468b80b50c1e26e40628bb88923194436c40b59a2e0a6c727828f0cca1edc0e486d70db21abc74f8d170536393c147951f1a2e0a6c727828f0cca1edca8986f91c120024026803f1d2e320c4dc80c52df6044c2488dad1d32200c05a8729105a143c85b8e9a97ff0fc41478bff28da5d24ba69695038a06f4a93911d0db15a56b8882932d29549e0e29526ae9b30041488bf8aa4f06fca938e090522380aa93d5270726393aba5c4b10135549e14786d7037e549c14889b92e9631f401d974cae97045cba5574d851e06fca93829113721b5c06d80ad1b4e043cba5ce5b0e5a398aba4cbff1cf239341528e7f183b06fc1c98e0697ff07441f8c28f2e8e5d14ba48bff183a306c744829305223b3472f81bf038a011470c927501b6006c1f8838b1d5d2ffe14782ad05520a5c7268bff1cfe2ff402281bf038a036c93a801b07e25d2c73d43f187e21d1c1be574b8716381aba4c28f2e8e5d1473c8e9d1806300414e82a11c9e3a4c02281c501b649d400d81bf1c125d24886864306fa5bd2ba4c1bf1c120fc4b7a5747ae8e0abc1518e78ae8f3a2414a8e9cae8b345c69382971a29576e11095da8b1343d42c44457a3f6115aba1c5ad2e451dbe219876ea5371f0c44387bf103e037c94d516b8b9a156c97f92c08f7721fc3dd875b0b3645aa96cc48f25b207a2ba0c60f03915cfe219876f23e95cf603885a12e7716440c15739a4da026c01d81c8a75f01349d7573781da48c2b9ad2570b7946ae2199487081a46aa0cbc1570b96065ab99c361012204d2b98c4a30a7a1462b97c76522ce1db2a78c4eb29e1458e30781570b96458ab96c81b25655cae30594aaae530c8c23b411f8662047ab93c53d24c55c9601f8190ae4703b486c572182d2436417e923aa2bb10cc8ae93baae3f105c76846b78d6e13da3d5c7ab0ff95c760d1917ea71b4e34b6a9392adc3069c20f84412dc15c6e91a8198ae334e8c9d257178b7a13240cc56cf83ea07c41db48518ce21ab4b67463ba2464414877863b10a133a6b8b8efb046a33a2b8bc1f7047633a2b8ac43302c249f2b89ccf5214212dc8474c61805a3182b88ce791d260a64727570f8cba1b42b86c09721955c2e3e9830926f105ee0bd8624a29b43cc35a914d05195c26206841915bd5b9e35596e70152450ab83c40916b55c162be837cae071a8c130826303215c069648b88adff05a40ef485b90b62b8cb7f8aa5065e2552b7fc3270652264aae3c1ad2b8d5bf60d681c8adf7345c0828c829fff3fec7ff86fb1ff9202e32a84f680f3202c3cb8078adf312dc06456f782d6017ab7ac38b1d1d42ae8558600816b02d40d38100ade35bc472756f385463c12b78ce790536345a97cc1f103e60c6a8e4c16723913c2e2e794ae9c7738ec9a792f91f4138ee78c8f43052e3c2a0d8c1b103bd218e4318e3aaddf095c8835435805650d489f8d3883f70b3c0fd56ed87de0df2b73c2b528155b9636f85430eae161442e919f903646348cf859d0ed12c0636486c316015b86306939303965b560219452ad7f0f148e7567d8a96189a9b0c77326c153ce22394f2acc7111c23b53b7a1924edab28c75b086e0f961b683e5240d4b3e2c892ce8b2b181c219861108b5146e3dd87bf104e207c2ca851aa937112482c545f88a61dda85ac6070b86583c85a54378b9e493293bc2fd062a1d02308c7f70c2221ac8c691218b2249da86ac175215d386e20a882a9c23113cb5f440b8816481a6d2c447247502160b5808521952fbe8398f47053a3f1a4cec5c32ca2116a415c4330ede46aa241c4831055256ea4d8eb4927710fc14647a39d6a0e4470647898f12256c03b807113391e2649d8a02898b1aaca1b424b89fa12d42464035adc25b54b3e96e50f122fbc01a87a305f6092c17c867907262fec6d38e511cc2019c26283a11cb601a412883cd0a22) (q (ReplayFast.packedGroup 6 0x2b5a8f2c30105fe078a56bd0e112da438430694ab15ae2b8c19b86f90dae1b0c74e8369045247941ca82171ce63afc130825304be3ba472f8c930cde50d28f2c3cf1d7d2b5e5778ae3066e2bdc3ab86df082e20ac51791e5084e10c4857817515ad47968f2876ca27f44fc0f551dba4662c2221bcaed15ea476c306923321c252ac21b51e3888e078a21bcb090c1247343618b0d12da235446c8ad915fa1d5cb7296e10e9e2b7c9688437020e52c28edca3515ea27a42e6860d21c248cca558633161a25b45848afd0a5e1d5c06f929b2dca49ac9488323066a2b6456f8a890786473a2efc5df0b4546ee2e291baa257128cb8a50ef81be14f42518161250e5b227f2c44308fd3df67f28f7d04563cd2862d463191d3dfe75191db1d69021604991e3010a06440b393bc9ed700b4b1d445788ae5b22732cf7f04723daa690ce4b047239c260ec2371c952ba62bf85790bf24cb24b3c03d02b92086025849a87030e0474747d7888e47023d3d161254113262ae92c087e3192c35043ad834e4e4cb4582638086072a124c3ad075e576a0c2c9670309091e12385392411091e574853315c900de9df874a806b00dc01a975c83db197c9474037806a00dcb228eb8806b00dc1f882a3052e0a8460e86c1051e00d4bac8ec71d26094c87a4035806a07b4690882121e907b688682010cce431201ac0351c9e344472c846f008e1e9c1248e5b01b607140df80b3015a07b4ba98229048e392c33781eb0fae20bc13184b10d1e1be43bb8e6284c7126c8d985870aee15c42d487250a5907b672d8c7d099e07b2124c7a7008e2fec5fc826318fa097cbb084c91c960174124809d031e130c433c5bd075e5602264c25f08de505c6d383690e0e015c3378867042a1f5c3fa87db09923982433c25f08de0e541e642638e0e12e41318da710ce0be47258a570602398252bc66d0d1e51b44224867846a5db2131c06d01ba02ac029810d04c51e9e081812d024604c463e8da71cb602ac029870704c7098c7308511216e1e9c071426398fa369c25c826305f6392a264c7231cc5098e33782350d1e505487740358992098c6888e5d006a39623d3c7f50f4d00d6727846f04c21aac01a8a5706d100d6727846f04c24f2472d806d0206048c6d380ab00a6219c37c871f1cc2144407187a70fea1b9c33881bf0069219e433826108de06fcb8184d11001219e23795a284c75b5c74b88671a2d00de1f882a3052e30741478e65006e098c89592812dae345cbb58e9aadaf094cb7782011a494a0601686ab1c9e344472e846f04c24f2472d824b1006441452b83690246369c055928104f54f2639b813106d144ae895975c80f3014c01684b50496043403c512b806e3af41f882a30d820a3c87c96ef2e8943e6147976a84c700dc73283f105460a5c147826321f2320c62a9475192143e6147946303f63a6a131cc1d18fa307401b8e5d051e0fc473282971c9e0a8c6888263025a44ac87c8368a25700dc60e8e5d07e20a5c7278a578e6a398a264d12b17f22fec7278d1118fa3974237825f007604b4bb096d306d2505c26480a1013a0174b6b96f6899311bcbaa84c8806f39941f882a3052e30741478037096212dc2598a5703db07b4895d12b040243dc01f8c54a257094c12c8c8283db393c6888c7d03da097c01d96dd01b5295e52b975c9a0b1ce43bf4a57806e12dc73283f1052e3a440fd8c8683db04b40988c8e806f39941f882a3052e307489580371c9e080468b4037a256399401b820107e23994895803705460a3c87b81fb00923154682976910062024891884b03d6344c17d8d290df619b434540379cca0fc41518c1d1a2207b4725803705f2369c05586ab05ee0bec72b8e610df619b49e484fd1cb6078cbad8803220a20b413d86e51cc610b421c84730e72295abadc037091d5d4e23783690e72398a9e4c48d0df6200c41690b71cc6144423987770e72396a87cc4731cc507b660e81ed18fa120e11a90f883db4f243378c1d07e20a8c688912b1cca0a3c729812d08de505c1b4803b2ec2082c5fd8bf90d56071486c81ed09fa036c93a8e5b2dba1c9426c84c7064216f41d583ed08a107b60f68482a82f00ec0969284a79330741f882a31a22399401bc0372ee144ae73283f105463074a0b802d006e5dcc9e4829704aa44aa9e4c2972792320aa0bc3f1052e3074a0b866f2ede505c337975b183a505c337866d2ecd505e1f88297183a505cbb794172eb63074ba994171b4e5db617c8e4aaea708a4ba983f1052e3074877976d108e201424757739a225dc60df8e02aedb08a434786fb2eda5dbe7278e6704823a42bb6d75b2ecf392c17d8e60aeb7094c11f8e6aaea71f44bad87d6a82f08a487c83f1052e307489593c904aa097cbae53c99c9e0964748512b98fa320c1298c869ccb0fc414b82a1183a1b04bac8e931cca08a412a8257047e32247658e6d21f319bc25b802d2d2e07ac36394169ccb1b0460e93c92eb1381e0228b87851e43da1f8cc1d0d820a3c7268e7d170e0fc473f8045055a43e473c4b879cfa5d9c7418b87183a3934360828f1c0e09641298c812e8e44acba997449c0f12c487b8203001a012401f86430cc2381c6408e872ed2200c8918e64a7930a3c9e483f0aed300dc2475767983a3934b22c28f219d2e1e60e8e4d2ed22e1cbb48c1d1c9a) (ReplayFast.packedGroup 6 0x445e2a793b8a18b01fc8f34b0f88662c3a111c223077d05660b4815901c93f9e3ae92ac9f2b183c24f4f71a6fe07a279bc04718664e6c96b4efb85520abc6884ef79dee3bec78f82331ea93bee117822b20153bde7ca8f7104723bea732cf39055e34ca4d9ce6513663cda732ce651ded26ce115822f1fcd078630e86010b620782274c5331365007e0f9800b003e02dc2745093840643dc320800b051932be21190f303e61874223937923c602dc07f80f901da0bccb48828d002251bc32886b5195e424c1be81a7215e1f5c2d8874b0c02388c0e2804d007e09b488b90c505e607cc07f80110fae1d2c23f86990ee943167118571218a3afc27e85011ae9431686289b91a46044474c511783e603fc00887d7177142b6a7e893d0a922812849c61d034e42bc30685b10c013c2ea63873a995f108c8f180b7051a111c9bc8caf08e23c2a7d2c53729e13c2e328864106fa080c7114cefa7da33bc37f87031dd133be74e86fb1d3532be6d291e3088e0bcc23f91cd07a11e863d0879898df0ce488b820e921f069c02481ef26f2078491c85ad02ba451ca50945291e33bcc6df85111dcd23be7798ee70dfa3bc2463c53d25111e1e2e6932a8ca715ec849464d8a8648222efc101063d167e01a8e9c8b1f46749e3450b8dbe1d3c3b443878d121e1a0eac72f1dcd00460ea924111d224141c3850b123a23c43029159117e004447d948111ba189c418927312510046285890f070e0754482924111d224742e089290022248436f92f280230d4c49485c1094612c427586132a4220c441a883d21da206c3ff94012566037436e801111ba05943a785df2159004649480110c9a1914ae1950b118e1a8446c82052ce60f144778433064a117a285c387120a075492088e9121e1934322850b22b223ec45f89290b1e237478588c70d425054494890f0ca6193449086f70dbe1a24775458f8a1623ec21d92952bf62482285ccaf19dd0e1e487924111d207547d2891d120a004432289170c1e47b410488d9035a14cc30288ad0b8613aca908833106a20543d88387083e0734060850a870f195c45685c3004623bc20a858f11ba0dec1e792f71d460e1c729458f91de460449488bf086626720eacfa5248223a40ea88bf0b1e0374911458f83aa22fca46890f248223a4456891d112e15042c7844d0c0e48fc418883d231a1ffc3d68929253a24842cf88ef06a211340d9841f088a598c85788dd0b5a489ca50874b118d167e7df88dd0b3e231c08fc071023d167e10b834d2a0a535446c458f8dba181c91f883110364da448241d5a91a243c92088e9003e00640e98101112e22b448e81d50dba037c2cf87791b7d07560b080df0a82163c0ea459f912e167c44b88ad1252037c36f8921087e0d4418e827d11b231bcac383ff11b931be456889700220064463809900e20c9c6375241a482243c7d2891d0c0e527c45f91cd11ba501444b8541257624a2a4fcfa5123a181c8cd8928a913111c23e4fa5a5be245a786cfc11f4a0a9478654818ba252bca4453218b924eb2920d2412642245aa36c5910ed54bce9da92a325654906920892111de243c47d89292536220c40f90f1120949064779241282a183448783d70ca6195c3b092f3120a225c2cc88bea82b15b436d8916a48323ec48e8905121e1704a9088311036527c06e90ed0c0a13ac477941511ba10a4a369241117d51b695290b511595056a519231117d4f2e0ba81e4a7930a5469553bd9f8e3fe414b9072a6431724a5052df8b8e5282753d1cd16693a067628e811d4d12f606f875b0a8612f271cc1a325bd388e71c83891c454c3ea4093caa58b0444a03511b8376446a95dd2bb240d1efe22392388a330584a6c44bd8f86221c3df881f0dbe10e425e8518a583442c61b529b885a47ea435c86b08b54a069908eeca3f71d6c36f876ca3eb0974b4251ddac425d62478c52f28f623c28edc5f70be216f28d5cd331aa20a746bd50cb883e0ff257fc6cf29f11fd63fa87e095f712dcbb44af797fe3492579c10718a92b866408c8507ba322256ecd5b1a660a446a84adb88465502410d2b91042072251bd5d10b224952519c77323a528c664f82311df128bea028ae293cb1b7c8cf496fa3f65b224b5c9e521b602624b4c56d0db5250e1e292c491e7173c3b9932a873b05948ee839c894f03bc86c443d886249cc8fa443795da10dc30690e1295610f42538ae311e62bdc4b78aff15c21664870860d250228da479c43715da129c571843d0c1a52ac870923311e625a44a192811465250e571860d29564384940894314620cdcb72496995c62bcc4b48aef145e0cdc36f81692476436417e83151d3d23cea1b852f11e62bcc4b492c115dd23cea1b852f11e62b744b5859915f523ce4798965290e21bc94948f3866e4b048d58ada894f10f4a1b852f0c1a52ac87091ad23b625b42538a35161a2bf494d88f315bd129e0b4923b08ce0eb221ec1ad0c1a438491994370b9e18649de8ae326b2107c36b8155039a5abcb5680db2a3202cc21e843f251910f61e2816d261e10f486590f70806133c26d85f70ebe19a425391caa77b114ca5a52c188664822943c5350d861d5cb3386df233e21ba940c169034e43642129377039a055494241df82d203b40ef52098dbe4a6c06f81d8886f10dc5764ad781fe488a21bd1db086e))))) (q (q (q (ReplayFast.packedGroup 6 0x57d4b4b5279a4f2107c22095fca5bb173cb8a512f83e607d4897512d8caa191c89651d9808a081a8d5c1f503de0e0a7bccce11e8e08ec8374f1f8546334a714ce291ef138ce719838b1fb105ee2e1817a9e235b4c7dd91ab05363ce2786c5fd23b130ae7868c2b05323c42615cf1f1e7d30a696e902097e72fcc1c58c2897eb30ac1c58bf487e3190c1f8534f87924aba99ac0d50126174491b92c929c54c9e1c98e1ca5bb0e2479d4fe980aa19bc9b94fc599820a6465b433f867e50826abcd571ff259246b54fa1896e1f3a6abcd571f8e0aac6ac46eb8dd60c627cfcf3b1f3e09447f5822b1f053e7e96e8cd49e3f3c341498f1e9e233f041488ff09e0b3c147888299054a39e2788ce4f05263932782ce551cfe0a447494e3baa2238ecac88ff89c774cd41498f269c4b121c24485250021356e71d8d5b1c4a0a4c1568f109c4b3c8c1508f049ab738ec9a782b3264d352e6a58e251ab60ab46bd4e25856e0aac7f44d4b9fc235c4157903498c702c41464af9816e04ea577caef1e623ed41488fe095df2bbc7cf82a51e112bbe14c82931e2d2b9e39f86730e85091e1238af915de151457346eb8de200443754c5998b208cc1188c6298b3316411e8d4a9b13316c6a282351ac9355e14a82931b19354e7d08d531aae0a546c44d579aa63f141558d569aa70ab415782971aa538867128e20af0b19643a8978500495e1e1b983c0af0b0dcc3a4561dac3a3a82b79c20121ee00fc09a547f9e265bcc7934e2ba8fe38aabc1cefb016234c2794cfd91e520aa480f537d806a3afa715ce2b1e2d0ca60fc83291e2d4ade9be83bf028a4adabbdd77b07cd5d2687b960d2e913bee01a96191df63a72b0cc0351d113bee1488e5e9a6334c477d8e5f054e349a698ce4f2c32345a697cd2f1a613eb614a8e329c5b38b41c58facaf03547c69f52f9a47a59ec1044d3fa5f234fabbdcfe3052e40fab79c291052e3d8a7d4c291054e35626a7d77b1e4d34c67d48d31056a5bca698cd31053a353aa3fd47f1e120a5c79c4e259c3e0a5c71256b7ad6e3ceabbfd3410d415df6b488600aef73eac14d8d6aaef3406c15a8d6aaeef350c79382951e2539967328f16a8fb0abc79c4e3f9c7e0e4c79d523d8c82190c91e828c9c6b0de41bb865100360a32717c29d1c6938aea3e8f9e9c3f38bc71582a91c3d5dd614a82971a1e07447245773aee60aa41578c56aee732941538c64aee30c8c7ee82a9054e3682bb7cee91dba12cc771576d8cca1b42bb5c1ad08055d9e7358ebd045e394abaecc7d045e31fa2c7c5570b1d5d6e0398a20aeb316b49955753a77e46b40ae56eba5865bac863ceb5070a3a8a07ac0f5218d45061fe914108054b0e9618eb4add71e8caedc0492ad6190c8934e819d025bacaed83db1cf55d463068636ae9302240c857478eee18daba2d685174548760d3921cae2b05a40c94fa99a5e3c8c7d4829b1acd5c1622e87f70ffa5c0e8c691a5146d5bc637e87051d395b06b6096dd8712394ab6bd7472e895b4e8d582a3056a3c22b57cf1707123f62b53c1a3085621aa958c175089e4ac2b4bd48b229246cab45c4711d411a162e2880f0f621a12b42d685021e045c6345685990604346d64ba39d32323c0888d2294cf26945d180df14cd5a0611d8d388f9f08d401387ceac7700d46938e890536397ab1ac75724d558b633082570d39588633282dd0f6d57b62fd85ed25e34bc431955e590c655ac7bf55dbadd63a92ad1d0592b46409aadcc1f103e60c62ad1c3df1f8d4ede2a593b726c55436a868cac8c4758d431152ed87864bb2ac3c1a32bd9550632f85828ee305b43b8550daa1a3e2aa95c217078154860248206a72319949c8550d84763be2a7ecf851fda08ac11982311e7a415466b803f28f153e62bf9704a907520c92a54f1889a4ac2967c75b085a116c8be92cf0ff953ae1ca83d28d4b136c35254db8dfe1aa428286caa9b308cca1054b5846656e4a1054a38af216bc2d28c2f2b7a0104273549f8e2e4fea107c671041d520602481cea8f3096c10354758e5a1b42a37c041185d514e117866f0d1d50d625880a0a82b15e42bf89678312259a94ac4b725295006029810b00f54fb63968576a7a7045c4ab457b807615ec2bf80ad29b54ee62d2952aa73706fc01281bd0291156608684fd0ab14dfe338942b26db58443734d89852636227d0d36d1f42353c1508d5c9f430adc1518fa0a6db359c7d4829f1fe94be6af29479052a3eea69fd5e51fd134be69782a7055e0a547884d2f9a5e34fc1488d569a5f0a5c1548d2ea5ef44242c152f38aa6155c5cc52d98af2543296bc86307d2388a95dd2bb0a9e152c4cf52bb9332155c5cb52b38bd61492889d1131b2a4224280908ca55b12d4ba845218c3616bc2908600a227444c84c84ff1b41444e27e85051b312096338943487f31ab40549427222609da1fbc3f907ed156612584b5100e20942ac513b8ea244ea56ecadd255a3c5c14a8f08a55b0a9c14d8f9ea53b5d24b7847258e4a4db2308c4330c21019e2dd8066a52b00b4b4b5289815a5a9a8dfc5c5237d3dc601c8f70a4830b0c8494fa58c123e92463c5c5118d48fe01c92d8a4730a9cb4044c5852e131201bc46b006d31860368c60a44f0994b694f019e020042904c2d128e9479e16f93d28d7b02f435e51e3a5f258b28cec44929d5) (ReplayFast.packedGroup 6 0x2a645a4843300ee27524f8d5d7140210e44f84b539c5e2dec2158b529c5f10cc21c8b389c43068cacb4b05a21650c2578d65b160a1b0c57846bb8d761d8270fce211c3e0a44717568d806a3b32b45c2a71ca95a066b88f3105363ed2305cecd0c163952b2ecd711e620ad481a565b8d8a1b245dd5649827e1cb469a560f855e346aafcc2311e0551f6153947cabeb5d8c87b804903211246321849084471d4c1114a0d8d8a1b2450655f18d8a1b245bb533ba6763ad2af3c43b2cb91afe36f86beabaf575c4aa80771315575e0398071153555068689540ab6711d476855ad8eae1d645b247c18a6a1f022edc20b0bb511b6235846d1fc1566623a8fecab2321cca8354f1812657c20d9c1b329e11b9633882112c221b92977c28f05220a5472a92ef1a39145e36f8516aafb086c375557786d64d9aaa0d32f0805529e039807513bd275e039807513ad4a1e3049286873b10ec1ce539f8ce21b9a93cd4a724f14c5e96f93169c4b38949cf553b88de5a2aa9ac29d2dcd156601685588b1358342c4472582561c923edc7010fb52ba62f48ae880cf16c403354e980565a02125c02d0495538e0239242a9bf1744b8b54af896255da52bc23514ad02162428084a39316d48e45317a2c65a32674c06d19d11eee21c87baa4e307ccb854af3a62e5bec0858af293eb1d4c93849d593ea10ac4ea54218d061baa938c5b70ea249c29bfc51126fd31d635089b28dd3041c63a469baa821a6a279d0cf29150a16374828509e5498e2759262a74329dc2518a648bab121c24485d4a7071534b35537380221594712521584fa48528afc16122bd498e2989262a6d7477caf3496b8af225aa8cad195253d4a8e29992a326d547f68be845b0b4216448fe53698af257d488f52a3a546189a293c52700214d8e224952aa60328d453b824914dd4bde4f48249141d4bb6008938ea5ab10b42198a4a8c170ad468e44f18a7a128c93197312b5a13c4305522b8ce60c6a0ccc16b00fa066285ed0bd2b654856afc9504a30b0d648c251f7a3ee3a82908cec72ed2383a8fdce671d3608d464151e185ca4764174519f802a059c96a51858d9e1a5c3a147ab82c2534a08cc07108c21eac08c51178ff616849084865a22e2194acc46bf8a6a4da2279c4f30d7d3e7e36183e69b333bc416c8d2a979b05ac0cc4ad39ad6340c0878d9890531c2477047eba9d215d23dac7011fe5188e30387590822188a1b0c42d081a0d823c5c1111d2118f621683608c171b8c31e45dd9f3e26ca2edc6dd2a09175629680108a2f14fc28b450b829646ea1f2c4310b86116c8bd85d72c1d067e80484b7199500a60b084330eae4eec3fb87f90ff645f48af90ed0ede45b43d885910e9a067c0d096572cce060c90186a900a600a400343618b864654ae842499f4a485498e41818d7a0fda0acc1590c1647845ee92c90c1647840ac8bc12bae4dcc9df85c704924bdc56993551612106c36481f903023ce2124c60b23c20564aeb838706c209243a78b3507865594975424986c2056430591e12bae2eb450c85c50db6158c5e684a3178213ac3ab861523323c04297928b0dba1f5c542816104922d8498c8439166a1774221922a8493056430591e12bae466478087d7150a0d849b9942129c6537c20f843f161255f459a418188e23d0a0acc1592bae5594aeb85c70c164efc36d9373070e158c5e78bc30d86092459b83e506c22ebc285826f00da46cc048814b143617140b181812a6a1ebc36e972c8a170d84aeb838723323c049df8471243601fca9e43e597861b0c5d78ad525ee1a247ae904903f211c458693a120d610445b242498db6158c5e78bc309d6575c5d784a30c160e1c9b9852f0b8e15e430c83e515aa4bdc344878b1eba1b741a7901304563e5c124953487cb575c1c3956525d90e1e30585c72a825a5a0acd5d72332182c8f093731e021b6c2b193bf0b8e0e1c0ac83e517422ed453b86090d860f9c59583c5128652bcab88ac50d1241221f3c7570e9e059421d918510fe22048b687eb27061d921f2c6db2bae0e1c3ab852f0dbe1f045cd84a307ce2ca43a7850b251621fc2f185d522da596c57a83e508225aec5a843e58b8e4efc36d860b1e02575c8cc815914de10ec3ab937307ca2d4420e92f727410f9e36d852f0f82575c2e3860b23c20e1c1a783c5128652bc97b95712ce62af21c3c7570db614bcaeb85db0f6a1f045cd8a0f10522d4420883872e6e29ba1c3c4a30dbe058421c81a323f64c0443f888101ba110c3f8880f07ce0e1c1389585157920a63da95d70db614bc3e085db2332182c8f08f0128420d3ca6f841f274a1a8c55e921b025e088442647b58db6158c5da86c30bb61d5c30595d726e64efc1a79737088629dc3da8b57082210e40d1936320ae21bc23887ef08465dec57e47b58c16575c9b994212d461b6c2b18a132e6e29dc0b08bb50c12575c5d085c515fa596c8d9887729be052c3da953b1589176e30595d726e61b6c2b1852f277e176c5098b2b176a4c643618b5728420d3c912843f14ee10ec81f847123da4f5457e45db8eae1b7c3e08b291736283c3a784a30b8a4a2c2ed88288f831b7c3ab86090d8613ac8cf88130f8147ee21c91fa870f171403b8386aa231af430054e3a842182caeb93732d455086aeb9564a333191cb4b415982b211ac8cc53738b8e)) (q (ReplayFast.packedGroup 6 0x2624ac6842112d9534e49f89d3141e284c124859913d210844f9539b865602d41f58e94a49f595c87687f7277547be98e91ef2bc1482e8f88b5aa387285453e84070866457c48a89110bb200a28d7c0df16ad21e6219886f10f2521c3ff89f32bc210844f449cd88662732848c1c9235e2bca7e8c1bf23653f362b6974324993d7e8e883ce9e6b15b4905480b87d20fb49cd880b27713c7e1f591c09bab45b498e4dcb8656470a08cc7730e7204642cdc6db17110bf66ea8c5c830b18cc2dc92b28233061439c872f0ee6046417e8c72823350dc06e8323080e0bcc1a68353068e166c58689c515aa286c08c80c51785166e3ab84070b3611843fb87fb21da1ec46e584331456254451a83d500e204646eacf1f1971372eb2b917d14565cf44a8459b93a610cc22e87f721da46342cd81da98e7183485785ad0c6506161a6818498d318349278632830b1ce43978723030a31a46394dc582c210cc22e87fb0f625ceca694c698c1a33a431985ad21b20d1c6478c95192631a42888afd179e29dc01a843305e2322a674cce90a5531ce39c8773030a0d4c9198dc5191d31b66368c729b8b26545b8854916f131b6636822f18d533a629485a9158b17ac31941858e721cd43918347030a43d4271835319d237545624ce9a1ea138ca1b8cb3996601c403a8a069967268c03bc077127d06161a387390e6a1cbc3918dc506a60614562d233158a257c0868db8830b1834a1b92330c6616a4295818519d2372c08697890a2232cc84e8f5f05de3f426e2c7390e4637141a992331bab37545624dfbacca27726edd4a715692b1630694370c6616a42d6852b21b2257c4e38db701be2b126eac4b9156537166e2877304761ce46ed8f349b8b1dcc1a9823b0e7212e49198dd51b8a376ea1b83d49bab04344d14ce9a1223d54674829d05de3f326e5cdcb1bf608b414e8dd505de376a7e8c29d1fa15ea605496faaf4f152c4c657a592ae47cc4ac57a389621a827edcfdb1c755e862a689568a4f336429357998c7e5e62bcfc66505be1b62bcec4e913755e6e5b68b74af33192436c4b6d96da15142998b68af2f035c36b57958a6e15345be4deb859a469a6aec1d1027d336e0a383768a4f418c66d84b720b512266ae8deb2f2906be01f912682df05bc0d74487890e12242934d5d9aba33f2bcacde102123fc26aecd5d021e3612984c013261137ae08a81071bd5469e05891a696772cec6608d5d02263fc25b6cb6d0a622df2b6dd74f1a3941aeb6d8e54946341ac5188f6ca24b153454e47f58fea1b9a78cc2b51b1932b66568f19198208ec7f94c7198e24494660577baef632223edc7f50fb55e4e092873e8c770a7431d46e58d521b92b17c5bb2c5d5e460398c88a24b44947f840cd819a3a4a2bbc4b10aed18ee31d87c5281d5dee68e81051b65543637f911880bf016c02f52bba98a477a835ca312ef63c6282ec0552f153cc67da9035053a3cc266ec5552575336666e905d0972336266ec4b3096a33727a0cf4120d53cfe8318f3f0476336a7e1cc9f19be0a7465d4defaf2254326e3cdef19fa0ad46e34d81856a36027a0cf41053a3f0abc8d791045e08d464f4dd99b8e0a746ec57919e8233741168f8aaf1f419479f82b51b094dfe116937eaf1b12dca0c4b0196022ee25ccc0a7020a2e62bbdc22d198144960868de096774494bbd4a5196762942b9ac61d2e695cb692b90d8a84f39546d98ecb283239b20f3d25703cd449608b81111b0931c6a138cdb021e31c2066d72d1b65032e43983bc8007032c00180cc80c304040309124af17009c03d578992b224e403b899aaef7317cbb0c115191d475e0b091d6aeb706a40ae5737a35a1e1c050406180c20402b98c1171d9121468828850a2334464b00572d82163222433c05d007604bc4334cad995a327c11e8f40995b08e411b8cdc946328c411b822b19595c5e2879715896215cab68ce5505523b3224ec4b109394dbe25b936ea70b4e14a175427822e042c6f5536d8ce24db4a1351a383e64344b484a578d525842246c4b914ad0846337868f108a211c89188050422000424644db851e468a074c4db01d14bcea2792f2a6171aac98596d0ae1706249f056fb8056510ca7456f9899a4422074c71d01d10cfe386833ea8a708e43379453108a211c89187c72dcf08440008d38a8ab50c40018d38a6df00b4a00936f285d219ebb0809d098e136443352f3807604bca2a45518aa226ae2a692f289d313a44d556d38cde1a3cb5dc82f2da15846b009611273d50b637d942cad63596cad094009e4319941698f20ad2f029cb4b52e5a5ca0332b4bc1092d2d450e8a181e88193044c06449a1851e547a074c67304ba03a22a8c5510a962682af4c5eb2bd15a8e0c481c6ad2f12cc064c4ff01912e6628296f895cb0a3c36b499995ca1b145cc4551935615444cc528f8cc64a3ab2dc0a7020a031a131c263050d565e2b0810083db197c0f69149039d2066a6a88191f494e2e2588570a49302543f68699271545de22d876f0fed036e14780daa21700eca9c4369851e0da2717d6b120dd27de2a389a8939b49248bb4933926627dc03a89d8938f38bc4e68075138d38be038975a9693058c4b7845a93e315ac99a89da93af1824b3349d593e22d244eb842d145a254c03889d493af290c4eb89449693575c4e549f193e2) (ReplayFast.packedGroup 6 0x1144b0a41dd8a0e15b4a1b86db11a2016c08c90e10c1a027c212924d267e4c6c871805901ba0d7c06b840714fa10cc0088b5b0346077443796670d820924184831505ce47d439e42498b5a16acb028249007a46249f095dd077509260e493392c15027e46885070ada50dc02d86db14fa10cc926860d023218640d6842116060d4c04f83cf077a033c75b933f07da4ee401d85a507e6092435b944e877b10840d681c9007a25741f58fe31ae60abc153903f2c423cca04fc50700b615b4a1b86db249a438430681190c324cfc0d685ad0b5616942cb803b0242033c1f983bd062e561402e809e877b00ec2d685ab04920fa402e807f07aa0ef22cbc1ad0276072402c803d23124d8c9f041dd8eae1854876918d24aa16842cb81dd0bce29dc2758a6e91a3141c02d8fcd0eed203613f8d089017016c3bb450780b61ddc406880b286e15849648507137229f45ad8bc50b322ee2283c80d101650dc2b092c90eae1ce429784210a0e4c04219939b1605203640592c92cde4714597480b9332202c08c840725aa20344f9916513a520363ab92d500da2342405c05b139a1dda3b5c4330eae57843fb918d0ed616840eb880d1015279e6ea87f8939b279c0d6860d023201b430c92332e722734210840713722c0c1958a151b8a29f24f3c60d02320064919945e939b15e436d87390ac21c841f9944e9333183402d8119003248cc3bb495daf022b7200cc1a712ba0064b9c495d834e5ce49848009002e0164b9648d1a41e116c88b917c90ff516418e432f82b22f5202dc32f00b6107c23884670ee623448e6887e865f4b243b98bd500b70cbc211877308e211cc08c87f117ae056402d432f8232119c197899902b24384211841f0ee6101c58186c50a1a4c6cb33886f103625724ccc1e3025231ca4aec6c517722e945ad8a7d0a8e43c421c8bc50ac641e234dc03d23110cbe233847308e21dcc34d8423083e0464286805b142a2d6c1979319239a2cba02dc60d0c32171c36d84f300b6133ca45432f96b62c0c53e86c508720cba34dc4230a1a4b24581923b083e1b141978a7d087610e45898b51131252940df955e865f3ff419789b880b7436c2bc80a101364a6402d869a8a33068c28c48d191a22cd24a1c5912cc124261c583931ca1241e182884c919f320c74d823b1c9d229e74a8d1f0222322a438ca1f28822a4a1f3c60907cd1e2e09890248653321c3c58d1a834b0ca4a1d8b20823304640d24329961e21c208cc11908ce107c2398471119e0ca44538ea711a32f745b093191431229e08c846708e611c4194841f10ff3adc410cbdd16c210e454243298846107c4688329239a13cc8d9814b2d810ca620f842311a221fc2798159119e101c48383291042271243fc4f30db6229ca4543298652208443f895f2afe25b2194ca35065228aa43fc82110fd241e41f8eb691a3233c4689405083e241a41fc83f13a5241e53e8b5b2ac62f5a468c423080e26e44108a14919f06440ab85cf083e250c91d88ab94fa2cbc5eb924b16b52086af98821190d229e1378267099a19e4874487f88722622410c32f104121c65208a3a907f286c21c89f283af1b141968b1503ae1764ac445e18d8656542f0482b8eae0cdc219816103ae25742ec8870904301cc21b45e1902a45b42f043f387e654423b3c4330ecd2036406832b11a2279c4678766901b1d5c415845d0dba1fdc3fc87fb21da46348b687b124aa520c2d085910bb2076cb3380dd2182203457591d713cd203698e8a0d2d922662405d0ed231a4954a4185a10bb2076c06f8909120e00a450847bd90fe45b44eb4767805217648af45a3851e10920d2c777023306943b98767034a1dcc08c85a314b22de49198b7117261ef42b6872d132a01cc5c48fd1101610845a09319238a2c7a405cae309e61b24bb98cc88f7b1dcc0d2859a8b4706943b985a30ecf5c044ff45a3834a1dcc5c9861502c22de45c486db0a5e159c2b685610e422dc44ca8b810b8a01cc06f84a30f7a49f45ef8c950ece168a370c0dd2cad06960d286e10fe34b245eb46e1834a04643b99233175e1b844e287e18ada1b8e36d8bd68dc3286c0398dcb161a10845b291f1190e3d7c54341a5834a50dc2b6856100221b8495292dd259205540a889130fa51b86a1b852f080e4b243468bc5139a29f2346d2c9137119f66418e97096e3a6a283c9b5135a25b42758609263a1b2443b88170a0e122c9f489b8834b04644068f35034909262d680111015069640681a724661d5c30681190ee6069437085610e421cb439980110cfa09247e8919921210926306882104920a3c5d280731906323464a8c9319220cc4336868d108e1f1c41f81e929b631f416d8c54849309246e58b02849310dc5cd8249174119f600889b91fa21b8c2108989263219f2371c89312da13cc2128f1f1a5d1b8691986db0dc22e940398c8f0a922ee2370c757080e45ec33ed1d112f506969198757080e22ac453893f140e470c2978561141e284c12484a309d627a421089f3085a47444f793451f7e0db4b28928b10fe069437186e10fe245b433e83e113ae1f8461b51c38db62852406d2330eae04648e186db0a5e15b42b0872d1fa2534c927895114de29949d08a7715e6171403984eb01ba324c62a97270a0a2032927cfd108665cec57980dd249d5cee4d6816123e2))) (q (q (ReplayFast.packedGroup 6 0x2a1a7e8c9f329ba292a7e6d2c91c813f2e0a8936a9f4b46849ae83769c833904597917514f9390601b8b5a8943153425048cf9d921c347654769a04e468472046459f9640aa310c4392675082e208820a8883233c3108c7d047a397220ece050466385a141c76905065ad4afc4037883a10fc13e83fd27460d0c8978441006e06b4ad581cb039a40a40a280d90bee4a3486a83c507460e941d08645265a0c5c03290dc8ed30a0c654822b19690a0e66596b51e4d06de0db801b0505110620e8769088257f49bd935704fa1f4c06c97188ed31da40d68037083a10fc897945d04fa0d0c81490cb274617dc8f68fcd078a46741d1836f07420e947f4831701b219140328fd122662b3c23e87750e363e927e8c43f04fa432c7e6841d274606b41b783c526591da620e843f04fa40a486593a30eba3f448e687689fa310fc1a1827d21963f341d0841d006e0dbc7fe919d074a0e8c1e28fdd2001191613e831725124e8ca2e80251fa2535c322911f05c9400621f841d04fa4e8c8f68343062e3fa42da928928ba06b423e9359265a1dd438a814b1fa2372ca6e955d138e25027fec0371f9a0f144ee8fdd883a00dc13e8343087e3f3486583a1233a0e941b783a3078a3f727f4d5bf2cda01241714fdd8686107421f827d062e4a249d191ed28ba06b423e932d0eea1c6c7e8955d1f493f4613e9505062e1bc40804fcd887e107413e93a320521d748658769a14a4d622edc7631b410e6e0b1874f0736176c3b44fa982ca10ec8db91bc9f4b028465991fb19223d7e1198c7e8c43233c11c823719210f9e30380710f19082e19a8bde806f1d2c105841d006e0f0c0d6951d274d0ee650c83e7141d082e105874b073b183c85992790b5a5282105c3c907861d2c20e81ad0c1e47b41058951150228f44e98a870c0e058c2e183b90c42109c53285c904fa4a3487e420b86aa0f0c7af8bdb16621d5c1ce926b0416037421f96069ebf1d2c30791ed07920f0c3038f1f2752537279ac16107fe271431090ff175d3c7e50d89ef141e4e0c49f43e78d860f9a6eac37b1efd372e644876319251e362e181610f1a4e226e2c5c302c246d49c44d8990562a1a6a7ca1b2b0e2cda62cc6af0ded20ae31288311056521c9398b129057292c4158a3c8943155c536407580ea12823d0c367090111b6236903881c71e84071428595fe0a1462c4d458a8a4fda68fd63d2c8134362ab97a69a130cd4673d53b17bd337601f94d6995f1bec8074c8da7e604d2639cc971d4204446954c5983fe196a141c283228130de1588d4497bf56cc74949e58a6a2792246c70109192e861189118964308c4a864867849a219a1b2c3652491032625a80c8962b0a44a294487890e48b2587c05b1d6918ee116863a9617040c66e4aeb804e596a3afc23d26dd08760bb821c850b1d7c142446d88ce11b2526c5d129e1290602d877e8b6b048488540678b6a019a51dc05b232d00a620b8028921f11ac48745d58baa478a51cc57f233d284611a8fe893cf51ec99a49cd82f252ba4ccc6052545262e02d8e928caf195cbc2494398b23622412c22d10491f4e07f80110fa523463af92e290f34d2caac8d3490cb162c26780a08d0b1a1441a48578a8a262a308c4330c2120ae92d920690331aec30048179a1a497c42b80f10de2024487980690635202e2a08b728fc30a3c94e95591a611daebb897791fb91ba66a78fa92eed1b8e437970310ed18463fb861121da46342ec85d72909179e94f90c9253e153441988152b9d17862a9854d16cd16fe74684731cf1166e01a8ef08b2f0c1465742499ad6092480d4507a1ce56f43a144658dd2319a1f9cce718ce141467942498a0a402202dc05b080e09249df925323a62f5c5dc8bd5250e2f12124c05b04924efc4dc43bb886645da124c05b277e016c8d6824900b61e1c995841f084616fc5818a1517ae2e945ad83bb00e629f41f6c16125f90eee02d932b0b5a040c85790d908ca0c2405a424980b646b402d93bf1712092402d932b0b8e2852124c24900b61e1c1dd93bf241629f21ddc60d02064cac2e38019192e01cc5d242498492016c9df8b88849310841248a0f143627a43ab966f263a27bc43c918113a5092602d8421080e0fb437c86d704920fcc5e142498df20eec28386c310560922283caf50ed629ba1f6c60d07da016c2838bcf26662f72283c05b08421d5c2cb859b0a0e115c584450780b6141a2cdc45715f9165e5e08bb50a0f1584ba8445793ce53521f9cb0b1de10fb6210805b07da2f0c40c8b0c87db1d5c97b87570a1e0eec980816101be45721ddd32b0b5a46a20d2ca39034904666c8907b022a400204fc1630852115a02dc1192592027c02d8b888233046404f805b13fd046602d87770232027c02d856d0b3504664058179013e016c08c806d077626545c98b8914b205841f98b4107da250c52643f3813e016c5bc840708422b8c36489d710ee205c7d295af17010fb6a438b40877b13ac36f8864849329bcad8854f0ff2178453e409f9016027c3f8809f0fc2027c08c83bb150e092404f8a1b23e22d921ddc60d24660062124c09f0fc2027c12485610dc509260d6860d0232186412485790b8e436c1f9923301361b6c39c8721289d09265eb809f813e202a0eec6c50d9229b204fc8d10a0e016c2b694370db629f4219809f03ba) (ReplayFast.packedGroup 6 0x2c4a1a1d4ab16522cacb72882b0c99082e01b83550106108c46e89ef04160d0c0ab8b2e86874ffc0b5883e810722ac1aa839b01061834211834307720f9c4328163237a46c4440924b033a1ec45a3850b03950ee601b94a90772052c8d98bd686870d541cd8083006e2b6c3068423295614643a78757068652a423b84272556220c40f88e914de2a1453b86090d861afc7ee810725a123a6935924b235d146601b8bc3179e2a1c30494a92b5a14645b24865a632292a1dcc163150e2d945d792a1217246ea041c355006e2b6c0418a1b0772274a041c355084618347e4803715b6082c2e792c907ce21940a88bd708464c6c10580370c4207bc474802501065baa474c90512423e7c45f4865a7fe05ac41f88bf1252492c474483f947646ac866439b87ce1a341cd893e9057109cb944465ab8a119408581111a050d5645583548737271498c898886ab0e6c4838355073623cc2e195d10c0e20c441590ed166e2a1c9508b6487370e6c598886515010e6e1aa883f0c0e108c48785c32ba220c43f4918d12d62a1c51e87572556109c1a1839a92d7170cae881ad0c1e108c4b58b370eae59dc3608343087e09f494694e705c925ae30394dd02963cd2487cf1f13a523ce80089ee9157108c01b88aa90cb108c21f936706d62192455c3432cc520fe1a18423006e598c211803708ee10fc455435587ce1da49648bd1006e108c1aa92c908ee109c45581692e1a2f5c41f92ab165d20fe44291a5177235145d2476987ce108c01b96ea8c2f185c71094648ca71c1c7f946219efe4684431458f836e4344898802508020dd4aa0408381062f321cdd5770735135e01b94f687cf00dca5443afa6322c8a1aec6051771082e21180d902aa071a01bc42304160ebc01b83e706ba069c30e874b0c1e194c0e591cd1f4a4e4ca79846b2daa243c472841120460e2479e435d88460ebc1f3874b0c1e069c105835d006e072c8e68fa5084e11f4487931e87cf0f9c1d7c3af09ae0f0c515820b09ae0d742118bdf006e0ebc26b83c3159e181c54b919b15a9135e105803709ae1d2c1e4858f0c421f0454046218c0e292c41f85c31b11163e26b874b0c1e0f24105835d084600dc31087c11622163c5ae46219f4a1da40a581c703960674310860713e60e0c0b0917f271209041628427248e20c23b4ca3f29ba20fa26bc3af041600dc1e888f314562b3c26b8a96875f0ebca01820b12d60f143b48a7d14662f440a594dd14291da6211835d01ae2ccca0180370c1e4964b4e8153039a17f43b493550886497c23e80110e5a4e3c8714a3fa9ba27ca4b5c3af041608a41e8835d0846035c5999403045256d40a881892cda04d4944830d26e64daa3e0c773277d1886303919b1a9d0ebe1d7820b084600dc3e0896b078a10443108a810ee64efc53e4621845218849b087732e6e28fa310c62117b52f7e3b992b4947f32cc670496b8f8208a41e888f3120f2cc45408f2d10cb3ea45ed47c18c0e08a43e083c5107e241c038817b0f1a052c53784110a9a29f47648c890c1e2192483c60712a2466c4e2483f8c0e274c8cd8a1a8f8308a41e884d7147a2a1c2089651033a461c53e44d78c0e466c8ba8b36875f0ebc105803709ae2d743b993bf16b5135e303898900e21e3452543af841600dc1d788f313e50ebe01b83af078a27ca1d7c03716ba2c4c4c48b510a9a292c303966b16c9082e211820b075e0d0c26b83c922c62b3226bd4890846082c8e68a3f0c1e4e4c06c81a703963f24574861d08d642bc48785ad0b7216eca50936929f65cd21f3d1cd1b4a0f421d7d1cd1b4a08a41e8420b89ae0f0c211803704162a5c51584110c422b52105c20b09ae0f0c1e28423006e0ebc211860d06b6035ca01815921c22ccc0e6954524521a8c866970b009204d448382e2875f0ebc5b08a8507ce4cec21c8bdc875f0f1441f8bdf1f9a10449df8475078a18341e183af12a201c419a8fdd014233021d7cd09277e11d423585c70c320f0c1e289c5087253f41d7896b0f82335cb958cb29f9b1b6c9df847507860f144c48071066a320c05084cf26412f7e5ad84111a1226e241fc9f3143224fc19a8411142a4efc41f846b2b31082e26b83c3078a082c5158acf13ba181ca6e878d02962b34a0190ff2cc90f9e2088b608417135c1e28423006e082ca01814b1fa210443ba8ed084173f341058ffd17be270454283e717b12f7e2088bdf066a26f42e193b713593ff652581611ff9082e4f98a19041624fa7e6ca1517aa26e45e88a7d00e2155c30392da9c831dd423e476982a60f0c42194d72bb64eb40bb85ab0886554a26bc423006e3f3472084d706b6035ca0192592d3a0564599814b02a646847e8876913de28f4a6e8b308ed30f441b684110ed211ac99188bf2a993f467e88b5c89af108c01b84d7162628f459b84390b1f104499d44d79c823f3401b858f200200dc26b900f204a4c645435025a77e11ac3078423006e3e9499147c1935a27143e089b4a01f26245b08a4b16ca10ec939864d0f5e2d5cb64972b168d40064f989d32496286a2c7cfcd09ae390401b858f20022a1454089510b86155c8df93c714ca20d43d8965302fd400601b8fcd0b1e135c72091751ffb2d744c48fd1029646fc87f8b468b1f27cc4e98a19127e285c2c792a09fd3241c09a4fdd8c1a52ac5378a772dca)) (q (ReplayFast.packedGroup 6 0xd2446143df912e00dc03a840f07be40bc23a9058912f00dc03a840f03e607d47da84752b4522360f781f511f9220e9cb80f1062d20e67e48074903f40a403a48118c1a016c9bb40d781ae01d23ebc7fb0f621fdc8c690ed2426448490147bf802207cc98347b3a78243dc02282e88bc700441a78037269e02448b882190bc5167e008807d011243342cf81c88f5f108403a478b806e5e622f1c26d2cd2099a2cfd4c52431129e008934f012205440aa81bf2c4d067601b8075094e06743df44a7881e5942242c03700ea134c23981428023245c30784850b16052c96f891d0c0e52842e488fb0b5a4fa4456801129ba05ec45f8073094e225a289c1a708750d161a2807489e3387c1c58f0689a700dc698807489470acc79344458b3e5a3221dc05b25050ba66a982e900e9102626993bd1f560a8480d43ed870a3ad21cec35d0c4d0e1e22881a51d290bae01a8ecd1cfe4bbc749424785d64c3c03a417f87ce04d20afc8392ba10396085811718a101d658680e5146a01d40af860723362b7a0afc15f1606183c9ac8ae300ea18449dd415f81ca28d4581815713d201d40a594dc81cb0e1cb918247029601d407285c32ba220d43d8815f02fd091e03a8387034e2c0c307861f03965d042c390ff0b5a129c86c90af048e049477384670ef103961c3810303a60394517438787da2b8c1ce8b030c1e10ec22283870811111621d83ed15c60e74226923b2cde278221dc39d2d7a27a2204c9e11286278a1f6c39d1606458c487439d960610241ce8409239a2c0c1f68437834e4d7c00887d688132b8c03a85c3160610244b688d511a6235c46c8adf0c0e5744b378417106220cc56c91f9103645b48ea966701ba03e470880f315fa57fc2788aec88132b8c216807512da10248ca8af487db233498c88ca870f109448240e588a62c0c1c3889f113a2724496921d125245cc0724387a5922c0a111c145263d066e2248223230503be077848680eb2c0c583819b15c6235458685c113d201d451a81a7088a4c5c56c931915bd01d603a85e30a262c1c0cd8ae3086e17044f4807309622c34081860d00b60fb456f93a5087e128a03acb0703362b8c3e08b090db614bc2e089e9086e12c42bc8b0d0eae236446a85e30a26040c306805b0c32109c9c68a3502c210e421d8adf15b24d649d2814b008646ec46392750f5e1ecc57e85fb231a20443d48075070e499c90b8a888bc72c1c21b85c50bc5144e583819b15c625b40ac8b0283372c1c0cd851312da15b436d8b028a272c1c28985e392d627a2289c78b0a262c340b0896f2775144e21b8b0683372c1c21b84b10f16114c58395c913d22c243bb8b0d0c1a016c31a97471da214bcb84819b274a2bf42b192671119066e21987570335128e9338c8a83371b7c251876d0336220c2f1881f0a251e2e20b878a911b10dc31789e92af225b23c5cb070c1a016c3c581cb034e28d23c5c9ab146a2c1c02d860d034e0734021843709622c342f780190f1622349bc87d303c522363068437096200648e2805b089a27a4bc88963263225923c5c89d2f2222322f7c05b0c1a069c0e685ef01da033c0088c692e5a15b43c549ab960e25ae2e08b0292871d6c204917a90db181c20696a68d0b01cc43685530d0924a686f921a9243006420b8c88921f227c44e87d68b83055c8d94515894614e42e081610a2a4fda432c32310ca21ea269d3bd05260ab47ea44c38986134c2de490797de241c7b182a11e25241e14c82b31fa924160ab937691e70eac1d283fc91d307cc99748dd9f2e08b467648abad324074850870d21352206440900b20261bf480a488191021c1c3809018910332bc806487b9f321c14385909c90cb1c0c3869096907f347cbcd482b9ef232b439c8f3e901b0a846e147698ed233e415b8dcc8ed30acc1588d008e1f1c3c15982b11a4d1c3e68882b71cbd1b869e48e8c8b3f167c14996188d7f398cb6682911d191546bb190f72782441c0228550884711d4211864d8c9a0a941598e9c8c9b393c1568e5e8aa3354c09a830523f6250c15582af1d990d6e9e0835a8a33345c68e82a51a21142e748823d190d12f63968d5c88475b44673435b84025b5a15ad0cf0b0505f6ba793cd2db5050e7318ef1056a34aa041cddb12c100de211808306b6035c59980370ed212f448e8c2724362f4201bc083280a108c0a18083006e54241ad94030a161da425e94e5084e052c06b95e91666309c92f801124364cf49548bd714fa1d5c303817d268a2ee443d85451405142e3b4814301060d6c01b934f01225a84211848101ae5234af597330e661cb4136949700c602dc8b844d782da4adc1db44bd828600dc56d417d87fe05f43028b288287108c0a1417d8b864bec9c4816102fa20c403690ed0dc204d2065c53513ca1b7c42e870e80470034011814501950f9e07892ec82870f9c01b808328060d6c06b8b331e0218340e685fd0bfe12f40a190e102b211dc0ae8049007a4d54646954904dd12f630685cf238e590a1f3c08306b600dcaaa4343868615444cf89f713750ee625e94648737175caf3434393562c2c5d38549177505c6a83817122ae0d0ca80880d06ab0364acf4343a2ae5642105c0d31019020e041842309ad020e455820b006e0d5456d8083166a1834211933712f628f459b8343164a01cc2e294a925fa) (q (ReplayFast.packedGroup 6 0x1744a63807502be34bc32e86d882bf08a4afa89b30ba2531c14680b702be04ea042c037045257d43d38367136630e400b808502be0044a638367006e01d4270813b292a039c044936b051a15fc0b38d2f0cba5dfa270c03709c25274631836706360c5c389870f05c913860088199246d02162b589db23fe024c27080ad01091e9e1b389b3187200dc2d485b90b6e16bc33b819929be205c257470f8022005c01b843f102e07140df80cf0322477c2cf816706f2065432887470b4e4d6a233c46729ca1d543d380930e1e191c32781f118e91e9e23387a70c161f6439987f3860626ca3ecc30902791e9e393872d13660c3c09e475588ce00dc03a934b1a6a1ad43968af912751c3e049807d08ce00dc097870f003615fc0b387a70c1624ec35c87548f4f1c9c4d98c49044e5604325843f03161dee1bc8e228e1f004403e91df01620b943939799044e26ca370d7990e751afeab98fe084fb09f403a469f85660adc699460b806e477403a45dd89621a7a223ce0d0726394a214ce2d0852111a2dfc05b17a1165e3708ea08a1b004492b90ae890b11cc191803700ea34ac731829b0b7d10a61c58428888f3eb468543e1884e00dc1f08074884b42b4505436d86da3d1c6a182b71ec50db61b68f1920e50db6159836c87c31afc73182991d190db61588da084e33d5c1588d9683bb1c3c30540a39d920adc691401f884a165c00f80a307863f92051c77b006e11a4b0695131601007e3bd803700ea00d41388463006e01d43bd8485083e177402d8af108d2424c00f874b07920774a8980a3141909c601b80750ef6107c2ee848506da11a43ec8597084a1434203847f084e223413883e1088e1fcc3d381dc911b00dc03a8d3f037e38b414b8fea9113583c748442588d2222420f80370849222601b8075006a1dee286877b1de121b671e838b203d1dee238850d1d7d165e02d877483bf0c1409a401f883e00dc0d381e3003e077c0e185968ecb00dc20f842088d3107c23444858d8a2cd2234c48508d211bc286803726fa01d2242c03700ea11a42868efa88d3121423494f90a1a00dc03a91510ca25bb4006951908420d3c62546d3a6ea341a269cc3f17d91216286848488d3143401b807509a611a4b1d45dd8d921b145a744698a1a134c2ee86d308e611a2369c0371c5601d22eec03700ea11bc77d458b837e34c2269c0370b161774369850d09a51b4e0df8bf517e610822eec03700ea14342c584e908e20e2478a44e99c465abc0df84e88b1711bc2398c2889e35abc274cf2928fa0e24699446dac425c94a8f4429a7863f62212c3492125108687980b1037a0714bbe435f88420d7c21285370a822eea212d79d084352dc210853f0a8626a2210d4b7134e0f7e2ab8bb086bf2f1c274854d1765078601a8ee283bf43cc184969103c1057e39985dc802f005c1ef88ec802f005c446846d111e057c0df81df0842109444d836106be22da212c1f303de1dec21986d28843223c0af888d002e06fc23688c106be1dea0efc1df002d057e0af8017113e22321afc421113201d20afc017111a223c0dd815f11ca077c93488a106c2237a0efc1571225057e446801707be06fc212840708da223c47283950c0e42d421481df232a057c0ab8bb883bf077c4dc81571111077e214875903e607bc1af82e70d821d94437918d2556077c4574017911a223c010800f003a005c2c5886d084e2494216966f09e2228c459923b1141228e45496bd117913c6b378607080e07cc0f785c30c4a20cc41e916d0ffe599c23086c1064613c403a82e7084206f445b926911b521b64478607111a101c43688a30b22572c48c92cb115d228e303840727e921b62e193f482bf116c0af87f70b2616442e187e9216222822c5c88d080e223c2c5886d11462492436c4331231162e447886d0b162392451c61108b5162e323860f0b165d5cb7e489f884201d423681bf113307cc0f7963b253a1cbc44c488b9d1a398c14d8d2a8ef7052c43688e129ba055c45146e38522389a369c6e30c0e101c21096672e0a01d414b82a91c9911b644f88e5124a0f7c447861f0ef6105c2ca88ad082e181c010800f003a005c45d91f9111611b422488b307ca226c96488b888db22ec32a81f303de191c0fa83fd084211b403a86d306961b1445881f91ec522b632a81f30c8e07d422683fd084201d4369859a913f223c2068607259e249244ec16d078122660f781f5112f398c1c48eb283bf069c0ef8898911f246c02d888d83de07d498f4341868201d2278c1f303de07d427848838caa191c31994750c69103e0f981ef16664d2c03a42e585ca356c03a43df87be103c2338473006e07cc0f88883225a0c62441c3df081e11c4239803700ea07cc0f78e2a88db07cc0f8888288d306fcb5b440f881e00dc32a86470db20f7c01b807503e607bc0fa8f071a5e0e2c0df8e1e881f54541efc03700ea07cc0fa8469083619540f7864708da103c44b83df2b463cac14e91111f6111a60f781f508d211ac7bf4469806e01d420d846888db00dc03a865503e607bc32386d91ab511a601b807503e607bc7a38fc71c760a44234846c881f103c0f981f507fa00dc03a81ef001e07c400b834f0692223c46181f91e7a3be41cb88db2d9e0f14451809900e2327a207c1f303ea0ff401b807503de3ebc795888d03f2) (ReplayFast.packedGroup 6 0xd5e1ab807481a3034403a44bd8eb6185a0e9c44d08cd02fe06a85ee817302e45ec8777277e2f5205ccbd9017e27045ec81d3006e01d448f8a8517ba2f042cf8ea701722d820e9cbd903a61b6c5ea41d383a62f62209c4bd0329074e0e9860d017e00dc03a805b17ba104c5b09359274a010c3d98a190fe62eb40398bc124ce1b5c3648c928fe7156c5e086d7250a2e543648dba8f674b245ea441380b610e40d1803700ea104c8d887b31d891f6601b807508363b423d9c44316691e9e3e986e08f4356ec03a439988620e623c5d5c90efd06c60d880248eeb3e1466b905320aa120c82b4771855a366a3b5cd17055a349a2c5c0370b1601d23b2d12310a119360e09560833719347668e5505523a4a008c011033505c6008817086ab00441aa4755802223a22c7c0110b1d1c3e0089500850b004414240fb802203ea377c01123451b86008972c83cf00440f3467b802227d232dc011256106ce00881b28c17004489d45e380222bfa2d3c0112e35167e00896e08aa3004492b44e1802249c226bc0112bfd12f600891c8894f004490c44818022472a236c011267111a6008952288cf0044b6a43c9802253421e2c01110e50f0e008913086cf004490d435b802247021a7c01122e10cbe00891828517004488041bb802243320ccc01121a105ae00890d282b3004432d402580220092065c159177202fc0b58547006e01d436394051466056402d8bd714fa1b5c3ab80cb178a158c20d9064819700dc03a86c701965b143448b2f159a0f0ca72416ba1c205645d240bf94660cba05cd20722ce53d2042c085079202e2042c08525922b3205cc011006e11a40a88155002e02e405f921902d61b5c1a7803708ce01d20b5c36706b502fe05c846902aa524c01b819900fa16942d3834f090202fc1ad81b9038205ac25e911d0db2190caf2416b81720d3c23b81990b5201f40b58469002e05540a881bb0c160f9c181806a837711a400b8155006e0f14afa40bf81720d3c24081990b9e1dd205cc34f002202e40098469037e005c0aa8fca8173004423481bf002e524c01b807522e20d3c05f90f301725cccb798adc817f00442348017069e007c8b881bb037e05540a89493006e129c23683e7027602fc396828b0db248f461444a7802211a400b834f22e205540a8803700ea0f9c25396f32f0511a601b934f2bea111a1adc477090200dc3aa951f215257d4174835b2e65119e69a82e92bea1efcb9943c580224abc0a880912c4e033c2f14085869e0212138c2711eba0a647e7427185660a847874191af1e09c415982b71a75057e8258f3b04763352042c15f010a007a0afc229010a057c351809321c200dc88384670eea11f4181828282bf08a401b815f2b6a43da0afc01108ce064400b83c5010a00dc23480b1088201f4044812f286e43340af8e3507ea3902234c46703225a8c7f44467810a08a401b87b30dae0b9221fc2931935064611480372bea06421adc0b712750c5e8098ff3056e35920c8c19108ee0214114803700ea0c5c1728d35016224ec32086490d3a1fca18bc037010a1b5a0c8c229006e5d24234808584520d9c0428771078a473c233844308fe0d6ca6387330e360c5c0df91510322527418e435b806e02141e2822906ce57d4b394317810a0f141b380370886473c26b8075027e04ec044830512b902160428367006e01d41ad831708ce4d2c1728e3b08d61c9c38a831d02421102211d799173d0d6e0428367045200dc03a835b0f6502161b38229006e01d418b8551062e119c0428367006e01d421f847d08465a8cb244423862e021421f84e1060a108a27bc13d28960944bcc873c884708a4233842306ce11f4396813d0f16512a211c36708fa00dc211807489c30c5c1b3808508ce10fc23e8017006e01d427087270845138600880b104522134620818f00fa024c044949d23be44c40af8375063e19ec37886ef1471119e1b38229006e57d42334317883e02120afc01103124aea042c017006e02140af84e1062e38d40088471006e118c1b3822900ea13dc141818900fa02242cf90cd038a53143b587bf063e1c5c09d44f7860a0c1c8ff84f70e1e19e4370470f8d42512c39d914f026913de31f8641051a004c11343178022005c01b815f09c20d9c03a808508e21ba40de81bf01aa033c0e284630452205c18b870f299248d40c985a70eca447436c84f72ada4ee23b2ce1f072651fa387d44b025e5e645734317862e048414144e182be00dc1b3822900ea424c1ad415f86ce08a401b815f21261eca0afc22902be0d9c23e803700ea38ec270830923fd138601b80751c764f940588c3d051a0c2c785415f8022005c1b38229006e01d40af82e51a6a02c414686b913e2531c39e852f025e106c415415f86ce00dc396815f229e2be4aac415f8e2a02142358367045200dc18c831d2f3257da042c367045200dcafa8467006e08a4042806902be29341b395f51892005c270870f032204d40aa815107cd1c3e1148037010a57d41b380752896192c3c5837909d113861b3870f037e0644a61807d293a1d9443f415f802200dc11495f5002e0d9ca2882510012004c00a819109c206fc9b54085806e08a4afa8367187226cc04285a502be1384387876508fe1c6c18c44e186ce08a4233d3fd08ce1e820afc037045257d41b389b3010a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4fc0788a5f0126274208cc01705ae14bc24387af05c21b042038119094229143ac964710ee4694b2a89cf114204ec52e80f10a7229a2250c03700de2de208cc01705ae14bc24382e1023204ec536803701e2016c037878c8233005c16b852f090e0b8401b813b01e2046403787b88233005c2978487006e1fc2077c119006e185c28d82e105ae1ebc37886dd0a5e4fec0778b772a2e3432077c52f0d8201bc07784a10c2629c2077c66300b614bc00b80ef06864c845dc46178a3600dc08c805b080e1df45df8b750eae38448bd8b268a370464378852f00b6146c5ec854f0dba016c01b88b11719146e08c86f10dba14bc17082d70d82101c01b854b0a9a1ebc5b1964710de4634a8b886a82331b7429782d70d82005c20380370f5e046428d86170a9a14cc4c78b831686275c243886f14a2507230bc51b0a5e005c2038b7316722dec2a0875b131a591c243886f149e46345a9876c8a3714bc00b806f0a3614cc2a08613135e121c5384613802e101c3ab964710de46343b69461085a121c4c0451b880e184c5db8b4b0c0e146a309c06f0a5e005c203854d0c0a07642c6851b8eae146a2c6ca47090e260a0ecc9b7090e29e208cc7af11021b7417082d70d82016c203803717b21c4c38a811903b22df45aa8bcb0c1254bc28dc42d2e5d0466297801700b6101c3be8bbf169a2dd42438757085a26a43b68119110e49dc3ff8ad3022a11620ecc05b0f5e1b7429782e105ae005c01b853709d622c45b68b8f167e26445a18609090e29540d18b5f0b1a03740ec86130a35163602d8a55002e04e44d5806d13fa185ca3281610b1a42ea458c7af05ae1b0403788d90eae22c246cc01700b62a0c24389be916301bc02d840713ae21bc8c6876d084e10b44c293651491220635786f92a8e1bda435c993130e5b0c4e147f980b6289c0378aa28fe35a943f847b980b61e343dc87f18efa14d43c147b996fe14fc5b9478d97b22dfc5bb478380b629cc0378b7c8efb016c535806f16e90b567308e591b4e31f42ac8e5a806b0d2401a41c580b6253c0378990806b0b540e280348bcb0fbc46c41c5837a071402d877d0bca46423bec0b105aa016c1f794f911621b5c300834d0efa30822f2c253069a16fe02d877d2d6514567dc9049054635e2037c51500de068c21584070c0e21aa2cac21706960c6a28ac05b080e01bc4b28bda80df145403792c90b7d145603784070b2a1fc21b2d29d02cb06fc22340e1880e577a037c9a701c210cc0378164841b0f542d585ad2a55059602d8bda81c3269c03780e100b601bc50b40e180b6101c8af845b0bca1fe48b687af263a2ef2037c40713921654b2a883d0ffe01bc3d795a517b901be203859502ca2cdc4e484072caa20f43ff84610646181c3c694dd029a053c3dc84270b2a059422987af0656563c3d7805b1246249c3bc89c515aa085c4408365179e2ebc037851501c21e0c3e8820d1ced27262038595143526ee88e86630bdd269e4dd8407134d1ee620385c302c24c420b2c40702ca1ebc4e487b913c2278e98989f293c31ee40b287af13b74b245ad49318d1a24c24e4d17502ca1ebc4ddc05b16b926ae04989e7026d269e2ca8b6482cb101c0b293130b2a1fc450d416582ca10bc02d958d177925b64b68451063d25b618d83eb063d25ae35a85ee92cb10ac8b241c9869e07224b1c14900491ef63de920691031bc4a76468f8cde08d4347487bab424172432c88110ca1c2443d448781da121a4aec6610e79250e3bc8d568cdb12cc33694cc927712dc508492d9ade0e2c68749299c6e0e2c7ef41d39022074c289428f851e318a210c28f084113de14792f889230a3c27b4423851e12420b8c28f084501d60b880748417082c03a4925851e587a43cc28f10f10d561aa80748eab1d5403a42b5851e0ad22c7c58f00e9247e9b38074850b0a1403a41b7836e01d201bc03700e92476147979892370a3c9424919851e30ea48bc28f234d243e147944c91fb0a3ca344365851e0d92377c28f0ddd13ce14784f291f7485403a48e99b3201d2472d1e100e923868c2807491bf0a3c91e48db851e59a246cc28f1c69235e147914c91ab0a3c8a9485b851e216a469c28f2ab1162614785888bc7178c03a48cd851e5832465c28f220d230e147974c91830a3ca0b48bf851e4a5a1d6c28f075922f6902807491770a3cb7748b9851e443245bd5c700e922ce147893a91630a3cb4848af851e5ab2456d5bf00e9228ea8580749143456c03a489fab2601d244dc28f2add22661479518911f47b403a488d851e533a43fc28f28c521ce147946a90a34cc403a482ba87e01d240bd45d00e91fce14793c08f6f0a3c93347b3851e1eda36cc28f21e91b5e14790f28d9f0a3c85442dd85ba01d216fc2df00e90b4e169807483fb07f403a4209851e082216bc2d700e90b3e167807485c30b8403a42db85b601d2162c2c500e90b26164807485a30b4403a42d585aa01d216cc2d900e90b36166807481b3036403a42cb859601d2163c2c700e90b0e161807485770aec03a42c1858201d215fc2bf00e90a061408074857b0af403a427f84fe01d2069c0d300e9080e1478202840b0a3c10246cd8d9a01d21acc35900e90d1e1a380748bdf0a3c36c428d851e0a32176c2ed00e90b9e173807483ff07fc03a459f8d9e01d2171c2e300e9) (ReplayFast.packedGroup 6 0x31fc641822b18f9151602d81f301b2183491981bb0c660fc40e5956b0a8916de2b094368b5f09f4144805b006e0f34310428985e603fc1828309016e1bc42b0805b0c2e0a24309873f0e7a1dcc33682c50b5e14942f585fd0b6e520410345b78de2158407e80f106120c1407f82f30c2e0a2405b86130e7e1cf43b9866d058a0a040f9889f03fa096c34a825d22121efc0ac85b706e60eda2dbc1a51ae63344350903c8b5f18642d485b90b5e1294bbf825b0b6e16e41df81a51d6d1a86956903a8cdb158417986f1016e0a24309873f0ee61cf4078887f2b82183405b86130cda2232309c8d3058d0a262b086f105e6185c13e82890bde03c4ae0827d0ac21bc4179861700b61cf430985eb0dda52cc350825b1a95184e13e86f105e6158439e887f0e7e1dcc07895c10c2619b602d804d275e569c4dc8bb916760314336854908322daa336cd97055a358a30bc66512b9184e10489a112b9178629585290b524bfa13dc6ad015609ea2cac0ad00c600922c6c02d0cd90f0e1e184048ae32f9c5f286008a8b16acb2545399a563bc41578ea08a67222475f453184b25d9226cc51d0d6d121e33796ba88d33b2469182b11cb510d67a884b7194d01d608a84ff00ea07a21f4c111018d0b861708940875f510c69c43ab9e260e4c7184379921251ca170c06f12a90b5ea7c8c47071230c2165d6dd1d45023e0aa834f2dee169a03ad3530005013e1bc804f0e2e1c5403a404f875e023c16582d705ba013c3d791a085bb0e841cf8318809f023c0278037075600dc02782dd00b61de417043ab87d21142170c7af0869023e1708379011e1cb416e96b285c30eac1bc808f0e52013c16582dd05c20b5c01b87af09b2055c29884692b6e121a234c72d2b9a11a2298c1892d5d13663d783ab06f2023c39487170df2013c16582dd05c20b5c01b84d9007a513c29882290a66026c74d8d171c9e519c74f453382520c742ca84508a6300f4a3b93e089b30eac04782d71d221ebc1bc8729009e0b2c16e82e105ae00dc24395b707a9121e01b8451034a3c6c6618d5f1f463fec45397a8875700dc16b82e105ba0b2c0278379011e1ebc1d5872d0e521c5c37c848687571cb43948717289e0eac26b872d1851135e01e970b031251da1d5c03d09ae50540c4824d06320c6c094927f09b2131c22883a907564b3226bd2eb034a114475b44878882325c7798e8d258a34aa03ac0751dcd0de61bc82dd00b600dc3bf889688d328940378aa086f31ebc16e80372a4a55ac1bc4435834a10967a583931c850de65208377a64e398a027c04f06ee54943d791c506f10dde02782dd05ae016c01b808f0e521cb43d791c506ee468466d937902de5c8c18780ff0ae252e421283cb1c7d10961e78268811f01d4773805b006e1de2027c0370a36109416e82e1006e013c04791c5079e30a2047c0f301f2005c0b491c5069e49140ca8193011e1f4a027c0f301f2005c8e28c29079e063c1a785cb0ba24914ade804f0fa5109601b9231254a0f3c1d7c03700b646420ecd2a5079d07267ad83931c8d046674c8d23020e36da047c08f079903be2cf94210bc502360d381c880eb0b2c16b805b006e03bc0468075023207641d7877d0f5e2d342128bb10a7a2e5c21a80f901e62ee400b84d6886b016c18e92a5089e2efc5059319164d10963be805b0a5e101c85f80ff172e2efc18e92a5085a113c2128b49164d0ebe08c81d9011a016c4d4436182a61e9a0ecc11900ea01bc04681d9075e0d844a543af8a822ed21b0c11900ea023436084070f5e26043ac964710de21dc8c691a52caa24dcb5e89af1f7e25d20e4d2a501f203cc0e441d981de14bc0ec80ff0a523c3429541d9823201d40378a6e823301d4037808d01de14bc203811906c2153430281d9217e1ebc4a292cf12a507661b085330a9a01d4037808d0a5e0b5c3608017080e25343d7858d0eb2591c43b91a52caa24e4b5e81d90f7a25da1b0c08d00b626f402d854f17b214dc5e4811900ea01bc02d920d1501046603a806f011a03bc16582d700b604641b085490a6e29845ce87af01fe2d145d5831d254a113c1d78a0486c3023403a805b023201bc077852f05960b5c01b81c5133e14c43d789b1130a03fc46c831d254a113c49e931912f10466037854d0a6615144cd89490f5e03fc4bf89a5254a0d8449a4075811a016c01b846900ea308c2a6885680eb11a401b805b01de023408c859f0d822e3401b805b023214bc2a68533131e435c06e8037241a251c00b84070f5e25f43ac964710de43b421a8973137219ec03a4469806e016c077808d0a5e005c5ba898d0bc215045b990d701fa03dc26b8bb88233046423489910a9e2f62234c54d0a96264a08ccb751a1a2dda046c05b006e04640468b750232023429782d7002e016c037848714d5023629c811901de14bc16582e105ae184c09f8017090e01bc02d944f011a06ec53d813b08d25d02309c01705ae14bc01b81190a7201bc24382e100b6298429895170f0514e608c84a1806e128228dc05b0ef1128602d8b8c823303bc29782d7002e00dc2438119094215142a585330a5e146c0378a632a3629d228dc5450a9614bc5bf951b16dd128608c85450a660b5c29787af05c21b0401b84a12a2e2e02250c017090e101c03784a10b8658e424381030b1a58ac52144a18276)) (q (ReplayFast.packedGroup 6 0x1e0038181051206b4306805b04c64e9205acd3505d9001e0c0828906c2016c1068433002e02d43ab84172cde001c49f89ef23de11243d083471fda1d74198845313b9001e20b86090eae10cc0b093bb23fa1eac8af83bb2b161fdc3fd814b029e05342c8874d03421aa487687b10306595c8d980531222245400340b583020a240d6860d00b6173ca1b8a3b0b821c8439c8155002e02d441c834f289e169c8ce966f165d114e1a382170d6e1bac2f181ff05c908361b084530512116c0c089510ee612c43ab805b082e29f42e385c12cde2c3c22b8a3d297623cc1ea87a1123e0d1c8ce95290746148c8ed418180b6183414493a501aa15b492685a9035a072c36d888f2bf605740a2818100ea10142fd95ed27b21c5422241818c1a0a240d6805b039615b436d93a501aa57ec0ae8145249a1694447861906a608340c084f8841b114c4ad820d079d13e602d860d274a0ff4a5d8aef03a24df222dd22500310a2605f82890ada1b6c53e805b06c20a242b690e10db655ec5ad840d0c12068c3ad86150f763b1c6068ec909f2209a144c7d306c2116c3ea89f311c6239c14447d58f7a116e3e992d513a6292c4a887730eb610348be845b0b4225ba3e9d5fb0032170453e8b5b2e0e25923dec41712c902fe28980bf00311ee632381ef0caa17bc6ad436197720d842e0878286c325a41b04783920624045078a6f0ecf105c3b345e18ac21bc42f04773a4661d265cd86090032299447c88f50052281c377d2c917490066919836100322e92270c017034e5bfc9a486e0875b1384370401986c200644dc43618e7e2044289804324661b6c3968739002e0d8402d80b12aca0b9200cc73f075a1bbc91981a70a26183402d874901a602b420c8c692dfe1ce400c80cc8e93204428980430e921dcc96492a502a2244c3e947739022144c0218a1511520d823a4c3ad0dde1834919805b02f201cc490473f875a1bbc02d971e875b183402d80370ee65d641d646ef9726144c408860d11da119c02d8b89120a27fc8e8844d163e4c645a046ed802e119a373cfc519391ade325863f069a55f2350d34b0e5e091a255c4ab198919ee509965913dd19b6174889b269518c620a8621abae24ca30bcf310c2e3c241598fba8c2f0a641508f388beb0fec35d45b799c21d8c67945af80b21efa290c5eb2c2d046608c852119ee04546d64521821e5b62197d6851d3236dc0858c8e8513182401441ed81b207f417640758ac21bc403a8ce882e32acc2a48abc80eb158418282f3051250dc0f6817100ea08a41ea8f7c82e31834b6340758de203c4179828900ea18342d780fd0c2e16dc0f68561191e50dc07f8305061202dc02d81f302e21a5434b82670dde17d429085250dae0cbc1e745f58c1a17f4978417182e2257a2dbc05b0c3213248bc95a70bea17ec39388bf1a6905c62b0943700b6271c6ed817127aa10cc55345af83da1584a1b86f105e601d4144830501e202dc39e8ef711a616dc135916f1bf6323a0f6c5610de20bcc03a8289060a03c405b805b03da1cf498186b511a61dcc2db826b109a45bc4af85ef0cc6085455985458832336210aca9b0a922a720f6c5450c1a01d414482f301e203f405b86f10a1e016c37c8617042a16bc15282a90456061466f9071022e0154b00961100561f543538795051a01ec0d684b1096a07b482f45af842a01d42a281850de203f407882f3051201d430b850f00b618842d78cc905663302310cff7056640622d7c22d0df24db4354841b1fe9085637880fd01e20bcc14480750c2e15142b094370a1e1be42d78c9d1e4a01543388f270ee61c9c79186a90dce4db442c82290f0a3c5ca7582148b5f1bc407e80f105e60a2403a86170a8a0c24287805b0df216bc64f8f4504624db43548f430e4e3d1a30bc60d0ac250dc05b805b122e21e469a81ad0e4e073c8b5926c8b5f0ab42b0805b030a1cfc9ea8ca50ee6115408b89948a8b01d414482f3060a158402d85450b5e185c77c8ef5055a3bfc39397508c2f016c30b8f6d05663dd43938f768c2f016c15282a91f1a1c9c7c745af9ee63bf41528f8a8a8b158437882f300ea0a2418280f1016e016c343873d11a616dc135884d22de16bc2a284b3156516de0d68917087516be343884d04d6326477a84b927a515162a28f6f1eda4a3c61b4545854a0a9c7c3928f1a9114661528f4e89570a9465043bf854a3d3210fc21f0a320aacb45421f8a323a4c1588e4e830b1ad432e85ee80eb09f407f821f030a0a241798305061203c401b81a504521584a1b83cf04ce09a47f18f33207a4fc434c903b24fe01d406c8d72843f061414082f30de215840f9821f077e1d4425585078b52158492644ab81fa0c2418281f30ac21bc41798281030a087c1df8545051203c429285eb09561a6406c85068a8b02dc0f987bf078a5e1a283c0370ac2016c176872710fa18c42839103244e15142d78d6b2022332c08989b88b5f2e2422a906120d236349568ce08a8b41ec83b8ce5255a3642255c6f10ac214942fd81f3030a087c1798281077e09f4144830501fa5674135914f0e92016c1b987bf007a071a10fc4ab043d0efe2f181590d2e1cf210fc695043d061613e828905e60c1418480fd0de207cc2d785450b6e1bc42b0859f0cf600dc1ea9103030a0efa2a2c05b05da15842a2873c8c27) (ReplayFast.packedGroup 6 0x6744b0427b91820c82109cf110a2a34fc109827b05fa07ec2358d51054235c2235c2a3056e3ed213dc21308d634fc788869104f60a8c7b382f91732375a13dcd471aa208fc4668203170e342c321800d07162bec17c8d6d10060bec67d837d220a35f41eb827a8d23084c241846b9a7e3c4434882a3056e3edc2358fb48d2334fc7888d751aa211ac150888e842734fc7888fbb1af60a7c81a81fb05fa0a7c81a846b20861a444668203170e38f44368643001a2bec1be86eb10060f5c1ca9123220a084c7c082f905f6379413d904c8d2312dc114823f1f0219bc34884b7108e212c40287951ed6031482e45f5806e016c48c860d0be91e2614f8e8c8f07104459e473f8d721abc17246e792ae288406f8aac8d1b1f54289447b88f60d2423b463d80b2009221bc68d127d06760ce8437230225440ce841f00de265221bc19d083e25ec4ca84910d1a101c1f2893e833b1244203863d086e067421c81a32ca25c74346892e833b18f44bd843726320674346892a833b10dc373819d086e4c6449f419d833a168a373c437263224fc01b8437240e22148d284072ca2176431e8491002e05a495280ff01f203cc1a794b9136a4fe44d14437926218f44b88491002e101c1f283ff12fa251421b89b88c7b2624373873f080e124431e89948e7f1244303919b127e5af44a846e7a39a26e48f584911312254421c971d127d124602d89bc88fb1ae439d4479882e599a235d645059d10a61a48d0482cb034c01240b782223e82042c783053e1fc200dc03715ca0d4421486b502ca00dc235841f084617bc46986650cc6237c23c86bb06f2002c05b801b038643949d6815d12ce021457989b888f310a4235841f006e1ad42f788df0cca0b2a235c03702ca087c21486b50f7a00da214c03710ae0594214866d02ca071c214c85702ca00dc20f842308d61994b1087f30412230c006874b06fa10a2235c16510ae4a7401b43d184c25b8a1c4c6550bdd0d9643181451efd093668883891a31088e2718c331e6e12a41b3416590ae074401b83d1037e3f6c1e88165044607040dc81bf03a200dc23583650b2a048409787fb0e2a0c7c126849107424c7a21fc043006e5d4c065874c84470f440df8037044611f47688c3d0e7d088e21f83d1008606fc0e88017006e2b94396813d04460f9a21fc3d1037e010c01b889905d50f8637382a507c10f4621f914f083e074401b842308f222840b2843f229e06b420f86b5006e17bc96386630cba2b942118c3d03a211f439681f30e96107c8f483d109c622a4b5f88a30f1231e2454c0370e9a0dea451c78918f90f4606a8085027a0f9c1b783d09143059421f914f035a107c01b92c70e962b9448e8c3d122e04849ac93e723d21c5418f87458742512a23cc1cb21d60e0a21fc165087e07442388376887f059401b95670e96479c78243e1887e32720b2c03715ca05941f0834908f230f423b447987c20d960e8836487c30f8423c914e87c307440b283e108f505960e8816486cb0d241b2803705d71d14175436588e20d241b28036904f209c765489f98362fe41598c0e8f071e0c6b8489b9e92363c1589056911f40d41518d708b1b1c042c643438a5e0d7c86b83428693215c1a444739d0a3b2414c8e5a88b7397469282b11d950d2622d834908e600dc444c8cd1c0e071a443c049008a071a440ce5b1dc60acc76448798b5216b403544759ca63afc1598eb488b711d419180371ca6116c1598ebe901b37746ec82b3101921ae64d82a1194920364068ddc90b300f40dd4857806e0d4457248518cca0124102482797fe3a1c692829923ce397234fc69f2cb91fee57280368fe33c246a882b11f691f56233881084e309c47a047d38d6a1ef633285ee8ab335ec6be8cfb1aea31742ac8d768d3f1a7c6bd82b11e711eee1508d7a8f570a846d047839aa20a6469947738bfe05f60be88d703b91da635a820c8eb71da46e3474d8036003406d474983a2226c0e34745888a1cfe39f82ab054a0a4c72681d11a291cfe73c829f0532345c0e88e4e8dd72e1c101800d2279185630a8e3a8dab011c9f442d585aa397a35bcc81053231f233dc7370e5202d22ded4f90b79185620481d11aad17d60dd81ca8a4720c429145e181ba48ba2d3c43108be1fdc3fe918d234a4d0c8c545a58b864ca4b2a45a19da23bc41598e628b3b005c06780d501da1b822cac1cb039a010c44c45938d6a1b522c8c3451145148eae88a370b26498227cc6052cf913de48c921e8843108416440238036008a19fc233067d129eb4d81da88b7339caf94401805a24ea1ddc71728650d8601b885085db1d1c2fa42e383e21652144c4f70585082e07b820a84c7183c482420d916600da0edd34b05c506661d2874481131124afe8199080223441b8815880fb022403e81bb039607340a884a683af0a5c98541a184665b4a0c0c41903ad053eade92a7257202d20a6c415068d00a63ab80070c1a45e48e9873f235a016c3a4814d0866053c43e85610f0600a40c0867b0f7a105ca4d89f2830344ac486890b0ecd00a63c186090051053e98d814d000e474c8d6814f005322544488029127d053e00391d3029a06042d0859d235a1cfc3c181a10ffa053a0d0c433000e49f48b081db01ba17845e24181829a10cc92a88870ffe053e9dd814d800e474c39f8a7d277e))) (q (q (ReplayFast.packedGroup 6 0xbbc44c8075008e138c0b8820318da00a45e1854914cd0bf617e89ff00e22a9a17ec029143601c456a4271869a02141a983470562246490f860d0032027c1a891792ea21cc42b0942304e2203414c8621005201dc53342999f8621ac1598299197901de04194a700ed09c6ba887370e6202141a383530c1a45e49df92b9069a0ac448c921f013e0d44177869f05fa1884014808304e237ba17ecce1056633ca0c8c5ab0b524882042c08503220ac6a1b873923590646042835306a2064410ac995005227120c8c08506da01d4179860d06a6006404f8347069a08540148bc3018a064429b8bce83230644158917914ce0284a538c66842b02141b6807505e618341a98019013e0d1c1a8834d042a06448bc82fd01421884398875b042603143758d8c83231ce4397819085631d6c3988cfe842b02141b6807505e618341a98019013e0d1c1a8834d040645e4397875b042614dc5c0421396e6037c52742038a5e028410a82032d2614f45b9420396ce14dc5b44085813e0d1c10183d3013e0d1c1a886f905ea0bcc17785d7010a1cac39882131da211a422d87f5092212c41588cf71a26506468842b185620d6a3fccdbf021234aa3fac35306a223c44c746eb98ca0acc62b45d7813e0d1c39781dc87a70d1c04f80850e5e0f4c398871906a60d3410984151b1a3d1c83a90691be204240fc851112b10f4e17993ce842757a42944085813e07741a3400b810a0d4c00c800a810b021420d8346810b021404f8351069a0f2c3bc9038810b5c84005c365069a0d1c703808506ca19941a683470426190404f83510dd62e1c466800b0bae560c887427b922e09ea1b2c3d3010a190c04f83651ba91ef66278c310566314a313c4191329175e14685d684270bc41e98627010a027c1a382130cc2185a109c09f068e0d3430b8e0704251a8628887f48c4f021404f83470e5e1994ab443d386a20d341e6436d813e0d1c101c6a1279d02161a3834d0406021439c87bd07a6189a042c085286e0d443bc83d30f7a027c1a3836d069a5ba22ebc4510bad1ef63de80850e7250dc3fc46e79bde336437347f98f7a1fde1a887788fe3395c15990831f2237cc671937f20f11f56023889880f31f5403c8f6319e6428c7008f9b211a426408684b50a2208b4bd2407985663d4c7ad8dd100f232a23ead07320d241846f8807919c11ef61e98347069a23f404f8351079a58c23ddc69f0e3e0acc6798e011f36427cbc6908c8f2b011ca99471fa0e641bc8308f8f0906338234fcf611ea63c0c65484831ec515667a59059056642121e9c351069a0f341e9448183e2503424043d3813e0d1c397841b2071021604f8351069a0f4c34f872f20720d1c1a6835107a6021447e869f0ab21cbc7de82991e7515664b58346810b1a7c398872f0ab2027c1a9834706a20d3481c896b010a1b6448784e30c62317414f8cb88d3f156404f8347069a1be43ca82f305de1c7c34f86d9121e1ef43dd8f7b20665264667929520611ef66bd8f811bca41246699043020a10023ddc2b718ba351c6bc84831ae91c7e1a68347013e23f423a4559813e0d1c1a687350e561c7c39b879505e6156447e96308ab31a7c36c890f0ab2413c15b90388f2b185c47e87950f763eec15b8d508f770a7c3dd4795911e3ed2138c2b304e20bbc46e823b045e32c2138c2b3053207dc138823b19791df604f8907068d1a4611a8e4a8c530d4c1a8834d08d62552313c09f06da0d1a2ebc1a51aa9118644d8461056e0acc69b44619b023cf2218c6d71031085610a8954810b0214b40442f886210bc5164397907e0bf60508621191d027e04f834706a20d3423082fd072d162639c81428a2b3d84781823519511246b6f85532c7d11ae8928aa288c307e4553445da5920f5217ec34706a20d3417e845d0b12172c1ea445d86a2027c5c44457a05a0e2c72440e181c216ac40083d4833b06744cb40e1879a22741ea409f81c2027c1a381f9072f0e5c73143b7833a254a1cbc3510a350d6e0848da685c32a1c9678a4a838b0d441a683d481c30d341a381c5013e0d4c170835b072e067407087fd234a4a7c5dc439780de29fa1adc351069a0bf4b9083d485fb0d1c1a682030c8608043f988cd1176016c1a8821305e20bbcb4383b71c520b843bc8b2f20820e5c81042e18c1e24920e2c06f00b60b84541835105c20d4c0e283470eae115c3be42e186a612441a8834d08ba05e41ea834d068e027c17e845d00e207e417081a7089a49a41ad84311e665d94668435b889a005c02d835b16591176b9082fd034e016c2038323262a49a44f642fd868e005c02d83510b4611341ad8bd2813f016c1a6809f15a2016c04f834d06a21fe40d3840706464c549348a8c85c30d1c1a885a2813f0d4c1a682fd069a027c17080ff01ba0d1c19193d129aa464c9e38541156d0b8604f80dd00de0d4c1a38351069a0c8c17093d11445027e1a68353013e11740ce81e300de101c19184610ffa469494f8a2288bb0d3403785d7254a11742e189dc88bb0c8c20395d908c1027e1a68353080e0c8c17f846b0c4e113c861851505fa1174548809f0a822ad48f98ac68c4f01bc2ebc34d1459145695289de88d7109c20383232e0911762138407064611ac22e87f70ffa46348d286270c52175ca36446b884e0d340378407145a4a944ce89de85fb) (ReplayFast.packedGroup 6 0x5542065c0bd002e032c02d88870bea071a05ec01b036a11cc9df860d0c86016ca08835115d218dc33480bd0cf610fc1c14473a77e1834992805b2af502f60da93bf264a00dc02d86190d461d2c23d80bd23b911c61448ec288b74234384908a88af426484a87092021111e0f987b887ef39cc1568e66841b06d43bf40bd8c82083405d80bd07ee55b4300443185563192211c2ad056e316a1f4c64111f90f9e1498cbc86930d2438586528693418c3848ff0836b0fa41a48289006e108c0da801b0336011405883e708ee0834320820887cf011401b95130e962e1a0dac3e90862108c1a48289003602c422384770372010c0f9803703365914466888d0e9609049d68153079221e418683e70369111e01b8769041a1b3c0cd4431869200dc14484310036066a218c42307d20d2401b82890a6200dc0588477041a190401d8208884700dc1a4828905d51086210842305560a7c73c4423ae223a4a210d6951a2d0fa614480370692006c1c5c38b1d9a3a741558d2687170e2c15b876a87173a4c1578d1c86a343ac0e5814526590a2628d8471069200dc1a882892c4206fc299435186a2146c1a4858b05110d4600d851a8513146c2388349006e0e2c00f87150df2111c0e887f313420db4114803f05120d421c5c51b08e200dc223836d05124df21adcfff06b61c2437f907e86b70d6c83e437386e6385c7028c770906384a1b9c3730716321473484831d510f4e514806f15490f062de83c0876f5e545ba439b81b2012ca5f439784a623321b9c38b1d590db6751838b1c190da6a7c80b1002617949e28421073e0e84934861b0bbd0a261f7828883bf0bbc0ef436580aa12dc016952700f50d6e381908286a721c4037834da87a287217ed66b0bb20e6a0c5c2fd1d85023e00b869b0316023a126c379037e09321a3c5050d96214c00142fd8a360d1c01b847106920bf41a684f1069a0bf41a48471006e0d1c46d8298869b00dc87c82fd069211c401b84e9068f146c01b8471083e0d2417e94f906a60a2436b8347037e0d342104347a9f20d1cab5874709a6446a1a3c3471cc90d4e28d82fd069211c401b8e2b0cc222e4b6b435186523a447608e7d280e346a1a6cc2d07262fda009c013002a59e4146434787261b4a190c02707d10a664368299055e38ca14cc2991a150bf6393801e85ab4b5c3bd40b7855e0aac14a90731faa02dc024967b08ad02de1579645211a08245c38661213e413c298824119e602dc7cd42b381ae309c8e9803707aa4642158c00b0efd0a661c58d6c850f096c465427b9d8e3b3c6448ecb1d261d7c6d942038aea080a138c13515e606760ce806f076d080e1af8ee683f30f141e041c980160da201ac1bf006905fe1a2817e838b07bc0f982e4836b0a1c8ce9140832f57242e08b8900522f5a0b8c60f0012056c0a6415f8e1e543c012414d838e4e640e540838c1a4eaa005c00b013e0d1c1a6888880ef190414640718c4200a40418077134a01c450441498e1e3892057c1a70cb50216022891a80f3174427184e70b6622fa005c347013e01e40e281b506ca0524057816d00161cc43958171010a027c1a98347069a1d340e481971866138c0af9047029a151431441c98bde108c8dc837d21d60e7cb4441b586ca0524057800b0e621c64395807902e2021404f8353068e0d34323866312324f5c8dc81f9036a0e84056834f083607246709075091a3e3a0fcc4e302be411c20d8e2f0299002e005809f2585002e04283471182052438c8079015e027c0c4800b070606d61cf83a1064105263be8079815e05e4042809f06a60d1c1a8834d03e60bd417882f305de02c410181f904e21cd439b800b02da1ef42ac80790cbe011c7ca827b03760d3c01281b5053205241b9843085332f84a14427ba92201ac33b96ca84e307e4101808505de0bcc04f8353068e1be413887950f7509c60b887f683f302bc042834706a6226436a81f3010a02c4057834706a6027c17782030e561cbc48c834f0e6205c41a68c3309c607240fc814d083633620fcc1f90a29080e04282ef05e20bd41a9827b068d02be04f8347015e168404f80af06a205c41a98ed1010a0d1c1a6872b0e321cc410182f3229e09c444c81ad008e165427185eb0a5210541cb427186a637aa101c34d068e0d4c04f808502e202bc395873104063b44457891909ee1adc13884e329463cdc02385b303763e544dd427186a60d1c1a8834d0c61080e23988271da2198c27b86b709c612e4af7814c815f0d44057834d068e027c39783d50c2d02be04280af008e0d4ca9940af810a0d4c0579533068e027c0e2c72f23b902be0428043015d053655897a1155502be1a3809f0e5e02bc0e585eb23ba0bcc177834d068e0d4c04f87230e721cbc39a814d00da1be429481c5238a002a0e2c4e311020b540e286e71b65071613882b32edd02be04280af029a01b439a872f0e721c8c04f8353068e0d441a686f9035a069c8ee82f105e60bbc14786a7038a27543f88ec4838b138c02380da829b0d1c04f872f02e2053439a87391102477431482ef038a5d9a0a6c7350e5e027c1a98347069a1be48ee82f305de080c05084b1029a509a138c2b31b7639cca0c8ee8840731f464482b3192505c6042809f06a60d1c1a8834d12320064158921f04e21ce43978735042a0bf414c8c8f05e6)) (q (ReplayFast.packedGroup 6 0x3a7a107d0c5004a0e141c88e8f041e3822100c01f008a082417580b1111a07443218b870452591487c81ef055a3b747748201218a00941c283911d5e3864107c36f214908061568103024a04bc6dd8c9306ca1d7c1fb83071ddd077600f844483af007c782419b803e1022070c01f03b9032600f85a0816f007c005819a80b7007c0cd404f803e477201bc01f1da200dc7ea82b71ab100de14f87aa806b153c2a68bd8803f016c01a80b70182080405b80c1006a00dc00f846f01c1007e027801f049a00d200fc035006e007c3f9404f816e00d401b8289009e0a547f540b7806a00dc05b80c903ad038600d80e0816f00d4144820f016e11bc6bf420f841e00d2100c485016d023e58281be809f016c1448fbc806b11c4047805b05120804027803505b60b3c64b8e8d1de234ac75080a9258206fe0548320806b08040278035011e016c14483771cc63a3444b8ef1037e468469583a12c1254d2100c0350b45032602d828904bd027e2589148806b016c14487af006a027c0df888a813f0a2404f8e1c806b0a1c04f87af011e016c1449645051a38c463d8e450192343c10081d1006a3922064c2a3015239240648e470e622b92146c7af00b60a24b10859a850f1ebc143828d037e5884070428d850e027c3d7805b051238c4bba8e36850f027c3d7805b051202dc0df8e310dc638da04fc28d0f5e016c1448597050e027c3d7428d82960a2414381d106ed0a1e14387ae813f027c57242878512016c2cd401f86c6007a138c3131ced083e01b805b0512166c0e8820f1d85097e0e8859a811f0a240478ec2849b016c144859b006d083e237805b051207ee7468e6305223a820c5c03b015a18f2047c2890316023caea8376811f023c0ebc2891a5502de02d8289016d062e02d8289031206fc0c583d5006e11bc29886e88317016c144825f04b202de374818a811f016c06080b7009e023c1738037051211c4baa8376816f0a24060808f00b61ba40058289011e016c06086e9003e02dc14d8e62835f1f6c8a5418b809e0b9a05bc05b05120eacbaa8fbc811f062c14481fb23ea030401f80b7009e023c4218ea11de23bb476f86ab0e121e020cec33d0989062e02d82891d19023e0fd80c104b2023a05bc9a101c1023e02d82891fd63ef414a804f05ce413c8fa904b0e12023c42188692089023e82787090d5608a41218f830cde06840eb84b12212532a046c259035d01be186830b03c9016e05b827d011a016c91d808f011a435402dc18b00b6181c037840705c1016e0c5806f00b62a020c5c0b7006e2d040ce820f031602dc01b840716f24edc2e192c913fd06760ce80b7006e2e42107c0b7006e2e220ecc0a70379062e05b84a0811f02dc1618037079e13ca046c08d016e0b0c16482bd006e0a2416b818b03b2083c6268c29238a0ed413f8309011e09c2107c0b7058613dc0c541d98512124471f418b816e00dc16182bd03160c0c185830909e225b20c5c0b705860a248d08896811b02dc01b82bd07a60c2430782c903160234138826508b9023600b808d089e5ae20e1c4d32142427c37f9016837b00c41d7419d83864b240de80b70586013c16482bd006e0a241ea83cf042e0e540ec830b061a4f2c05b803725920f540ce80b704fe0b2415e8037002e0a2413882b308da0f24ba0419d816e0b2415e803705124f6c0ce41d984521be439d826503b23c9c6658f77104a40720ecc1d9196a3c0c6a6940f022250e20ecc24d041e448c3f2833b03b232a40888d42849b368c67a80550222584a0ecc825041e319c3e887c72815070e0de80b7006e070c5c4806f14f9070e05b8037034e070c91781d88387187405b8281009e0af401b80170512016c184830d01f20c1407f923b0e760f541e786970d321a5430581750ba612bc1e041bd831606f405b82c3009e0af401b82890e760c3418389b304d2078c1a99040837b02dc02782bd05120c2c0c5873a816f0a1c05b95e30b4502de0de80b70b4506f600d841f038603048a88641117206f42f2824c837b0a240e181bf083e4544328864111720a3423f81bd278a0304126836907420c7cbc9801e851b118c22182d483870a240e1846308860c2c2f284e90532236c39d801e8387107c144836d038611fc69892410d9e1ecc3a5828d056a55b4872436d851211fc20f8d312482544c3a54287883e02de1f780b706da02dc28a82c30fa6236c0df85330586591414481fb05e6412c822904f1bce35fc5cc8cd4816f145416187d3016e06fc1cb80e1851214e205bc51505860a1c29887d32c8a0fbc14480b7125a080412083731de102de28a82c30a620fbc1f58289016e24a4177825301c1145614483ef112d13ce1448c291c7e0fbc8d043d3809e005c14482c307d60c2c181830904fe13cc39d815b0dc211441e984f785120e7c44b44f3809e0a24185873b06120c0c16184f108a213cc1cf85be89e7013c144873b07a74bac4d9905107a513c614492a5089e5ae471f44d3ad52406c37d8709203912461cf96b2891b0124a3c447d9fe21ed47fb447b8c8e195436881c4817b02f40cb4477a3a61d32239c47d05d110fe41c83c90299032e0e3975b039902f60658037017a22e40da801b00b61682065c05b036a46b4574860d017a00dc30c81c7039a4e943d98772817b06d401b80bd09e6032c466874b00b6) (q (ReplayFast.packedGroup 6 0x51523ddc3a12272089a3dcc36302220e0a3dac27f03b51ece2948369096a0dca3d7c75f040d1eae166949d0635079e0d381e68f4b06ec4b147a3895e0e44713434d869a1f4c00d4797835a05aa1dbc1b5076e15344054611836a2e1222fc4330c22117a1e5c1b507951e569b8942c8713191c1c44781836a1de42f6c41704990cee2f685ff03990aa600d878106760aa4257433b8676556a3c0c3630676406a23ec47d051107768f381dc88fb0dc437d84d2803f007c23e4527803e149a3bfc01f119d0d2600f8348888f007c2234421803e10821c5c01f071511ce00f847288f7007c23d443f803e10fa065c01f019505c600f81708447007c111471f803e1c7a0e2c01f03890f8600f83e08e7f007c39f414d803e0532041c01f010505f600f817c8efb007c4404469803e11a210fc01f043d19ee00f867a83db007c0f6477b803e5a8a3bac01f113d16de00f85b688c3007c2304089803e022223ac01f08e9053e00f814e8ee7007c638476b803e2bda2cac01f0b2919b600f866c8ed3007c9c9475f803e221a229c01f08a50f0e00f83c28e93007c3a4475b803e1dd23a6c01f1c5d1d2e00f88388e6f007c4a140a3803e028a18bc01f062d1c8e00f93808023007c00846bf803e1afa375c01f2f21103e00f840e8dd3007caf44263803e098a373c01f1f49163e00f858e8dc7007c48f46d7803e41aa36ac01f1b9506de00f81b68da7007c46846cf803e2cea244c01f09111b2e00f8cac819b007c06646b7803e5dea34fc01f2e611a6e00f968c8cef007c4724669803e484232dc01f2749194e00f92c28c7b007cb0d4631803e431a314c01f2dd5129e00f84a685d3007c1744621803e30aa30bc01f1d01185600f8ae08c17007c57445f5803e22f22f2c01f2e31177e00f87a28bb3007cb3845d7803e2f8a05ac01f0169175600f85d48ba7007cb1945c1803e256a2dfc01f2bf916f600f884086c3007c1b045a3803e205a2d0c01f1f4d165e00f93a286cf007c1b341db803e076a2c6c01f230d162e00f91468517007c145416b803e05aa2b2c01f1a91156600f8d868a8b007c6c14533803e37a2298c01f206114a600f90608a37007c7f74515803e3b1a27bc01f20b513ce00f906689e3007c83644e9803e362a269c01f20e9131600f8ece895f007c7a34247803e091a251c01f1ca9128600f8c9e85cb007c1724491803e383a242c01f181d11fe00f8c10839b007c0e641cf803e073a201c01f080511c600f906288df007c819446d803e3fc2231c01f1f11117600f8d84888b007c62f4443803e347220fc01f1ba5102600f8e6c880f007c7bd4405803e3a4a1fec01f19110fde00f8eb487eb007c66043ef803e37b21f6c01f19f90fae00f840487d3007c1fe43e7803e3f021e9c01f1cfd0f0600f8cba876b007c6d943af803e35c21d5c01f199d0e5e00f8de08707007c6c64373803e41a21b8c01f20dd0db600f903886d3007c6704365803e37c21b1c01f1ff10d4e00f905886a30aac157828885530aa4144434d803e18520dac1b5003e1f62150c2a107ce3322150c2a1055a32da19fc42319910cf61f4828e86770ab42514321803e5daa175c87115320d32173c01f1d910b5eab582c9803e4c7a141c01f05d5093600f8ed0838f007c1e692c2819f007c0e3407d8cde1f243c296e68037007c16780cf00fa38ec00d828323a609343a082c906161bc4b0e801f23ee506a126c01f05064f9471d82d7024a106c1264283803e4f9471d914f035a033c03e801b1bd622641418043258e0e0c1fa8aa105c3007c8fb42d58032565a167c01f030a38ea164c01f059e41a2067c01f00fa4f9471d914f0d6a07cc058801b019e197433c815905920dc41e682d510c5033e00f8e3b060a0c1c9f2874105b60b5c20d80ce85af4a3c2b587d480fb007c71d93e505ae1ca403e826b05b704bc48b407d803e4f9471d86b5112e085c2f7864306f601f43a642d7803e4f9471d80b10d6a0b5416b83070e82093c43142d7803e4f9471d896b272201f448b42d58086036c03e85ee859f593c80842c9803e1fcc8dc42c399e6427c11a8f9a857b043c19f4215842a1f044dc42b5803e40dc7f08f7b14ae333a159c01f1461072e00f81ca853f0d3ca62429b836a1dda14cc7572c6d0a4689f94e88213094c0e482d08003452c3ef879f014e144408480c700021e92146c87305890a2600f8ecc850f1e443cd800284bf005c0ac424d803e1cb438b8729025e033e8308ff91be241bc83a875f19c101f6005824d050e007c32080d7051e06b4067825f003601f42b2939d17d646e417683f525b247dc5c4407d803e005c12f864101ae0a3c06781ad0cba190c3a0830d0de204f49ce8beb23720bb496c8289038201f41a8428984be0dda143c25f04f7016c06b425f803e035c33286610cce1d0c39d812f060e106c38f424d803e185406b420f803e1de471d4209803e3b2a100c01f008a2e1c114964521f207440f782eb016208047658ec71d9a082476490c509fa009410785310f460fb40a28ea4841f007c7648103027a3224186830506ca163473a4209803e3b1c7658103024a04bc13d8c89060e0d947364201803e011410482eb016222340e88643170e08a4b2290f903de040c1008e971d363a741078125025e36b4641867d00a600b4241807b1cce1e5c183882f285a) (ReplayFast.packedGroup 6 0x26f42e189c11126195c70880f701fa254476c8ec302c24bec9019471073e0ea40a5832d08be1e9228bc0dd137a27044e287e900eb14fc28b80748fd303fc4da45a7889a26221ccc3931d850dae4e089bd0ffe24fc3fe8831231a1fa4400897b06d60e644a882fd13890e6622689c5240e26221b5c93f02c6195c4de85c3138a169c9038399065a0dac4c44801927e27044de87fd106243b432b88012796254476c84331389200649f84271c2211244a8946513111ffe2a589ac8ffb170c9da89ac80eb20c49284071861a0c040ed401b80ea01c400d800b05c91fee005959a8fef1cf40dac30d05d104260da8108841f06d410742b1836a0ac23fac1b51515189e0da8626842706d4109446b836a11aa3c5c1b50f151e360da878c8e6f06d439b47f1836a216a1c3c1b5070d06960da81a485d706d417547e5836a27523edc1b52be11f660da97468f6f06d4a2243cd836a0f323c4c1b5154507260da81c88f0706d44524779836a2dea3bac1b515391cbe0da8b728e3306d45274713836a2de235ec1b5162d1a560da8b748d2306d44754657836a265231cc1b5170118de0da8a9e8be706d458c45f1836a2df22dec1b5171516a60da89fa8afb06d458d4561836a2e22290c1b51549141e0da8a1e89eb06d455044c9836a2a9a261c1b5155112b60da89f888ef06d44ff4451836a27f21fdc1b513d50fc60da8a0087c306d44ec43d5836a2d021e7c1b515250e8e0da8b3e86eb06d41ea4359836a2962167c1b514a50ad60da8a5a851f06d44e54285836a1142137c1b51725081e0da8b1e832f06d45c84191836a2e32078c1b5171d026e0da8b1c80e3002c03885610036566a038c6610036002c03a82e9008a01c434c912680e301d4378800b03de01c418d824507e101c60da801b001601d417486f10ac207bc02281490cc203c448d82150db6065c0d4809b040e1a5412d824500e207bc0b58375050901c60da86f10016006c0cb80e50a1e1be40c882b5082e01c20c8c1b50512334c039841713fd006e2b0801b0e4e1c4c137401b80360642137c6390c6e16a4959419180164c0a00dc01b0e2a1ba42b0819080e306d43c1401b8e2a1cbc00d916f0ac24a3c038807507c25e7c35981918c1a4bc2038c01b0e2a1cbc2b082df051e02b416785070a4a17ec06c835900e206442f180fd0cad01c600d80d70e5e0b7c0da819722de0e4c1378071190d0e4e0da83ce86b3158438a8507158a1492167c1b503e24ec442688c500522322147c5610e2a33a200dc1b50ac2006c01d82cf0e2a0d64147819701350a3e00d82cf0e2a0a3c2cf85610db64c32147c56106b200ec147891b23e50d660908ce8859f006c16785610c8e167c23b818b217a494c147401b8ac20fec00d859f072621f498683a301420d6498143a38ac22fc21c9c1b50036167c1fd85610e5e1c5420783a3007e065c306809b23e64c34264805909ea0f24145409b813649fc256852a803715841c986390c6e16a42f5926f0a4a17bc332801a87271cbc26186650725130e2b085ef24de16a492643fba4a61cbc2b0951687471cbc1c9c07503b5006e38c801a859f158416781210c72148431b42cf8ac221f4986828f05b24c0a147d4370f6d071e9f1823b0d2106663c48d2a82fb1c9c1674097836a1de203cc7d12c8a0e4c0be81cd0986591405b87d105920e4c0be81cd012e0fec03c40b797f60e3c23f40798fa259141c9817d039a02dc45f856b00f1025eab58651012d05f62fc85f30bfe05f205bd64507260b243e881990afa1d1c0e380b68333591416487d121d602de0e6928f016d01e6b2283930ca60b240cc87d100f243acab590a5039a0e7c1d1828f098715e46198774851f0a3c2f883fb87f626ec027428f86420a3c00585bc851f073432688bf09861af4005925c80f359141c982c90fa215f43a38079038f17cc0bec1ad037205f203cd64505921d1c328857d0ca61f440e680791fce025e147800b050501e60da87d1039a005c0e383cf0d32025c4f38078887f183c21f4491838207441c9c7d909460e4c24847d9871e0e4470147d1836a183c306878117110806141805b07160804ae047c980162b92038c1b500e11dde36a872d191d1db613f82e88127024c07243e187c21d3627180e48ddf3bb477384b31dbd1b163a6872d0a4d0fc6a6383f10cf219840ac459185d25db40ed450d8a1a117e06c80ce889f1be422740e581ca2eba227c4190d8a1f221ffc6c30511060e29f929b231e4942072c1b501ca060c3bb85ec81cb0ffc0c1802901c90ffe0da83ff0eee09340c1840d168d0ffe0da818300521de43ec8b4686db113c1a941b3883609320c1c1b516e103965d781b30dde2994503843317523114b2f88850eda1b741ff8b2525f605842e1845f030603944d18b9b29c220c45ac80dd0b22570c1928ab2836706d45d78ba9082e1f6c503877903660f541b641b387ca2c94225911513461f441b781750b8623dc14c96550d8220f43ff800b036653540f647d187d2595441e87ff0fa11f6e1318ba486d70dac371416581b205923ecc40d04991f5620682e68fa3535413e463d836a18f23e4cae505111ece39387290f65188601d803f016916863968ae487c318842d084b907c2149a1bfc1ad06fd1f061d883a705951ed606987b48f470e3c3d147bda14e211442391050f8e))))) (q (q (q (ReplayFast.packedGroup 6 0x1a8cb1685690b9a45120efc08505de077c34d42a391760daa0efc085047e1fca009c1df08860a8c0ef808500260abe03a82f30d6d0a8e0a78289054658620fcc00b0c790436173810d0769077e02380131132053c34d4013810a002c00981a5808e02ee02580ce8027004c24d824d21c20832009c60f029e0214157813102561da4067865b039a005cb22948f017606ec0ef801305e258bc23081f903490abe36d863c809f0d2c0274185801602120a7c7c9010b08040a78185186615e4947804715ca111c15780851e6e1c9c34c8873055102160a78201030a4a3c2b58084855f198c7ca85b3095206ec4dd429189ca03920c2c201029e0a44bcb82910402053c1d480e50ad658a40c287ed06d6515c1544291852208040a7808515ca0802153c72915c902163968084852301d417383fd022e10120c2c36b0fda21ca0a7c38b08422b940c28291029e0a9c2b580e5055244241d442a782720c343a0414f830a0a44396814f06d50a461c5807515ca0a44367872d0f710a461fa8445055e0a9c14a828909421f4c1e0408580ea0d8c1b482a9021602141b2401980321ce4396836700b6128c20483fd052208221b3c019012e159c072910905c30ff410484b70a29068614b81a0859715142008558855f0fd41578444829f04e43fb866312d5006604b800b06d6006436d814e8033002c87085cd09ce12a403a87730d9e006c00c9422826b0b841fe40cd802e04d40308043004a051403a80cd05960b840858325870a36ba170c38519090b2e1c28e8e826b018405881dd01a501860308097026a3b0a08cc13b023201d209ac135040b1dec1ba4135840a0dd409a420580ee01840678157040a0c2404b82e10ac10ace396820c84770c240ed4135826a01dc1848205894e1d7c0ed4135826a0ca403a840f06ce05fe2e08560826b0ca4050d39500e901de09a820480c310ec11d80b500c2183405e840f019e00f40dd805902fe028403b8214814302f4919856d014105fe09d86330b9a0282030c43b047606ac289806102fe0acc09f856d04290ace03a8af30202006c10a417f847610ec0d680cf0c8655ac05e817e84f7077c182820595e601d20bfc37505950186306823b016a02f4004806100ef198c1024061881e10ec03b81a9001205fc11d85f9035a183428981ab017a033cba9807503b618645798309114e03f418280b50d6a09ec03085cd05d61f94309427b8b5651d4319423b8ebe449c3af80bd0c1a199c102d48b019501de0d681ab019e1f843af8851040a01dc174422383120dd2091c66f045e4d4206ac0d5086e479c03a84050946088c066812307fa1a7c015872d0fe20b341e9823b041234e43e287cd224620b441781eb08120c4c2628703285e5c5c85b423b81aa10dc202807504460ff434f872d0fe20b341e980d90246479c25192430a2a07a43e28f2f28b613143b284088447035421b840500ea088c393823b076a043cab882e684771c9c01d878b2a71088e11d80d504460394050840b017a4fb211dc0d5044614548f384a3086e101419684b1247e10dc6f581dc844700ec21b840500ea4a3ca3784cf05ce043c1da92c92a71035602780d7044607740f980d500b60f9402780d70446077411d81f301aa016c202832d025e1dfc173812108160394040832506ce10b429040d581ae03545c341dd83ba075a111c04f01ae088c0eb91e70d35088e027823b01ae03541118b8704f5088e0f980d70b420dac111928e8477035c43981d700b61c9c32e85928247479c159945b0d95013e09882e702460ed409683fd01ae002c027920909465e5c144869b05ea0bbc26284090d521bf49bf404f81ae04b41fe8123076a014c09882e702060dac10486d92f2e12e402784a305120bd411d802b0f2a13120b4c1690361112e3618690887b1b6ca5e443783920b62196c4a304720822192c08123ce09340968121025e035c196832505ce075c0f98367159610b61da8715295a13142888ac088170b9c28a84b304110f96947946f01020d9a1d4c7b30d890e661cc87d103950e660d5875f035a22321b6c20d20f50dae271852701c90a662b580e4836305bc0d84215816a552c0ed4087810e03920c1c03b019d060620b863c82c31294072414d8c1e055c2e592bf029903ee2e680e480eb271403a82151382224c32b80fb065a06040b0897b087a2544346840b0b4d058603a91d100ea08544e0818102c226d436f865701f60cb470d8950830301d44498657084e10cc346895082c30604918865700ea08544e080fb065a058420a80bd127e11640a587d712a1060644989b902c2054c0ad870e82c301d410a89c10cae03ec05e893f102225440b0818081f7060c4a880fb0e9e47144bd40fb8306254403a851301b2224c06986e101ba26b4408868d084e08544e094b1136a03ec0a989b8830701d405e8183127d01d621b89c500ea25440c1c657112222543b340758cae105c0c18075138226f4449836b12f610dc2e1836d1312112c8ea89c505321b04005827d0dc603e4174836f02c90db61b5897b0cae025c4e2842d06d90dae4de8657138a0f9421b41838c4e03de04b824c80eb1be421b89c5041a26f44e0865702f20e6407b89b50a7e060c03a92511312037441891d52cea254207bc20d02f2271432b836b01ee10cc28b895081ef05e4106836b0732) (ReplayFast.packedGroup 6 0xdf625f80e486f31a640724095812a03921b6c69301c90da624980e486cf125c072435f89ba03921aac4cb01c9020604080e486a31724072434b895203921a4c1a70b150d0e21c84bc867f0994ab840b98c3e02e218dc29b277d0a7614e8cea862f03942b4807485e3159c0724091812201d2170cd912c9a37d2158c2b11d3d0b761a4828885ab0c1409cd745027201d2158cc95022234a2152c3a52b51044e6418ba30226345a070c4e301ca004c07082b105aa12d466382a519450b5628c900481c3138c072801305aa0b7425c83bf01c10b76255801285ab12cc25b8c8e847f08fc00942cb854a396215cce5d054a3a6a158cf55054a402a157ce5b054a3a62151c12d122d0a7684a84b721110a061be837884c3427c12bccf3096e423211ac235082a1e3429f85350d2908d620a878d0e5e152c2f8420f841e08d41a8851a84a70c5c1a887710ab108fe19f8423086108d61078351056e401a107cd611b260ab42a242038ab60392016c2810059049600d8bce81e311dc0148a1a81db34f467c94d91a5900de2ce86e901da4d94b9185b901e200dc092852c81e303b42ce800b027603c403b41fb85521f4c29c412586161bcc8f28590806f4d9407681a70b3a10ec1068125068a0bc45728036824b069c2ce843b0ade04920fbcec328f21cea078c1a70b3a073430780cf007a04a4270409b81e20e8c22893190135077e7278c7d0216369a092c59d00c103362e880e4815f4a0464b40899d423b9c3868eec80cb3a647728ee11d0a1ef472d402d83b6195439f802d019a0b9435881d7289e05942bf86b300ca022432486510bc6035c0fb861d0c322fa43db941306860a141b6402d83b6075c06b86550c92194417285e30c8202bc0dc81c1005a077c2bf81250c3a447a0efc1df03b602bc0e086550c92194417281d701ae06e406c87b50bc61ac4359873f02be0d7c2ba968e83bf0b9435986b103b602bc30c80bd0c161932016c6510112019405793df03b6195432482e503ae035c0dc80d90bc61ac4359873f063a0d8432692d90afe00b403a87eb065d02be0ed80af09220b92092c0150afe508c30d911e815f076c0eb87b50caa192432882e50bc60194359873f039606a41bf8125041a02ba092c065017a0e4c71140cd8076513c0dd408983ae0b940ed8491011102be06c80d702be080a044c6490caa1944320879700ca429445b40658c92190403281ad011101960ed82e5024a5e5c39f865515ca1ed406c835500ca0c6c18e8221042e0ec40b281bb0f4a0a7c06640658caa076c09282e515ca036439f8065289e15eca0981bb09224472032c1db024a0b9457280d92f2e02bc32a86b10d661cfc8e281df02ca052403281fb182a304c1738e5b0c9a0e3470a41fb8a760d7c2e6843c83bf00542bf81a92846186c0fb412585ca075c36640af85ca02bc366872d03f502be17281db0e7e5e5c05781250636077c07e85750ae60a6c3c341dfaf2e2fa432a8ae50d621acc06c81bb03ed049632a81db05ca2b9406c87b52f2e2fa4359873f042e08d40ef40af8caa076c1728ae501b21ed4bcb8075024a0e5435886b30e7e15fc2bc8165015e057c110944f0aea02f4129823f04ae083a11fc2210632109ca278337047e095e97482dd24520a6cb5942538bf217a461a8c25188620942b8423f879e0f8431b85070772130a107cac30a422aec54a85991451049611f82e503b61cfc3668253024a083a129c31b0f820c72107c1db123202b416a820e847f08a417281db0d661cfc32a979715ca2fa43da80d903be08d418c823f0f56513c90f857b0316131c2e881bb07660a7a11fc2290c92455442642358caa1ac4359822105c606ec2bf81f7892218020efc35501b20c6c18e87eb04420ec405e87a5019b026406641859dc63b9437f8e9880df1544037415d835a0faa0a7d3dd0499050e0ba83ca8257069c067803d0b15043637f86e482130a2c3b683c8820b0e4c13640e1a00612dc805408590f6000a027c40507fa08f4104401380260412016c0bd02b9004e0098085005a013c904836b026204240e4823f029e03841444105810a013c016801324120dac0988109075502ce05984d881c311bc2988483080d013e027808505de0382027c04f01c20ff40828ae5010a09341588105010a00b4009836b02620bc43ad8289049a07cc316868d021a16540d68820821b004c36382e0820b004c08280190e3d013e042804f039209841d58085009e03840e4826105e604341538474821b043403a404f805a013c04240e1829e128c144829d07a500b6016812b15c900b601680e0825700b404281050b1200b4082808500260dac39a8142820b004c04287310e560daa016c013010a041401682a2820b021408281c904a60eba016c52f010a0c8c0fb81850d82041415c87e310be0ff40ef856500aa004c2a2802d020604ac1f682570ab20b2c25b823500f61e3c891942b0e21095e04282570fe5041604283fd03be041445d8013010a0dac15781c904a6101c2378075018a4a5429842e18a2a082494a8408855f040c095853307de3e8420f410587fa077c0828075055e0d9c1708409020a1f3c3b542af830a02141a593ea830b061431e801306ce0dac34d808506d203942b482ae86d30d9c170c01305c10d9e04283670e6a09321b3c08504ae0724009863d04ae)) (q (ReplayFast.packedGroup 6 0x59c02d84db013a01a4128416784fa013e02782290c51013e1148061060a013c04e82cd01ae077c11b86d4813b00fc02d8327054e04f2034c27d035a175432e805a809f08a403080b1007e19e40f8805d0e8a00ec012829f06e900fe114809d007e013c220832d02ce34840f8805d00d20b9402d80b50c420c0c05883d5004a15fc0c983a104fa1edc0ca419385ca016c09f4069807e013c0b38d2108820274114806903ba076c0c9823917f62fe40cac03b00ba07c406b8165037602640c494c5031e061c1d095808327013c0ed822903ba110401f81671a4201740f8832d013a306460b8e8710ce3b840c9843907aa0f6c0b2811f028a165c45b4193874e0c44a258eeb061e19ac35687051b721a848a54167846608ac72e406980d20b340c9413f84fa047c1ec833c80d3013c01f841b0659013e0b38069027e00fc04e822903260b140274193845201820c6c29505d1059e11488cd07320772034c03f027e01a40c98233070a39a20a1c3a102ce59fa09fc22900c208a404e803f008a449c31f813f02ce050c11e8f5e82cf190c31f87ba828739c41188c90827f00fc04e822904461d1420e839100d310241198208807f08a42028e9b00d247ec733822f1c9e00fc89480ab8ec63a72034c09d045201a41d083cc80d301a4b7a8e0880d302741148069088206241e58229013a01a4727840507420e02034c405119a01a41d083a71d1e3a54371838880d355d431f884300d2512c1e5867d031a0a4204ece91045259cc04e80a5a3ce018204ed67307ee3afc75e82ad04661c242858e6b013a02941898311060e36c42e0819d1cf902960b48ec1025e1aa468d9409068e3ae204ed67304523af4285803f046639ac02e8c0918163afc38483f7055a026404e80cd015618fc325866b0cfe1a0c760816d02ce530441580a51cfa50c43ee88490d1502ae75e82331cd60fdc75f82ad2ce602ac16283051a36041c6d840ab84523af4b39850b046639ac02e803f01320274066822702da06540e2813f05d1013e0a184390156047c224806903e2013c02e944b0c7e1a0404681db00760f0c1e58187031e476a0b4c86502d1013e0278135047a064e1c28eac828710e4055811f0892093c31840ab88720f5c05583a70c6102ae21c830f044a047c05583b507ba36aa055c22508720c440ee8361023e1c8c0a1861500ee042c11e8237027a02ac7438e4d032639f2055c3dd0156082426284a3286219e4a7186612aea1f74bd188070cd1050e08f82510286588c1044143823e08e40a18e7d07ba0fda0a1c25100ba0c440ee81f1023e050c0d883dd090a131443381af05cd06c67268bfd1d16479c433870302d31cf405c414383b600fc1428169028606c2112c4390622077408f87231cf63ac41878daf085a02ac21884372296089433c8c851a321f7c75681070f3e1c0c09d968301723a8c26b8e0a8873185c1f4c3e9023d10de6038c050862321402e825128b23ab475881af1d56219c7514431821608f411b8ea31d5a39440c9c6790cc255d40338192885b36bc747830303ba18c41d3944b190a01dc08580d683270f2cbd18192867b0c140f8842d00ba018401d833d229e02c4012805b053e026406b442d9b5e3a3c642807702160cf48a7805b01ad0f5676b8e5704723a521c4c3d9023d0a0e06a824c830318340c0401d8bd65892007c01d001e07bc0f9838901b6091a0b1c0d7019d047e21883d5086e2d740b18097085a02e45b28b13001602e40d385e1006e181c141965516a2153441e87ad106645b4418881b023e2a5c7088b5708721b0423c44399332498c36e83790e7510c61ea843116c910de1ea842d017200a45b244319496238c4738767050510b61ea86f9053617b2211c041077d060607d81808507276c4f9413f82a20d3c0b280b1027e0a0a20ac0d701690a6614c80b88827058429584078de202e2200c1612a0502861a280a082c7105c0b14193819a024c0c9416396b6100413189f316b62d74200803702c646fc1a885a5029643f2200ca4b0802278c5ae4401872a2d6c00b81570b96183c0a6858d02e2033c1e685ff08250fd600580b8862f035c1a28060832f00f403f802483030c5c31940b9817206040cb41d383a611342df410382065d2a04ec10301390fbe081971487d7040c9c543e5820615da04cc1030131036e08180da879f040c2ba4101820604020e4c103286904fe08181c880eb04fc03a4137826e01d209dc13b00e904f609e8074874b0e9403a4299853201d204ac09500e9020604080748127024c03a4345868a01d206bc0d700e90e0e2b18074826304c403a43578ada01d2094c12900e904ce0998074825b04b403a412f825e01d2045c08b00e90bbe1ab807480ff01fc03a4121824201d2075c0eb00e90346068807481cf039c03a4127824e01d201bc03700e90ae615c8208855f0abc173406f83e601ba0d0c709034106660cc824c838f01b40e3429f83520a7a0cec2970339093e12783cc8543176c1c1429585de09ea0eec1dd084101f6117807c837f0a840094023852a06fa010c02100450a8e15182be867b0cf41624171801e05c204ec4b101390f062588498877f12c424d43b989621a8a072c4e701c90ece26f80e48763125407243af8aba03921d5c4cd01c90ea626780e4874b157c07243a389a203921bfc4c101c9) (q (ReplayFast.packedGroup 6 0xaec1638e9900ce3b8c01f825d00c9028e03480a327de3b8a037c2c704ba05a2034c06905ce3a6400982c5071e396a034c2f51dca0afc3e48ee30efa482477086fb07e9019e5d1807480cb1c2c414405b811201163a180b88027080401f8013008a4d340e88420808b075c10f805b01621ad457285ef06f2198c070803b01b60252009c03f00ca004c0eb805b0d6a2b942f7869700d1004e1008065269a19942108045093a019c149801280cf3a0c25984b51d0e21fc640406585ce0abc15682931dc64d347424013881621fc009403f807e01940eb805b0d6a17bc01f8065055e016c033865d00d3198c15c840b09660b2a032c02f00c2035c034806f066e02e40328ab900522afa032c02f00c2035c033806900de0cdc05c803f0a92034413e8ee705ca1c9c38a806480df1e2436d84f480d3187c03080d700ce154c04b8ee680cf00fc0178061013201a405280d301b202dc0e282e500ce02e4037827d023e034408b83ad01be2b3c2a0854d156e3dc4511840108560c2472b40df81320eb456785410a9a2adc51187fb080210ac1b683091916135476940d18faa047a037c02f01321e2401f806900c202943ba929f107a1eb42358067017202dc17281c501b2034c060806f1b6e046c1868ee5060a2e84737406f81ba1b8428380df080218da033c03f016e0b940178061014a0364069806901320cdc033827d08d60c2c03782eb1da902de0178061014a00fc034809901821b0416680b701720cdc3c4877508d613e43028e5b1d0a20cc40a85f50a1213b42779142816f00bc0308283014a0364069803f00d2167c0688c331f2a02dc06ac411023d02de1a88579035a22dc2c68017079202dc164834b0ca60a941e540d181320354235840d01a2047a06ace5b1dce3b6c393871503d23b849c28ee481a30264087846b159e15042a68ab715ae288c55f843316b2148a052c03f00d200bc04c82af065611aa034c06101ae016c57282a90836035201fc06123ce00fc75f803f005e018403480a501ae21cc36c82ad0815029675d870b0a92154c29e80b91572006c55b4069807e01a43d78ebc8133183407d863280d300bc03091e70d0e1c240b480690132035c0ee86d9060e0ab428a82e7081213f4108409980c2479c3438169007e02640ee8307055a0c3419582e708120af41da4099858a39f2034c06123ce1a1c0b4803f052e02ac735806101a6035c3af8313013a017466e809902a2177a01fc06123ce1d7c01f81430f5e210c5c382c500d20294104840908160f4c055c6ab034102963b1806985125dbc1c8874d0446386201fc06123ce00fc14483851d5d00fe0308069007e0e14755403f855a034c06b81ef022e043c09a803f064901a63d7802f00c2479c3af81ef08fe121410482dd05ce210c5c3840b06d6145406b80d3032a13f4087803f042236a201fc18b0b6a016414f402f807e08a403481dd0cee00bc09f82290149019e0c296f11d3e1c2c777402f807e01a403382e523ea00ba033c067007e08a41dc816700ce0344017803f01720cd4049812f04523cbc1ba80aa81a308a40b3802f007600fc32e806700d207746018c011d220cfc74c812106be1a7433a934101a2017c0c3809881a3024c040835f0c9e4d0406883ca8243059c01f865d005e019c05c822900d204f42aa85dd024248aa0b3c03f005e01a48fa81da8157580c760402f80ce02e4114806903ba04f401f8c8102ce0ff46418335190e123463b80ab23ce01dc62a80a9005e031c3cc9105107650c41ed8c95062a322a055cc8300ce02e419a822900d2077406b82e880cf08a409e803f0156019c0b391d9031d019e033803f00d208a40ee87270ced019e09e80672c3902ae1148069007e1c74394873305d24bcc64b4069827a00fc114806902ce0a3403b80ab07fa320c62a82ab058e324c0c7830d192a1bfc05c8733192d063e62a8c832ec201d2055c069045200fc09e8167051a01dc0558e670812344c1558111058e01d4739830d1cea1bfc05c87331ced02ae114803f027a01a40b3828d0cc208c408980ab07161ca42c940ab80d204f40b38405058e02aa089c11300e9059e309813f827e08b41188e4e827f04f460e8e6680d304f401f8229027e01a40b3835f032639ac0c783b9039258740ce803e832700fc0b3835f027e01a411481af031e0ee40e48193033b1c9c20a4167827e04f436b822902ce06bc0ce8e4f071a0dd40c48e08833b08a401f819d027e059c35280690456396c0d880b90e4e1c6c05a8e5f1cc21aa492693f11cb213f4a24884f105a4e7c28785111b4e048419883b683631c143858e611e5e397a0d7d2011ca5067609f8193827a58720b3c13f027a39ac72586d704520dd40c4838d1c0904fe01f8229051a018209ec03f009e08a409e813f23b201da09fc03f009e08a4182830f0872050ca9085de827b013c033d1f5007d013e02780671d21034601d816d078a02640684067809e101401f86790452019c09e830500d20c0c74a81e5027e0e8418388fb070d04f601f867904520b9432e813d0e8a0e84afb809d0e521a7209ec03f08720e9c127404f807e013c09e8167013a094432983a1074e10e20b3c03f009e08a433c830f2bee10e41d08652827b00fc02782e5045219e43949154813b0cbc09e4069807e016c35a817d11a9013e01f8305009e) (ReplayFast.packedGroup 6 0x171c87e81b900b6006c85582ed0591016e01d80b5008e0efc2e3849d21fa06e4a7186190172190c05a82e504fa1aec96c80b319dd007e072801f0e1a1c14278404d915602e201dc84304520134333849d020a0b7c16282d102121be41bc803b0e86502405180d72a860c4c02d8e8d1de23bb40558e7680b7406c80b8fab19963ddc34786ab090d00ee4218667009a1274084810505a20b14953835103de00ec08a805b0e42555c21f405b86a207bc06b805b087d045617880988077210c333804d093a04241bc810501a60b4406b8097017e0bc400d803b0201042608c820d0232045405c810505a2035c16f81c3021204ac090410985ba042422b412b8a3e0f3a090c119022a02e408280d705be04ac096828902420424a049098825b1c2438590951bfa50240858cf08257046405c810505a2035c1b18109202250249d98cca824338040858cf282330c6c95341158cce013424e83ab000504262a78557082e1a52082c10505a607bc0268667254e12744218351087e021c00380a080770d2c043821900750416421812105de0ba40f7804d0cce3e549538015022a210c09082ef05d204240f7804d0cce3e549538015093a046409c96f906fa09fc012821d04320412090c8430682048200ac01502a60a2a090c00702134a9c333804d093a3e5442181ef04aa021c084411b80fe01d208cc84303de053495341178ec6093208ac0eb0f7d044e3cb811e821f0bc405c404981fe0122086c04901fe078a024c049001600dc3768513079e00d4289820d1dcd012685785b1034e187402484670382195432c85bf0ec242aa024c10d03b60124857814124760d22086d0af02e605d40a0923b03e6119c0f187bf0256012414a82f300c20e4c13340db81b60fa2072c01f08e21c0c279405180a21d3206dc0db0c89037e0888cf481b70f6c1ec8fb281a336447a59087270e420201ac0b9006a150c1ef40cb861a04e2063c27d05c902de00d80b8814b00f4081406f84fa047a009c013080901a6014812480cf012c06540518aaa0a72003c06900c201440378067016e0ac405280c7071607fc0fe8007021e0bc424e867d0e6631ca003c02f00c20e2c0fe81111a4e344c02a8b21021a07dc0038096818f029406f8068814b0344030805100d231cc31680b901b602dc158806700de01dc05282e9071633bc0fe825b24860c242c1817e814b02e403093ef084207f40638337014a490ca458560818f108401780c681b7018403480db00de0e2c0fe80e5021f025c63940e58c5e4efc2e7862b0195036e03480db01bf1cb463940db80d203443178c7281a3083463940c79cf2399c1fc8d16816f01bc03480b70cca527a05bc1b500ed019e03b831318e601dc030806f048a014403482b1031a0c14332872d084202e40fe80a5080a39e403b8063081e0c3c10d8217114e163c03340a582221c0c69240a383861cec05c406f80de393c1c7840480df01440888443071e3442028c06100a201bc63e405199060ff462a82ab03fa028c052805118fe090419440a584b60ca2051cc9719260ba4641806900ee028c186873305621bfc05c40a39926320c034852f19221c24044c777017101466488c8307fa31541558069005e0b1c6408c97015219bc1558077081e1cb405c87030562147c18a88a707b6047c41d969f0fba0e543c281b7283e01440129379020101be1c783fc80d301940c78113022e01d202dc065000615242a9853d1762155405c80d9002a1bc40a4403f841a000201dc0e50e9a09ac1a892a6804f026404b40038132025c000c06500023a84037803f004e045c0878115192e36fc695803b00063bb4044805b01720b3416f88e10e823a347318069162a09c2001cea1022e000c64b40958a92154c34a402780023a8401f806f1842035c067833b0dd2103c03a813b007a016404a81bb25b2108c377800384ca3b0a000c0a50016000464b800300fa34ac09b802705e63a340cc80a905de0b4c0638e630f3a1e64b7d87931dda197417c8e772c121d9402a978b1de619cc2ee407d801654b2001c0a5001602e400180a301ad000e03280a5001602e477887071dda000464b824d1a56033c15b850105de000c3ce880704963b7c025865f224e0e3c7314001814a0934032812d1a56000477882b7068900060968d2b024e36fc0538f211cc6053c01882c1018e3a343ce80011de60bec73b807d1dda19cc1e88ec2814b0fd40d983232ea201942ab854f11fe1a5405288ef0dba02dc06980d906021b84535973f177d02de18087f8814b01942aa854f0aae5d442a18bb102c206cc16c86e925ce1fe2051c8ef05ea166a04ec09500e901be0098ea080d31274377406787b6047a032c0651cb60e3c173406580ca019c03481e103aa54da034c06705a6028a033ce99002600fc03482df00cd01a674c803f1dc601a40328e850d5601bc74c8013007e07f4173809d191e0c541898ed51cde0f6c13a87dd0f0a3aec0f594791dc101be74c8013007e07f403782df02d251e475d406f9d3200fc033c06700d3096475d406580d201c403280b900163a6408c8067007e004c186806e80e301a423480710582028e771876305cd01c603484691cb6348c173802f1d320464033823b007e01c476a80a31dca11543e387e706723aec38195d2814748e477082651d75019637c80690146)))) (q (q (ReplayFast.packedGroup 6 0x2600d806300ce00ec023805d063256e418f827f001203ac05a80cf079253ba004c049008e017418c827f063e56e400d806300d6020402c837f007602d4a77801b00c6007429281010012127a040c01b00c60f0400d8063008e017418f806b2b72016621f8059000d01ae1d183c10b02033a024c04700ba0c6413f831f2b720124286405d80d6006c03180812a620172040c01b00c64bd2035c01b00c601ac040975f27e20d440b482cd289e02ca040c06b0082183c01d87b50036018c20781db002a09f41848025023e12740408411091101ae035805d803600ec05a81db059a0c2409c40478076006c02e804700820b540ed405d83e2006c031803b1f2a01ac0ed830501560a2c02e8138815700ec00d80631f2a1ed40f8806104320f241a7805a80d7006c0318067aebe000a031c6630cbe05a200dc01900c6006c178829a80c7006c1aa932b0031013e160804b852a027a015c40d07fd006600d83ab075200ec015806b00960c1400c82cd013d0066035801b07520eac015804b060a0c3413e811f01460064106404b80d6013c02580ab00360ea4023806703d9012e015803b00d6006c1d483ab009e09ac183804b185e02ea027c06b0156006c1d480d1079e018c015803b00d6034405583cf0096006c13e80c7185e047c1d583a9014602b401d801b075200ac035804f015609f4063827f03e6079c17580d281a3006c1d7806b01560ea406840d39d2a322c0858db4818f0ea40238367016a1194396821480d700ac17a82f3057e002c055801b06fa034c1e7404b805609f4055801b06fa0ea402580c7079e01ac15f82f301a71ba4296406b803602ac06383cf00760d541d483ab005609fc1d881f306fa034c135860f01b60054387806a81b7006c1d483ab0076034c13580ab018e0f3c05c804f005609f402582cd01b60c2407f82eb06b5036e00d83ab00760d541d4802b04fe07cc069860f04d60df403540d3803602ac06383a900560c14068c20d2a85031e00d83b10056013c05583ab075200ec00586f904fe09f402581f30c1e031c05a80150e5a0094232953d01f20c2417580d0818f002c16680bb812e028a056c3030033104400c404b85ea0c3402580638e42550a025c11f082218f2015c063007602ac05680d30096006c1d4802b06d2031c17f80ba815b002c05640c78af20f3c00b861b0a3a1bcc37a8159041a0d4c06d82e10e8e1934bab402b807602ac03180d30096006c1d583a901de002c17d82ff018e08347c9802b210a37d4672863b1e9503be1728c3303b5034e0958725015b1c5c17240638076013c055852f00c60c8c1a080ad01ba034c0778663048e030408e87a9106e0e7456440ef81a64d1ca9880ce81a702ac031800b079e02b407e801b06aa02ce00b843e815b005c00d837d007602ac031800b079e14b42f588b506820ea41aa80b301a602b4035c58725920f2403581770796194a069c01b0076018c00580b90756198c214847d0ec649ea059c01b00c6002c05c804b07560bdc0598663041a420484386fb210902ce00d837d0156018c00583cf0a5a17ec2fe82f7080617ac1aa80ad087210fc11086e6815b17f42f593472a62073a031c06300760b94331802d0156006c1d494752a85018e00b801b00760d5417281db186602ac21f80fd079e1cb401d80ab00360d5417281db0cc630cc1d5804b00c60c3c21f80fd079e1be47468e771dda398c58a8ea080c7076c05682e5005a0c64adc8063079251d4212404b8076012c059802d05ca198ca3a824c816707e4025c03b009602cc05dc0c705c902ce02580bb0076006c1d583a900160c0417d820d00573c4c65f8fd31bbe3da401580530245012e05d842701a6005c00580b900360eac0258e871d121bec745404b80360df4055800b079e22d433182d90166012ca77815701ca3e5400a858a81670b6433180ab00160f3c1a08427009e006c1be94bf103e1b4400596ab01660baa069c03b005a0b940ed831d063256e43da86631866018c1e494751e260e3471840bb8176109c1ed811f0b7e165c2d186e30076006c1aa81ad064217dc3ae80d305ca076c18e83192a9e011c171814701dd034e21383210bf617dc0d685bf0b2e168c371803b009e02ac00d837d0682002c1e7954f0a5a091c07f80fd02ca0dbc547842f0fe902ee1ed811f084e00ec06382e50016083400d83a906020c842fd81ad0da6165c2d186e3007622dc2f2874b0736051406080bb1cee325c7318dbf0c7623a2063c663293d02ee17d84810cc60b92059c0ff079d013e05d80b30076002c02740bb80360eac1d4803b041a3bb4af78c968167006c1d5803b07524f8c0e3975c8157006c1d4803b01ae02ac18b82ef04f6076a055c03b00360ea41d580d7068a027e135806080cf0acc232401b80360d1400d80d7007602d4331849d0096058a00dc03b015602cc033860f0036027cbaf859f018d027e01d80b5115a198c04f40678076019c1e0859f0169006e00d83eb015600ec05d80d32ebe190c32380470de2039430782d7039503962fe81a902bd02ee059803b016a198c05d849c8167002c055c3e50037006c331849d0782171c0b84067808e0efa00dc01b0c1a00ec1df83c1001a011c0258643115a0a0202dc067019d006e00d831b0e724efa00dc60d0c3200ec05a82e5008e12741df86410af2) (ReplayFast.packedGroup 6 0x4208fc16102a6025a02ec66300b902e60b08290801302e4004402b8056002208ed3050011046e0a880088233053c0044115829a002200fc01f0011043e0a48008806b00d4004405180a20022085c147001104162258008820304fc00440f782760022078c139001103be1de800881d704b400440e788b60022070c11d00110376082800881b7279400440d381de0022068c0eb0011031e06d8008818b034400440bfadca0022056c0ad001102ae0558008816f16140044095a5260022044d425001101e6381800880eb0cd4004406f866e0022035c333001101a6384800880cf1bfc00440638d86002202ed135001101662a38008809b1c3400440458e0e0022020c701001100be2a780088053018c00440218d12002200ec5550011006602c80088027106c14440118a5e0262007c44f0011000e004852f0aaa000a004c021003a0644008800f0026002403980210b86181c31288350f6249940bd86850afa052c24594fe8023004410b822907ea0e5400e80130042002404a806507d6101c04b80211d4239dc779867102d231ba008c00f00260024039801d004202540bc81c901122732004c0130042007400c8351275a01e400483b700210066010856080230d449d6806500f2006a007c0290026004400c80cd0aa6003c952801d00ca03fc1f54019805e007404b80110052003c0098477141e1d5c20b854d22f60dcc4f78a151c220fac1a8401180824eb4008801d012e00a40098477141e105c2a685e700320dca020ca150023003c0088411021500be017802107e100be0078263004216f2014c01d142e003c131801d17a1003e0338021001d004600e80f6801f00740c8835900261c4c94f8831001e00441fa802f0052081c939826e8053005c01484c880230044964835d23361de2008c605233609ba007c00f0ef2004c2a680c5253e20cc40a86c9257a45b4020400f8026003c94f883322da1d5c026400f8026181c8cd800f0d7a58d417e80dd042614bc2a98412801f0fd4007802f0ee9003e10b83c702da004c00783f5003a016c008809702ba017409a819b008a0b6c1364067803a004c0108451051e0fc425687830c0a153494f919b05fa20cc1fa83fb22da00bc1f087570052013636480418836591a014c04d00de0404035811480130074203800880431e0400ec0bd01e200a400e8021002643bc04c4029817e00a402087188053007401080130a6e0192010c0b700d218e200ec01d005200840924041805229c2010c01d004200a405f8a868043043c00e8029002643bc05e8a1a803b043c05e80bf016e004c00e87190e5e43bc256401d816e18e405f8013021e00749698358803b043c05e88230f861eb40108477002601cc71c801c8043008405f82b480432074407810f017a02fc0098021051e171403984bb2b2a0b3a010c823017a03c43d687c3002601cc948801d918e4b840a580c10039004e01083f50082050c03a801301ad01063c0802080271064009402182d6035c1fa80410042076a020c16b01ae0fd403382e9004301bc020802108220e4c1fb406782d6035c3af807500820084360934d00ce06443ac8411006e591c43788770fde4694b2a828f07f6068c8b4407587ea050c08d40678676033c08f8145018d01061fa80d3008201d4033812f0836004a033c3f5259201046198749026e04ac03380e080eb034c1fa820080830fd49648061019e02440aa866d00ea04f414c8067077e0102069c3f502be035c030809100ee035c06780a101ce0d3a010c3f5004205a40b18096804305c40b183f502be035c03080210f6a025c069807f007a00940a2889681a70fd403a81192b6d008606b83f502c605c40af802100ee028407383c90ac100861fa80d700c207fc3af815f23ea00843a9875101a6097c04b812082e3033c06b816b82c60fd404b8169826e059e1268ea105260ab4746934d1de1058e0a186db0ac1046e0af8061019e10ec03a811b10b10086067809100fe096412181bb0042162a04ec09d00c1057e22380d7081d057639b80970279032e16680ca82b304bc030415786c61d8c80d415381f60eca05cc6f918b1010602080b881ab0f5c06a41518df20f920a7c6f9288d053637c83ee80d301a405c41498df20f3a01ac6f90069051e37c8f9c82870d5c05c411f82ba047a078c0f10171049609280b881370f5c04d414183a6047a09fc6f9042904f60fd80b882771be42c841398df208d209bc2a9017101e603c80b8826b0d3405c412d8df25db2095c17d0171048623980b8823b1be423d4029805202e208cc67b017102fe05f80b8822b114c05c410ba2b2047a084c321023d041637c8ae482031e8408f40fd95ae047a008c011023d03e63aa811e81df1be43ed40eb8df24da206dc6f90fb1034e2f180b881a31be4b8740c78bb2047a05dc5d7023d02ce2df811e815b1be4aa340ab8df25492041d223023d02060b5811e80d71d7408f40678e5a02e2031c6f90ded017634b80b880b706b408f40598df20a6a026c449023d0126226811e808f54fc1b84041847e083c29c84b70e66094a01fc05f0205002e00481a50036002c36d83be8017002400d809880130024005801b007d0076041811e802b1d040264009808e017418c801b001205a416680632b720c7c03082cd007609a4135877b008216bc7ca801500b5)) (q (ReplayFast.packedGroup 6 0x5e4003802101fe01cc86c85ad01fe43640b985bb0b7216c40b780210a262044021860d006e187400180230f4e059407a80b101ba47940df402383ea07cc4418105199a0a241ee8cbc800f004401b80190c1a031c08a91c5000e4c642f940198022471400e8063012e00440bc8019013600740318011006e00bc2e186228033007401b802f01fa0124041810f021a02cc079909901ba1432008c011002b003430680fb003218d2003c01d0eae18240c0860d09d602fc07780db06461d2c40980e1023a0304067843b000e01840d4803d010e0092008c01d0022016400a811900c900461ac801100420032008c61b002a007402c80970046009c0bc8065183e004419d86e9019e34ac014801b1dbe02bc282850309f63bc41a180ad0156197402d80bb01f20204bd192d9155e0bbc080402981ba034c7784023803a016408d8064802b00542b040218406026200ec713082e00041fb401580324efa009c12f026610ec0678061035606a40cb401181ae04c406e81670191003600080971d85000e02f803f014a060a000c019022e000406e80128003008c00e8003000212bc7ad801b006a105c2b04001801a045c0118011002a01f400e8029003600041a0802080530074001838f06e500061a0802902360002014c0bd06e900861028375017a033405c810e803b0d14008c023022e004400ad27b05110046011800d003a076c008800500510046011801d03b60034020803b00420054018804d1eb600441868df88063000c84a4021801a008c0148023003a076c01d80790062350c6d18021061a340a018c023007601e408380311ba20e3c1b24031804600740ed830d09a60e3c7b2401d801a008c020801d0a520e3c7a9401d8046398c0068023008200c401d80d700ea00e40f487cb1012123c06c80d7003a0ddc0c48103245200d4773403b86c60e3c7934031801a008c75080410062035c01d80288083198c00d8089002900ee02880791de6550c1dd8313017a09ac1ba403183b600a4002807908ca0c3406f8da280530dc41c78f608047045c00680410046011c80b866505be4d34044808d1b3a3f4c8508cf10152023a011c117008200ec01180d703a2055c026806f0ba600d42b04023801a045c020803b005219949a680eb0112023435380450046332c0038d6b00621f3caba82411eed008e03c8da309a63f5c67a80a900461e6488280d504f101160cf80792e2500a6020803b02ae01342e9802904ae09643bd81c902b100a6150803b211a00cc0208157008a08a412c82410b6e3e6c08880290109011615082e90146055c183820505863e6c2db8055022201ec014828680830b4c7784035a75a522c08d8350801b045c01a80ad0156031432e86b50d62093400b8411022604241cf90a506f61e8c006825b224d00d6144838f07223d8c2468e488017198c044800a806335ac7d58e37201202a4bb490fb2d0500b601680c4805300c417480b500760924889803501ce36548468067211e0c3407480291bee0fcc28780a7008a2baa01ac031016a00ec889824905d200d46d0806900ce36746d186610ce600a408583a4805319cc35c8028806b018428280b5006a096c8274035806202d401d803507e61414174909f0146098418387cf1f3500d612c8ec28063037429c402780ca009c03680370266057c03080cf0122022c03f814b037610ec0e686030c1e18442d48dc5059d009e06b812f01ba034c84c402181ba006c16080110042009c1838f76804f00c406e80568043037400d8011059a0b046b54011800a03741668075020e36540f487c5224653641838d4c800b03740138021047200140ec8079059a004401a84e908ba006c2a281e90f8a448ca6c83070ac900d61c78026800b008403c8035008204a46de8027071e00d402081290042009c11c80dd059a0fb401881bd000a0c1c091841e80830374166934d05821a1c0254035a69a0044038402780224d34038802100f24d3473086b500ba4d3472c830700420374166934d004e392c0278d10804f4d3401381291b4d009e010807901ba0b349a682c10d0e009c01a801b086a010403b404580a6038a020c313013d00d60108079269a004401a4027804201e49a68011004e00d601a8f58804f008406e82cd269a0b04343801b004e01041838cab008a31ac6508c571932013e01994b5226d01163438c61008a33e46e08fa11b910116a00878f0f22448c3cd913701d9010603c8f51194e373c6a08033047a5ac2013c0dd059a4d341608305013d008606e82c100424d34727402181ba0b0401082cd1a2d0086343802101ba0b349a6804e80434d3406e82c1004e029c0de82290042024c1ba86be804f03741608011071e0e5c094846c80230134008802701ba0b0435a934d00ba3c741c7851a806b037416080ca804f0114020802705ea3bba013c04d008a3a72008c04d008a14bc343848b096600441448027006a406c08f809901e100d60018687091614bc259874d054600440208045024e0bd46ff96971b3d009e008852f0966011401a809d057e009c6d0409d80060044022804d096600d406b8d66802312cc026804101ba0b041668035002235a201ac00309fe00cc972401181ba0b3416084b3091614bc343830d0242047c29784b3002200d404e405780ae048a090c04d1ad65a5c6f140118966) (q (ReplayFast.packedGroup 4 0x34000802f00b20602000c01d00060004031841705110006001841700060004006800500220054001801d00020014008800708ba002c27b800f068a0b040618009002500460018007001602b4006800f00220d141a080bd0392005c1b54011800602b4007846d003e01bc035865d018a5e8c08086b5048a0042003c003001e074403e802d003d00160018001001e1b7404486af0cba11c40038345000a035c07b401588da01bc0c040138002004c1f3400b8006003c005401380060074007827304ee025435386ad10ea03dc4308323016e0d12004c0330fba201c2474001802a000c006800f001204541a280e10026035c00c80a100ee00040dd85c10ebe08ea00bc65d2f4500260018009001e006c0068383002e003405e8a150006105c001800d017a01bc007898b0682072437540178006003c105800d0c1a18642e383e302b6005c07280d0800f0074001800d0c1a01bc30c80b710be45b404a805b000e171c06840098006003c00d80ad001a1b74a4580090706001e00e800300de02dc42e800717ae1dbc53e40198006003400780d70875004627983e709ee117423180a900661d9442a4007803a000c003802b02820032003c003001a00dc289806f00fa10142068140800709bc001800d017a11da001c0110032050400c8011006e) (ReplayFast.packedGroup 0 0x3a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31669 : (runProg 6 (evenMask 217) (s31669,get4 s31669 0) p31669).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4637 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4639 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4661 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 15] [40] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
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
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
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
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h26 h28 h58 h62 h64 h78 h80 h87 h90 h102 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u122 := (R u58 Z2946 58)
  have u57 := (R u62 (R u58 (R u26 Z2953 26) 58) 62)
  have u60 := (R u62 (R u58 (R u26 Z2959 26) 58) 62)
  have u50 := (R u62 (R u58 (R u26 Z2964 26) 58) 62)
  have u42 := (R u62 (R u58 (R u26 Z2965 26) 58) 62)
  have good : Claims4 f s31669 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3620,(R Z7666 u64 64),(R u1 Z3 1)⟩,⟨(R Z930 u90 90),(R Z5020 u127 127),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1515,(R (R Z6246 u16 16) u80 80),Z1515,Z1515⟩,⟨(R u109 Z2328 109),(R Z7169 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z174,Z3883,(R Z7811 u64 64),Z174⟩,⟨(R u87 Z1072 87),(R (R Z5304 u60 60) u124 124),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R Z1677 u80 80),(R (R Z6766 u16 16) u80 80),(R Z1677 u80 80),(R Z1677 u80 80)⟩,⟨(R u113 Z2616 113),(R (R Z7324 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z348,(R (R (R Z4637 u60 60) u102 102) u124 124),Z348,Z348⟩,⟨(R u87 Z1184 87),(R Z5495 u42 42),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1959,Z6897,Z1959,Z1959⟩,⟨Z2846,Z7408,Z2846,Z2846⟩⟩,⟨⟨(R Z589 u28 28),(R Z4851 u102 102),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u26 Z1312 26),(R (R Z5771 u60 60) u124 124),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2196,Z7001,Z2196,Z2196⟩,⟨Z3318,(R Z7527 u28 28),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3686,(R (R Z7696 u28 28) u64 64),(R u65 Z31 65)⟩,⟨(R u87 Z979 87),Z5199,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u78 Z1553 78),(R (R (R Z6292 u16 16) u64 64) u80 80),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R Z2456 u64 64),Z7190,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z192,Z4074,(R Z7847 u64 64),Z192⟩,⟨Z1104,(R Z5376 u42 42),Z1104,Z1104⟩,⟨Z1784,Z6786,Z1784,Z1784⟩,⟨(R Z2678 u124 124),(R (R (R Z7342 u16 16) u64 64) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z380,(R (R Z4712 u60 60) u124 124),Z380,Z380⟩,⟨(R u87 Z1200 87),(R Z5671 u127 127),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2035,(R (R Z6925 u16 16) u80 80),Z2035,Z2035⟩,⟨Z2874,Z7429,Z2874,Z2874⟩⟩,⟨⟨(R u45 Z633 45),Z4872,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1388,(R (R Z5799 u60 60) u124 124),Z1388,Z1388⟩,⟨(R u43 Z2224 43),(R Z7033 u64 64),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3382,Z7569,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3773,(R (R Z7747 u28 28) u64 64),(R u65 Z65 65)⟩,⟨Z1017,Z5258,Z1017,Z1017⟩,⟨Z1601,Z6476,Z1601,Z1601⟩,⟨(R u113 Z2507 113),(R Z7264 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z247,(R Z4250 u127 127),Z247,Z247⟩,⟨Z1125,(R Z5397 u42 42),Z1125,Z1125⟩,⟨Z1866,Z6820,Z1866,Z1866⟩,⟨Z2734,(R (R (R Z7359 u16 16) u28 28) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z434 65),Z4768,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u87 Z1228 87),(R (R Z5714 u60 60) u124 124),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z2058,Z6943,Z2058,Z2058⟩,⟨Z2891,Z7456,Z2891,Z2891⟩⟩,⟨⟨(R u78 Z715 78),(R (R Z4898 u60 60) u124 124),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨Z1412,(R (R (R Z5832 u60 60) u102 102) u124 124),Z1412,Z1412⟩,⟨(R u43 Z2247 43),Z7068,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3465,Z7599,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3829,(R Z7781 u64 64),(R u65 Z125 65)⟩,⟨Z1033,Z5280,Z1033,Z1033⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),Z6724,(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2552 113),(R (R Z7304 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z315,(R Z4530 u42 42),Z315,Z315⟩,⟨Z1141,(R Z5463 u127 127),Z1141,Z1141⟩,⟨Z1885,(R Z6855 u64 64),Z1885,Z1885⟩,⟨Z2801,(R (R Z7383 u16 16) u80 80),Z2801,Z2801⟩⟩,⟨⟨(R u43 Z519 43),(R Z4798 u127 127),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1244,(R (R Z5747 u60 60) u124 124),Z1244,Z1244⟩,⟨Z2083,Z6975,Z2083,Z2083⟩,⟨(R (R Z3153 u126 126) u127 127),(R Z7482 u64 64),(R (R Z3153 u126 126) u127 127),(R (R Z3153 u126 126) u127 127)⟩⟩,⟨⟨(R Z773 u80 80),Z4954,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1487,Z5972,Z1487,Z1487⟩,⟨(R u45 Z2309 45),Z7109,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3525,(R Z7643 u28 28),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3639,(R Z7672 u64 64),(R u65 Z19 65)⟩,⟨(R Z934 u90 90),(R Z5028 u127 127),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u26 Z1520 26),(R (R (R Z6254 u16 16) u28 28) u80 80),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R Z7176 u16 16) u80 80),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨Z178,Z3974,(R Z7822 u64 64),Z178⟩,⟨(R u87 Z1083 87),(R (R Z5324 u60 60) u124 124),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z6770 u16 16) u80 80),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2647,(R (R Z7328 u16 16) u80 80),Z2647,Z2647⟩⟩,⟨⟨Z357,Z4659,Z357,Z357⟩,⟨(R u87 Z1188 87),(R (R Z5503 u60 60) u124 124),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1966,Z6905,Z1966,Z1966⟩,⟨Z2853,(R Z7413 u28 28),Z2853,Z2853⟩⟩,⟨⟨Z605,(R (R Z4856 u60 60) u124 124),Z605,Z605⟩,⟨(R u58 (R u26 Z1316 26) 58),(R (R (R Z5776 u42 42) u60 60) u124 124),(R u58 (R u26 Z1316 26) 58),(R u58 (R u26 Z1316 26) 58)⟩,⟨(R Z2205 u122 122),Z7005,(R Z2205 u122 122),(R Z2205 u122 122)⟩,⟨Z3328,Z7533,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3722,Z7708,(R u1 Z37 1)⟩,⟨Z989,Z5204,Z989,Z989⟩,⟨Z1573,Z6306,Z1573,Z1573⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7205 u28 28),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4110 u60 60) u124 124),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1108,(R Z5381 u127 127),Z1108,Z1108⟩,⟨(R u107 Z1819 107),(R Z6792 u64 64),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2682 49),(R (R Z7346 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z386,(R (R (R Z4728 u60 60) u124 124) u127 127),Z386,Z386⟩,⟨Z1214,(R (R (R Z5684 u60 60) u102 102) u124 124),Z1214,Z1214⟩,⟨Z2046,(R (R Z6929 u16 16) u80 80),Z2046,Z2046⟩,⟨Z2878,(R Z7434 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4878 u102 102),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1392,(R (R Z5808 u60 60) u124 124),Z1392,Z1392⟩,⟨(R u107 Z2228 107),(R (R Z7054 u16 16) u80 80),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3395,Z7574,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3795,(R Z7759 u28 28),(R u65 Z69 65)⟩,⟨Z1021,Z5263,Z1021,Z1021⟩,⟨(R u87 Z1609 87),(R Z6552 u28 28),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u113 Z2511 113),(R Z7289 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z269 u14 14),(R Z4310 u127 127),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1129,(R Z5403 u42 42),Z1129,Z1129⟩,⟨Z1873,Z6825,Z1873,Z1873⟩,⟨(R u62 Z2754 62),(R (R Z7364 u16 16) u80 80),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z455,Z4775,Z455,Z455⟩,⟨(R u87 Z1232 87),(R Z5724 u127 127),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2062,Z6950,Z2062,Z2062⟩,⟨(R Z2942 u122 122),Z7464,(R Z2942 u122 122),(R Z2942 u122 122)⟩⟩,⟨⟨(R (R u78 Z719 78) u80 80),Z4922,(R (R u78 Z719 78) u80 80),(R (R u78 Z719 78) u80 80)⟩,⟨Z1456,(R (R Z5844 u60 60) u124 124),Z1456,Z1456⟩,⟨(R u107 Z2270 107),Z7075,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3491,Z7608,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3861,(R Z7786 u64 64),(R u65 Z130 65)⟩,⟨Z1037,(R Z5285 u102 102),Z1037,Z1037⟩,⟨Z1656,(R (R Z6732 u16 16) u80 80),Z1656,Z1656⟩,⟨(R Z2574 u122 122),(R (R Z7309 u16 16) u80 80),(R Z2574 u122 122),(R Z2574 u122 122)⟩⟩,⟨⟨Z331,(R (R Z4544 u60 60) u124 124),Z331,Z331⟩,⟨Z1145,Z5476,Z1145,Z1145⟩,⟨Z1889,Z6869,Z1889,Z1889⟩,⟨Z2816,(R (R Z7388 u16 16) u80 80),Z2816,Z2816⟩⟩,⟨⟨(R u107 Z545 107),(R Z4805 u102 102),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1253,Z5754,Z1253,Z1253⟩,⟨Z2093,Z6979,Z2093,Z2093⟩,⟨(R Z3232 u64 64),(R Z7500 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4963 u60 60) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1493,Z6012,Z1493,Z1493⟩,⟨(R u109 Z2314 109),Z7138,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3572,(R Z7648 u28 28),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3656,(R Z7677 u64 64),(R u65 Z23 65)⟩,⟨(R Z959 u23 23),Z5038,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u62 (R u26 Z1526 26) 62),(R (R Z6260 u16 16) u80 80),(R u62 (R u26 Z1526 26) 62),(R u62 (R u26 Z1526 26) 62)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7180 u16 16) u80 80),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z184,(R (R Z4037 u60 60) u124 124),Z7833,Z184⟩,⟨Z1096,(R Z5362 u127 127),Z1096,Z1096⟩,⟨(R (R Z1756 u42 42) u50 50),(R (R Z6774 u16 16) u80 80),(R (R Z1756 u42 42) u50 50),(R (R Z1756 u42 42) u50 50)⟩,⟨(R (R Z2652 u50 50) u60 60),(R (R (R Z7333 u16 16) u28 28) u80 80),(R (R Z2652 u50 50) u60 60),(R (R Z2652 u50 50) u60 60)⟩⟩,⟨⟨Z365,(R (R (R Z4681 u42 42) u60 60) u124 124),Z365,Z365⟩,⟨(R u87 Z1192 87),Z5658,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2006,(R (R Z6917 u16 16) u80 80),Z2006,Z2006⟩,⟨(R Z2864 u64 64),Z7419,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R Z612 u80 80),Z4863,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u58 (R u26 Z1326 26) 58),(R (R Z5783 u60 60) u124 124),(R u58 (R u26 Z1326 26) 58),(R u58 (R u26 Z1326 26) 58)⟩,⟨(R u43 Z2213 43),(R Z7015 u64 64),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3352,Z7542,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3758,(R Z7734 u28 28),(R u1 Z41 1)⟩,⟨Z995,Z5215,Z995,Z995⟩,⟨Z1579,(R Z6346 u64 64),Z1579,Z1579⟩,⟨Z2482,(R Z7226 u64 64),Z2482,Z2482⟩⟩,⟨⟨(R u65 Z226 65),Z4190,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1112,Z5385,Z1112,Z1112⟩,⟨Z1837,Z6802,Z1837,Z1837⟩,⟨(R u113 Z2712 113),(R (R Z7350 u16 16) u80 80),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z395,Z4740,Z395,Z395⟩,⟨Z1218,(R (R Z5699 u60 60) u124 124),Z1218,Z1218⟩,⟨Z2050,Z6934,Z2050,Z2050⟩,⟨Z2882,(R Z7444 u28 28),Z2882,Z2882⟩⟩,⟨⟨(R u109 Z659 109),Z4884,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1397,(R Z5818 u102 102),Z1397,Z1397⟩,⟨(R u107 Z2234 107),(R (R (R Z7058 u16 16) u28 28) u80 80),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3434,Z7584,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z88,Z3811,(R (R Z7767 u28 28) u64 64),Z88⟩,⟨Z1025,Z5270,Z1025,Z1025⟩,⟨(R Z1621 u127 127),(R Z6600 u64 64),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u113 Z2515 113),(R (R Z7296 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z276,Z4355,Z276,Z276⟩,⟨Z1133,(R Z5411 u127 127),Z1133,Z1133⟩,⟨Z1877,(R Z6840 u28 28),Z1877,Z1877⟩,⟨(R (R Z2781 u102 102) u126 126),(R (R (R Z7369 u16 16) u64 64) u80 80),(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨(R u78 Z486 78),(R (R Z4781 u60 60) u124 124),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u87 Z1236 87),(R (R (R Z5729 u60 60) u102 102) u124 124),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2066,(R Z6961 u28 28),Z2066,Z2066⟩,⟨(R u107 Z3041 107),Z7471,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R (R u78 Z723 78) u80 80),Z4930,(R (R u78 Z723 78) u80 80),(R (R u78 Z723 78) u80 80)⟩,⟨(R (R Z1463 u90 90) u124 124),(R (R (R Z5854 u42 42) u60 60) u124 124),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u107 Z2277 107),(R Z7081 u64 64),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3500,Z7624,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z158,Z3874,Z7791,Z158⟩,⟨Z1042,(R (R Z5291 u102 102) u127 127),Z1042,Z1042⟩,⟨Z1664,Z6739,Z1664,Z1664⟩,⟨(R u49 Z2588 49),(R (R Z7315 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u87 Z336 87),(R Z4592 u102 102),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u87 Z1176 87),(R Z5483 u102 102),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u45 Z1904 45),(R Z6877 u64 64),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u87 Z2823 87),(R (R (R Z7394 u16 16) u64 64) u80 80),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u107 Z554 107),Z4838,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1293,(R (R Z5758 u60 60) u124 124),Z1293,Z1293⟩,⟨(R Z2097 u102 102),(R Z6992 u28 28),(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨Z3237,Z7506,Z3237,Z3237⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5002,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1499,(R (R Z6172 u16 16) u80 80),Z1499,Z1499⟩,⟨(R u109 Z2320 109),(R Z7144 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3591,Z7654,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3679,Z7682,(R u65 Z27 65)⟩,⟨(R u87 Z968 87),(R (R Z5051 u60 60) u124 124),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u62 Z1534 62),(R (R Z6276 u16 16) u80 80),(R u62 Z1534 62),(R u62 Z1534 62)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7184 u16 16) u80 80),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z188,(R Z4046 u127 127),(R Z7839 u64 64),Z188⟩,⟨Z1100,(R Z5372 u127 127),Z1100,Z1100⟩,⟨(R Z1778 u102 102),Z6779,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨Z2673,(R (R Z7337 u16 16) u80 80),Z2673,Z2673⟩⟩,⟨⟨(R Z374 u16 16),(R (R Z4690 u42 42) u127 127),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u87 Z1196 87),Z5665,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2021,(R (R Z6921 u16 16) u80 80),Z2021,Z2021⟩,⟨Z2870,Z7425,Z2870,Z2870⟩⟩,⟨⟨(R Z616 u80 80),(R Z4868 u102 102),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R Z1383 u28 28),(R Z5792 u102 102),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u43 Z2218 43),(R Z7026 u64 64),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z3372,Z7558,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3762,(R (R Z7740 u28 28) u64 64),(R u1 Z45 1)⟩,⟨Z1002,Z5247,Z1002,Z1002⟩,⟨Z1588,(R Z6364 u28 28),Z1588,Z1588⟩,⟨(R Z2486 u80 80),(R Z7238 u28 28),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4230 u42 42),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1121,(R Z5392 u102 102),Z1121,Z1121⟩,⟨Z1856,(R Z6808 u28 28),Z1856,Z1856⟩,⟨(R u113 Z2720 113),(R (R (R Z7355 u16 16) u28 28) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z402,Z4744,Z402,Z402⟩,⟨(R Z1223 u23 23),(R Z5709 u102 102),(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨Z2054,Z6939,Z2054,Z2054⟩,⟨Z2886,(R Z7449 u28 28),Z2886,Z2886⟩⟩,⟨⟨(R u78 Z702 78),(R (R (R Z4891 u42 42) u60 60) u124 124),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1408,(R (R (R (R Z5825 u42 42) u60 60) u102 102) u124 124),Z1408,Z1408⟩,⟨(R u107 Z2239 107),(R (R Z7063 u16 16) u80 80),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3460,(R Z7592 u28 28),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3821,(R Z7775 u64 64),(R u65 Z115 65)⟩,⟨Z1029,(R (R Z5274 u60 60) u124 124),Z1029,Z1029⟩,⟨(R (R Z1647 u28 28) u64 64),Z6717,(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,⟨(R u113 Z2519 113),(R (R Z7300 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u78 Z290 78),(R (R Z4360 u60 60) u124 124),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1137,(R (R Z5451 u60 60) u124 124),Z1137,Z1137⟩,⟨Z1881,Z6849,Z1881,Z1881⟩,⟨(R (R Z2785 u102 102) u126 126),(R (R (R Z7376 u16 16) u64 64) u80 80),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨Z500,Z4792,Z500,Z500⟩,⟨Z1240,(R Z5737 u127 127),Z1240,Z1240⟩,⟨Z2072,(R Z6970 u64 64),Z2072,Z2072⟩,⟨(R u62 (R u45 Z3115 45) 62),Z7476,(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩,⟨⟨(R Z748 u16 16),Z4942,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1467,(R (R Z5863 u60 60) u124 124),Z1467,Z1467⟩,⟨(R u45 Z2301 45),Z7098,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3517,(R Z7633 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z163,Z3879,Z7804,Z163⟩,⟨Z1067,(R Z5297 u127 127),Z1067,Z1067⟩,⟨Z1673,Z6755,Z1673,Z1673⟩,⟨(R u113 Z2605 113),(R (R Z7320 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u87 Z343 87),(R (R Z4611 u60 60) u124 124),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u87 Z1180 87),Z5489,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1944,Z6886,Z1944,Z1944⟩,⟨Z2840,Z7402,Z2840,Z2840⟩⟩,⟨⟨Z565,Z4844,Z565,Z565⟩,⟨(R Z1302 u90 90),(R (R (R Z5765 u60 60) u102 102) u124 124),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6996 u28 28),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R (R (R Z3313 u124 124) u126 126) u127 127),(R Z7512 u28 28),(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R (R Z3313 u124 124) u126 126) u127 127)⟩⟩,⟨⟨(R u26 Z894 26),(R Z5013 u102 102),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1507,(R (R Z6234 u16 16) u80 80),Z1507,Z1507⟩,⟨(R u109 Z2324 109),(R Z7162 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3615,(R Z7659 u64 64),Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3632,Z7667,(R u1 Z4 1)⟩,⟨(R Z931 u90 90),(R Z5023 u42 42),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1516,(R (R Z6248 u16 16) u80 80),Z1516,Z1516⟩,⟨Z2329,(R (R Z7173 u16 16) u80 80),Z2329,Z2329⟩⟩,⟨⟨Z175,Z3884,Z7812,Z175⟩,⟨Z1076,(R Z5306 u127 127),Z1076,Z1076⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z6767 u16 16) u80 80),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2617 113),(R (R Z7325 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z353,(R (R (R Z4639 u60 60) u102 102) u124 124),Z353,Z353⟩,⟨(R u87 Z1185 87),(R (R (R Z5496 u42 42) u60 60) u124 124),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1961,(R Z6900 u64 64),Z1961,Z1961⟩,⟨Z2847,(R Z7410 u64 64),Z2847,Z2847⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4852,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u26 Z1313 26),(R Z5773 u127 127),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R Z2202 u122 122),Z7002,(R Z2202 u122 122),(R Z2202 u122 122)⟩,⟨Z3319,(R (R Z7530 u28 28) u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3688,Z7697,(R u65 Z32 65)⟩,⟨(R u87 Z980 87),(R Z5200 u102 102),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u78 Z1559 78),Z6296,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R Z2457 u16 16),(R Z7192 u28 28),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z193,Z4078,(R Z7850 u64 64),Z193⟩,⟨Z1105,Z5377,Z1105,Z1105⟩,⟨(R u43 Z1789 43),Z6788,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R Z2679 u124 124),(R (R (R Z7343 u16 16) u28 28) u80 80),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z382,(R (R (R Z4725 u60 60) u124 124) u127 127),Z382,Z382⟩,⟨Z1201,Z5675,Z1201,Z1201⟩,⟨Z2041,(R (R Z6926 u16 16) u80 80),Z2041,Z2041⟩,⟨Z2875,Z7430,Z2875,Z2875⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4873 u60 60) u124 124),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1389,(R Z5801 u127 127),Z1389,Z1389⟩,⟨(R u43 Z2225 43),(R Z7035 u64 64),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3384,Z7570,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3774,(R Z7750 u28 28),(R u65 Z66 65)⟩,⟨Z1018,Z5259,Z1018,Z1018⟩,⟨(R u87 Z1603 87),Z6482,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u113 Z2508 113),(R Z7271 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z251,Z4270,Z251,Z251⟩,⟨Z1126,Z5399,Z1126,Z1126⟩,⟨Z1867,Z6821,Z1867,Z1867⟩,⟨(R u62 Z2748 62),(R (R (R (R Z7361 u16 16) u28 28) u64 64) u80 80),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R u65 Z437 65),Z4769,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u87 Z1229 87),(R Z5716 u127 127),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2059,(R Z6945 u64 64),Z2059,Z2059⟩,⟨Z2892,Z7457,Z2892,Z2892⟩⟩,⟨⟨(R u78 Z716 78),(R Z4900 u127 127),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1444,(R (R (R (R Z5836 u60 60) u102 102) u124 124) u127 127),Z1444,Z1444⟩,⟨(R u43 Z2249 43),Z7069,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3467,Z7600,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3830,Z7782,(R u65 Z126 65)⟩,⟨Z1034,Z5281,Z1034,Z1034⟩,⟨Z1652,Z6726,Z1652,Z1652⟩,⟨(R u113 Z2554 113),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z323 u23 23),(R (R Z4541 u60 60) u124 124),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1142,(R (R Z5470 u60 60) u124 124),Z1142,Z1142⟩,⟨Z1886,Z6859,Z1886,Z1886⟩,⟨Z2804,(R (R Z7384 u16 16) u80 80),Z2804,Z2804⟩⟩,⟨⟨(R u43 Z522 43),Z4801,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1245,(R Z5749 u127 127),Z1245,Z1245⟩,⟨Z2084,Z6976,Z2084,Z2084⟩,⟨(R u62 (R u58 Z3176 58) 62),(R Z7485 u64 64),(R u62 (R u58 Z3176 58) 62),(R u62 (R u58 Z3176 58) 62)⟩⟩,⟨⟨(R Z774 u80 80),Z4955,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1488,Z5976,Z1488,Z1488⟩,⟨(R u45 Z2310 45),(R Z7117 u64 64),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3528,(R Z7644 u28 28),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3641,Z7673,(R u65 Z20 65)⟩,⟨Z936,(R Z5031 u102 102),Z936,Z936⟩,⟨Z1521,(R (R (R Z6256 u16 16) u28 28) u80 80),Z1521,Z1521⟩,⟨(R u109 Z2356 109),(R (R Z7177 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z179,Z3982,(R Z7826 u64 64),Z179⟩,⟨(R u87 Z1084 87),Z5353,(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z1731,(R (R Z6771 u16 16) u80 80),Z1731,Z1731⟩,⟨(R (R Z2649 u50 50) u60 60),(R (R Z7329 u16 16) u80 80),(R (R Z2649 u50 50) u60 60),(R (R Z2649 u50 50) u60 60)⟩⟩,⟨⟨Z359,(R (R Z4661 u60 60) u124 124),Z359,Z359⟩,⟨(R u87 Z1189 87),(R Z5505 u127 127),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1967,(R Z6907 u28 28),Z1967,Z1967⟩,⟨Z2856,Z7414,Z2856,Z2856⟩⟩,⟨⟨Z606,Z4859,Z606,Z606⟩,⟨(R u58 (R u26 Z1317 26) 58),(R (R Z5778 u42 42) u127 127),(R u58 (R u26 Z1317 26) 58),(R u58 (R u26 Z1317 26) 58)⟩,⟨(R Z2206 u122 122),Z7006,(R Z2206 u122 122),(R Z2206 u122 122)⟩,⟨Z3337,Z7534,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3733,(R Z7711 u64 64),(R u1 Z38 1)⟩,⟨Z990,(R (R Z5205 u60 60) u124 124),Z990,Z990⟩,⟨Z1575,Z6308,Z1575,Z1575⟩,⟨Z2472,Z7215,Z2472,Z2472⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4111 u60 60) u124 124),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1109,(R Z5382 u102 102),Z1109,Z1109⟩,⟨(R u107 Z1827 107),Z6794,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2688 49),(R (R Z7347 u16 16) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z389,Z4734,Z389,Z389⟩,⟨Z1215,(R (R Z5690 u60 60) u124 124),Z1215,Z1215⟩,⟨Z2047,(R (R (R Z6931 u16 16) u64 64) u80 80),Z2047,Z2047⟩,⟨Z2879,Z7435,Z2879,Z2879⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4879 u102 102),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1393,(R Z5810 u127 127),Z1393,Z1393⟩,⟨(R u107 Z2229 107),(R (R Z7055 u16 16) u80 80),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3397,(R Z7577 u64 64),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3799,(R (R Z7762 u28 28) u64 64),(R u65 Z70 65)⟩,⟨Z1022,(R (R Z5265 u60 60) u124 124),Z1022,Z1022⟩,⟨Z1610,(R Z6556 u28 28),Z1610,Z1610⟩,⟨(R u113 Z2512 113),(R (R Z7293 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z271 u14 14),Z4322,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1130,(R Z5404 u42 42),Z1130,Z1130⟩,⟨Z1874,(R Z6828 u64 64),Z1874,Z1874⟩,⟨(R Z2757 u50 50),(R (R Z7365 u16 16) u80 80),(R Z2757 u50 50),(R Z2757 u50 50)⟩⟩,⟨⟨Z459,(R Z4776 u102 102),Z459,Z459⟩,⟨(R u87 Z1233 87),(R Z5725 u102 102),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨Z2063,Z6954,Z2063,Z2063⟩,⟨Z2999,(R Z7467 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),Z4927,(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨(R Z1460 u90 90),(R Z5846 u127 127),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u107 Z2272 107),Z7077,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3495,(R Z7611 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z139,Z3866,Z7787,Z139⟩,⟨Z1038,(R Z5287 u102 102),Z1038,Z1038⟩,⟨Z1658,Z6733,Z1658,Z1658⟩,⟨Z2575,(R (R (R Z7310 u16 16) u28 28) u80 80),Z2575,Z2575⟩⟩,⟨⟨(R u87 Z332 87),(R Z4558 u102 102),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1146,Z5477,Z1146,Z1146⟩,⟨(R u45 Z1892 45),(R Z6873 u64 64),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u87 Z2817 87),(R (R Z7389 u16 16) u80 80),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u107 Z547 107),Z4809,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1254,(R Z5755 u42 42),Z1254,Z1254⟩,⟨Z2094,(R Z6981 u64 64),Z2094,Z2094⟩,⟨(R Z3234 u64 64),(R Z7502 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4992,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1494,(R Z6028 u64 64),Z1494,Z1494⟩,⟨(R u109 Z2315 109),Z7139,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3575,(R (R Z7651 u28 28) u64 64),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3671,Z7678,(R u65 Z24 65)⟩,⟨Z960,(R (R Z5039 u60 60) u124 124),Z960,Z960⟩,⟨(R u62 Z1528 62),(R (R Z6270 u16 16) u80 80),(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7181 u16 16) u80 80),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z185,(R (R Z4038 u60 60) u124 124),Z7834,Z185⟩,⟨Z1097,Z5363,Z1097,Z1097⟩,⟨Z1771,(R (R Z6775 u16 16) u80 80),Z1771,Z1771⟩,⟨Z2660,(R (R Z7334 u16 16) u80 80),Z2660,Z2660⟩⟩,⟨⟨Z366,(R (R (R Z4682 u42 42) u60 60) u124 124),Z366,Z366⟩,⟨(R u87 Z1193 87),(R (R Z5660 u60 60) u124 124),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2017,(R (R Z6918 u16 16) u80 80),Z2017,Z2017⟩,⟨Z2867,(R Z7422 u64 64),Z2867,Z2867⟩⟩,⟨⟨(R Z613 u80 80),Z4864,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u58 (R u26 Z1327 26) 58),(R (R (R Z5787 u60 60) u124 124) u127 127),(R u58 (R u26 Z1327 26) 58),(R u58 (R u26 Z1327 26) 58)⟩,⟨(R u43 Z2214 43),Z7018,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3353,(R Z7545 u64 64),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3759,(R Z7736 u28 28),(R u1 Z42 1)⟩,⟨Z996,Z5218,Z996,Z996⟩,⟨Z1582,(R Z6348 u64 64),Z1582,Z1582⟩,⟨(R Z2483 u80 80),(R Z7228 u28 28),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R u65 Z227 65),Z4206,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1113,(R (R Z5387 u60 60) u124 124),Z1113,Z1113⟩,⟨Z1849,Z6803,Z1849,Z1849⟩,⟨(R u113 Z2713 113),(R (R (R Z7352 u16 16) u64 64) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z398,Z4741,Z398,Z398⟩,⟨Z1219,(R Z5701 u127 127),Z1219,Z1219⟩,⟨Z2051,(R Z6936 u28 28),Z2051,Z2051⟩,⟨Z2883,(R Z7445 u28 28),Z2883,Z2883⟩⟩,⟨⟨(R u109 Z660 109),Z4885,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1398,(R Z5819 u102 102),Z1398,Z1398⟩,⟨(R u107 Z2235 107),(R (R Z7059 u16 16) u80 80),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3436,(R Z7587 u64 64),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3816,Z7769,(R u1 Z89 1)⟩,⟨Z1026,(R Z5271 u42 42),Z1026,Z1026⟩,⟨Z1625,(R Z6698 u64 64),Z1625,Z1625⟩,⟨(R u113 Z2516 113),(R (R (R Z7297 u16 16) u28 28) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u78 Z281 78),(R (R Z4357 u60 60) u124 124),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1134,(R (R Z5412 u60 60) u124 124),Z1134,Z1134⟩,⟨Z1878,(R Z6844 u28 28),Z1878,Z1878⟩,⟨(R Z2782 u126 126),(R (R Z7370 u16 16) u80 80),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u78 Z492 78),(R Z4783 u127 127),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u87 Z1237 87),(R (R Z5731 u102 102) u127 127),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨Z2067,Z6962,Z2067,Z2067⟩,⟨(R u107 Z3045 107),(R Z7473 u64 64),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z724,(R (R Z4934 u60 60) u124 124),Z724,Z724⟩,⟨(R Z1464 u124 124),(R (R Z5856 u42 42) u127 127),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R Z2294 u124 124),Z7086,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3501,(R Z7626 u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z159,Z3875,(R Z7793 u64 64),Z159⟩,⟨(R Z1063 u23 23),Z5293,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1666,Z6743,Z1666,Z1666⟩,⟨(R u113 Z2602 113),(R (R Z7316 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u87 Z340 87),Z4596,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u87 Z1177 87),(R Z5484 u102 102),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u109 Z1930 109),(R Z6880 u64 64),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u87 Z2829 87),(R (R (R Z7396 u16 16) u64 64) u80 80),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u107 Z556 107),Z4839,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1296,(R Z5761 u102 102),Z1296,Z1296⟩,⟨(R Z2098 u102 102),(R Z6993 u28 28),(R Z2098 u102 102),(R Z2098 u102 102)⟩,⟨Z3310,Z7507,Z3310,Z3310⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5009 u60 60) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1501,Z6174,Z1501,Z1501⟩,⟨(R u109 Z2321 109),Z7148,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3595,Z7655,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3680,(R Z7684 u64 64),(R u65 Z28 65)⟩,⟨(R u87 Z969 87),(R (R (R Z5055 u60 60) u124 124) u127 127),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u62 (R u26 Z1537 26) 62),(R (R Z6278 u16 16) u80 80),(R u62 (R u26 Z1537 26) 62),(R u62 (R u26 Z1537 26) 62)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7185 u16 16) u80 80),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z189,Z4054,(R Z7841 u64 64),Z189⟩,⟨Z1101,Z5373,Z1101,Z1101⟩,⟨(R Z1779 u102 102),Z6780,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R Z2675 u124 124),(R (R Z7338 u16 16) u80 80),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4698 u60 60) u124 124),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u87 Z1197 87),(R Z5666 u42 42),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2022,(R (R (R Z6922 u16 16) u28 28) u80 80),Z2022,Z2022⟩,⟨Z2871,Z7426,Z2871,Z2871⟩⟩,⟨⟨(R Z617 u80 80),Z4869,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R Z1384 u28 28),(R (R (R Z5793 u60 60) u102 102) u124 124),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u43 Z2221 43),Z7027,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z3373,(R Z7563 u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3763,(R Z7741 u28 28),(R u65 Z62 65)⟩,⟨Z1005,Z5248,Z1005,Z1005⟩,⟨Z1591,Z6384,Z1591,Z1591⟩,⟨(R u49 Z2495 49),(R Z7248 u28 28),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u65 Z237 65),Z4238,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1122,(R Z5393 u102 102),Z1122,Z1122⟩,⟨Z1859,Z6809,Z1859,Z1859⟩,⟨(R u113 Z2725 113),(R (R (R Z7356 u16 16) u28 28) u80 80),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z403 u80 80),(R Z4745 u42 42),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R Z1224 u23 23),Z5710,(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨Z2055,Z6940,Z2055,Z2055⟩,⟨Z2888,(R (R Z7452 u28 28) u64 64),Z2888,Z2888⟩⟩,⟨⟨(R u78 Z703 78),Z4894,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1409,(R Z5828 u102 102),Z1409,Z1409⟩,⟨(R u107 Z2240 107),(R (R Z7064 u16 16) u80 80),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3462,(R Z7593 u28 28),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3825,Z7776,(R u65 Z116 65)⟩,⟨Z1030,(R Z5276 u127 127),Z1030,Z1030⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),Z6719,(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2521 113),(R (R Z7301 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z296 u102 102),Z4470,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1138,Z5457,Z1138,Z1138⟩,⟨Z1882,Z6850,Z1882,Z1882⟩,⟨(R (R Z2786 u102 102) u126 126),(R (R Z7377 u16 16) u80 80),(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩⟩,⟨⟨(R u78 Z503 78),(R Z4793 u42 42),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1241,(R (R (R Z5740 u42 42) u60 60) u124 124),Z1241,Z1241⟩,⟨Z2080,(R Z6972 u28 28),Z2080,Z2080⟩,⟨(R u45 Z3121 45),(R Z7478 u64 64),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4946 u42 42),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1468,(R (R (R Z5867 u60 60) u124 124) u127 127),Z1468,Z1468⟩,⟨(R u45 Z2306 45),Z7102,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3519,Z7634,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z164,Z3880,(R Z7807 u64 64),Z164⟩,⟨(R Z1068 u23 23),(R Z5298 u42 42),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R Z1674 u80 80),(R Z6763 u64 64),(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨(R u113 Z2612 113),(R (R Z7321 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z344,(R (R Z4612 u60 60) u124 124),Z344,Z344⟩,⟨(R u87 Z1181 87),Z5490,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1950,(R Z6891 u28 28),Z1950,Z1950⟩,⟨Z2841,Z7405,Z2841,Z2841⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (R Z4846 u60 60) u124 124),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R Z1304 u90 90),(R (R Z5767 u102 102) u127 127),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6997 u28 28),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R (R Z3314 u126 126) u127 127),(R Z7522 u28 28),(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩,⟨⟨(R Z906 u50 50),(R Z5015 u42 42),(R Z906 u50 50),(R Z906 u50 50)⟩,⟨Z1510,(R (R Z6236 u16 16) u80 80),Z1510,Z1510⟩,⟨(R u109 Z2325 109),Z7163,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3616,Z7662,Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3633,Z7668,(R u1 Z8 1)⟩,⟨Z932,Z5024,Z932,Z932⟩,⟨Z1517,(R (R Z6250 u16 16) u80 80),Z1517,Z1517⟩,⟨(R u45 Z2331 45),(R (R Z7174 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z176,Z3885,(R Z7814 u64 64),Z176⟩,⟨Z1077,(R (R Z5307 u60 60) u124 124),Z1077,Z1077⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z6768 u16 16) u80 80),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2626,(R (R Z7326 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z354,(R (R (R Z4640 u60 60) u102 102) u124 124),Z354,Z354⟩,⟨(R u87 Z1186 87),Z5499,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1962,(R (R Z6901 u16 16) u80 80),Z1962,Z1962⟩,⟨Z2850,Z7411,Z2850,Z2850⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z4854,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u58 (R u26 Z1314 26) 58),(R Z5774 u42 42),(R u58 (R u26 Z1314 26) 58),(R u58 (R u26 Z1314 26) 58)⟩,⟨Z2203,Z7003,Z2203,Z2203⟩,⟨Z3322,Z7531,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3691,Z7701,(R u65 Z34 65)⟩,⟨(R u87 Z981 87),(R Z5202 u42 42),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R (R Z1567 u90 90) u126 126),Z6302,(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7198,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z194,Z4082,Z194,Z194⟩,⟨Z1106,Z5378,Z1106,Z1106⟩,⟨(R u107 Z1815 107),Z6789,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R Z2680 u124 124),(R (R Z7344 u16 16) u80 80),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z383,(R (R (R Z4726 u60 60) u124 124) u127 127),Z383,Z383⟩,⟨Z1212,(R (R Z5677 u60 60) u124 124),Z1212,Z1212⟩,⟨Z2043,(R (R Z6927 u16 16) u80 80),Z2043,Z2043⟩,⟨Z2876,Z7431,Z2876,Z2876⟩⟩,⟨⟨(R u45 Z638 45),(R Z4875 u127 127),(R u45 Z638 45),(R u45 Z638 45)⟩,⟨Z1390,(R (R (R Z5804 u42 42) u60 60) u124 124),Z1390,Z1390⟩,⟨(R u107 Z2226 107),(R (R Z7037 u16 16) u80 80),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3388,Z7572,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3793,(R (R Z7753 u28 28) u64 64),(R u65 Z67 65)⟩,⟨Z1019,(R Z5260 u102 102),Z1019,Z1019⟩,⟨Z1604,(R Z6492 u64 64),Z1604,Z1604⟩,⟨(R u113 Z2509 113),(R Z7277 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z263,Z4274,Z263,Z263⟩,⟨Z1127,(R (R Z5400 u60 60) u124 124),Z1127,Z1127⟩,⟨Z1869,Z6822,Z1869,Z1869⟩,⟨(R u62 Z2749 62),(R (R Z7362 u16 16) u80 80),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R u65 Z440 65),Z4773,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u87 Z1230 87),Z5720,(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2060,Z6947,Z2060,Z2060⟩,⟨(R u113 Z2934 113),Z7458,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u78 Z717 78),(R (R (R Z4902 u60 60) u124 124) u127 127),(R u78 Z717 78),(R u78 Z717 78)⟩,⟨Z1445,(R (R (R Z5840 u42 42) u60 60) u124 124),Z1445,Z1445⟩,⟨(R u43 Z2251 43),(R Z7072 u28 28),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3488,Z7601,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3831,Z7783,(R u65 Z127 65)⟩,⟨Z1035,(R (R Z5282 u60 60) u124 124),Z1035,Z1035⟩,⟨Z1653,Z6727,Z1653,Z1653⟩,⟨(R u113 Z2555 113),(R (R Z7307 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z328,(R (R Z4542 u60 60) u124 124),Z328,Z328⟩,⟨Z1143,(R Z5473 u102 102),Z1143,Z1143⟩,⟨Z1887,(R Z6862 u64 64),Z1887,Z1887⟩,⟨(R Z2809 u23 23),(R (R Z7385 u16 16) u80 80),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u43 Z531 43),Z4802,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1246,(R (R (R Z5751 u60 60) u124 124) u127 127),Z1246,Z1246⟩,⟨Z2085,Z6977,Z2085,Z2085⟩,⟨(R (R u62 Z3182 62) u64 64),(R Z7487 u64 64),(R (R u62 Z3182 62) u64 64),(R (R u62 Z3182 62) u64 64)⟩⟩,⟨⟨(R Z775 u80 80),Z4957,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1489,Z5982,Z1489,Z1489⟩,⟨(R u45 Z2311 45),(R Z7133 u28 28),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3545,(R Z7646 u28 28),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3652,Z7674,(R u65 Z21 65)⟩,⟨(R Z957 u23 23),(R Z5032 u102 102),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u62 Z1523 62),(R (R Z6257 u16 16) u80 80),(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R (R Z7178 u16 16) u28 28) u80 80),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩⟩,⟨⟨Z180,Z3990,(R Z7829 u64 64),Z180⟩,⟨Z1093,Z5358,Z1093,Z1093⟩,⟨(R Z1754 u50 50),(R (R Z6772 u16 16) u80 80),(R Z1754 u50 50),(R Z1754 u50 50)⟩,⟨(R (R Z2650 u50 50) u60 60),(R (R (R Z7331 u16 16) u64 64) u80 80),(R (R Z2650 u50 50) u60 60),(R (R Z2650 u50 50) u60 60)⟩⟩,⟨⟨Z360,(R (R Z4663 u60 60) u124 124),Z360,Z360⟩,⟨(R u87 Z1190 87),(R (R (R Z5507 u60 60) u124 124) u127 127),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1969,Z6913,Z1969,Z1969⟩,⟨Z2859,Z7417,Z2859,Z2859⟩⟩,⟨⟨Z607,(R Z4860 u102 102),Z607,Z607⟩,⟨(R u26 Z1324 26),(R (R Z5780 u60 60) u124 124),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u43 Z2210 43),(R Z7008 u64 64),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z3339,Z7535,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3735,(R Z7729 u64 64),(R u1 Z39 1)⟩,⟨Z992,(R Z5207 u127 127),Z992,Z992⟩,⟨Z1576,(R Z6312 u28 28),Z1576,Z1576⟩,⟨Z2475,(R Z7217 u28 28),Z2475,Z2475⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4112 u60 60) u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1110,Z5383,Z1110,Z1110⟩,⟨(R u107 Z1828 107),Z6797,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2694 49),(R (R Z7348 u16 16) u80 80),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z391,Z4736,Z391,Z391⟩,⟨Z1216,(R Z5693 u42 42),Z1216,Z1216⟩,⟨Z2048,Z6932,Z2048,Z2048⟩,⟨Z2880,Z7440,Z2880,Z2880⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R (R Z4880 u60 60) u102 102) u124 124),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1394,(R (R Z5811 u60 60) u124 124),Z1394,Z1394⟩,⟨(R u107 Z2230 107),(R (R Z7056 u16 16) u80 80),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3399,(R Z7578 u28 28),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3800,(R Z7763 u28 28),(R u65 Z71 65)⟩,⟨Z1023,(R Z5267 u127 127),Z1023,Z1023⟩,⟨(R u87 Z1612 87),(R (R Z6568 u28 28) u64 64),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u113 Z2513 113),(R (R Z7294 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z273 u14 14),Z4326,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1131,(R (R (R Z5405 u42 42) u60 60) u124 124),Z1131,Z1131⟩,⟨Z1875,Z6835,Z1875,Z1875⟩,⟨Z2764,(R (R Z7366 u16 16) u80 80),Z2764,Z2764⟩⟩,⟨⟨(R u26 Z462 26),Z4777,(R u26 Z462 26),(R u26 Z462 26)⟩,⟨(R u87 Z1234 87),(R Z5727 u102 102),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨Z2064,(R Z6958 u64 64),Z2064,Z2064⟩,⟨(R u43 Z3016 43),Z7468,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R (R u78 Z721 78) u80 80),Z4928,(R (R u78 Z721 78) u80 80),(R (R u78 Z721 78) u80 80)⟩,⟨(R (R Z1461 u90 90) u124 124),(R (R Z5847 u60 60) u124 124),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u107 Z2273 107),Z7078,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3496,Z7618,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z141,Z3868,Z7788,Z141⟩,⟨Z1040,(R Z5288 u102 102),Z1040,Z1040⟩,⟨Z1660,Z6734,Z1660,Z1660⟩,⟨(R u49 Z2576 49),(R (R Z7311 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u87 Z334 87),(R (R Z4578 u60 60) u124 124),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1147,(R (R Z5478 u60 60) u124 124),Z1147,Z1147⟩,⟨(R u45 Z1898 45),Z6874,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2819,(R (R (R Z7391 u16 16) u64 64) u80 80),Z2819,Z2819⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4810 u60 60) u124 124),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u26 Z1255 26),Z5756,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2095,(R Z6982 u28 28),Z2095,Z2095⟩,⟨(R Z3235 u64 64),Z7503,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4997,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1496,(R Z6064 u28 28),Z1496,Z1496⟩,⟨(R u109 Z2316 109),Z7140,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3578,Z7652,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3672,Z7679,(R u65 Z25 65)⟩,⟨(R Z962 u23 23),(R (R (R Z5044 u42 42) u60 60) u124 124),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u26 Z1530 26),(R (R Z6272 u16 16) u80 80),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7182 u16 16) u80 80),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z186,(R (R Z4039 u60 60) u124 124),(R Z7836 u64 64),Z186⟩,⟨Z1098,Z5369,Z1098,Z1098⟩,⟨Z1772,(R (R Z6776 u16 16) u80 80),Z1772,Z1772⟩,⟨Z2661,(R (R Z7335 u16 16) u80 80),Z2661,Z2661⟩⟩,⟨⟨Z369,(R (R (R Z4683 u42 42) u60 60) u124 124),Z369,Z369⟩,⟨(R u87 Z1194 87),(R Z5662 u127 127),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2018,(R (R Z6919 u16 16) u80 80),Z2018,Z2018⟩,⟨Z2868,Z7423,Z2868,Z2868⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4865 u60 60) u124 124),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1360,(R Z5789 u102 102),Z1360,Z1360⟩,⟨(R u43 Z2216 43),(R Z7021 u64 64),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z3357,Z7552,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3760,(R Z7737 u28 28),(R u1 Z43 1)⟩,⟨Z999,(R (R Z5219 u60 60) u124 124),Z999,Z999⟩,⟨Z1584,Z6354,Z1584,Z1584⟩,⟨(R Z2484 u80 80),Z7234,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R u65 Z231 65),Z4208,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1114,(R Z5389 u127 127),Z1114,Z1114⟩,⟨Z1850,(R Z6805 u64 64),Z1850,Z1850⟩,⟨(R u113 Z2714 113),(R (R (R Z7353 u16 16) u28 28) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z400 u80 80),Z4742,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1220,(R (R Z5702 u60 60) u124 124),Z1220,Z1220⟩,⟨Z2052,Z6937,Z2052,Z2052⟩,⟨Z2884,(R Z7447 u28 28),Z2884,Z2884⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4886 u60 60) u124 124),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1399,(R (R (R Z5820 u60 60) u102 102) u124 124),Z1399,Z1399⟩,⟨(R u107 Z2237 107),(R (R Z7060 u16 16) u80 80),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3437,(R Z7588 u28 28),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3817,Z7771,(R u1 Z91 1)⟩,⟨Z1027,Z5272,Z1027,Z1027⟩,⟨Z1627,(R (R Z6715 u16 16) u80 80),Z1627,Z1627⟩,⟨(R u113 Z2517 113),(R (R Z7298 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u78 Z284 78),(R (R Z4358 u60 60) u124 124),(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1135,(R (R (R Z5416 u60 60) u124 124) u127 127),Z1135,Z1135⟩,⟨Z1879,(R (R Z6847 u28 28) u64 64),Z1879,Z1879⟩,⟨(R Z2783 u102 102),(R (R Z7371 u16 16) u80 80),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R u78 Z496 78),Z4789,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1238,Z5733,Z1238,Z1238⟩,⟨Z2068,Z6963,Z2068,Z2068⟩,⟨(R (R Z3047 u124 124) u127 127),Z7474,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4936 u127 127),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1465 u90 90) u124 124),(R (R (R Z5857 u42 42) u60 60) u124 124),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u45 Z2299 45),Z7090,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3505,(R Z7629 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z160,Z3877,(R Z7795 u64 64),Z160⟩,⟨(R Z1064 u23 23),Z5294,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1669,(R Z6747 u64 64),Z1669,Z1669⟩,⟨(R u113 Z2603 113),(R (R Z7317 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z341,(R (R Z4609 u60 60) u124 124),Z341,Z341⟩,⟨(R u87 Z1178 87),(R (R (R Z5485 u60 60) u102 102) u124 124),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u109 Z1931 109),(R Z6882 u64 64),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u87 Z2832 87),Z7399,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4841 u102 102),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1299,(R Z5763 u102 102),Z1299,Z1299⟩,⟨(R Z2099 u102 102),(R Z6994 u28 28),(R Z2099 u102 102),(R Z2099 u102 102)⟩,⟨(R (R (R Z3311 u124 124) u126 126) u127 127),Z7508,(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R (R Z3311 u124 124) u126 126) u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5011 u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1503,Z6176,Z1503,Z1503⟩,⟨(R u109 Z2322 109),(R Z7151 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3613,Z7656,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3683,(R Z7686 u64 64),(R u65 Z29 65)⟩,⟨Z970,Z5197,Z970,Z970⟩,⟨Z1547,(R (R Z6280 u16 16) u80 80),Z1547,Z1547⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R (R Z7187 u16 16) u64 64) u80 80),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z190,Z4062,Z7843,Z190⟩,⟨Z1102,(R Z5374 u102 102),Z1102,Z1102⟩,⟨(R Z1780 u102 102),Z6781,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R Z2676 u124 124),(R (R Z7339 u16 16) u80 80),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z4700 u60 60) u124 124),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u87 Z1198 87),Z5667,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2025,(R (R Z6923 u16 16) u80 80),Z2025,Z2025⟩,⟨Z2872,Z7427,Z2872,Z2872⟩⟩,⟨⟨Z618,(R Z4870 u42 42),Z618,Z618⟩,⟨(R Z1385 u28 28),Z5797,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u43 Z2222 43),(R Z7030 u64 64),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3375,Z7567,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3764,(R Z7742 u28 28),(R u65 Z63 65)⟩,⟨Z1008,(R (R Z5255 u60 60) u124 124),Z1008,Z1008⟩,⟨Z1599,(R Z6400 u64 64),Z1599,Z1599⟩,⟨(R (R (R u49 Z2505 49) u50 50) u57 57),(R Z7253 u28 28),(R (R (R u49 Z2505 49) u50 50) u57 57),(R (R (R u49 Z2505 49) u50 50) u57 57)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4242 u60 60) u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1123,(R (R (R Z5394 u60 60) u102 102) u124 124),Z1123,Z1123⟩,⟨Z1862,Z6814,Z1862,Z1862⟩,⟨(R u113 Z2726 113),(R (R (R Z7357 u16 16) u28 28) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z404 u80 80),Z4746,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R Z1225 u23 23),(R Z5711 u42 42),(R Z1225 u23 23),(R Z1225 u23 23)⟩,⟨Z2056,Z6941,Z2056,Z2056⟩,⟨Z2889,Z7453,Z2889,Z2889⟩⟩,⟨⟨(R u78 Z705 78),(R (R Z4895 u60 60) u124 124),(R u78 Z705 78),(R u78 Z705 78)⟩,⟨Z1410,(R (R (R Z5829 u60 60) u102 102) u124 124),Z1410,Z1410⟩,⟨(R u107 Z2241 107),(R (R Z7065 u16 16) u80 80),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3463,(R (R Z7596 u28 28) u64 64),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3826,Z7777,(R u65 Z117 65)⟩,⟨Z1031,(R Z5277 u102 102),Z1031,Z1031⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z6721 u28 28),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2549 113),(R (R Z7302 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z300,(R (R Z4504 u60 60) u124 124),Z300,Z300⟩,⟨Z1139,Z5460,Z1139,Z1139⟩,⟨Z1883,Z6851,Z1883,Z1883⟩,⟨Z2787,(R (R Z7379 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R Z509 u90 90),Z4795,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1242,(R (R Z5744 u60 60) u124 124),Z1242,Z1242⟩,⟨Z2081,Z6973,Z2081,Z2081⟩,⟨(R u109 Z3150 109),Z7479,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z750,(R (R Z4949 u60 60) u124 124),Z750,Z750⟩,⟨Z1471,(R (R (R Z5870 u60 60) u124 124) u127 127),Z1471,Z1471⟩,⟨(R u45 Z2307 45),Z7103,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3521,Z7639,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z172,Z3881,Z7808,Z172⟩,⟨(R u87 Z1070 87),(R (R (R Z5300 u42 42) u60 60) u124 124),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R Z1675 u80 80),(R (R Z6764 u16 16) u80 80),(R Z1675 u80 80),(R Z1675 u80 80)⟩,⟨(R u113 Z2613 113),(R (R (R Z7322 u16 16) u28 28) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u87 Z345 87),(R Z4624 u102 102),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u87 Z1182 87),(R (R Z5491 u60 60) u124 124),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1955,Z6892,Z1955,Z1955⟩,⟨Z2843,Z7406,Z2843,Z2843⟩⟩,⟨⟨(R Z587 u16 16),Z4849,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1305 u90 90),Z5769,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6998 u28 28),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R (R Z3315 u124 124) u127 127),(R Z7525 u28 28),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨Z921,Z5016,Z921,Z921⟩,⟨Z1513,(R (R Z6242 u16 16) u80 80),Z1513,Z1513⟩,⟨(R u109 Z2326 109),(R Z7166 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3618,Z7663,Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3635,Z7669,(R u1 Z18 1)⟩,⟨(R Z933 u90 90),(R (R Z5026 u60 60) u124 124),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1519,(R (R Z6252 u16 16) u80 80),Z1519,Z1519⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z7175 u16 16) u80 80),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨Z177,Z3886,(R Z7816 u64 64),Z177⟩,⟨(R u87 Z1082 87),(R (R (R Z5311 u60 60) u124 124) u127 127),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R (R Z6769 u16 16) u28 28) u80 80),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2628,(R (R Z7327 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z356,Z4657,Z356,Z356⟩,⟨(R u87 Z1187 87),(R (R Z5500 u60 60) u124 124),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1964,Z6902,Z1964,Z1964⟩,⟨Z2852,Z7412,Z2852,Z2852⟩⟩,⟨⟨Z599,Z4855,Z599,Z599⟩,⟨(R u26 Z1315 26),(R Z5775 u42 42),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R Z2204 u122 122),Z7004,(R Z2204 u122 122),(R Z2204 u122 122)⟩,⟨Z3325,Z7532,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3719,(R Z7704 u64 64),(R u1 Z36 1)⟩,⟨Z986,Z5203,Z986,Z986⟩,⟨Z1572,Z6304,Z1572,Z1572⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7201 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4109 u60 60) u124 124),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1107,(R (R Z5379 u60 60) u124 124),Z1107,Z1107⟩,⟨(R u107 Z1818 107),Z6790,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2681,(R (R Z7345 u16 16) u80 80),Z2681,Z2681⟩⟩,⟨⟨Z385,(R (R (R Z4727 u60 60) u124 124) u127 127),Z385,Z385⟩,⟨Z1213,(R Z5682 u102 102),Z1213,Z1213⟩,⟨Z2044,(R (R Z6928 u16 16) u80 80),Z2044,Z2044⟩,⟨Z2877,(R Z7433 u64 64),Z2877,Z2877⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4876 u102 102),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1391,Z5807,Z1391,Z1391⟩,⟨(R u107 Z2227 107),(R (R Z7053 u16 16) u80 80),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3390,Z7573,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3794,(R (R Z7758 u28 28) u64 64),(R u65 Z68 65)⟩,⟨Z1020,Z5261,Z1020,Z1020⟩,⟨(R u87 Z1606 87),(R Z6530 u64 64),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u113 Z2510 113),(R Z7282 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z268 u14 14),(R (R Z4304 u60 60) u124 124),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1128,(R Z5402 u127 127),Z1128,Z1128⟩,⟨Z1870,Z6824,Z1870,Z1870⟩,⟨Z2750,(R (R Z7363 u16 16) u80 80),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z446 65),Z4774,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u87 Z1231 87),(R (R Z5722 u60 60) u124 124),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨Z2061,(R Z6949 u28 28),Z2061,Z2061⟩,⟨(R u113 Z2937 113),(R Z7460 u64 64),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R (R u78 Z718 78) u80 80),Z4921,(R (R u78 Z718 78) u80 80),(R (R u78 Z718 78) u80 80)⟩,⟨Z1447,Z5843,Z1447,Z1447⟩,⟨(R u107 Z2269 107),Z7073,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3489,(R Z7604 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3854,Z7784,(R u65 Z128 65)⟩,⟨Z1036,(R Z5284 u127 127),Z1036,Z1036⟩,⟨Z1655,(R Z6730 u64 64),Z1655,Z1655⟩,⟨(R u113 Z2558 113),(R (R Z7308 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u87 Z329 87),(R (R Z4543 u60 60) u124 124),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1144,Z5474,Z1144,Z1144⟩,⟨Z1888,(R Z6868 u64 64),Z1888,Z1888⟩,⟨(R Z2810 u23 23),(R (R (R Z7387 u16 16) u64 64) u80 80),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u107 Z542 107),Z4804,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1247,(R Z5753 u102 102),Z1247,Z1247⟩,⟨Z2092,Z6978,Z2092,Z2092⟩,⟨Z3229,(R Z7491 u28 28),Z3229,Z3229⟩⟩,⟨⟨Z776,Z4962,Z776,Z776⟩,⟨Z1490,Z5984,Z1490,Z1490⟩,⟨(R u45 Z2312 45),(R (R Z7136 u28 28) u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3546,(R Z7647 u28 28),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3654,Z7675,(R u65 Z22 65)⟩,⟨(R Z958 u23 23),(R (R (R Z5033 u60 60) u102 102) u124 124),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u26 Z1524 26),(R (R Z6258 u16 16) u80 80),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (R Z7179 u16 16) u80 80),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩⟩,⟨⟨Z181,Z4006,(R Z7831 u64 64),Z181⟩,⟨Z1095,(R (R Z5360 u60 60) u124 124),Z1095,Z1095⟩,⟨(R (R Z1755 u42 42) u50 50),(R (R Z6773 u16 16) u80 80),(R (R Z1755 u42 42) u50 50),(R (R Z1755 u42 42) u50 50)⟩,⟨(R Z2651 u50 50),(R (R Z7332 u16 16) u80 80),(R Z2651 u50 50),(R Z2651 u50 50)⟩⟩,⟨⟨Z363,(R (R Z4664 u60 60) u124 124),Z363,Z363⟩,⟨(R u87 Z1191 87),Z5653,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z1996,(R Z6916 u64 64),Z1996,Z1996⟩,⟨(R Z2861 u64 64),Z7418,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z611,Z4861,Z611,Z611⟩,⟨(R u58 (R u26 Z1325 26) 58),(R Z5782 u127 127),(R u58 (R u26 Z1325 26) 58),(R u58 (R u26 Z1325 26) 58)⟩,⟨(R u43 Z2212 43),Z7012,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3351,(R Z7538 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3756,(R Z7733 u28 28),(R u1 Z40 1)⟩,⟨Z993,(R Z5214 u102 102),Z993,Z993⟩,⟨Z1578,Z6332,Z1578,Z1578⟩,⟨Z2478,Z7223,Z2478,Z2478⟩⟩,⟨⟨(R u65 Z225 65),(R Z4118 u127 127),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1111,(R Z5384 u42 42),Z1111,Z1111⟩,⟨Z1833,Z6801,Z1833,Z1833⟩,⟨(R u113 Z2708 113),(R (R Z7349 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z392,Z4739,Z392,Z392⟩,⟨Z1217,(R (R (R Z5695 u42 42) u60 60) u124 124),Z1217,Z1217⟩,⟨Z2049,Z6933,Z2049,Z2049⟩,⟨Z2881,(R Z7443 u64 64),Z2881,Z2881⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4882 u102 102) u127 127),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1395,(R (R (R Z5815 u60 60) u124 124) u127 127),Z1395,Z1395⟩,⟨(R u107 Z2232 107),(R (R Z7057 u16 16) u80 80),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3432,Z7579,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z87,Z3810,(R (R Z7765 u28 28) u64 64),Z87⟩,⟨Z1024,(R Z5269 u102 102),Z1024,Z1024⟩,⟨(R u87 Z1615 87),(R Z6598 u64 64),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u113 Z2514 113),(R (R Z7295 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u78 Z275 78),Z4353,(R u78 Z275 78),(R u78 Z275 78)⟩,⟨Z1132,(R (R Z5409 u60 60) u124 124),Z1132,Z1132⟩,⟨Z1876,(R Z6839 u28 28),Z1876,Z1876⟩,⟨Z2773,(R (R Z7367 u16 16) u80 80),Z2773,Z2773⟩⟩,⟨⟨(R u26 Z473 26),Z4779,(R u26 Z473 26),(R u26 Z473 26)⟩,⟨(R u87 Z1235 87),(R Z5728 u102 102),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z2065,Z6959,Z2065,Z2065⟩,⟨(R u43 Z3018 43),Z7469,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u78 Z722 78),(R Z4929 u102 102),(R u78 Z722 78),(R u78 Z722 78)⟩,⟨(R (R Z1462 u90 90) u124 124),(R (R (R Z5851 u60 60) u124 124) u127 127),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u107 Z2275 107),Z7079,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3498,Z7623,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z150,Z3873,(R Z7790 u64 64),Z150⟩,⟨Z1041,(R (R (R Z5289 u60 60) u102 102) u124 124),Z1041,Z1041⟩,⟨Z1662,Z6736,Z1662,Z1662⟩,⟨(R u49 Z2579 49),(R (R Z7314 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z335,(R (R Z4580 u60 60) u124 124),Z335,Z335⟩,⟨(R u87 Z1175 87),(R Z5481 u102 102),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u45 Z1899 45),Z6875,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u87 Z2820 87),(R (R Z7392 u16 16) u80 80),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4812 u127 127),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1292,Z5757,Z1292,Z1292⟩,⟨(R Z2096 u102 102),(R Z6991 u64 64),(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨(R Z3236 u64 64),Z7505,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4999 u60 60) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1497,(R (R Z6170 u16 16) u80 80),Z1497,Z1497⟩,⟨(R u109 Z2317 109),Z7141,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3589,Z7653,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3677,(R Z7681 u64 64),(R u65 Z26 65)⟩,⟨(R u87 Z967 87),(R (R Z5048 u60 60) u124 124),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R u62 (R u26 Z1532 26) 62),(R (R Z6274 u16 16) u80 80),(R u62 (R u26 Z1532 26) 62),(R u62 (R u26 Z1532 26) 62)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7183 u16 16) u80 80),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z187,(R (R Z4040 u60 60) u124 124),Z7837,Z187⟩,⟨Z1099,(R (R Z5370 u60 60) u124 124),Z1099,Z1099⟩,⟨Z1773,(R (R (R Z6778 u16 16) u64 64) u80 80),Z1773,Z1773⟩,⟨Z2667,(R (R Z7336 u16 16) u80 80),Z2667,Z2667⟩⟩,⟨⟨Z372,(R (R (R Z4684 u42 42) u60 60) u124 124),Z372,Z372⟩,⟨(R u87 Z1195 87),(R Z5664 u102 102),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2020,(R (R Z6920 u16 16) u80 80),Z2020,Z2020⟩,⟨Z2869,(R Z7424 u28 28),Z2869,Z2869⟩⟩,⟨⟨Z615,(R Z4867 u127 127),Z615,Z615⟩,⟨Z1371,(R Z5791 u102 102),Z1371,Z1371⟩,⟨(R u43 Z2217 43),Z7023,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z3359,Z7557,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3761,(R Z7738 u28 28),(R u1 Z44 1)⟩,⟨Z1001,(R Z5221 u127 127),Z1001,Z1001⟩,⟨Z1585,Z6356,Z1585,Z1585⟩,⟨(R Z2485 u80 80),(R Z7237 u64 64),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u65 Z232 65),Z4210,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1115,(R Z5390 u102 102),Z1115,Z1115⟩,⟨Z1853,Z6806,Z1853,Z1853⟩,⟨(R u113 Z2719 113),(R (R (R Z7354 u16 16) u28 28) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z401 u80 80),(R Z4743 u102 102),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1221,(R (R (R Z5706 u60 60) u124 124) u127 127),Z1221,Z1221⟩,⟨Z2053,Z6938,Z2053,Z2053⟩,⟨Z2885,(R Z7448 u28 28),Z2885,Z2885⟩⟩,⟨⟨(R u109 Z664 109),(R Z4888 u127 127),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1407,(R (R Z5822 u102 102) u127 127),Z1407,Z1407⟩,⟨(R u107 Z2238 107),(R (R Z7062 u16 16) u80 80),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3439,(R Z7590 u28 28),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3818,Z7772,(R u1 Z100 1)⟩,⟨Z1028,Z5273,Z1028,Z1028⟩,⟨(R (R Z1646 u16 16) u28 28),Z6716,(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨(R u113 Z2518 113),(R (R Z7299 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u78 Z287 78),(R (R Z4359 u60 60) u124 124),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1136,(R Z5446 u102 102),Z1136,Z1136⟩,⟨Z1880,Z6848,Z1880,Z1880⟩,⟨(R (R Z2784 u102 102) u126 126),(R (R Z7372 u16 16) u80 80),(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩⟩,⟨⟨(R u78 Z498 78),Z4790,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1239,(R (R Z5735 u60 60) u124 124),Z1239,Z1239⟩,⟨Z2069,Z6967,Z2069,Z2069⟩,⟨(R u62 (R u45 Z3108 45) 62),Z7475,(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩,⟨⟨(R Z747 u16 16),Z4941,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1466,(R (R (R (R Z5861 u42 42) u60 60) u124 124) u127 127),Z1466,Z1466⟩,⟨(R u45 Z2300 45),(R Z7097 u28 28),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3506,(R Z7631 u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z161,Z3878,(R Z7802 u64 64),Z161⟩,⟨(R Z1065 u23 23),(R (R Z5295 u60 60) u124 124),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R Z1672 u80 80),(R (R Z6748 u16 16) u80 80),(R Z1672 u80 80),(R Z1672 u80 80)⟩,⟨(R u113 Z2604 113),(R (R (R Z7319 u16 16) u64 64) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u87 Z342 87),(R (R Z4610 u60 60) u124 124),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u87 Z1179 87),(R (R Z5487 u102 102) u127 127),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R Z1939 u102 102),(R (R Z6885 u16 16) u80 80),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R Z2834 u127 127),(R Z7401 u28 28),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨(R u107 Z558 107),Z4842,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1301 u90 90),(R Z5764 u102 102),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R Z2101 u102 102),(R Z6995 u28 28),(R Z2101 u102 102),(R Z2101 u102 102)⟩,⟨(R (R (R Z3312 u124 124) u126 126) u127 127),(R Z7511 u64 64),(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R (R Z3312 u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z883,Z5012,Z883,Z883⟩,⟨Z1506,(R Z6196 u28 28),Z1506,Z1506⟩,⟨(R u109 Z2323 109),(R Z7157 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3614,Z7657,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3684,(R Z7693 u28 28),(R u65 Z30 65)⟩,⟨Z971,Z5198,Z971,Z971⟩,⟨(R u78 Z1548 78),(R (R (R Z6289 u16 16) u64 64) u80 80),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨Z2435,Z7189,Z2435,Z2435⟩⟩,⟨⟨Z191,Z4064,(R Z7845 u64 64),Z191⟩,⟨Z1103,Z5375,Z1103,Z1103⟩,⟨(R Z1782 u102 102),Z6784,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨Z2677,(R (R Z7340 u16 16) u80 80),Z2677,Z2677⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4710 u60 60) u124 124),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u87 Z1199 87),(R (R Z5669 u60 60) u124 124),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2032,(R (R Z6924 u16 16) u80 80),Z2032,Z2032⟩,⟨Z2873,Z7428,Z2873,Z2873⟩⟩,⟨⟨(R u45 Z631 45),Z4871,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1387,Z5798,Z1387,Z1387⟩,⟨(R u43 Z2223 43),Z7031,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3378,(R Z7568 u28 28),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3765,(R Z7744 u28 28),(R u65 Z64 65)⟩,⟨Z1016,(R Z5257 u127 127),Z1016,Z1016⟩,⟨(R u87 Z1600 87),(R Z6456 u28 28),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u113 Z2506 113),(R (R Z7256 u28 28) u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z244,(R (R Z4244 u60 60) u124 124),Z244,Z244⟩,⟨Z1124,(R (R Z5396 u102 102) u127 127),Z1124,Z1124⟩,⟨Z1864,(R Z6817 u64 64),Z1864,Z1864⟩,⟨Z2731,(R (R (R Z7358 u16 16) u28 28) u80 80),Z2731,Z2731⟩⟩,⟨⟨(R Z405 u80 80),(R (R Z4748 u60 60) u124 124),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R Z1226 u23 23),Z5712,(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨Z2057,Z6942,Z2057,Z2057⟩,⟨Z2890,Z7455,Z2890,Z2890⟩⟩,⟨⟨(R u78 Z714 78),(R Z4897 u127 127),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1411,(R (R Z5831 u102 102) u127 127),Z1411,Z1411⟩,⟨Z2242,(R (R (R Z7067 u16 16) u64 64) u80 80),Z2242,Z2242⟩,⟨Z3464,Z7597,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3827,Z7778,(R u65 Z118 65)⟩,⟨Z1032,Z5278,Z1032,Z1032⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z6722,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2551 113),(R (R Z7303 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z309,(R Z4510 u127 127),Z309,Z309⟩,⟨Z1140,(R (R Z5461 u60 60) u124 124),Z1140,Z1140⟩,⟨Z1884,Z6852,Z1884,Z1884⟩,⟨Z2795,(R (R (R Z7382 u16 16) u64 64) u80 80),Z2795,Z2795⟩⟩,⟨⟨Z512,(R (R Z4796 u60 60) u124 124),Z512,Z512⟩,⟨Z1243,(R Z5746 u127 127),Z1243,Z1243⟩,⟨Z2082,Z6974,Z2082,Z2082⟩,⟨(R u109 Z3151 109),Z7480,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R Z772 u80 80),(R Z4951 u127 127),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1477,(R (R Z5965 u16 16) u80 80),Z1477,Z1477⟩,⟨(R u45 Z2308 45),(R Z7106 u64 64),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3524,(R Z7642 u64 64),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z173,Z3882,Z7809,Z173⟩,⟨(R u87 Z1071 87),(R (R Z5302 u42 42) u127 127),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R Z1676 u80 80),(R (R Z6765 u16 16) u80 80),(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨(R u113 Z2614 113),(R (R Z7323 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u87 Z346 87),(R Z4630 u102 102),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u87 Z1183 87),(R Z5493 u127 127),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z1956,Z6895,Z1956,Z1956⟩,⟨Z2844,Z7407,Z2844,Z2844⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4850,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1306,Z5770,Z1306,Z1306⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7000 u28 28) u64 64),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R (R Z3316 u124 124) u126 126),(R Z7526 u28 28),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨Z922,(R (R Z5018 u60 60) u124 124),Z922,Z922⟩,⟨Z1514,(R (R Z6244 u16 16) u80 80),Z1514,Z1514⟩,⟨(R u109 Z2327 109),Z7167,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3619,Z7664,Z3619,Z3619⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31669 ok31669)
