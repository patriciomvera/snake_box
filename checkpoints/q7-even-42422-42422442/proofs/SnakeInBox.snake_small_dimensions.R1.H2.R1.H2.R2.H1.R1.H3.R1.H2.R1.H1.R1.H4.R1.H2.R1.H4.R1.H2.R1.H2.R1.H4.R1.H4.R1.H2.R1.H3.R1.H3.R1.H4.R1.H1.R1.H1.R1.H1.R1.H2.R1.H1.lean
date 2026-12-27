import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s35410 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408159) (lf 1098986069003206724) (lf 57349)) (node (lf 6509797401) (lf 139648178307096) (lf 6509797401) (lf 6509797401)) (node (lf 34638576148527) (lf 1004406080392364044) (lf 34638576148527) (lf 34638576148527)) (node (lf 7047258181) (lf 6936768482219049484300) (lf 7047258181) (lf 7047258181))) (node (node (lf 79791760533807327459983364) (lf 3408201) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1053936882281627786) (lf 139646433230876) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 972888033719779464) (lf 1004399485067329574) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 13429734147099646853164) (lf 7010555462912068419604) (lf 13429734147099646853164) (lf 13429734147099646853164))) (node (node (lf 87420906365067) (lf 3391869) (lf 87420906365067) (lf 87420906365067)) (node (lf 26941189333009) (lf 131952938975276) (lf 26941189333009) (lf 26941189333009)) (node (lf 62128917192777) (lf 122608297836606) (lf 62128917192777) (lf 62128917192777)) (node (lf 13724936101521842143284) (lf 1044925280483409956) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 83418980840616371656237060) (lf 83572547584016) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 16443154597) (lf 1135023662652096570) (lf 16443154597) (lf 16443154597)) (node (lf 1810643) (lf 6936768480020026228744) (lf 1810643) (lf 1810643)) (node (lf 1153060609204125884) (lf 9445831937515448074282) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 1335435) (lf 3522857) (lf 1335435) (lf 1335435)) (node (lf 88253503491431971867082756) (lf 131948911853596) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 139650796011678) (lf 1004399483456716814) (lf 139650796011678) (lf 139650796011678)) (node (lf 7449944167) (lf 8560145011103226118156) (lf 7449944167) (lf 7449944167))) (node (node (lf 900803498022609028) (lf 3424597) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 33538393350157) (lf 10603675678) (lf 33538393350157) (lf 33538393350157)) (node (lf 42336231399437) (lf 950356289807319082) (lf 42336231399437) (lf 42336231399437)) (node (lf 140203773485263) (lf 8560145015501272629268) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 26939175854093) (lf 10939990040) (lf 26939175854093) (lf 26939175854093)) (node (lf 131953275011216) (lf 14227767342) (lf 131953275011216) (lf 131953275011216)) (node (lf 102762974726246480931749908) (lf 1071984268823871592) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8523800631) (lf 7231916401692590342182) (lf 8523800631) (lf 8523800631))) (node (node (lf 10268893331) (lf 1143993478645350416) (lf 10268893331) (lf 10268893331)) (node (lf 16577388723) (lf 13825212494) (lf 16577388723) (lf 16577388723)) (node (lf 6510321749) (lf 7231979435594699227144) (lf 6510321749) (lf 6510321749)) (node (lf 9445881518900173848766) (lf 8560145030894435418160) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 9463472261) (lf 3195187) (lf 9463472261) (lf 9463472261)) (node (lf 88858040197222780681601030) (lf 927840484519739420) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 125908377247941) (lf 950350790772703252) (lf 125908377247941) (lf 125908377247941)) (node (lf 62129453998121) (lf 9445471634152094990350) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 42333143965709) (lf 3162467) (lf 42333143965709) (lf 42333143965709)) (node (lf 6936768500368374268044) (lf 12080021544) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535523139599) (lf 1004406082808283184) (lf 44535523139599) (lf 44535523139599)) (node (lf 8657969257) (lf 6936741473815424745508) (lf 8657969257) (lf 8657969257))) (node (node (lf 44533509398537) (lf 11544059948) (lf 44533509398537) (lf 44533509398537)) (node (lf 1089971177462849698) (lf 12080070708) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 1827033) (lf 6936615357632695353352) (lf 1827033) (lf 1827033)) (node (lf 16443580633) (lf 7231979452087373643814) (lf 16443580633) (lf 16443580633))) (node (node (lf 14563877013) (lf 900799096754339856) (lf 14563877013) (lf 14563877013)) (node (lf 33539064487963) (lf 1080976068271931468) (lf 33539064487963) (lf 33539064487963)) (node (lf 1827023) (lf 6936615359831718608908) (lf 1827023) (lf 1827023)) (node (lf 3252619) (lf 8560136024794692288562) (lf 3252619) (lf 3252619)))) (node (node (node (lf 10134560903) (lf 3506491) (lf 10134560903) (lf 10134560903)) (node (lf 26940786647049) (lf 16107044892) (lf 26940786647049) (lf 26940786647049)) (node (lf 57729796874309) (lf 950356289404665892) (lf 57729796874309) (lf 57729796874309)) (node (lf 876587) (lf 7231862348601457147924) (lf 876587) (lf 876587))) (node (node (lf 774698310208405636) (lf 3244399) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 34637770743847) (lf 927851479636181032) (lf 34637770743847) (lf 34637770743847)) (node (lf 44535523156041) (lf 1098994319501459506) (lf 44535523156041) (lf 44535523156041)) (node (lf 1153054011731804336) (lf 8560090981101837107236) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 12013707411) (lf 13691805772) (lf 12013707411) (lf 12013707411)) (node (lf 11363716799950764785700) (lf 109963377180726) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 5973385241) (lf 8781388844198808289288) (lf 5973385241) (lf 5973385241)) (node (lf 17114816755) (lf 792726998274670634) (lf 17114816755) (lf 17114816755))) (node (node (lf 1302559) (lf 83569326489624) (lf 1302559) (lf 1302559)) (node (lf 68723570860061) (lf 1004407179635572744) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990885) (lf 8781388846397831544844) (lf 1990885) (lf 1990885)) (node (lf 3326221) (lf 9002893916859104002108) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 155659) (lf 3178789) (lf 1153052355081388112) (lf 155659)) (node (lf 303139) (lf 7822338305145354944536) (lf 303139) (lf 303139)) (node (lf 69823216705583) (lf 116007872626700) (lf 69823216705583) (lf 69823216705583)) (node (lf 827429) (lf 9002803818478277361676) (lf 827429) (lf 827429))) (node (node (lf 79791760605869320014209028) (lf 3375437) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 33538393350187) (lf 86865311236126) (lf 33538393350187) (lf 33538393350187)) (node (lf 1044953874296242312) (lf 1004406082137194534) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 62129856897071) (lf 8781442893991406600212) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 113810124972175) (lf 3359103) (lf 113810124972175) (lf 113810124972175)) (node (lf 62125695672361) (lf 7822338316140471222316) (lf 62125695672361) (lf 62125695672361)) (node (lf 101553901283135817486237712) (lf 1098994320306765886) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 139104664576181) (lf 9003056033251550101540) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 99516071190661) (lf 79167521783824) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702859460757) (lf 116561655005256) (lf 134702859460757) (lf 134702859460757)) (node (lf 1827027) (lf 9445525674049088651272) (lf 1827027) (lf 1827027)) (node (lf 115457138711704186634616894) (lf 801737496064311344) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 7158066364012550996100) (lf 3260715) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88255274414894044026257412) (lf 11543085084) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1630403) (lf 950363984509779982) (lf 1630403) (lf 1630403)) (node (lf 16577798375) (lf 9445615748240659480588) (lf 16577798375) (lf 16577798375))) (node (node (lf 5033271307) (lf 3391835) (lf 5033271307) (lf 5033271307)) (node (lf 4094009381) (lf 113260301500446) (lf 4094009381) (lf 4094009381)) (node (lf 5436448781) (lf 1004406082405629994) (lf 5436448781) (lf 5436448781)) (node (lf 1080995317913796814) (lf 9003056024455457079316) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 44531361898505) (lf 13086556188) (lf 44531361898505) (lf 44531361898505)) (node (lf 63225878454323) (lf 17046683694) (lf 63225878454323) (lf 63225878454323)) (node (lf 8117540287063797563540) (lf 1153052361456877678) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2023655) (lf 6936777503711955402790) (lf 2023655) (lf 2023655))) (node (node (lf 10671546515) (lf 7600869285471334072336) (lf 10671546515) (lf 10671546515)) (node (lf 16577388711) (lf 14227865684) (lf 16577388711) (lf 16577388711)) (node (lf 6241820749) (lf 9445588724443871952904) (lf 6241820749) (lf 6241820749)) (node (lf 70927023841377) (lf 8560172052492199690288) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 10000375941) (lf 3391797) (lf 10000375941) (lf 10000375941)) (node (lf 88859811120685952352403462) (lf 100059450884124) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8412670170696942895236) (lf 846758099376635924) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13282160193960348811304) (lf 6936768483318561112078) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 81000833945388945089052676) (lf 3211625) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 846771849111306380) (lf 100062001020968) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 100948774286038799349235726) (lf 122607358312496) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8657969201) (lf 8781415881189735350308) (lf 8657969201) (lf 8657969201))) (node (node (lf 97316511015049) (lf 1597486) (lf 97316511015049) (lf 97316511015049)) (node (lf 1482805) (lf 113261777895476) (lf 1482805) (lf 1482805)) (node (lf 1728711) (lf 8781289765007005958152) (lf 1728711) (lf 1728711)) (node (lf 2105577) (lf 9445588740936546369574) (lf 2105577) (lf 2105577))) (node (node (lf 2080612379) (lf 927820694518611984) (lf 2080612379) (lf 2080612379)) (node (lf 34638576115755) (lf 950336496316022792) (lf 34638576115755) (lf 34638576115755)) (node (lf 106390194929471084095537232) (lf 6493920523659648335884) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3350935) (lf 7231979458684443410482) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208351879) (lf 3277117) (lf 11208351879) (lf 11208351879)) (node (lf 10920940892388331929608) (lf 927851479636181020) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 57730333745161) (lf 1004406082002976804) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040943819) (lf 6494001592850987663380) (lf 16040943819) (lf 16040943819))) (node (node (lf 918828891447050372) (lf 3441009) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 61027123585067) (lf 112156629106728) (lf 61027123585067) (lf 61027123585067)) (node (lf 53331750412361) (lf 950367286131720252) (lf 53331750412361) (lf 53331750412361)) (node (lf 16443662515) (lf 7231970443788607258660) (lf 16443662515) (lf 16443662515))) (node (node (lf 1220629) (lf 786467) (lf 1220629) (lf 1220629)) (node (lf 12685058227) (lf 12214599734) (lf 12685058227) (lf 12685058227)) (node (lf 14564368585) (lf 6936723444023752441864) (lf 14564368585) (lf 14564368585)) (node (lf 8658067517) (lf 7010609518202224869418) (lf 8658067517) (lf 8658067517))) (node (node (lf 105014031999119) (lf 7527046284777389129752) (lf 105014031999119) (lf 105014031999119)) (node (lf 68723570745373) (lf 1044951121154342920) (lf 68723570745373) (lf 68723570745373)) (node (lf 1990887) (lf 7010510422517748121612) (lf 1990887) (lf 1990887)) (node (lf 3227925) (lf 1153024867290447932) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1204357) (lf 3309861) (lf 1204357) (lf 1204357)) (node (lf 1351843) (lf 10603446300) (lf 1351843) (lf 1351843)) (node (lf 69823216672799) (lf 1153037512479866892) (lf 69823216672799) (lf 69823216672799)) (node (lf 16443580645) (lf 7010609501709550452748) (lf 16443580645) (lf 16443580645))) (node (node (lf 84122371432581) (lf 3440975) (lf 84122371432581) (lf 84122371432581)) (node (lf 24741897609229) (lf 819741997224280094) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893214411) (lf 116009617457190) (lf 13893214411) (lf 13893214411)) (node (lf 69826438094895) (lf 7010564470111323176980) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 7600770206283894702214) (lf 3473791) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 91882494582086001678942224) (lf 100059450884142) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1728707) (lf 1044951125180874820) (lf 1728707) (lf 1728707)) (node (lf 16443547861) (lf 6494019617145101828134) (lf 16443547861) (lf 16443547861))) (node (node (lf 810731505810817156) (lf 1080943082922541072) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 34638307680295) (lf 139651399532616) (lf 34638307680295) (lf 34638307680295)) (node (lf 1728715) (lf 9445534681248343408648) (lf 1728715) (lf 1728715)) (node (lf 141304358985967) (lf 7010609521500759752752) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 2483101701) (lf 3457327) (lf 2483101701) (lf 2483101701)) (node (lf 125906229436549) (lf 376860) (lf 125906229436549) (lf 125906229436549)) (node (lf 97926681079912863791333380) (lf 1044951121556996110) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040911047) (lf 8781695091172493295628) (lf 16040911047) (lf 16040911047))) (node (node (lf 11476770955) (lf 3318163) (lf 11476770955) (lf 11476770955)) (node (lf 103915728511147) (lf 138549069316126) (lf 103915728511147) (lf 103915728511147)) (node (lf 121509793800333) (lf 116009885892650) (lf 121509793800333) (lf 121509793800333)) (node (lf 1974385) (lf 6567788577942053109796) (lf 1974385) (lf 1974385))) (node (node (lf 1140957193) (lf 1597468) (lf 1140957193) (lf 1140957193)) (node (lf 92487031319406406334308386) (lf 1080976068271767598) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 729159) (lf 6051162634893771505672) (lf 729159) (lf 729159)) (node (lf 17114783975) (lf 9445534697741017825318) (lf 17114783975) (lf 17114783975))) (node (node (lf 12282159239) (lf 112159850332176) (lf 12282159239) (lf 12282159239)) (node (lf 12282405017) (lf 16107044960) (lf 12282405017) (lf 12282405017)) (node (lf 8389369885) (lf 1098953083654373384) (lf 8389369885) (lf 8389369885)) (node (lf 141304359002353) (lf 1098975073886928944) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 13221666949) (lf 3359031) (lf 13221666949) (lf 13221666949)) (node (lf 1035927981061849222) (lf 112155286781980) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13893181639) (lf 950367283447365652) (lf 13893181639) (lf 13893181639)) (node (lf 15638257865) (lf 8560136005003482988558) (lf 15638257865) (lf 15638257865))) (node (node (lf 81000834017453136398098436) (lf 3178861) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 26941189349391) (lf 13690830888) (lf 26941189349391) (lf 26941189349391)) (node (lf 131405532717255) (lf 1153044111965552688) (lf 131405532717255) (lf 131405532717255)) (node (lf 141303419363561) (lf 7010555471708161441828) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 792713258540826760) (lf 12214255651) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 29140480991253) (lf 138550545711156) (lf 29140480991253) (lf 29140480991253)) (node (lf 2023647) (lf 6125057697579801018376) (lf 2023647) (lf 2023647)) (node (lf 2056315) (lf 1098969576328790054) (lf 2056315) (lf 2056315))) (node (node (lf 10671579275) (lf 83565568294936) (lf 10671579275) (lf 10671579275)) (node (lf 94905178124558541550665754) (lf 1004392885984198664) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 827459) (lf 9445399575458545303564) (lf 827459) (lf 827459)) (node (lf 3227913) (lf 9445588747533616136242) (lf 3227913) (lf 3227913)))) (node (node (node (lf 7305658333200028598407) (lf 3547567) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 58827831894059) (lf 1135019264605519900) (lf 58827831894059) (lf 58827831894059)) (node (lf 99135754527527676485877768) (lf 116009483239460) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1126030764498567338) (lf 747678907372978196) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 25840603766799) (lf 3178869) (lf 25840603766799) (lf 25840603766799)) (node (lf 61026049777679) (lf 7527082324569524437036) (lf 61026049777679) (lf 61026049777679)) (node (lf 53331750412305) (lf 1071972722408276028) (lf 53331750412305) (lf 53331750412305)) (node (lf 2007157) (lf 9002857874867945439268) (lf 2007157) (lf 2007157))) (node (node (lf 46731190542357) (lf 16912769148) (lf 46731190542357) (lf 46731190542357)) (node (lf 103915996995749) (lf 13422362682) (lf 103915996995749) (lf 103915996995749)) (node (lf 14564270233) (lf 9445480638052814864392) (lf 14564270233) (lf 14564270233)) (node (lf 141304224719037) (lf 8781496949281563050026) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 999903581552427150) (lf 10201022488) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 11658900734476825231388) (lf 1153037512211431432) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 1925315) (lf 9445480640251838119948) (lf 1925315) (lf 1925315)) (node (lf 3424537) (lf 9445804925813288452156) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1204359) (lf 3227943) (lf 1204359) (lf 1204359)) (node (lf 1351717) (lf 3892641820) (lf 1351717) (lf 1351717)) (node (lf 17047216310) (lf 950350790370050062) (lf 17047216310) (lf 17047216310)) (node (lf 16443547813) (lf 8781496932788888633356) (lf 16443547813) (lf 16443547813))) (node (node (lf 684626317392527492) (lf 3244369) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 3020251149) (lf 1144001175226794014) (lf 3020251149) (lf 3020251149)) (node (lf 13893197963) (lf 1071979318001647654) (lf 13893197963) (lf 13893197963)) (node (lf 132507192090831) (lf 846758099175309332) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 927828394254614662) (lf 89619861667856) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 11879678096) (lf 138546787074094) (lf 11879678096) (lf 11879678096)) (node (lf 64327135043605) (lf 127557509644368) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664461493) (lf 765703201487142950) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 954862087049461892) (lf 9664004112) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 11437512784544503480342) (lf 131955086458956) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1663131) (lf 8560136001704948105224) (lf 1663131) (lf 1663131)) (node (lf 140204310388927) (lf 8781496952580097933360) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 4630618117) (lf 3244337) (lf 4630618117) (lf 4630618117)) (node (lf 1026919682161262724) (lf 131948911902748) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 125907840344261) (lf 1099000914155307022) (lf 125907840344261) (lf 125907840344261)) (node (lf 9076870068535266164902) (lf 9445831921022773657612) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13624500363) (lf 3473761) (lf 13624500363) (lf 13624500363)) (node (lf 103915728511141) (lf 918828887084204072) (lf 103915728511141) (lf 103915728511141)) (node (lf 120960038027404) (lf 1098994318964588586) (lf 120960038027404) (lf 120960038027404)) (node (lf 7584210993) (lf 8560036937906308562980) (lf 7584210993) (lf 7584210993))) (node (node (lf 5435957261) (lf 4496670760) (lf 5435957261) (lf 5435957261)) (node (lf 133602945179827) (lf 131948912312366) (lf 133602945179827) (lf 133602945179827)) (node (lf 974931) (lf 630578719991365640) (lf 974931) (lf 974931)) (node (lf 2105591) (lf 8560136018197622521894) (lf 2105591) (lf 2105591))) (node (node (lf 84122774184073) (lf 131951059927056) (lf 84122774184073) (lf 84122774184073)) (node (lf 12215287960) (lf 139654083887216) (lf 12215287960) (lf 12215287960)) (node (lf 794719) (lf 9445804897225986129928) (lf 794719) (lf 794719)) (node (lf 3162371) (lf 9445777897618454413360) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1006706695) (lf 3522871) (lf 1006706695) (lf 1006706695)) (node (lf 57727112241189) (lf 13690830876) (lf 57727112241189) (lf 57727112241189)) (node (lf 13893165191) (lf 1098994317488193556) (lf 13893165191) (lf 13893165191)) (node (lf 16175145161) (lf 1044913185855504398) (lf 16175145161) (lf 16175145161))) (node (node (lf 95117487743109) (lf 3309933) (lf 95117487743109) (lf 95117487743109)) (node (lf 61026184060967) (lf 16107044904) (lf 61026184060967) (lf 61026184060967)) (node (lf 999912930287337614) (lf 1004407182454145074) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 140753663541480) (lf 9445525689442251440164) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1204243) (lf 1597498) (lf 1204243) (lf 1204243)) (node (lf 64325524299813) (lf 1135006070466150452) (lf 64325524299813) (lf 64325524299813)) (node (lf 2023575) (lf 6936714436824497684488) (lf 2023575) (lf 2023575)) (node (lf 8255266875) (lf 9445804913718660546598) (lf 8255266875) (lf 8255266875))) (node (node (lf 4093878293) (lf 711652306692849688) (lf 4093878293) (lf 4093878293)) (node (lf 33539064504349) (lf 1004399483054063624) (lf 33539064504349) (lf 33539064504349)) (node (lf 942147) (lf 6936714439023520940044) (lf 942147) (lf 942147)) (node (lf 3195149) (lf 8560145037491505184828) (lf 3195149) (lf 3195149)))) (node (node (node (lf 40133852274697) (lf 3260741) (lf 40133852274697) (lf 40133852274697)) (node (lf 90068884532266470469812234) (lf 1144027563506122780) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 128107668906181) (lf 1098994318561935396) (lf 128107668906181) (lf 128107668906181)) (node (lf 8389533741) (lf 6936741465019331723284) (lf 8389533741) (lf 8389533741))) (node (node (lf 43433863536647) (lf 3252619) (lf 43433863536647) (lf 43433863536647)) (node (lf 1450033) (lf 112161729380396) (lf 1450033) (lf 1450033)) (node (lf 44535388905489) (lf 1153037515701092412) (lf 44535388905489) (lf 44535388905489)) (node (lf 68727329169461) (lf 9002866882067200196644) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 46732801187861) (lf 17047249022) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685058213) (lf 786490) (lf 12685058213) (lf 12685058213)) (node (lf 614427) (lf 7231889363602151653384) (lf 614427) (lf 614427)) (node (lf 1153060609606975676) (lf 8560172049193664806954) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 6509813789) (lf 116558433779736) (lf 6509813789) (lf 6509813789)) (node (lf 16912982188) (lf 950350790235832332) (lf 16912982188) (lf 16912982188)) (node (lf 8929278100447367282850) (lf 765688907835981836) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391773) (lf 1044939574134571070) (lf 3391773) (lf 3391773)))))) (node (node (node (node (node (lf 90117) (lf 3473695) (lf 1153029265336959044) (lf 90117)) (node (lf 6509797393) (lf 7822320290746845429784) (lf 6509797393) (lf 6509797393)) (node (lf 34638576148511) (lf 950363984375562252) (lf 34638576148511) (lf 34638576148511)) (node (lf 7047258149) (lf 7231916387398939181068) (lf 7047258149) (lf 7047258149))) (node (node (lf 79791760605864921497911300) (lf 3424585) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 128654337392778) (lf 1135039055815114780) (lf 128654337392778) (lf 128654337392778)) (node (lf 1044945627757707400) (lf 950357389050527782) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 13429788190295175299116) (lf 7231916391796985692180) (lf 13429788190295175299116) (lf 13429788190295175299116))) (node (node (lf 113809185431691) (lf 3416479) (lf 113809185431691) (lf 113809185431691)) (node (lf 62125695688745) (lf 138550008840236) (lf 62125695688745) (lf 62125695688745)) (node (lf 53331750363153) (lf 1044951124778221630) (lf 53331750363153) (lf 53331750363153)) (node (lf 16980549875) (lf 1071946878650286116) (lf 16980549875) (lf 16980549875))) (node (node (lf 99516071190675) (lf 684626314640162832) (lf 99516071190675) (lf 99516071190675)) (node (lf 16443154581) (lf 138546787385402) (lf 16443154581) (lf 16443154581)) (node (lf 1810635) (lf 7231916385199915925512) (lf 1810635) (lf 1810635)) (node (lf 2089087) (lf 6936777509209513541680) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1597579) (lf 3162411) (lf 1597579) (lf 1597579)) (node (lf 88255274414894044227608610) (lf 138546786926620) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 565315) (lf 950357387439915022) (lf 565315) (lf 565315)) (node (lf 7047274535) (lf 882782498147827724) (lf 7047274535) (lf 7047274535))) (node (node (lf 1138699) (lf 3490133) (lf 1138699) (lf 1138699)) (node (lf 4094042157) (lf 1144001175226892318) (lf 4094042157) (lf 4094042157)) (node (lf 5167996941) (lf 1004399485335765034) (lf 5167996941) (lf 5167996941)) (node (lf 140203773452495) (lf 9002866873271107174420) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 44531361898509) (lf 10201096216) (lf 44531361898509) (lf 44531361898509)) (node (lf 1466419) (lf 786478) (lf 1466419) (lf 1466419)) (node (lf 121510330671253) (lf 1099005866588143720) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986798647) (lf 792724799251415078) (lf 7986798647) (lf 7986798647))) (node (node (lf 10671562903) (lf 94567664025616) (lf 10671562903) (lf 10671562903)) (node (lf 12819292327) (lf 131955220676686) (lf 12819292327) (lf 12819292327)) (node (lf 6510321741) (lf 855758701360300040) (lf 6510321741) (lf 6510321741)) (node (lf 9408965512754617893054) (lf 9002866888664269963312) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 10000343173) (lf 3227955) (lf 10000343173) (lf 10000343173)) (node (lf 88859811120685952419553314) (lf 98962489376796) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 8412670172896167502018) (lf 950352989795991572) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 13282160193960349040712) (lf 6936723447322287325198) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 42334217707533) (lf 3228003) (lf 42334217707533) (lf 42334217707533)) (node (lf 846773498580123812) (lf 900818886352863272) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 61028331806735) (lf 1004407182319927344) (lf 61028331806735) (lf 61028331806735)) (node (lf 7584161873) (lf 7010528450110397169700) (lf 7584161873) (lf 7584161873))) (node (node (lf 5436219409) (lf 13087637548) (lf 5436219409) (lf 5436219409)) (node (lf 8929043885775664726162) (lf 98962489425972) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1777863) (lf 7010402333927667777544) (lf 1777863) (lf 1777863)) (node (lf 2007273) (lf 855775194034716710) (lf 2007273) (lf 2007273))) (node (node (lf 14563877001) (lf 7600977371862391160848) (lf 14563877001) (lf 14563877001)) (node (lf 67624059232307) (lf 1080977167783559246) (lf 67624059232307) (lf 67624059232307)) (node (lf 2089183) (lf 639588118269378572) (lf 2089183) (lf 2089183)) (node (lf 3285391) (lf 8781496953679609561138) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11208302727) (lf 3522875) (lf 11208302727) (lf 11208302727)) (node (lf 57727649128485) (lf 16912449564) (lf 57727649128485) (lf 57727649128485)) (node (lf 44535120437257) (lf 1004399484933111844) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449960523) (lf 8560027921910960783380) (lf 7449960523) (lf 7449960523))) (node (node (lf 918813498284261508) (lf 3285391) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 25841409253391) (lf 109957605818408) (lf 25841409253391) (lf 25841409253391)) (node (lf 53331750412365) (lf 1153037515030003762) (lf 53331750412365) (lf 53331750412365)) (node (lf 140753663492272) (lf 9002812838871671652388) (lf 140753663492272) (lf 140753663492272))) (node (node (lf 12013723795) (lf 13826023502) (lf 12013723795) (lf 12013723795)) (node (lf 11363716799950764785684) (lf 112162400469046) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 6510288969) (lf 9445471630853560107016) (lf 6510288969) (lf 6510288969)) (node (lf 17114816747) (lf 6936777505910978658346) (lf 17114816747) (lf 17114816747))) (node (node (lf 4228112399) (lf 1080947480969150488) (lf 4228112399) (lf 4228112399)) (node (lf 33538661785629) (lf 950367282642059272) (lf 33538661785629) (lf 33538661785629)) (node (lf 1876163) (lf 9445471633052583362572) (lf 1876163) (lf 1876163)) (node (lf 3293455) (lf 9445615774628938547260) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195173) (lf 1153055653616320592) (lf 77978150488493595035746308)) (node (lf 319523) (lf 8855355973274968883224) (lf 319523) (lf 319523)) (node (lf 69823216705567) (lf 1044951121422778380) (lf 69823216705567) (lf 69823216705567)) (node (lf 7852564549) (lf 9445525676248111906828) (lf 7852564549) (lf 7852564549))) (node (node (lf 84122371432583) (lf 3391821) (lf 84122371432583) (lf 84122371432583)) (node (lf 26941055131661) (lf 10603528222) (lf 26941055131661) (lf 26941055131661)) (node (lf 1663051) (lf 950363986120392742) (lf 1663051) (lf 1663051)) (node (lf 69826572574799) (lf 9002803822876323872788) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 113810124955787) (lf 3383707) (lf 113810124955787) (lf 113810124955787)) (node (lf 62125695672337) (lf 918828888426643500) (lf 62125695672337) (lf 62125695672337)) (node (lf 101553901350691461164236816) (lf 1099000917376532542) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16980549861) (lf 9445777891021384646692) (lf 16980549861) (lf 16980549861))) (node (node (lf 117108257235077) (lf 79167924437008) (lf 117108257235077) (lf 117108257235077)) (node (lf 134702322458773) (lf 13422559304) (lf 134702322458773) (lf 134702322458773)) (node (lf 1827019) (lf 6936777487219280986120) (lf 1827019) (lf 1827019)) (node (lf 115457138711704186097745982) (lf 8560090987698906873904) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 1089541) (lf 3309867) (lf 1089541) (lf 1089541)) (node (lf 99517413499013) (lf 918828887084204060) (lf 99517413499013) (lf 99517413499013)) (node (lf 1663171) (lf 1004407180038225934) (lf 1663171) (lf 1663171)) (node (lf 15638257863) (lf 1044912086343876620) (lf 15638257863) (lf 15638257863))) (node (node (lf 2885804043) (lf 3440987) (lf 2885804043) (lf 2885804043)) (node (lf 3020201997) (lf 116558836432926) (lf 3020201997) (lf 3020201997)) (node (lf 5167947789) (lf 950363986388828202) (lf 5167947789) (lf 5167947789)) (node (lf 1144046262788374734) (lf 9445831925420820168724) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 3288473615) (lf 286748) (lf 3288473615) (lf 3288473615)) (node (lf 32439284424723) (lf 918844280247222318) (lf 32439284424723) (lf 32439284424723)) (node (lf 9003002018649834406036) (lf 1153055659186454644) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2023607) (lf 7010564480006927826982) (lf 2023607) (lf 2023607))) (node (node (lf 12282159251) (lf 100065222246416) (lf 12282159251) (lf 12282159251)) (node (lf 105015642841255) (lf 131955623329876) (lf 105015642841255) (lf 105015642841255)) (node (lf 8389369941) (lf 882780299124572168) (lf 8389369941) (lf 8389369941)) (node (lf 70927023743073) (lf 9002893910262034235440) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 11074117765) (lf 3424565) (lf 11074117765) (lf 11074117765)) (node (lf 100066766635142) (lf 12214255644) (lf 100066766635142) (lf 100066766635142)) (node (lf 8412670172895966150788) (lf 950362885400789012) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13282160193960214593576) (lf 6936777490517815869454) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 81000834017446539126980612) (lf 3228009) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 846773498580074636) (lf 475176) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 100949364644900102929465358) (lf 1044957720908464176) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7583965233) (lf 9445498667844487168036) (lf 7583965233) (lf 7583965233))) (node (node (lf 97316510998665) (lf 138546787147822) (lf 97316510998665) (lf 97316510998665)) (node (lf 33538661834789) (lf 116560312827956) (lf 33538661834789) (lf 33538661834789)) (node (lf 2023635) (lf 6051198663690790535176) (lf 2023635) (lf 2023635)) (node (lf 2105561) (lf 882796791798988838) (lf 2105561) (lf 2105561))) (node (node (lf 3959660571) (lf 8855364976076177129488) (lf 3959660571) (lf 3959660571)) (node (lf 67623924949035) (lf 950337595827666952) (lf 67623924949035) (lf 67623924949035)) (node (lf 843877) (lf 6936642381429482881036) (lf 843877) (lf 843877)) (node (lf 3514795) (lf 855781791104483378) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13355835527) (lf 3309885) (lf 13355835527) (lf 13355835527)) (node (lf 1400875) (lf 927853678659469340) (lf 1400875) (lf 1400875)) (node (lf 99135754527527676485877828) (lf 950363985986175012) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040943787) (lf 6567788569145960087572) (lf 16040943787) (lf 16040943787))) (node (node (lf 918828891648401540) (lf 3457393) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 61026049810447) (lf 1135039055815114792) (lf 61026049810447) (lf 61026049810447)) (node (lf 62127843434569) (lf 116011093852220) (lf 62127843434569) (lf 62127843434569)) (node (lf 16577880243) (lf 846766895268331556) (lf 16577880243) (lf 16577880243))) (node (node (lf 46730922074131) (lf 1335392) (lf 46730922074131) (lf 46730922074131)) (node (lf 12148170917) (lf 131953610063926) (lf 12148170917) (lf 12148170917)) (node (lf 1777877) (lf 747672310303211528) (lf 1777877) (lf 1777877)) (node (lf 8389566525) (lf 7231970447087142141994) (lf 8389566525) (lf 8389566525))) (node (node (lf 999886538786652302) (lf 10200924184) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 11658617006051033448476) (lf 1044957718224109576) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 1892547) (lf 747674509326467084) (lf 1892547) (lf 1892547)) (node (lf 3277077) (lf 8781695117560772362300) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1335429) (lf 3326245) (lf 1335429) (lf 1335429)) (node (lf 1368227) (lf 927828389891653660) (lf 1368227) (lf 1368227)) (node (lf 69823216607263) (lf 1153044109549633548) (lf 69823216607263) (lf 69823216607263)) (node (lf 15638241477) (lf 7231970430594467725324) (lf 15638241477) (lf 15638241477))) (node (node (lf 110510650499205) (lf 3457359) (lf 110510650499205) (lf 110510650499205)) (node (lf 3020251173) (lf 86865311285278) (lf 3020251173) (lf 3020251173)) (node (lf 15772262603) (lf 1044951123167608870) (lf 15772262603) (lf 15772262603)) (node (lf 110621361578709332567834670) (lf 9002812830075578630164) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 927820697673220230) (lf 3506559) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 11216124826914795126800) (lf 12214255662) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1990867) (lf 1071972722945146948) (lf 1990867) (lf 1990867)) (node (lf 16443547829) (lf 6567806593440074252326) (lf 16443547829) (lf 16443547829))) (node (node (lf 954846693886673028) (lf 1134986279256293392) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11437260579116744491030) (lf 113263388508236) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 2056403) (lf 7010609499510527197192) (lf 2056403) (lf 2056403)) (node (lf 141304358985919) (lf 7231970450385677025328) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 4630585349) (lf 3506479) (lf 4630585349) (lf 4630585349)) (node (lf 810742502000967812) (lf 112155286683676) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 97926681115941660810297348) (lf 1071972719321268238) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040911015) (lf 9003056020057410568204) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624254603) (lf 3375457) (lf 13624254603) (lf 13624254603)) (node (lf 97318390292621) (lf 139648580960286) (lf 97318390292621) (lf 97318390292621)) (node (lf 120960038027460) (lf 1044951123436044330) (lf 120960038027460) (lf 120960038027460)) (node (lf 7584211049) (lf 6936723459416915230756) (lf 7584211049) (lf 7584211049))) (node (node (lf 26939175837705) (lf 138546787147804) (lf 26939175837705) (lf 26939175837705)) (node (lf 92487031301390908245950482) (lf 1080977167783411758) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 974937) (lf 6493884492663606050824) (lf 974937) (lf 974937)) (node (lf 17114783927) (lf 7010609516003201613862) (lf 17114783927) (lf 17114783927))) (node (node (lf 1253401) (lf 113259361976336) (lf 1253401) (lf 1253401)) (node (lf 1499317) (lf 16912449632) (lf 1499317) (lf 1499317)) (node (lf 14832804045) (lf 1152996279988125704) (lf 14832804045) (lf 14832804045)) (node (lf 17249067249) (lf 1153018270220681264) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 13221798021) (lf 3408183) (lf 13221798021) (lf 13221798021)) (node (lf 1035927981061849222) (lf 116553870163996) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15503794375) (lf 116008409497620) (lf 15503794375) (lf 15503794375)) (node (lf 16175145189) (lf 8781496933888400261134) (lf 16175145189) (lf 16175145189))) (node (node (lf 95117487743115) (lf 3195245) (lf 95117487743115) (lf 95117487743115)) (node (lf 61026184060971) (lf 13825065000) (lf 61026184060971) (lf 61026184060971)) (node (lf 131405532717199) (lf 846774592051052594) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507192074417) (lf 7231916400593078714404) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 96766755192972) (lf 12215148598) (lf 96766755192972) (lf 96766755192972)) (node (lf 64324987412517) (lf 139650057355316) (lf 64324987412517) (lf 64324987412517)) (node (lf 1826967) (lf 6272631650169745866760) (lf 1826967) (lf 1826967)) (node (lf 8523849851) (lf 1153012772662542374) (lf 8523849851) (lf 8523849851))) (node (node (lf 86871821664394) (lf 10200776728) (lf 86871821664394) (lf 86871821664394)) (node (lf 94905178124558541550600218) (lf 950350789967396872) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 876647) (lf 6125057699778824273932) (lf 876647) (lf 876647)) (node (lf 3293449) (lf 882803388868755506) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1122313) (lf 3178821) (lf 1122313) (lf 1122313)) (node (lf 90067113590792198824411146) (lf 954876376337989660) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 128106595147973) (lf 1044951123033391140) (lf 128106595147973) (lf 128106595147973)) (node (lf 8389533803) (lf 8560036929110215540756) (lf 8389533803) (lf 8389533803))) (node (node (lf 43432789811215) (lf 3228021) (lf 43432789811215) (lf 43432789811215)) (node (lf 61027123585039) (lf 100067101294636) (lf 61027123585039) (lf 61027123585039)) (node (lf 62127843434513) (lf 1098994320172548156) (lf 62127843434513) (lf 62127843434513)) (node (lf 68727329415253) (lf 9445579732637779984420) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 46730922074117) (lf 16912449603) (lf 46730922074117) (lf 46730922074117)) (node (lf 99517816152213) (lf 13690830906) (lf 99517816152213) (lf 99517816152213)) (node (lf 1777817) (lf 6494019600652427411464) (lf 1777817) (lf 1777817)) (node (lf 141304224522429) (lf 9445579735936314867754) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 8191210140077751713934) (lf 109961363914776) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 139100905971885) (lf 950340894631034892) (lf 139100905971885) (lf 139100905971885)) (node (lf 1925283) (lf 6494019602851450667020) (lf 1925283) (lf 1925283)) (node (lf 3490073) (lf 9445831947411052724284) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1335431) (lf 3326247) (lf 1335431) (lf 1335431)) (node (lf 29140078370853) (lf 327708) (lf 29140078370853) (lf 29140078370853)) (node (lf 139650796011678) (lf 1004393985898496014) (lf 139650796011678) (lf 139650796011678)) (node (lf 15369543845) (lf 9002857861673805905932) (lf 15369543845) (lf 15369543845))) (node (node (lf 900799099506311300) (lf 3293521) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 33538393350181) (lf 98966650126366) (lf 33538393350181) (lf 33538393350181)) (node (lf 8634004080183119200394) (lf 1098994318696153126) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 140203907735783) (lf 8560136008302017871892) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1187857) (lf 10939924496) (lf 1187857) (lf 1187857)) (node (lf 16107577516) (lf 139646432919598) (lf 16107577516) (lf 16107577516)) (node (lf 102762974726248130400632900) (lf 130856044576848) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104664330421) (lf 9445498668943998795814) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 954862087250813060) (lf 927820693310341136) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12819292339) (lf 138552156323916) (lf 12819292339) (lf 12819292339)) (node (lf 2056347) (lf 8781496930589865377800) (lf 2056347) (lf 2056347)) (node (lf 9445881521099734106334) (lf 9002857881465015205936) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 2483200005) (lf 3309873) (lf 2483200005) (lf 2483200005)) (node (lf 8412526040113556504708) (lf 138546786975772) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 112713432342661) (lf 1153037512614084622) (lf 112713432342661) (lf 112713432342661)) (node (lf 1908841) (lf 6272631653468280750094) (lf 1908841) (lf 1908841))) (node (node (lf 7453250302387237781643) (lf 3490145) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318390243469) (lf 376872) (lf 97318390243469) (lf 97318390243469)) (node (lf 990904631520952460) (lf 1153037514493132842) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 70926084202601) (lf 8781397866791225835556) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 44533509398541) (lf 1335336) (lf 44533509398541) (lf 44533509398541)) (node (lf 133602810945683) (lf 1135039055815114798) (lf 133602810945683) (lf 133602810945683)) (node (lf 974919) (lf 8559919828922833928200) (lf 974919) (lf 974919)) (node (lf 2023657) (lf 8781496947082539794470) (lf 2023657) (lf 2023657))) (node (node (lf 10268893333) (lf 138548129792016) (lf 10268893333) (lf 10268893333)) (node (lf 34638710399027) (lf 139654889193596) (lf 34638710399027) (lf 34638710399027)) (node (lf 778319) (lf 9445831918823750402056) (lf 778319) (lf 778319)) (node (lf 3187075) (lf 9445831940813982957616) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2617319431) (lf 3359035) (lf 2617319431) (lf 2617319431)) (node (lf 26940786663433) (lf 13825064988) (lf 26940786663433) (lf 26940786663433)) (node (lf 15503777927) (lf 950350791846445092) (lf 15503777927) (lf 15503777927)) (node (lf 1080992019110461640) (lf 6567779561946705330196) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 112709673787525) (lf 3342701) (lf 112709673787525) (lf 112709673787525)) (node (lf 34637904994319) (lf 16912449576) (lf 34637904994319) (lf 34637904994319)) (node (lf 1071978770998050958) (lf 950367285460631602) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1153054011731804336) (lf 6936777502612443775012) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 3422724115) (lf 13423108168) (lf 3422724115) (lf 3422724115)) (node (lf 64325524299797) (lf 9298239976024551850036) (lf 64325524299797) (lf 64325524299797)) (node (lf 9076798002143725928598) (lf 7231862342004387381256) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 17114833147) (lf 9445831935316424818726) (lf 17114833147) (lf 17114833147))) (node (node (lf 4093878285) (lf 86871619387416) (lf 4093878285) (lf 4093878285)) (node (lf 68723570860085) (lf 950357387037261832) (lf 68723570860085) (lf 68723570860085)) (node (lf 106994141370981130044981282) (lf 7231862344203410636812) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3244301) (lf 9445588753031174275132) (lf 3244301) (lf 3244301)))) (node (node (node (lf 40134926016521) (lf 3293509) (lf 40134926016521) (lf 40134926016521)) (node (lf 94569476931722) (lf 116554675683356) (lf 94569476931722) (lf 94569476931722)) (node (lf 128106595131529) (lf 1153037514090479652) (lf 128106595131529) (lf 128106595131529)) (node (lf 7583932461) (lf 9445498659048394145812) (lf 7583932461) (lf 7583932461))) (node (node (lf 43433863667727) (lf 3449251) (lf 43433863667727) (lf 43433863667727)) (node (lf 26941189365801) (lf 113261241024556) (lf 26941189365801) (lf 26941189365801)) (node (lf 62128917192781) (lf 1153044112770859068) (lf 62128917192781) (lf 62128917192781)) (node (lf 13724936101522781798452) (lf 9445588739837034741796) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 83417800140907063963435012) (lf 1135039055815114787) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12685058197) (lf 16107044922) (lf 12685058197) (lf 12685058197)) (node (lf 1007643) (lf 765686708812726280) (lf 1007643) (lf 1007643)) (node (lf 9445872513900345000124) (lf 1044928579018293290) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 6509813785) (lf 10201333784) (lf 6509813785) (lf 6509813785)) (node (lf 138551150149804) (lf 950352989259120652) (lf 138551150149804) (lf 138551150149804)) (node (lf 1876069) (lf 8560054939110678544396) (lf 1876069) (lf 1876069)) (node (lf 3440925) (lf 9003056047545201262654) (lf 3440925) (lf 3440925)))))) (node (node (node (node (node (lf 90119) (lf 3490079) (lf 1071984262045827152) (lf 90119)) (node (lf 6509764625) (lf 900803494800850968) (lf 6509764625) (lf 6509764625)) (node (lf 69823216705591) (lf 1004407179904008204) (lf 69823216705591) (lf 69823216705591)) (node (lf 958565) (lf 792710505600253964) (lf 958565) (lf 958565))) (node (node (lf 79791760605869319544422404) (lf 3490121) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1417261) (lf 1144046255204073500) (lf 1417261) (lf 1417261)) (node (lf 8560262138234951729288) (lf 1004400584578973734) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 13429788193593710182444) (lf 792714903646765076) (lf 13429788193593710182444) (lf 13429788193593710182444))) (node (node (lf 87420906365063) (lf 3441021) (lf 87420906365063) (lf 87420906365063)) (node (lf 62125695688721) (lf 139649520484396) (lf 62125695688721) (lf 62125695688721)) (node (lf 62127843385361) (lf 1044957721847988286) (lf 62127843385361) (lf 62127843385361)) (node (lf 16443662549) (lf 1153011673150914596) (lf 16443662549) (lf 16443662549))) (node (node (lf 117108257235091) (lf 9297843639466133225488) (lf 117108257235091) (lf 117108257235091)) (node (lf 103915996881045) (lf 112163608428616) (lf 103915996881045) (lf 103915996881045)) (node (lf 2056413) (lf 792708306576998408) (lf 2056413) (lf 2056413)) (node (lf 70927023726655) (lf 7010564485504485965872) (lf 70927023726655) (lf 70927023726655)))) (node (node (node (lf 1335443) (lf 3195179) (lf 1335443) (lf 1335443)) (node (lf 88255274378863047984037892) (lf 94561087356956) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 614467) (lf 950362884998135822) (lf 614467) (lf 614467)) (node (lf 7449927719) (lf 8560172032700990390284) (lf 7449927719) (lf 7449927719))) (node (node (lf 1006739467) (lf 3539285) (lf 1006739467) (lf 1006739467)) (node (lf 3288702989) (lf 109961766567966) (lf 3288702989) (lf 3288702989)) (node (lf 5436448837) (lf 950357389318963242) (lf 5436448837) (lf 5436448837)) (node (lf 9372026984762366017742) (lf 9445588731040941719572) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1140973577) (lf 13087473688) (lf 1140973577) (lf 1140973577)) (node (lf 32439284441139) (lf 16107044910) (lf 32439284441139) (lf 32439284441139)) (node (lf 134704470204565) (lf 1099009165123027054) (lf 134704470204565) (lf 134704470204565)) (node (lf 2023667) (lf 8560081975002093977638) (lf 2023667) (lf 2023667))) (node (node (lf 10268893319) (lf 9664053264) (lf 10268893319) (lf 10268893319)) (node (lf 12819292311) (lf 138552290541646) (lf 12819292311) (lf 12819292311)) (node (lf 8389402717) (lf 8560145008904202862600) (lf 8389402717) (lf 8389402717)) (node (lf 2105473) (lf 9445588746434104508464) (lf 2105473) (lf 2105473)))) (node (node (node (lf 11074084997) (lf 3309875) (lf 11074084997) (lf 11074084997)) (node (lf 88859811084653856798556166) (lf 1135006070465789980) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7822338331541218279556) (lf 950356288330924052) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13282160193960349040680) (lf 6494019603950962294798) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 42334217805837) (lf 3309923) (lf 42334217805837) (lf 42334217805837)) (node (lf 792728653582860428) (lf 98962489376808) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 61028197556239) (lf 950367285326413872) (lf 61028197556239) (lf 61028197556239)) (node (lf 7584161841) (lf 765702101975515172) (lf 7584161841) (lf 7584161841))) (node (node (lf 79724190736521) (lf 1335342) (lf 79724190736521) (lf 79724190736521)) (node (lf 1089970077883973778) (lf 109963242962996) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 2023641) (lf 7231763262812585050120) (lf 2023641) (lf 2023641)) (node (lf 2007257) (lf 8560145025396877279270) (lf 2007257) (lf 2007257))) (node (node (lf 972861642219094152) (lf 918813495263854608) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 33539064422427) (lf 1135020364117311566) (lf 33539064422427) (lf 33539064422427)) (node (lf 1826975) (lf 8559928838321111941132) (lf 1826975) (lf 1826975)) (node (lf 3293443) (lf 9002857882564526833714) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13355786375) (lf 3178813) (lf 13355786375) (lf 13355786375)) (node (lf 57727112224777) (lf 17046683676) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259970569) (lf 950357388916310052) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449960491) (lf 9002749779680795328532) (lf 7449960491) (lf 7449960491))) (node (node (lf 7527046280383705464964) (lf 3342703) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 61026049810471) (lf 1144024264971190312) (lf 61026049810471) (lf 61026049810471)) (node (lf 62127843434573) (lf 950363987596787772) (lf 62127843434573) (lf 62127843434573)) (node (lf 1990771) (lf 9445534696641506197540) (lf 1990771) (lf 1990771))) (node (node (lf 12013756563) (lf 14228414548) (lf 12013756563) (lf 12013756563)) (node (lf 93091568025196665124454420) (lf 113261912113206) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 6510288921) (lf 6494001586253917896712) (lf 6510288921) (lf 6510288921)) (node (lf 2072701) (lf 801734197529428010) (lf 2072701) (lf 2072701))) (node (node (lf 86441664369572064459407374) (lf 1143997876691861528) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 68723570810925) (lf 116007604191240) (lf 68723570810925) (lf 68723570810925)) (node (lf 1876131) (lf 6494001588452941152268) (lf 1876131) (lf 1876131)) (node (lf 3326223) (lf 1044938474622943292) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1106053) (lf 3227941) (lf 9445804950002544263272) (lf 1106053)) (node (lf 352291) (lf 86864103194652) (lf 352291) (lf 352291)) (node (lf 34638307647519) (lf 1044957718492545036) (lf 34638307647519) (lf 34638307647519)) (node (lf 7852564517) (lf 8560090967907697573900) (lf 7852564517) (lf 7852564517))) (node (node (lf 110510650499207) (lf 3359055) (lf 110510650499207) (lf 110510650499207)) (node (lf 3288703019) (lf 86867861372958) (lf 3288703019) (lf 3288703019)) (node (lf 5302231115) (lf 1004407181648838694) (lf 5302231115) (lf 5302231115)) (node (lf 69826572574767) (lf 9445525680646158417940) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 113810124955783) (lf 3408255) (lf 113810124955783) (lf 113810124955783)) (node (lf 62125695639569) (lf 9298239971626505338924) (lf 62125695639569) (lf 62125695639569)) (node (lf 696403) (lf 1153044112905076798) (lf 696403) (lf 696403)) (node (lf 16980549845) (lf 9445804912619148918820) (lf 16980549845) (lf 16980549845))) (node (node (lf 117110136316053) (lf 9663905808) (lf 117110136316053) (lf 117110136316053)) (node (lf 9002857884217955877012) (lf 131954818023496) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2056415) (lf 801715505831755784) (lf 2056415) (lf 2056415)) (node (lf 115457138711701987074490430) (lf 9002812845468741419056) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 872488965) (lf 3326251) (lf 872488965) (lf 872488965)) (node (lf 125906229502117) (lf 954857684640038940) (lf 125906229502117) (lf 125906229502117)) (node (lf 1613893) (lf 950367283044712462) (lf 1613893) (lf 1613893)) (node (lf 15638257831) (lf 1071933684510752780) (lf 15638257831) (lf 15638257831))) (node (node (lf 9597722763) (lf 3490139) (lf 9597722763) (lf 9597722763)) (node (lf 4094009357) (lf 10603986974) (lf 4094009357) (lf 4094009357)) (node (lf 100344237589254090412032012) (lf 1004407181917274154) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1144046262788341966) (lf 6272640672762163413028) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 5435957263) (lf 1335324) (lf 5435957263) (lf 5435957263)) (node (lf 63225878470707) (lf 927853678659469358) (lf 63225878470707) (lf 63225878470707)) (node (lf 9002984002601856041108) (lf 1153055659991761012) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17114783987) (lf 801731998506172454) (lf 17114783987) (lf 17114783987))) (node (node (lf 10671546503) (lf 9664151568) (lf 10671546503) (lf 10671546503)) (node (lf 105015642742935) (lf 138552693194836) (lf 105015642742935) (lf 105015642742935)) (node (lf 6241820701) (lf 1044909887320621064) (lf 6241820701) (lf 6241820701)) (node (lf 70926889525345) (lf 1044931877553176624) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 13221601413) (lf 3506485) (lf 13221601413) (lf 13221601413)) (node (lf 126456052375714) (lf 100062001020956) (lf 126456052375714) (lf 126456052375714)) (node (lf 1630279) (lf 950363984912433172) (lf 1630279) (lf 1630279)) (node (lf 16175145191) (lf 7010609502809062080526) (lf 16175145191) (lf 16175145191))) (node (node (lf 81000834017453136398098442) (lf 3309929) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 26941189349415) (lf 6442926120) (lf 26941189349415) (lf 26941189349415)) (node (lf 100949364644900102929432590) (lf 1071979318672736304) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129454063665) (lf 6567833613938326896676) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 792713258540826760) (lf 12080930868) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 33538661834773) (lf 12080382004) (lf 33538661834773) (lf 33538661834773)) (node (lf 1728663) (lf 6936642379230459625480) (lf 1728663) (lf 1728663)) (node (lf 1908953) (lf 1044926379995037734) (lf 1908953) (lf 1908953))) (node (node (lf 3959676955) (lf 1080943082923098128) (lf 3959676955) (lf 3959676955)) (node (lf 94902964506261946789871642) (lf 950340894362599432) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 876645) (lf 7231790286609372577804) (lf 876645) (lf 876645)) (node (lf 3547567) (lf 8560145031993947045938) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208417415) (lf 3326269) (lf 11208417415) (lf 11208417415)) (node (lf 32438747504683) (lf 954875276826345500) (lf 32438747504683) (lf 32438747504683)) (node (lf 99135164195684672269221896) (lf 1004407181514620964) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16846250155) (lf 6936723450620822208532) (lf 16846250155) (lf 16846250155))) (node (node (lf 1171471) (lf 3482023) (lf 1171471) (lf 1171471)) (node (lf 34637770711055) (lf 11543101484) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535523123217) (lf 1044938474622967868) (lf 44535523123217) (lf 44535523123217)) (node (lf 16846315699) (lf 8560136017098110894116) (lf 16846315699) (lf 16846315699))) (node (node (lf 46732801122323) (lf 786499) (lf 46732801122323) (lf 46732801122323)) (node (lf 12148170901) (lf 138550679928886) (lf 12148170901) (lf 12148170901)) (node (lf 14564368537) (lf 8560036922513145774088) (lf 14564368537) (lf 14564368537)) (node (lf 114852675792889672658288700) (lf 846770193803214890) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 999903581552459926) (lf 98966247473176) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 11658900734477227950124) (lf 1071972718918615048) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 1892515) (lf 8560036924712169029644) (lf 1892515) (lf 1892515)) (node (lf 3293461) (lf 9003056046445689634876) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1597573) (lf 3162407) (lf 1597573) (lf 1597573)) (node (lf 1400995) (lf 3087335452) (lf 1400995) (lf 1400995)) (node (lf 140200551833759) (lf 950340894765252622) (lf 140200551833759) (lf 140200551833759)) (node (lf 15638241445) (lf 846753701128798220) (lf 15638241445) (lf 15638241445))) (node (node (lf 110511187370117) (lf 3490127) (lf 110511187370117) (lf 110511187370117)) (node (lf 33538124898317) (lf 10603577374) (lf 33538124898317) (lf 33538124898317)) (node (lf 13758980235) (lf 1044957720237375526) (lf 13758980235) (lf 13758980235)) (node (lf 110620845065368920025317422) (lf 9445534687845413175316) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 927828394321764490) (lf 3539327) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 11216124826914660876304) (lf 1144014369366392878) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1728659) (lf 1098994320709419076) (lf 1728659) (lf 1728659)) (node (lf 16443416757) (lf 6936741474914936373286) (lf 16443416757) (lf 16443416757))) (node (node (lf 954862087250813074) (lf 711647908646338576) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 11437512784544503578662) (lf 116561923440716) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1728667) (lf 7231970428395444469768) (lf 1728667) (lf 1728667)) (node (lf 141304358887615) (lf 846773492338098224) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1409392645) (lf 3178801) (lf 1409392645) (lf 1409392645)) (node (lf 1026919682631049378) (lf 113254932529180) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 97926681115943859833552900) (lf 1071979316391034894) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577781927) (lf 9445777877827245113356) (lf 16577781927) (lf 16577781927))) (node (node (lf 11476787339) (lf 3408225) (lf 11476787339) (lf 11476787339)) (node (lf 103915460059301) (lf 9298086841542593069086) (lf 103915460059301) (lf 103915460059301)) (node (lf 990904631520952460) (lf 1071972721200316458) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8657969263) (lf 7010510435711887654948) (lf 8657969263) (lf 8657969263))) (node (node (lf 44531361882121) (lf 10940039198) (lf 44531361882121) (lf 44531361882121)) (node (lf 92487031319405306755432466) (lf 1135020364117164078) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 729111) (lf 6936606350433440595976) (lf 729111) (lf 729111)) (node (lf 16577781943) (lf 7231970444888118886438) (lf 16577781943) (lf 16577781943))) (node (node (lf 1677893641) (lf 116557896908816) (lf 1677893641) (lf 1677893641)) (node (lf 1499289) (lf 17046683744) (lf 1499289) (lf 1499289)) (node (lf 16980353237) (lf 8781695088973470040072) (lf 16980353237) (lf 16980353237)) (node (lf 17249050865) (lf 8781695110963702595632) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 7231862348606289805445) (lf 3424567) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 26940786663461) (lf 6442926108) (lf 26940786663461) (lf 26940786663461)) (node (lf 13490512007) (lf 1044951121959649300) (lf 13490512007) (lf 13490512007)) (node (lf 132506789388489) (lf 9445579720543152078862) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 112709673787531) (lf 3244397) (lf 112709673787531) (lf 112709673787531)) (node (lf 34637904994343) (lf 14227767336) (lf 34637904994343) (lf 34637904994343)) (node (lf 131405532684431) (lf 950362887414054962) (lf 131405532684431) (lf 131405532684431)) (node (lf 141303419363505) (lf 792723699739787300) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 96766755192968) (lf 13087719478) (lf 96766755192968) (lf 96766755192968)) (node (lf 64324987412501) (lf 7822338320538517733428) (lf 64324987412501) (lf 64324987412501)) (node (lf 2023623) (lf 6493992579054663139336) (lf 2023623) (lf 2023623)) (node (lf 8389615675) (lf 8781695105466144456742) (lf 8389615675) (lf 8389615675))) (node (node (lf 15944730714125) (lf 918817891967795224) (lf 15944730714125) (lf 15944730714125)) (node (lf 1548349) (lf 1004393985495842824) (lf 1548349) (lf 1548349)) (node (lf 843843) (lf 6272631652368769122316) (lf 843843) (lf 843843)) (node (lf 3326217) (lf 1153019369732309042) (lf 3326217) (lf 3326217)))) (node (node (node (lf 22541666164743) (lf 3195205) (lf 22541666164743) (lf 22541666164743)) (node (lf 90068884532267570048622626) (lf 113256140750876) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 110514274869385) (lf 1044957720103157796) (lf 110514274869385) (lf 110514274869385)) (node (lf 8389533797) (lf 9445480644649884631060) (lf 8389533797) (lf 8389533797))) (node (node (lf 43433863553039) (lf 3277173) (lf 43433863553039) (lf 43433863553039)) (node (lf 91277957943850287122169894) (lf 11543199788) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 53331750395977) (lf 1099000917242314812) (lf 53331750395977) (lf 53331750395977)) (node (lf 64329148440629) (lf 7231979450987862016036) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 46732801155093) (lf 16913031292) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702322573477) (lf 13825065018) (lf 134702322573477) (lf 134702322573477)) (node (lf 761931) (lf 6936741458422261956616) (lf 761931) (lf 761931)) (node (lf 139104664395965) (lf 855777393057972266) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 2080612377) (lf 112160387203096) (lf 2080612377) (lf 2080612377)) (node (lf 12685050028) (lf 950349690724188172) (lf 12685050028) (lf 12685050028)) (node (lf 1990851) (lf 6936741460621285212172) (lf 1990851) (lf 1990851)) (node (lf 3522841) (lf 882809985938522174) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1597575) (lf 3375401) (lf 1597575) (lf 1597575)) (node (lf 29139809902597) (lf 112155286634524) (lf 29139809902597) (lf 29139809902597)) (node (lf 17047216286) (lf 950352989393338382) (lf 17047216286) (lf 17047216286)) (node (lf 1099005867796758692) (lf 9445579719443640451084) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 900803497552822404) (lf 3375445) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 26941055082509) (lf 819741997492781086) (lf 26941055082509) (lf 26941055082509)) (node (lf 1679437) (lf 1099000915765919782) (lf 1679437) (lf 1679437)) (node (lf 132507192058063) (lf 9002857866071852417044) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 9346855575561) (lf 13087408144) (lf 9346855575561) (lf 9346855575561)) (node (lf 131953275011216) (lf 13690830894) (lf 131953275011216) (lf 131953275011216)) (node (lf 102762089264516544363790356) (lf 140751649374288) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9298262528114529304756) (lf 6567833615037838524454) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 3691192343) (lf 79171279978512) (lf 3691192343) (lf 3691192343)) (node (lf 12282388647) (lf 139651667968076) (lf 12282388647) (lf 12282388647)) (node (lf 9224371956932425629850) (lf 9002857859474782650376) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9445881521099733975230) (lf 9445579739234849751088) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 4630683653) (lf 3326257) (lf 4630683653) (lf 4630683653)) (node (lf 30239724216359) (lf 12080021532) (lf 30239724216359) (lf 30239724216359)) (node (lf 125908377215173) (lf 1153044109683851278) (lf 125908377215173) (lf 125908377215173)) (node (lf 62129454243881) (lf 6936714440123032567822) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1155085) (lf 3514795) (lf 1155085) (lf 1155085)) (node (lf 103915728511117) (lf 112155286683688) (lf 103915728511117) (lf 103915728511117)) (node (lf 120960037978252) (lf 1153044111562899498) (lf 120960037978252) (lf 120960037978252)) (node (lf 62129856913489) (lf 9445480653445977653284) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 3288473609) (lf 1597480) (lf 3288473609) (lf 3288473609)) (node (lf 133602945163411) (lf 1144052852273938478) (lf 133602945163411) (lf 133602945163411)) (node (lf 974871) (lf 6272532570977943535624) (lf 974871) (lf 974871)) (node (lf 17248985321) (lf 9002857875967457067046) (lf 17248985321) (lf 17248985321))) (node (node (lf 10268893321) (lf 139647641436176) (lf 10268893321) (lf 10268893321)) (node (lf 34638710399019) (lf 927853679867445324) (lf 34638710399019) (lf 34638710399019)) (node (lf 1040479) (lf 6051171644292049518604) (lf 1040479) (lf 1040479)) (node (lf 3195139) (lf 7010609522600271380530) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2617368583) (lf 3391803) (lf 2617368583) (lf 2617368583)) (node (lf 57727649128487) (lf 14227767324) (lf 57727649128487) (lf 57727649128487)) (node (lf 8486430125394151096454) (lf 1004393987374891044) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925227) (lf 6936714443421567451156) (lf 1925227) (lf 1925227))) (node (node (lf 112711552868493) (lf 3162479) (lf 112711552868493) (lf 112711552868493)) (node (lf 61027123601455) (lf 17046683688) (lf 61027123601455) (lf 61027123601455)) (node (lf 1071978770998018190) (lf 116010422763570) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 132507124957360) (lf 7010564478907416199204) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 10134659219) (lf 13423370312) (lf 10134659219) (lf 10134659219)) (node (lf 64324987297813) (lf 12214288438) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510288981) (lf 738665111048454152) (lf 6510288981) (lf 6510288981)) (node (lf 16980599027) (lf 6936768498711723900970) (lf 16980599027) (lf 16980599027))) (node (node (lf 33537050976269) (lf 10200875032) (lf 33537050976269) (lf 33537050976269)) (node (lf 33539064438813) (lf 950362884595482632) (lf 33539064438813) (lf 33539064438813)) (node (lf 1892581) (lf 738667310071709708) (lf 1892581) (lf 1892581)) (node (lf 3260685) (lf 882808886426894396) (lf 3260685) (lf 3260685)))) (node (node (node (lf 40134926082057) (lf 3342661) (lf 40134926082057) (lf 40134926082057)) (node (lf 128654404575394) (lf 1135023662652096540) (lf 128654404575394) (lf 128654404575394)) (node (lf 128107668906121) (lf 950352991003951142) (lf 128107668906121) (lf 128107668906121)) (node (lf 8389238829) (lf 6567833605142233874452) (lf 8389238829) (lf 8389238829))) (node (node (lf 81604190059559036492267526) (lf 3187075) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 26941189365777) (lf 116559775957036) (lf 26941189365777) (lf 26941189365777)) (node (lf 53331750395921) (lf 1004410481794383934) (lf 53331750395921) (lf 53331750395921)) (node (lf 13724904574675183108148) (lf 882795692287361060) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 83418980840614172431630340) (lf 1135039055815114819) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 16443220149) (lf 16912449594) (lf 16443220149) (lf 16443220149)) (node (lf 104576584825608356753915930) (lf 8560054936911655288840) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1153060609606779068) (lf 1071950177185169450) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 6509813777) (lf 131951596797976) (lf 6509813777) (lf 6509813777)) (node (lf 138551150149804) (lf 950357387305697292) (lf 138551150149804) (lf 138551150149804)) (node (lf 860261) (lf 9445498654650347634700) (lf 860261) (lf 860261)) (node (lf 3490077) (lf 9445777905315035807806) (lf 3490077) (lf 3490077)))))) (node (node (node (node (node (lf 155655) (lf 3522847) (lf 1153049056546455632) (lf 155655)) (node (lf 1335331) (lf 8855337958876459368472) (lf 1335331) (lf 1335331)) (node (lf 34638576082975) (lf 950367282910494732) (lf 34638576082975) (lf 34638576082975)) (node (lf 827461) (lf 8781442889593360089100) (lf 827461) (lf 827461))) (node (node (lf 79791760605869320014209030) (lf 3293515) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 26941055131685) (lf 819741997224230942) (lf 26941055131685) (lf 26941055131685)) (node (lf 1044953874296258696) (lf 950362886608748582) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1957999) (lf 8560081965106489327636) (lf 1957999) (lf 1957999))) (node (node (lf 113809185431687) (lf 3539325) (lf 113809185431687) (lf 113809185431687)) (node (lf 26941055115281) (lf 7527172396562072010796) (lf 26941055115281) (lf 26941055115281)) (node (lf 62128917192721) (lf 1071979319612260414) (lf 62128917192721) (lf 62128917192721)) (node (lf 16443662517) (lf 8781695104366632828964) (lf 16443662517) (lf 16443662517))) (node (node (lf 117110136283283) (lf 9371630615761105649680) (lf 117110136283283) (lf 117110136283283)) (node (lf 134702859460773) (lf 113263120072776) (lf 134702859460773) (lf 134702859460773)) (node (lf 1810587) (lf 8560081958509419560968) (lf 1810587) (lf 1810587)) (node (lf 115457138711704186634747998) (lf 7231925414389403238448) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 1597587) (lf 3244331) (lf 1597587) (lf 1597587)) (node (lf 88255274414891845003001860) (lf 810742494416699420) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1614019) (lf 1004406080526581774) (lf 1614019) (lf 1614019)) (node (lf 16040927463) (lf 9002893890470824935436) (lf 16040927463) (lf 16040927463))) (node (node (lf 2885787659) (lf 3359067) (lf 2885787659) (lf 2885787659)) (node (lf 33538124849165) (lf 112160789856286) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535388872717) (lf 950362886877184042) (lf 44535388872717) (lf 44535388872717)) (node (lf 1144046262788374758) (lf 1153002877057892372) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 26939175854089) (lf 10939072540) (lf 26939175854089) (lf 26939175854089)) (node (lf 32439150206995) (lf 16912449582) (lf 32439150206995) (lf 32439150206995)) (node (lf 9003002018649834406084) (lf 1153052360651571310) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2089207) (lf 9445525690541763067942) (lf 2089207) (lf 2089207))) (node (node (lf 12282175639) (lf 98965710602256) (lf 12282175639) (lf 12282175639)) (node (lf 12282290327) (lf 139651802185806) (lf 12282290327) (lf 12282290327)) (node (lf 6510321693) (lf 8781505937789120135176) (lf 6510321693) (lf 6510321693)) (node (lf 70927023841393) (lf 882802289357127728) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 13221568645) (lf 3326259) (lf 13221568645) (lf 13221568645)) (node (lf 88859811120682653817520134) (lf 1144013269854748700) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8412634141899923931268) (lf 950357387842568212) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108807456308923179341512744) (lf 6936741461720796839950) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 80999653353768227677749252) (lf 3342691) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 846773498580123788) (lf 12214255656) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 100949364644900102929465414) (lf 116010288545840) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8657969233) (lf 8560054952304818077732) (lf 8657969233) (lf 8657969233))) (node (node (lf 97316511015053) (lf 548910) (lf 97316511015053) (lf 97316511015053)) (node (lf 1089971177395601554) (lf 112162266251316) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1777815) (lf 639585919246123016) (lf 1777815) (lf 1777815)) (node (lf 17248887001) (lf 9002866883166711824422) (lf 17248887001) (lf 17248887001))) (node (node (lf 1269787) (lf 8855355968876922372112) (lf 1269787) (lf 1269787)) (node (lf 67624059232299) (lf 1135039055815114848) (lf 67624059232299) (lf 67624059232299)) (node (lf 8657838161) (lf 6051198665889813790732) (lf 8657838161) (lf 8657838161)) (node (lf 3318163) (lf 9445579740334361378866) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10134610055) (lf 3244349) (lf 10134610055) (lf 10134610055)) (node (lf 57727649128457) (lf 918844280247222300) (lf 57727649128457) (lf 57727649128457)) (node (lf 57729796874249) (lf 950362886474530852) (lf 57729796874249) (lf 57729796874249)) (node (lf 16846282987) (lf 9445471637450629873684) (lf 16846282987) (lf 16846282987))) (node (node (lf 918828891648401546) (lf 3375473) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 34637770743823) (lf 954875276826345512) (lf 34637770743823) (lf 34637770743823)) (node (lf 44535523155985) (lf 1004407183125233724) (lf 44535523155985) (lf 44535523155985)) (node (lf 7852679219) (lf 7010609514903689986084) (lf 7852679219) (lf 7852679219))) (node (node (lf 7748434236364146507923) (lf 14228676692) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11363716799950764670996) (lf 116560447045686) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 5973286937) (lf 6567788562548890320904) (lf 5973286937) (lf 5973286937)) (node (lf 8658067573) (lf 9445534699940041080874) (lf 8658067573) (lf 8658067573))) (node (node (lf 105014032031887) (lf 94568200896536) (lf 105014032031887) (lf 105014032031887)) (node (lf 68723570810909) (lf 122604673957896) (lf 68723570810909) (lf 68723570810909)) (node (lf 1925351) (lf 6936723446222775697420) (lf 1925351) (lf 1925351)) (node (lf 3178773) (lf 1071960072789819452) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1138821) (lf 3260709) (lf 1138821) (lf 1138821)) (node (lf 417827) (lf 86864505847836) (lf 417827) (lf 417827)) (node (lf 69823216672815) (lf 1098994316951322636) (lf 69823216672815) (lf 69823216672815)) (node (lf 6778560549) (lf 9445534683447366664204) (lf 6778560549) (lf 6778560549))) (node (node (lf 110511187370119) (lf 3408207) (lf 110511187370119) (lf 110511187370119)) (node (lf 33538124898341) (lf 94568603549726) (lf 33538124898341) (lf 33538124898341)) (node (lf 99740291179273090748661770) (lf 950367284655325222) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129856700463) (lf 6936777493816350752788) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 711647915559436422) (lf 3441023) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 11215841098488869093392) (lf 12080021550) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1745107) (lf 116011630723140) (lf 1745107) (lf 1745107)) (node (lf 16980549813) (lf 9445831934216913190948) (lf 16980549813) (lf 16980549813))) (node (node (lf 117110136283269) (lf 918813493921284112) (lf 117110136283269) (lf 117110136283269)) (node (lf 1499191) (lf 138551887888456) (lf 1499191) (lf 1499191)) (node (lf 1826971) (lf 8560090965708674318344) (lf 1826971) (lf 1826971)) (node (lf 115457101795695841518534718) (lf 9445534703238575964208) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1409359877) (lf 3359023) (lf 1409359877) (lf 1409359877)) (node (lf 125905692565637) (lf 1080958476085461020) (lf 125905692565637) (lf 125905692565637)) (node (lf 46734412161093) (lf 122605076611086) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577847527) (lf 1152998479011381260) (lf 16577847527) (lf 16577847527))) (node (node (lf 10403029131) (lf 3539291) (lf 10403029131) (lf 10403029131)) (node (lf 97318390292645) (lf 131951999451166) (lf 97318390292645) (lf 97318390292645)) (node (lf 112713566560397) (lf 950367284923760682) (lf 112713566560397) (lf 112713566560397)) (node (lf 1144045712696983758) (lf 6494001601647080685604) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 44533509398543) (lf 548892) (lf 44533509398543) (lf 44533509398543)) (node (lf 92484965266054652776169490) (lf 112156629106734) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 9003002017000365523092) (lf 5239505895649074839560) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577880247) (lf 8560090982201348735014) (lf 16577880247) (lf 16577880247))) (node (node (lf 12282224791) (lf 109960827043856) (lf 12282224791) (lf 12282224791)) (node (lf 9076653868811560468630) (lf 139652204838996) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241755165) (lf 1071931485487497224) (lf 6241755165) (lf 6241755165)) (node (lf 17249067261) (lf 1071953475720052784) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 11074183301) (lf 3522869) (lf 11074183301) (lf 11074183301)) (node (lf 126455045701766) (lf 475164) (lf 126455045701766) (lf 126455045701766)) (node (lf 5302198343) (lf 1004407180440879124) (lf 5302198343) (lf 5302198343)) (node (lf 132506789404873) (lf 846754800640425998) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 81000834017453136196747268) (lf 3342697) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 34637904994347) (lf 13422362664) (lf 34637904994347) (lf 34637904994347)) (node (lf 100949364644899552838074382) (lf 1098994319367241776) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 111225898279995991730552880) (lf 6936768495413189017636) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 79724123619464) (lf 13087703092) (lf 79724123619464) (lf 79724123619464)) (node (lf 64325524299827) (lf 131953475846196) (lf 64325524299827) (lf 64325524299827)) (node (lf 1827015) (lf 666607517010395144) (lf 1827015) (lf 1827015)) (node (lf 1153056760913527000) (lf 1071947978161913894) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 10671579283) (lf 1134986279256850448) (lf 10671579283) (lf 10671579283)) (node (lf 94905178124558541550665770) (lf 950349690455752712) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 942181) (lf 8559955859918876213260) (lf 942181) (lf 942181)) (node (lf 3211529) (lf 9002866889763781591090) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13356032135) (lf 3350935) (lf 13356032135) (lf 13356032135)) (node (lf 32438747488267) (lf 1080976068271767580) (lf 32438747488267) (lf 32438747488267)) (node (lf 99135754527523827993837576) (lf 950367284521107492) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15772246187) (lf 7010510426915794632724) (lf 15772246187) (lf 15772246187))) (node (node (lf 25839664226315) (lf 3506545) (lf 25839664226315) (lf 25839664226315)) (node (lf 61027123585063) (lf 98967589650476) (lf 61027123585063) (lf 61027123585063)) (node (lf 62128917192783) (lf 1044951124644003900) (lf 62128917192783) (lf 62128917192783)) (node (lf 9224480056519836713138) (lf 8781496945983028166692) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 29139004497941) (lf 1597536) (lf 29139004497941) (lf 29139004497941)) (node (lf 16443154611) (lf 139650191573046) (lf 16443154611) (lf 16443154611)) (node (lf 1777865) (lf 8781397851398063046664) (lf 1777865) (lf 1777865)) (node (lf 139105067245757) (lf 8560136020396645777450) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 999903581552459918) (lf 100065759117336) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 95509714816837451367415836) (lf 1098994316682887176) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1990891) (lf 8781397853597086302220) (lf 1990891) (lf 1990891)) (node (lf 3408153) (lf 9445777904215524180028) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1138823) (lf 3211559) (lf 1138823) (lf 1138823)) (node (lf 1466531) (lf 100059182333980) (lf 1466531) (lf 1466531)) (node (lf 12819284126) (lf 950349690858405902) (lf 12819284126) (lf 12819284126)) (node (lf 16443547845) (lf 8560136003903971360780) (lf 16443547845) (lf 16443547845))) (node (node (lf 110511187435657) (lf 3211601) (lf 110511187435657) (lf 110511187435657)) (node (lf 4094009387) (lf 954849988058660894) (lf 4094009387) (lf 4094009387)) (node (lf 15772278987) (lf 1071972720931880998) (lf 15772278987) (lf 15772278987)) (node (lf 140203907735787) (lf 7231970434992514236436) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 927828394321764486) (lf 1335363) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 132503030833297) (lf 475182) (lf 132503030833297) (lf 132503030833297)) (node (lf 1744981) (lf 1153037516237963332) (lf 1744981) (lf 1744981)) (node (lf 139104664461525) (lf 7010528451209908797478) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 7822230218758660702340) (lf 86871082516496) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11437512784544503578646) (lf 13690994764) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 2056395) (lf 846751502105542664) (lf 2056395) (lf 2056395)) (node (lf 140204578824383) (lf 8560136023695180660784) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 2483134469) (lf 3211569) (lf 2483134469) (lf 2483134469)) (node (lf 1026915284114751620) (lf 6442827804) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 117111747322053) (lf 1098994317085540366) (lf 117111747322053) (lf 117111747322053)) (node (lf 15503777959) (lf 9445804899425009385484) (lf 15503777959) (lf 15503777959))) (node (node (lf 11476885643) (lf 3440993) (lf 11476885643) (lf 11476885643)) (node (lf 95119232770189) (lf 11543085096) (lf 95119232770189) (lf 95119232770189)) (node (lf 112713499443340) (lf 1071979318270083114) (lf 112713499443340) (lf 112713499443340)) (node (lf 7584211025) (lf 747687703466000420) (lf 7584211025) (lf 7584211025))) (node (node (lf 3288473613) (lf 13087522846) (lf 3288473613) (lf 3288473613)) (node (lf 100617462112403) (lf 116554675683374) (lf 100617462112403) (lf 100617462112403)) (node (lf 680007) (lf 7231754255613330292744) (lf 680007) (lf 680007)) (node (lf 2023669) (lf 846767994779959334) (lf 2023669) (lf 2023669))) (node (node (lf 10330573011789929414664) (lf 9664462864) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1482905) (lf 138554572243056) (lf 1482905) (lf 1482905)) (node (lf 16980353229) (lf 9445777875628221857800) (lf 16980353229) (lf 16980353229)) (node (lf 141304291885296) (lf 9003056039848619868208) (lf 141304291885296) (lf 141304291885296)))) (node (node (node (lf 1105927) (lf 3473719) (lf 1105927) (lf 1105927)) (node (lf 22542605918217) (lf 13422362652) (lf 22542605918217) (lf 22542605918217)) (node (lf 15503843527) (lf 1071972719723921428) (lf 15503843527) (lf 15503843527)) (node (lf 15638241481) (lf 882783597659455502) (lf 15638241481) (lf 15638241481))) (node (node (lf 112711552835723) (lf 3260781) (lf 112711552835723) (lf 112711552835723)) (node (lf 26941189316623) (lf 786472) (lf 26941189316623) (lf 26941189316623)) (node (lf 1071978770998051014) (lf 846774592856358962) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 141303419314353) (lf 8560081973902582349860) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 96766755176584) (lf 1335354) (lf 96766755176584) (lf 96766755176584)) (node (lf 33538661720085) (lf 9298113875234985246772) (lf 33538661720085) (lf 33538661720085)) (node (lf 1630359) (lf 6567779555349635563528) (lf 1630359) (lf 1630359)) (node (lf 8523833403) (lf 9445777892120896274470) (lf 8523833403) (lf 8523833403))) (node (node (lf 1946329101) (lf 83569326391320) (lf 1946329101) (lf 1946329101)) (node (lf 33539064504365) (lf 950352988990685192) (lf 33539064504365) (lf 33539064504365)) (node (lf 942187) (lf 6493992581253686394892) (lf 942187) (lf 942187)) (node (lf 3178765) (lf 9445831941913494585394) (lf 3178765) (lf 3178765)))) (node (node (node (lf 22541666230281) (lf 3227973) (lf 22541666230281) (lf 22541666230281)) (node (lf 90068884478223274941366282) (lf 1080977167783411740) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128106595147913) (lf 1071972720797663268) (lf 128106595147913) (lf 128106595147913)) (node (lf 8389533773) (lf 6494019607249497178132) (lf 8389533773) (lf 8389533773))) (node (node (lf 43433863536651) (lf 3309941) (lf 43433863536651) (lf 43433863536651)) (node (lf 91277957943850287122137102) (lf 109962706092076) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 62127843418185) (lf 1153024867290472508) (lf 62127843418185) (lf 62127843418185)) (node (lf 68727329300565) (lf 8560145024297365651492) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 46731190509573) (lf 17046986878) (lf 46731190509573) (lf 46731190509573)) (node (lf 134702322573461) (lf 14227767354) (lf 134702322573461) (lf 134702322573461)) (node (lf 1007691) (lf 7010528434717234380808) (lf 1007691) (lf 1007691)) (node (lf 1153060609606975708) (lf 882798990822244394) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 2080612369) (lf 113259898847256) (lf 2080612369) (lf 2080612369)) (node (lf 16912982196) (lf 1004392886252634124) (lf 16912982196) (lf 16912982196)) (node (lf 1990819) (lf 7010528436916257636364) (lf 1990819) (lf 1990819)) (node (lf 3375389) (lf 8560172060188781084734) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1204363) (lf 3506473) (lf 1204363) (lf 1204363)) (node (lf 55528894308389) (lf 6442778652) (lf 55528894308389) (lf 55528894308389)) (node (lf 139650796011678) (lf 1004396184921784334) (lf 139650796011678) (lf 139650796011678)) (node (lf 1892455) (lf 855760900383555596) (lf 1892455) (lf 1892455))) (node (node (lf 900803498022609030) (lf 3391829) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 3288703013) (lf 100066161770526) (lf 3288703013) (lf 3288703013)) (node (lf 5167996997) (lf 1153037514224697382) (lf 5167996997) (lf 5167996997)) (node (lf 140203907735759) (lf 9445579723841686962196) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1140973581) (lf 10200834072) (lf 1140973581) (lf 1140973581)) (node (lf 16107577488) (lf 13825065006) (lf 16107577488) (lf 16107577488)) (node (lf 102762974726248130400632852) (lf 140752454680656) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8523800679) (lf 6936768496512700645414) (lf 8523800679) (lf 8523800679))) (node (node (lf 3691241495) (lf 1134986279256391696) (lf 3691241495) (lf 3691241495)) (node (lf 12282388631) (lf 116562057658446) (lf 12282388631) (lf 12282388631)) (node (lf 1810525) (lf 9445579717244617195528) (lf 1810525) (lf 1810525)) (node (lf 9445881521099197104318) (lf 855780691592855600) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 4630814725) (lf 3162419) (lf 4630814725) (lf 4630814725)) (node (lf 30239724199943) (lf 918833285130780700) (lf 30239724199943) (lf 30239724199943)) (node (lf 117111478853765) (lf 950349691261059092) (lf 117111478853765) (lf 117111478853765)) (node (lf 57731273269289) (lf 8560027918612425900046) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 24740957921293) (lf 3539297) (lf 24740957921293) (lf 24740957921293)) (node (lf 103915460010125) (lf 6442827816) (lf 103915460010125) (lf 103915460010125)) (node (lf 1695823) (lf 950362887279837232) (lf 1695823) (lf 1695823)) (node (lf 62129856913457) (lf 6494019616045590200356) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 5435957257) (lf 10939531304) (lf 5435957257) (lf 5435957257)) (node (lf 819754100241744018) (lf 100067638165556) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1777875) (lf 6493893499862860808200) (lf 1777875) (lf 1777875)) (node (lf 2105589) (lf 9445579733737291612198) (lf 2105589) (lf 2105589))) (node (node (lf 10268876937) (lf 7527172381168909221904) (lf 10268876937) (lf 10268876937)) (node (lf 33539064487979) (lf 8855365009061525962828) (lf 33539064487979) (lf 33539064487979)) (node (lf 778271) (lf 6493893502061884063756) (lf 778271) (lf 778271)) (node (lf 3227907) (lf 846774591849726002) (lf 3227907) (lf 3227907)))) (node (node (node (lf 9597689991) (lf 3440955) (lf 9597689991) (lf 9597689991)) (node (lf 57727112241161) (lf 786460) (lf 57727112241161) (lf 57727112241161)) (node (lf 1646665) (lf 950352990869733412) (lf 1646665) (lf 1646665)) (node (lf 909419) (lf 7010501419716539875348) (lf 909419) (lf 909419))) (node (node (lf 112711552835717) (lf 3211631) (lf 112711552835717) (lf 112711552835717)) (node (lf 61026184060943) (lf 918844280247222312) (lf 61026184060943) (lf 61026184060943)) (node (lf 8781650092016033906830) (lf 1044951123972915250) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140753663541424) (lf 801730898994544676) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 10403094675) (lf 13691543628) (lf 10403094675) (lf 10403094675)) (node (lf 11363464594523139899412) (lf 1144014369366425654) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 5973385289) (lf 8560027915313891016712) (lf 5973385289) (lf 5973385289)) (node (lf 16980599019) (lf 7010555475006696325162) (lf 16980599019) (lf 16980599019))) (node (node (lf 85837127663780156267462668) (lf 918817891967893528) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 68723570860077) (lf 1004406080123928584) (lf 68723570860077) (lf 68723570860077)) (node (lf 1925349) (lf 8560027917512914272268) (lf 1925349) (lf 1925349)) (node (lf 3293453) (lf 8560172059089269456956) (lf 3293453) (lf 3293453)))) (node (node (node (lf 79790579942186610048679940) (lf 3375433) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1053936882281627786) (lf 138546787385372) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1044953874296258756) (lf 1004396186532397094) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 13429788193594113032236) (lf 6936768486617095995412) (lf 13429788193594113032236) (lf 13429788193594113032236))) (node (node (lf 81605370723237347941498886) (lf 3219847) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 62125695688749) (lf 11543511084) (lf 62125695688749) (lf 62125695688749)) (node (lf 62127843418129) (lf 104459175329854) (lf 62127843418129) (lf 62127843418129)) (node (lf 112434676543674628493180980) (lf 8560172045895129923620) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 83418980840616371454885892) (lf 1135039060579942512) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12148056213) (lf 17046683706) (lf 12148056213) (lf 12148056213)) (node (lf 1827037) (lf 8781415865796572561416) (lf 1827037) (lf 1827037)) (node (lf 1139548161054572732) (lf 1153014971685797930) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1946361873) (lf 138548666662936) (lf 1946361873) (lf 1946361873)) (node (lf 1564735) (lf 950362884863918092) (lf 1564735) (lf 1564735)) (node (lf 7852597349) (lf 6567833600744187363340) (lf 7852597349) (lf 7852597349)) (node (lf 3522845) (lf 9445831948510564352062) (lf 3522845) (lf 3522845)))))))
set_option maxRecDepth 524288 in
private def p35410 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8d23efc619046208443ef82c700962ae61c082388fbf35ec33082310fbe1f1c1068387057e41e469c8dab014e12ac3038a0b9b4e09da3e3cd7b0462361481f82d10f8e01a46a347c79af608c46c28211207e0b4c12786331b5d08be55c8285045e1f1c6d8422f869208441178239009e353c0258d390056004455c828520f236ac21190670462182c1aa835b1b1a365c19f82b520da35ec83a80a7095609dc8219040845f2ae4142906720de08445058d7b045e34e415f8d97077e42046c6422f95720a145058d7b0462361430a8dad0d8a18646d89075045e17ec2ee834920f236ac2119067042200e405384ab0d02234446a87bb0f82208c43b8277086a40fc28b8519049e353c83ec01903312ae61a482311b0a0844119804b20fa2ae2840c349077a368c1cd8341067e1ba40b08db106b6353a46dc4d50ab51f263e488daa0ff23f440a5067841a35ec1a48a0b04220a14833823294171f1c55c8a0b1b6141be1a482311b0a084483782850466012c83ec2a51a7141ee3a18daca0df0d2483c8dab084608443e38db10c0a41d455c8a0b1af641bc11c802b0096013c69c8d4f014e12ac820904304f141be3e38db11572282c6bd90750c0a0d2483c8dab0462361410885e10c2a36b4362907b1a720afc6cb834f06b61dac6c68d4f203a404c468906d0f76208c837507b814e12ac6d38278a0f30844029861b047141de3028423007212ac21a86f90d052ae63e38db1069208c46c28211209a08d41198dab0bba1854006804b009e36b469c84b71a9e12ac1aa8ab91b1a0e7412950758f8e36c41a482110cba19846bd8a0b0466003c13f4a0b869208c46c28211056a0adc6cb8d39069e0d6c6c68d4f009e08e42f086150c36404c6d68dab096e0e741cd84ab1ad6282c6d147c7869208c41088619046a08e4008802b0096014c0278d391b5612dc6a787df0f8e19846bd82b51b2e0d341fd8d8c9417097416a8abc8fbf361436286c91b5a1cf46d947c78c0e12ac21183490462084434088d511b21f043e388770fbe10d40bc8175019e029c6bd82b51b2e0d346c686e906861d0c39f83b50dc6282a839c8d10d0120663e08818918f176c3e488c6a0e310a403584d50c621172837c2850fcd41b66bd8d85207e0b3c1d58da2a0d7205447e8834a0d3007c1a25067809634e411882a51b091f9e330827484631f9c118482591fe209225ec21120ca08dc2ee85df09794196006800f049e179c13f506382b60cba830c1dd014e0a541f5827310cb410c432505fa0861f5a82ec42700a6186c223504f884e014c30d84488fdb1f1c3f6504391fa208a420c81711fe2102003c20f000e015c199838f04a112f6127801704fd12de25e8583096d1f9e10882b905760abc6cb8d391af6413c8218dab0c361f9c11c505b892a12e23f3d0431b56186c15c8d97057634e41578d7b209e1984142834906fe353c3f3836b1b194166067905791b2415645887de8fcf00d40ee8427014e08341df815b04f2208c3dd87d70fce033c0bf849d0a2e112a821c2bb1a720abc6bd80a70cc2083415c8d97050a181c2558039208641546c683bf04f2208c3dd87d711a2033c34181dd0ed6353c1c58db0a0ab00e4211837306ea353c6d881dd0a32033c21a90538fb6414647c8876a0870aec69c80390956181c21182b91b2e0abc6bd904f014e19841068285042208e42f086191b621dac34188d111aa1eec3e0882310ee09e421a83bf0a3236348218d4ea09f029c330820d050a0844008802b00a608ac0278dab1a9e108c30384ab03ba033c3eb87db0f761f04411887704f210d41df85191b1a36c41fdc6e9068908c6108904d1b56413c007802b0096013c69c8d4f046208d41a4836b07020de46c68db11b2e083c0ad86e70a3207740bf87e70f7620fc19a83bf04f635ea118c04f1a9e012c69c802b001e108c10885df0bf618641188db10956146421a88770f821f6c46a827f1af619840538299019e1a0c0ee876507f6365a827d04d1b560844119823706920dfc1b5838106f2177c2fd8d4f1b1a36c46cb815b0a32083c373876b0dfe23c43dd883f066a0efc13e8d7aa09b0844029861b046d412e46a904991f22032823c609007608a2822c66f01720a02821c16106892ae66b5825d157141063eb8873019e05e421a48c38f82230c2ed4e638cd609fa6d3c6811aff208c47e88d0822f083402e82e30489045608a8017022d35de6ae8d9706ae353a6a4cd491cc60d6c7764d4986b20d7474d4d4380b6188c1224d3d9a8634f46a482e71afd34f617982e91a79350e6bb8d4305d6369a81fcd6b1b0a0b346bd503d84ba09546af50238b82408a81dc0b10566038281cc47908e6156a602c66b0d51300e6018c050ab540de3cc86aaa06b19b413f50338b86107c636502ba0561a92818d01903e640be0e880288913114c22a8252890712242a18482a05b109c2928617089540ae33486670b3940a645a864b9206227a324c64b0b961922813c8a111f61fea44ac48d09591f2e3e58894a04b1704228849109b1408e22884dca043124425946ad8cd60a0a355c6ad0bce1aaa80fc805117a244a44bc1cb07b20f42285c4630862142c43a88ff112d4076330867ea03718843328694a03306a40e781f2a02f36bc35c8d84a02b02bc059859ca02705841a1501184120892807c04901c5) (ReplayFast.packedGroup 6 0x365c6d8803b0536088440688f911aa42646bd902d077a368c1178d5d0c1a361414d876b203a405c364908d1b6542661178d5d041236146cb829b0076088440688f911aa183484c866b0ed6405a84cc22f1aba08246c28d97053600ec110880d11f21f6c84c8d3903ba42146a380b505960a0284cc0b10505405e6d79017212f197c33f5085814a0484063497b9046205410b822f1aba08241c7897b0482174c312800500ba36bc6a3908504ee35ec847c66b016a0a0a842c217045e3574142829d050e34e46bd9077816209ea505c21714160cfa816c823102a09d413985d3000a0912505cd85042e08bc6ae8209003e0044013816302c2353c01d8a0b068217842f786e50dd61ba46d8860d06ba089c406880f11f2238c46a88f5205a41dc6cb90850dfe422e3b283f6a10b08bc6ae860d17ca2f9c28b85191b5611242259039093a36b43628680a0ef08bc6ae835d0c1a1dac8428682a05b08bc6ae8285050e0a046bd4a0b803e085c32e8661050635ea4bdc22f1aba08241c7839d1ad609541214251901208bc6ae80370412282c1288d6b11a221cc404822f1aba00dc5f28be706921984304901104b236b44bd8db106a60d7483b8d8d1a9e36ac213861300a21cec3a48db30ece1a0c24e844720720e7c586c1bb077125ee6b5822f1aba202401b86092022096483d48cb8ad2156a128c809045e357401b8be517ce084c4658dad0c5a25ec6c68b0d06921d0c6d8835d1a9e0e74128901300da01bc375874d0ab52d6e81c865a961b08bc6ae820914171824114497b919636b4404822f1aba00dc1048a0b045218344bd4a0b919636b41178d5d06a625ee3a18db09197084c46888090fae029c1178d5d006e082430190110452098c6c2897b0d661ac46d78633063e093408d839d0196363424e84ab119636aa4bdc6610692084c1178d5d17ca2f9c340867f141612746d588cb1b1a0e741dc857312f636c41ae87671a9e36cc80981bb0e7217a42ad897f80de09424bdc39d04261ba439b83430032058c12888f18c6e156a465c22f1aba0d441a98d4f1b6220fe028902c8feb23e446547d991fe1f623f4c76b0d051f7e4138819022d0c3e09b830e8f731ee400547cd82420c3a3dec7bd00151f1e35f86448f8723e446a42318096084411847c18846182c28c843484630de411d422f845e08c46c282a5054634e46cb870186f241b2117c7df1b621f1c6cb87010056012c029804f1a7236ac6a7876b045d1eee47e883e845f077411782311b0a0fc428c886710d21f043e187e90fba05fc00490868f031f343fa47018f8e365c3ef8db1045e08c46c282110f02353c302876b0e0236cc3bc86c912f60dac6c6820f0dce056c47887bb107e0cd41df8d7b161a08dc15b8d3903ba00d41f88aeb10da1f244bf4b0d8c2a08b43718b0c92f7084411c8b5b0c2a1b8a380c7df1b621f1c6cb876b0c0a1e046a7822f04623614108897b0bae1b9c6c6836b20f208e46d586150a3236b4362867f11aa1f04479870092f71f7c6d887c71b2e1dac30287811a9e08bc1188d85042225ec6c6836b20f208cc11c8dab0c2a146401e906f1b5a1bfc25586c511e634e43e082b711aa40746bd497b92f61f7c6d887c71b2e1dac30287811a9e08bc1188d85041e0c8c0ad88f10f7620fc19a833307760e3c6d1908b0c2a186c6d68dab0d8a108c84a8daf211b1e5420c508b8f8e365c11787811a9e056c107832311e21eec41f8335077e35ec3ef8db10ed618141088237056e34e40ee803515d6145c28c8dab084e112c2db877f2103165c25c4aeb8dfe05fc47bc7ed11ed25fe3c08d4f0fbe36c428b85191b56109c4bf48f18fbe36c43e38d970ed618143c08d4f045e234447886ff0a2e14646d584270c3625fe225849d210125f642188f9104d25ee3c08d4f0f8e365c3ef8db1045e08c46c286050ed642343a48dad0d8a422c4be8b0d12f62bac4bf836b045a09746c68d6b0dce056c84a8daf211e20fc3dd88d111e21a14842c6ff093a4212847c633045e08448478332a12b197c31090938cfe42462ed88d111fa2302846c7810fbe36c43e38d970ed6353c117908b06d636340ad908ca11f0e3c126508d8dce083c3b5860507661ecc37d88f10f7620fc19a83bb0832368a845cd4f0fbe36c41178be520f236ac28c8b570e9614b23c0c7c71b2e1f7c6d8822f046208441bf82390c2a36b43b587810dc61ed45a8478184623614362908a8ef31de42c28780a1170dfc1178b4ea113076c1f55087826e031a842c5170a32112c6d55083884e112a840c4270fbe36c43e38d970ed618141188d8504222f9434186850cba1ac436290171b5a189c2fc87250dde1d8435350758c4e196a837c423086a1bfc820c87915e3238c47a4a3fa082234a3e3c3790fbe36c411782311b0a41e46d5860b147e18546d686c520da34e425b84ab15e20ad46bd87c7141541b6108804b057e08ca505c661041a029c2558a0a947f1f7c6d890791b56182c2118211046a08e415a82bf0056013c6bd87c71a72353c10680a70cc212ac28c8277086a208c47e88728fbf084430c87df147e365c1c382b50469419e034824ea08323fc41b4ab98496093400b85e7050528fe3ef8da7056e18641088ab91a7208bc029822b009e36ac25b8d4f0956077451f4da78c3208446d347df8c3208443ef8da78702)) (q (ReplayFast.packedGroup 6 0x20c287dc20113cd0636287818c830f063c0c38028a1f312442ce50f787b61db287ac091011600a2879c3d110a7214c878c90310b943be286842f0a35429e3a990a690a3242c42850ed8e5a1cc42fc452b8ada14aa875c911112723b444950e98e3616d43bd50e7864a225a0c6c18d0a5543962b185010b91438e0849024a1c318b432d50df8ca617e486ec75f0eed436e30a8234a1b3073c01450d78b6a14aa403c871100d43562ef865aa1a7166c3bd50d186b23b92867c39710ab23ec42a50cd916e1fc647d87f0a1971ca439285f891e723e447950c98d3e135a863c7630ec217e2862c5130ec21bba861c2eb1f31430608484d8a17f143c2d9852aa17b143c2954527886e149a85dc50f0a4d22ee45e88baa173058419f50b7835a028622a855a813f027c00680a0a133194c84c50b5864a3f1a383c7070e2617e2859c7b30e4e170c381870b0eb61e6c858c6970d3617e2857c1d1020207aa42cc87110b142b645990ab92162422854c5b70ef9429e2de872108221e22852c451090d24064818900920b2414850851e914322843b688fb1209227e44f90a392062202850c8fb1141427e481890c8fdf227c48187eea13b189c3cd50998e4e170c32685f90ec61a5c3cd50978e061c2c2fc4805917a20123fcc9030ff142560e881ec844b00fc112508f8b6610dc2944e638162398a846c66b0d4d25fe399879c8bff17fc3224637842618dc4bf46e5842642341d4855b0c6e1b92846c213049a23c639488f0a11717cc2f38063049d1fce45e87f2a0f702c407050778f7620223c2c34921151aee3c286bb0d2540560a380e081d702dc2ce40e781ce003c0754d6b8ade156a5f3c16103210dde10b837691eb199417580ab04ed21ee316906690d3019c2ad486791c621a2411c20313a50dde0b0837707f5205605582e304ed203610b83ab04991b96037824e8beb02d413f444b80a206621f7c423095610d2128c21706de1ba41a14243916221ea0e9d07f1011009e12c8d6a8013074c10b822f1aba0824004802704860d0419f85e10bea1b94374801102c236c46a7860d00760d74114880d101e23e447188d511ea09446cb83f507ee0ac43b28d7b0dfe198428b85190d0642646d54251845e3574004821704860d043748db1067e05846a7835d004e4052121c0270012074c1178d5d04120e6c1ce8da31ad6090c1fa82bd056234e46bd82e10cc2029c128904304ed090e1ce8d6b0736368c1c780270012085c1178d5d1b2e0fbc6d883fb003e05846a78d77007641ec1178d5d0412180c31182590452090c47e880887df365c1cd8da3004e00240e9822f1aba0d6451e8d97045e35741ac8b4115de0ef46bd82b303b634e2140c0490321090e1178d5d04122054411824302fe0bbc6bd86ad1b5d009e0048285004e0fd46cb4027845e0aa46ae4009845e35741b48d97055208bc6ae836f1b6218341b68d4f00760da46cb834903a6085c1048229101223f440a8823212a00240138347071e0e6c1ce8da31ad605fc6bd8249856641da0bfc2e1077a09d413985d3000a0922013c22f1aba08243068349007608a440788e30fd6085c0ac8165066e009c0ec817e804f009c008801f17ca2f9c28b85191b560a046bd81d907dd0a061598281208a177c336844b096216721f7c5191b5608bc6ae82090c1a00ec114880d11f2219c46a90970c2636b43b5901d07de423c36083bd1b5e36cc8468da2a12f14646d58517004e00441178d5d0c1a112c24e876b0a4719843414009a12a08bc6ae820906de36c4306834906da353c01d8229101e238c3f5880d11f223541b48d97042e2f945f38d3903ba148c6b5800904b236b41d983470022009c0ac816302fe145c28c8dab212e184c2249039213718a42fc50978bbe425c84cc49d0895002669c836d1a9e0da46cb81dd212a08bc6ae820906de36c43068349007608a440688f90fb6074c10b800921320a0c00f83b3068d426669c8d7b014e031c08d822f2135002669c836d1a9e0da46cb81dd212a08bc6ae820906de36c43068349007608a440788e30fd6203447c87db11aa202447e881503a6425c24e8009018e046c84c509b85920c6284cc65d045e3574306876b0cfe091e358831e801317c42ef822f1aba00ec10b8209000a0024053817f1af6145c28c866b1b5636bc22586250022091c1c78346a12f19741178d5d0c1a1fa284ac36f1b620d241b68d4f06d240546cb428185660a02847c6b3212d40fe3599094a02f115401450158dca08bc6ae82090c1a00ec114880f11c623d43b586fa9417029c067497b8846146421941d39b0a08bc6ae81d304aa35ac1ce821704c636b4316824c83a7074c1ce82170a4617a41264523842e0e741a380190495088e0ee908483a7361410b8d6b03a60b5c81f82d91a8e423c6d741d39b0a085c1178d5d04122f945f3897b11fa20241118d9706d2282c80b8225005600fc01d80371b56353c69c842702c206440cc81c10376148c81685e10dda1bac80a855b005211540358447095e16740e9833f073607c2816c161068b085c1a25017845e18246ae4a0b845e0a7c6ae4223842e08bc6ae820907aa0a6c5058db106de1ba43048223044a35dc015803f202605846d58525076a065a505c2090c1a0d64111497b9ad6361410b822f1aba08244bd8a0b06920db41b4836f1a9e) (q (ReplayFast.packedGroup 6 0x91213bc20d04ed09ce106827284f3083413c4275841a09d2218c423086110ce2118432886b108c21a4229841208a2264c5bb0991147e286851e8a37143428d45218a1a14822e4c5b90b9116fe2de878883cb16fc0f2478b8b7a1e2a3c3c5bd0f0d1e3e2de878e899f16ec26744cd8b761332263c5bb098d132e2dd84ca844f0824113422184120882431c87110c520864388820909f21c442748a7917a229a3fec8bd0ff9221645e8884801723e400547d191f21f423dec8ff0f7921d647f8874901723fc40548b191fe234a425c8fb10951efe48187be9117240c44548879216221a42dc90b10b520be485882e90df21bc47248af90de233a43ec86f10f9123e458848e913722c444d47e391621f8a3e9c8b10fa51fae47187ea8bb723f42ed47b991fa1ee2456c8fd11b9176e46085da915723142ed457d915e15f2454c8ab0af9229e456857c910f229c2be47bf915215f2247c887091d002e3df800aa15f16e487245278ad216cc293509d834607b23c6c5bd0f19250e2e18942a12b15c487d50678b8a4252822c21721711f0601e87c091eb083447a45f5842a17d281ac21320cd398e10a8e6287f7085c1fd44898426122280cc21520691ab610a86ac8477084411d4239842208e2221c4270885112621384488ddf144c37741678a2a059a11ac211046908de10882368467084411942538426094a13dc21504f5093e109824e849b084c126424b8426092a297c50f0a5d14a628785288a5b143c296449b8856126a222c4270889404e057900e888f109c22344d98b82136222ec42908b90a0e10a82829b1b085413e427f842a09fa26dc5c109b5135e2e084d689bb170426e44df8b82137a3d1c5c30f451e6e2e1879a8f3f170c3cf4d5d845e3572004c0091b190d1e10b83468687085c1a1433f842e0cfa1a0c21706812c1610b901283e317140f841eb8b8a07aa0f6c5c503d91e762e1879c8f43170c3d04b038eb64422580c72d218921ee109887a95ff085482244bd855e12f257dc5c520312be60d081c483e717140f94af788a6156a57ac519036d2bce00c819695df124425c4aed8ade1ed4547c6590e9d279e482802883df17140f749a3808202624a1c731213925062e084510ab521de57f88770ad6143c57c8b031282250c100820303f2279c4d18a8f0b8a068c48283b7076a2bb41fe8aef15e62bdc1f390fb030a062c01490b70e721c9c3928b0506822bd43d490b495db08044f385b915f22c0c2d883b7076a2bbc57983e715f62c043d690e511662bd448581cb0eaa0c9442d83d108022bb257dcaf9160608044f383b715de0f9c1da8af307fa07e454781a30b8a080c4d188770ad6143c2d88ab715da1b9411e8afb225a2bf62e38f3695f7158c3d287b3160a1d4c57d49058b8a42ba474c519199d228e37c890490ef23a457e8af91606228c57f47c38f8621da451c55d0ade14342d88201040607e44f389a3151e43ec1da816915e60edc57783e70df2147c45188bd109a0d8c1928af491d344e457e48838d9e23a444149058a1a16c41f38904a147113c44a846d2146222a89ccaff040244e289dc6150cb544e64f38af715f244e2482c76d02f22412896ccf915da2adc1da86e515e6446e11e8f3e95f72bd42dc8b05225a446c57d84e90d221724856878aa2732c0c1db8aef02f244e41f3850d0abe16c428f88a3117a21341b183b515ea0c9457951398df20edc577489f913e11aa89bc101226b0414014513386f60ee2898c4e911d9436e10890daa25f1d7c3ae85f8a24f161c2cd877ea21723ec44147ff90e21ffa87dc1a3012e071284fc37b07e93e0e38487192161242648585bd12121e22421c8f910852be657f90fb15fe427c3ad87af15f2449c2e1872712fe442c55b8b0115da0c0c18d8af3034615cc57a8941225e025c0e283b721720fd457783d9064a3e0a897cab715e62bb411e8b0106060c6c57b85012257331c79186370ab5427e5828aff15ea2be484f8b00a23f1d5c2de84050e421e2284fc7ab076a0edc5798aef0e42436488f885da13e217257cc941128644ac57c8afea2571ed485983b707ea1de257cc20313462be489350d98eae10148734af9834617142b9894112862be432c80970906121c1da81c500a2115420c909521b207b257cd12b03462bdc57c83b515e62bd4582911b034617144a08ab715da106411e81f11e860414125512d83461714084912903e144ae0d185c50b0e07b4894c3b50831449e0fc8a8ea24b170c34f879b0f3e1ccc20b50c18b8a1144860497f8b8a10544bf51238b8a1a7c084879b0aaa1372890c88d10fd447e3ab85bd22361e2257cc5c51282250c27a84e915f22bec084849103d6136425c81cf03a2116488ec0db00511476286851ca237102457648ed889e11c2418c8ed10620bda474c8fb11d1435e2b590d68f8b002c45887c48a57143c2da852aa193114486451198aae07126b7c8bd114535866da8d6104b235ba446c90b1119445e02080e0a22b103c88051138e4e1ebc85991118e9e431484c50d78a1e435a29ac5350a660e62293c50f0a4d423e287908e909310e425b435f920621241af48eb91da23aa887c7290c9a1d3a886c5b70eed442e10189a2a213170c3d787270f39435e38690d6a20f1ed436f51058952379a881c7b52151440611e8398a1ff0bdc87ec91111da) (ReplayFast.packedGroup 6 0x174311906b85ae0c4483582448b97172c2e98680a4ab020c929c87d0fa9494605382cd04ed493e348878aa49b1a3c27784caa44f1ba41a151f9808205148fc41b980c206e4913524b8ad616d438690baa4931a7422b84d6a48f1104259515d8b6e4572922c47b0c26011c22452438ac613a42e452418ac648fe2d285c8a07f17f481f515b8eae456a91ec4ef0d1648ec3c385330a7617248b884c6a477244448988931176131c29885c8a47315b4048818b038948de2b18501121148d670082ab1d9d48ce6c6828301620b2a918c0470c2611ec223522f856e012c074522d91d622e2915c5b50b6e420a908c6170ef13546908826304ba099c6a85211a422099412c8d64a42348446aa52298022038a582ce0d160a373a6c7cd8f04ca09646b34d8f9e5e095c6c752278086027290dd21b1bea0a4c6ec521b8532486a912c2e104e9488e0a384d8a443003c00f81929c23096412e8ece9bef384414b82ad1bed38467b482991c21487e12c825d1da1373601d803f006e373290ec6190469486e1558ec0a433012c119521786a63aaa90aced9054a378a909c66b1b19484612f8eaea41f007c0cc520da1760662905c049033148262d780c503bd481e319917aa40b16d438b8776a3fb155c0d481ad23fa1362901c5a30b9148062d184fb0b9147fe2d184f50b9147f60858028a3f701348fcc0ad01c547de02780530a5147d685d90bd00a2064257dc8f104a523f657d91f303e623f42cc845909b147ce2ab81ad09b247c624c8028a3df16640f9508f8ad2423a8f6c27f0cd61b7a8f5c049009a14a289bd1d9226e40be8ec81f103de06b481751e9a1da1e823b6c7550ed9479e0568112a3cb17841a051e3915e204a44ac1d7112947863ab8908a3bf165c25951dd8a8e155c24251db88b2041c26c51d9839e06a40f6519da33a10c2884c1cf2211475e323808323ab1f4c46651d3a1b2217488f51d1839e16728d8c04101c544e624684ca9fab03146e54fbd835a44e2588c32508060f6c7de4af381f646c40f243638a3e21341b14a9da0163f541a98f04854f41243ed4295852a2bcc54e8f5d054e37ca579c287053a0a6c6fa4a9d851e0a447004295953a3b3c6eb82951d7d2a7654e8dd505423b0254ec28b05123762549c00d15e52a465498a910826102454e4a919522102c5884a93954610142088a9295471034200840f1545473e0289082a15b1e3485685c8a39b18ac314855aa397168428f51c9a25e434630887789adf35bc8e490d11f8d47261a783531de535be7878d6f1fe546a68d481b6a38f1c84484c9090b91471608481ea884317142e184209a5b1dac69651c3885e14728e0c00f04fd46fe05582d104e535be1a58fd690b3216448a484d9ade2132867d11f080a06741928721219e243a429c19d072f0c94202872121b2214c1cb51bd904a20da8ddc7c90d01242648488b2833716dc2594195833600440ca51b98cb211fa8dbc0b500511a263318689115546d63a988a28bb7176c43951b38cd609fa8d8d15f099916fe3ab84090b7d46be058827ea35b018c4d151ab808e420a8d4c0730905469e34f84d6a34b189c863515b8812456a8d1d0c70f354686025823aa1ef1d5487b519f9156090c218519d90fa204a8cdc6a30d4217e28ccc1d1021607aa8cbc45d0ab5465621684baa327185c221490787a2218c4835191815a03828c7c555090d463622884d6a31744bc3bb5189891a221a8c3c7250ddd46162cc84b8a30701348c0c617089145fe22790b6a27b16842ae84f5085e44f28bec107005145ee0348252a0e7176c83951798f5e1d6c8bbc7270f3544b6390912ca2eb124426f51738c36420a8b8c893117145be27190b6a2db196424384830aaa20fc576516b882a07b28b4c89312221e328b3c04d088d45962d581750df2147a8b1c59709751e8e39984150f45458600c8190a2bf224c40140a180ce02828aed12f0b39456e346878aa2b3011c02084b6a2af01240705155892617e219cc72f06721bba8a9c5770f0d125e24b869909ad454632f85fd0c8e1a0445888c8a29f007c0c8514d885a12da8a5c45109b14526887912f0ef5451e24a84b4a28b113c2645143808e11120d8c0ad01d106ae0d881aaa28310dc25b513f899a43ac3c5513d8a3a192c45a85c8913f16a4217889f0a3923be3e588eea27306a4014512d8ea616fa895c41903e1449605d8028a247124426b51158d1e1332884c1a902cd43ee07684c887870f0c44350e58f8a22aa86fd07706654316029861b047542e63ad879aa16f123426350b580a2111a84cd063019541be24884d8a0d31a34207878ca0cb184c221506380161f6a830c81120aa0342514c45108fd21de43b8a28a08f027402180470a5940f602180470a5140ce0d8903180ca156a6bbc4412175350e22985f8835706ac0144cc9999244aa55cc64d21bd142e211850a9217448c89249038c1641ba0bfc20b02fd001e109800691ff083483048fd8b8a40c247dc721222923e63d990988d77188435d48e5845e35da471c5c520650896307822491bb171485b48d3842a2ae240ac20b10290fbe30383ee919f096c81e48c5804241a2460c20f20c522f612f8d428fcf08343f34871842a419213ec21304f91e2610490468483082c1204333841e0cca198c20f06610cd61078334865f083c19742458416)))) (q (q (ReplayFast.packedGroup 6 0x7e453142cf93a2170c2e2855115320b3c435824d04960dbc3168063083e307a435c86b06d60b3c54c855113a2170c2e2841f152e323412e82d9059a3414683926919592a5e2e185c505aa2a8c5488c89190a0eec5af436f85ba1b8465b42cf953221ac2a882cf13a22cd41a485c50afe15041b5838106fe42f4210836f191a342c6278cd904b60974373815b17c234149228cfd007a14643058a97166e07e45754b358b861714126824b0c5a018c20f836f183d2a6643582cf0b1a15fc1c083b10efe2ecc4ecca6311c708044ff486b876627442a882f910d6318c2e185c511c6095464c841f191a0b741b748e393a215444358c5d17b2238a435c86b049a092c316806313b231d41338bd093b3098c13092ae90d70e8c4358c6d04c6098468292a917c115462e185c50aa20ecc20f886b1985154616785c10b1a170c2e2857f0aa21aac36a877d257221ac6868d010b8e2eca2a8c5c50b82276418b81150aa230d493b8a991a0d15461678551254e17042e18b27150b2eec3488ba48aa317142e089d9062e045435882cf050a170c36b8a8505664ae42e285c1022a21ac2e0854f0aa2154c2a08c2b1a02300c261811f13652a1693b886b195a341461585fd14f340746bf88f493b34a242c6857f0efa276416785c10b8629e459e8b3b0d162cd253cc5c317761a345db49d98b86171495c8d0710d7170c2e28c1325264a6a370c63304990cbe1f880c705df415443542cf8b82170c16782ef0d561d943db9273150a4aec6948d0d197a0ba494d42cf94f20cbc6138cc125760ecc167439580d2092a167cce706de0b541678c89072a32a2177ca7905de4aec5ea8a8513b2306c5f590350c5a18cc3704c1f97c2099c6824c1b97b2343465682cd25792f6616a929a93b30bbc95d8a8517aa29e44e88c1b17d62f644ec82c6983701a41d9824a97d731fc60d8c8c950b2f5417789d1072a02d49438a851a5a2f6439f8c9c97b3096c12e874917d52f5617792bb14f227445ea8c1f072a02d4640928717b2097c3a48cca983f330c6518c1b877a304e2e185c525362a842098b7e97ab29e464a4a85950a095412d8bd0950b2f541308c5c85df29e419792bb184230ac542929b05aa0bbc9368c1a950b30ac60f82cf253529e619785c10b8a29e418b8115184e1dac3b48c390e7e30f253cc32f24f217042e186ab0eca1edc18f9273187a34a467d81471826076c53c86910d1a29da53cc5c10b8629e43478a84a4e71d9496092730b864aca960c7650f4e49ca93cc7650b861edc18f92bd187a33ec0a38c1303b628c2197d27925762a6419787650b864b0418b87b7257a3432960c5c10b8a2a5458f80f3134949e695d8a9919ce0cbc2e085c3258232b41758d070d561b5493c52c199ce0a141a4854f0aa2154c2a082af056631b460186090ed200dc686822925121b5440986b11a02341c3e484a91637197c3404a99a536171454c8b158812104c5504a998b86171455985c10b8603ec5d3432fa5764b04962832f1532330a197d2bb25824b141978a9987660dbe2e185c515222a6458d8b14865f4aec4e88ce7065e323412a92c718d90cbe95d92c1195a339c4e882852592341c47a882710860cbc3b58d0a865f0d241c08c6d07060dbc1318261189e3364957815b077e0e3c19752c999ce274463192c78ed60e0468552c5a58a0b6c1688caca58b330c1738ca2a5834aec07692c105de49b49628c8d05b63202962c2ed05ae330a961c20114614b061db8b23257f28c410089eaa57b170c95b52bb8b86171495cc3b3083d4ade59187a916514ad66348cc104aa3222959c7ad176932763b58c9ca54318b495052b180c6093a957c24d049618b40318beaa55b018c12552aba37a0c4a954c06319eb18b41274cd199a233d43b38cfa9a5b34b467d8767070233d2696c38119a31da46964c958ed23342631c2c324d249b463192a918ba098c64a52a984ba095463a4c6398c6332c12c8c80a54f16342bf877ca52b04dc18a4ccd83a649ea177cccd252a0b741775295a52a330a666cc351a0e0b6c66643c387820f0a952c56317114a8e15380c6a543093c00e85f8a53f07e4545529d88221014550529b8b86171458b8a9508162ca294cc1d7018d4a5e2018b7e85df0bcc1778c21072a320294ac2df05b230ac1ca8c8ca527101c2048ab2a52318cc127528f85ce02ac13b528d84062ab2945c4670c8d4a262c685c30afe1edc387877e93b317042e280ad13b14a1e2e085c5250b017c08c52838cca09da4ecc14513b14a0602f8112a4ff1afc93ec6210c8d49ee02e82f124e149e63b48d0ca4ef170c2e2841ca4eb018c0144b1b88062c6a939c5c317722edc3d48bb0a4e318941224ae1976a07e45324a918b8617145484adf95c62b842718adea4df07e456b526d8b82170c935c66b0c661aba934c5c10b8619ac31386aea4cf02d43564a8d95ae2b4c2718ad0941b22bc40d49d980be04424e8c3b713b22a344e88a1e93b317144ec8a0c951b07d493349d98b8a2a3410089d8a4cf07e44f049d183f62742544ca8903f22862932c76b1445498e3199034a4c300dc11043958b8217141ca4cb78b82171416782db196e30d41cac0b500d204621c9c3950a7a0e4a829c56f0ae60272064c0390862414c064525f8062404292ec06f00d2136292dd04b0d01496601b9010a4af) (ReplayFast.packedGroup 6 0x4d462809350a6cf15ac85f53618cb2120a37bc55d26c1195637986f71155193e32a864f0bf14d9624a80baa6c712e425b8493017241e416453618de2472a9afd35f135e141c5c6535f8a0614044dc48798fd621e29aec68f1f5d4d6e24884daa1f3170487c535990ea23229abc3bd1ec111c603d8470a6ab12448c653538b6e12e299bc501266d36b66d68f0104ae3d3299cd33912194d462778b86a64b1d6c3d89324a69f07e4496534d88ae156a8b4c68b22d242da80fd01f03c94d2e0288480a2fb168c8be528789f64a1a580cb0121614d26448910b26354d1e1ee8876a2df45bc5b253458d16296a9a1c75b0f6242a27c1c75b0f624c8c7c1879aa68305c428f533f802600940c8490b8eb6242a85ed0bd0a5e15a482e472d8e5a1e7299ec49123b54cee28084fb17094ce687883d2a66f13a45d15335809e06621e7c051079d235e43388d6a66721bc40d53318b6e0374577532f809e08ca996c57103160152995c21704260eba994d22d0d9d4c9e9089082a64b44341be90a8a6471ec4990c75b22194c7e5d481f914b94c7618b82caa637113c270846ca63302f40ef531783f22962880c19f081a440298ac31710ed4c4e343917ea623105c3ce530f949e4c3610089f0a61707e452b5309833e0792983c4f517114c1645d9242a22b113c88a52d78b564b5a981c437096921a60358868a603017c0144c63809602c415b8c6304fd4bfe06592fda0ae1a0297dc8a710c147ae3018228a07b0cd42e78228887f01a40874055887e40f48f591f700a94be605e8152a2ff13848bf52f789d61b3a97ac0dd096d4bce21b8569202e023424052f1886e120a977c0dd02ad4bb683c82c4a5d702b40ab48ef8d9e23bc266440b8822102a974c73515ed242e3d8890aa5cf11448d352e59fa23a941a88efaa5c71c6438485f8a5c3122c3df52df90321f6a96ed05d05854b6e7ee84ab1c294b661cf855aa02f10a480b52d782ea228296ac48d01114b4e3e98082a5a3139407d923ca2bf139407d81e522be48f2967c537216d43de02592ae920f241c87b52cd84a6115c31984dea59702b496352c9834200a2963c05f021d45ce0299172a58b484422152c186fe4af6027823886db092c126806d11e102e605c828282c305841b68342a577017c04c52b98c320aec61e40e585660392959c7330f4115062a0859ca2fb1234271869124761e32072c0b101c9040e081917c9153428445452af8c3208e2951c45909bd4a863ad877ca537170422888caa35310b428c91a8a52f09b47b9529384363bca944c4530c713dfe7f482971efd4a1e2718ba2a4f31d4c484527388a232a2936c063013549a613683d2a4af18643bf5251a07a071291ec68f227148be21485110ab547c606980d900512be62b6818515f13fee7e68ea106aa3fea0b3c1a102cd3b4e7c982a91da5470e11a86190eed46b66d48ffd04ca3bea88cc5432231469e243848122d7184c84149c980be010404d44ff89fe13ec27289c8a2cb243487883d0811314342d487be810f021c0008088a1d71e348759138a1bf069404781c4a19316640f550778b52470a835c213254141a612e9256913f157c44f4f5585164942792c72120d13aee0d481ea891f10942474d518b86354264ec5a119390f3e30b83ce9d7302c49174db5808a08ca6bfc1af22d535b62b091649ac3170c864422584120892124c21504910fbe01c83ee8f3f137426d845923e11cb6398872d218e42c43cf48cb8a1e232a263c4e9089e131a6a8c511085215cc696c7270ab534363ab923c9a171c3c3bc48a18df2228428f4cc19982358412f82651d75341e7d686b9200934162cd877c998336d47aa82571e0d233e6a88cc1119e3ae41308d6c9a030d2c6c74cfd802a008c0cd80e899cf0864154921a99b348cc161419b884e10ac0cd4ccb884e10a404b85710901330e2158429234d33066a88d871dae095c7924cbd8ad614a265bc925040224c2656c961085e259a654c10309321362651c7b322ed32762ae85c88af71a1c31d86da879f149422443cd879e15ec1e64c99816a46ca27cc9b7172e13e45c54b15876e2c5264ac00d001e0462600c62d0c2a08dc006824e97ef09ec6c6800f18c52ad62e085c501e203d455a4be197c230041548bf6991b19c42fc4c8980ba41aa45ec20b1179321683b83349903052c8d64c7f8bce09fa63ad1e30c8931b600980e898c7177c11b4c5d816209ea627c615187b012c11b4c39874630d6316824c98571b9c19a4c218c2a307a3ecc7d90195307e022823697c30aac5f04c139826204260dc4a91455304e3e9807e9807020c5f5c7d310212f861568c6897b3146453e4b0789562c1a5eac1fd14bd088e01a822297a324dc0fc893096bf4a8c1144b15962a2cf659e8a5f03f6274a59ec1f5167707e44fd4b378c5a094a59ac1f917692c562e28a99955a284410089da952f4a5c559440b88162d72548c369075d27460eb9084880f198413b42cf859e2744142834906f20dec1b4837d080e1714435ca310aa32c8c0fc8a94880f17142e1841d0aa20e3c2038c6d1a16313c66c860d00761b9c0ad90df0451101e2e28b150b861714559840716fd15462e285c3083a15445518a9116dd15466368d0b189e3364306803b0dce056c11488090f760ccc11e8c8d0dc2092c4698d0700d232b41758c2a86df)) (q (ReplayFast.packedGroup 6 0x1472a2bc5b50e1a1dda934c40924d1515644e888d22fd4d062d69340831f063c02a54538e2a4d9aa28c01701c5513e348878ea89b1c540c648a18812243487892688b5716ac2af88a0893719a424d544b8c261d3aa07c56f12814bce2d184e3281d061ea2485990b0e423c981914702be4e8406a92f3030d51262cc85870876036c25a538b8ade121a95ec61925793dde300938a8ba741fc82181170ba6205272ccf6f1e720b8c7284e579cae3adc12f8dac9caf08641328dac9a8f39646a384651cad35ee7bb84651af5511e2328efca88b16cc21b84b2a887502436c54419fe23dcc1728f3ea87f26dc3d489bca87b0c049dc42f786061a3c17b4295852a0b0443b543b9aa225e2a1cc0af01c550de00d8021022550d62898344a867068c0f554318bde0d1aa17c125023e34ca064c465019136fe0d2903096bf0aac3048b5e9a7f34fc0988dbea85b069c0d184168c5318a48e69039285715ac2244d6b8cb61cac6b55429a8521adc3598fe4a8533f9c3618feaa84f051c0f55425a84a0a7c1498f5ca84b3b3c1468ec0a8471b4ca04542183a207aaa0fc08b012e06f48cb541da18216444a0541b837e010c0a492ba8dcb0db41d386e4a83318241559258a82f0b6434a5415911a42ac85b853b0f0d504e0218198a5270f8c9494af3889e2bca8b2c32522ca447a934c1cb07ba49a2a08c75507c2072c1e8540f8d22123491d924ea81b1ed49d345378f7e224c29b84ce80eb01d4872540b80de093aa04c8f90ec2328a483c755064a0f6c48353bba77622caa03cef305263dcaa02d0ed2171500e3e2882aa803035c06f8028a7ff06bc0f6519f8846467a3efc7df1029321639387a08b9b17342eb8c85045132363ca86aa9773144428985910b2632323d3cbb917622ed43d38bb2a7fb184c22453fb8cc24a3a820c4a508c610c237ec51912f6410437e45098d6e130c28453f98a8e0e9c771503d904e4124421903ca7ef0aa43c4528d90de1a52825c2b906f208d27e2c66104f13b8e31b825300da156a74ec35d0f1133368258228844f33341134e9381c202bc0f54997932e3a4c5ea898c9d2707dc0fc89b6932f284494689969d1f005c007809a9cb7396c7e28e8f06b20d2c7494e6583ae07646ec4e5b9cb6399477883551db539961a6835b1dc5396e72d8e5d069e3992747cfc51d1e0d4c74e4fc586ba0d5c1a88fc4a437005c00780989bab486c15682971ba94fd635c8b1aa7e7171c4db53f18d6e2c6a74bd3f1007600fc74b53f19cba00f477453ef8296010481d447d838611f404f53ed8dce0cca9f5c60d06ba00ec1134ffd80663ff404153e9903620b4122800504ed07ce2cd81f2a7cf014425a51c78f52471a9dfc109277d4f9645990ab22b54f8e02f91e6a7c3073c0f5532d834a04140f55147812e15c42d98437211e4cb42408185202e03548a353df93f6080c4c053dd8526148a47bc9a704062d320bec15b0a321b9c0be88f70dfd21e60be887908694f6e1cd833e82f7056c0bd53d984ae098479341fd9536269c0fe8b4ca7af4f5c9ec8e67069a3b929ecc35706963a529ebcef31d3e0d447e353d59b3e11947f153d388a612129e8c019003e044a9e7c00d0032066475d516989ca45a29e6c33f208a058c0e253cb8b42168c2d38a6c950f07e45435253847a3cb27fecbeb04493e9605a82829e931804232808724a610c26d4cfa51e92097412d82551ffa36a477d93c9808a4f1e30a8238a78b02d413d53c38a2a143c0cc52518ada062c92846e98dd20d029e0c0db02ad4efe0d1890503d605540e790f4a77b07340cf840303c94af61c592bca6d717f431184670d86191a45ec601117a10c443a8816a46b003c0894dd7a46a375a0c6c56d031901562b4805482cf0514056809900524b1c0e7816699c74dac67153bb911a42ac26553b9847a0bda9dbc69f0eb6328a9dac017049d4ece65e871ca7630ad413d53af806a077406353ad87024aba730c26324b1376e02e82d704893736031809c9b8f37347308dc7007a376a730c035007239829b7c1dd145548d615482ab053e38026ebd36f1bae0ab491a536f85464dba9d5c51906ba2d529d4c66d1b194e9e1f98d0aa74b16ec2d19188a74716d43ad8776a743057c0c8539f8a1e144c38e539d88324e5a265c4cd099614ec8a9539b8e660a0c336879aa733155c0f55397834607c29cac66505d209d29c9ca3d169a07e454d5391802200341a185e904a54e3e008800f056a09fc2f78344a71b00b42fe84ab2717119421847e7852e1f9a9c4c06700d6156c0e0856b15254e1e08d935f171614145d85385975e1eac5d55383964e1eb4592538196d61eb45b6537f96de1eac5b54953876a254a9bed0b326454dee5d687a9175d48f65c787a9172135de388856b1aed472e272923ca1bf15748e550778abe41da4e4c14513913aee2b890de8cdf073c75d40b98cde02e291bc5b50eed2ae63da8ab8a3e71eac91b4689835247ca212c4250d1145b62b7916ca1471384851450b8066142a686c7ab1a194de62498670a6ef1c342935375937a1eac4dc48039062200a9b9c65108a611fa9b8d0af13e54dbe1528dd88477013c11d536d8856109c25d536b8a2a144c1a14bbb93fe1eb44fe4bb9a6d62eec3d68bb8a6d71eac3d48bb6a6d31ea44ff535188ae1362951c49125454cde9a893371719) (q (ReplayFast.packedGroup 6 0x1b5418d53eba7d650646218bfb29a70deca6954e5a9c2537c65d94e529ce1d9c65886c729d3171c5e354e78de214fc2a58cbb0e9e443c32987670da625c45dc54e5a9c21bc42c985810eed22f623288bca9c332e443b82a9194e537c1558bfb06fa534c2ca854d29c2538c4cb8041232207aaa71cbd71886153429f81c5036a4f7e9ef89d2a9c316542a6853f284e052c0e284aca9bf328414f8876a9bb0d241ae94d31885536e3a48cb2a9b3119c65854d78a3232e2a6ac50f009a4ff422f8cb10282021aa69c049278511162c8850f0b0212e422254d183d6265a980c0410a2214540569300a99f0aa414b8c5e8a8314fc2a04899825222623f2c1230fc94cce2d984b89133129444c46958c4a49ec99986949be7533c6f982971c01533e15682991eb9533682e92bd2175532e2ee85df0d4d43be2af90eea99338bc71490018952400a717c4a5095638ba7f0cb8f085e2eb2713d0011fc212a415e8e26a98f42341644beb806208845f5808484eb19941728274a98b1cac393841ea98700b409a80828fcb01743f24899a082118c82888990a111f9617880a50fc9426e397909aa98327eca5fc9b703fe297aa25c4750965464e2219193289552f68cd9178a8ff11942194b5f806e2d7a4e8c03513a122f601988bc9e9300cc7a44f8383363e0a8cec03f23392cf615a8b3ca2931ed48a44aeb8c162baaa2cc40528fd4fde2b09458a6fb066c9be50418c0e41029eec60927b9398614e8e60886b183c21a5087851a421a615c35518554b2e0a292caa68315849a0538f86ae4fda4bdc60b12f537360228dcc86e30dc49c754bb808a4eb2a5cc2bb189d35de2d98d769987330c44442fd85fa21daa58d0350bce17d28d4c56123514c7606e931ca60716cc9814435807e10d2916c6cf245a3272210c4211dc551ce0d19239226d50ee0209190a82b19840538873048621f482188d90fc209e434183e1019d4676307919d04494fe60319290a777013c1bf8232a3831824808508785a202ac20342a796160a9ca0c4b0b806e12a409180ca939f273c10281ff14fd27a64f494731615273e4e7820113253d361a883551e1d2cf61bc823495332a6459e8ed504ba3c0259ec25904aa3eb254ccf4d1e46098c75b46fd8c161bf24e5c4e3139508d611a82330bbe4702523d3c504f607440f74a458c12497a521c54d0b3926862b880950389267e4d0899d0f52267a445ca4514861ea4523452983ae421a256cb3d15310e2e2ae88a283ab42ec1c58528811345fc447888b0b5e12342dd842f28aa02240ea84aca74b15649fc48ed8b9245c485b478780e618ec47645338b46123491d94150f0e22cc29985c8911322244ac4dd58c8223b265ec5b319790bee11e82fb1e21339e900917122fd32de7b9828d1f392bce3478af2995b10544b1c1af03e107ce20a897f035e07ca444c889196e25ba4b0c4e9277525766738dd49113222444ac91d12de080c498488992c652e44b7842712ba25d492589670a1a24c40e58889111a42ac44a87a5033625849d2917f0ea21d5c343917712f12256a5d85732962068c4aa911f287522264b784e912ce1684444889d0336259c4b08cad112a41da8e3c59b0eed25764b78ccb12ba158c27491c7126152ee0fc8936a973332c4ae51c78b4a1d542b981f9126e52c40d18955287610148e353118e4e4c429a4c42f0ac251548bf81b5269152de20a8b02a96b15ac38a852ca967068c6a854b18e5617140d7922ea95f164c2c6855aa263158c89854ad8126055aa55c2b104f534162c38d04974f2e9c3478b28966b2cd455951c9a3921df2a54c2b928f9529e2da90baa94b18446b547e58cbe1f921c2c04f070a08caa51c2af183d52862af87ef20ed527e9d6874ea637360491ac12b1a8144860cc800d24691326227842f091a4c6c89084c8a93b1be486f5149a292109c92551498ad64522a4dc20b0c4a231a8f2d1e5047152666ac825b1d65525e022809ca92b076c0ec8dcea92716dc87c549189de1a2c9dd517d881e45f2a47c1eb0b324302a46c911112645faa45c70d0ef5522624384830876405aa43c5990965031e83180c6a90b068c20c81eca9071c843c641d383a6497aa40c4152565474628a91d0a8ff1c843ab90d910ba1e3a810c5b7204151f61c3921ca8f7067447d4f7780663dda8d2c727190a46943ce54799e3e39241718f5ca14710bc85154778b861b841b694758b2645daa35c23d28d551ce1008a2aa8e30e8c370546f837e20fc242546da08a3c728a4d24b0e1a16d49089148a1e743cc1c950b989c63cb2398c24d0dc21cc485c45eb849a0e5412585eb001a40baa35c32508023caaa34c85f10aa0e4aa33d21d0ef11fbe3f781b6a05716743ad902a941b184c8b341178c46191c50681168fcb1adc31284c301fe1a5443787e490f3083405580590f7105f628c860702b605f433e8878a8cb15b485d5463828e0c624bdc03d12f5518603081bd0131517e0f584169857056c6155015815a4052504c4ab0a322822575c519007a056c373835515d5517682a80caa8ab515483b48919afe166c3d145359f7a156a266c44f09da133228fc88f1122192c42a85350a3d44fe348913ea8b71d5c3c553bba776327237bc64b0ded444e2b99112a2231c9c888416780be01040b35153a4861a44459888d2156454c263545982e2) (ReplayFast.packedGroup 6 0x412c5fd836b194e32940ee8aeb14a60f7c5164227988602ec62f904d195e1464113854d0a7e07142a4853f044e18ec2428bd7195e119428781b51405089e05d8c5f008a164c2878581275a32e40c08c43044e36d4826837906d632bc3bf8ca7194a14643b58aeb268e2e02113c0bb18be06046218045275a32e42c985910a1e160415d82b917f6329c3bf876b03ba29f428c81fd995e065e25c917283030114287851506fe06fc0cb40bb8176310c969822681770b046598603044e07f410c85950a2214542a6803b0bca30740f580bb19420b14131812b0082518c404881320fe22bc2ff8c7d0426018c01491f11d1e265422f81e324fe32aca388cb4817716542a685e503d6089c2c885110a2a060418f814b17f602ec0eb84ad125a43d20c0c03b058232cc30186b1030231f412c862318ea518a0c0c2270bca30749fc92ad196a0e8c65582f31956089c9fc8cb5030232e401d82c11966180c0fe8285071e0e74652815b06a208a440487bb115a230419983bb0bae329c35d837d19761dc41fb45ff8c46376a2f2c5e5195e0b0465982270b2215242c0853f196211fc23085ff00822fec25a81d7094e299a2ffc21903fa089c2ff805f0135179610c81fd044e060465c85ff00760b046598603050a144c2878515008e185c8418cb1093a1794114834906a20d1465245e5844e011c408881320aa22bc2f28213177231f22f2c227137e1b320c0c22703fa08640c085e50bff05240a282c48bcb06040fe828500760b04659860306ba08a44088243183a17fc2f28caf12f6118465845e5844e07f42ca85910a22145402385e518fa084c03191f1224917fe0c0811b03fa0a1401d82c11966180c1ae822910224154113814b17f6029494c418183fa0a1401d82c11966180c1ae8229102622bc404907f030232bc6018a6d0bfe31f2366c22703fa0a14288851500be4c040148bfb0146032a2f2c2c11966188c12c8227008e204c457880920fe07f410c850f1942376c60e85e50892117c3f686cd196117962f29301058917fe1608cb30c4609645dc8c1d1bb6328418f86b10bfd2ee61138047058232cc02f809b08be1fb43618cb094db089c1098cb114da04b45dc4a6d8a22145411380470426018c01480a303fa0a141608cb30c0608a440890550a1e032c5fd80d7210617745364c03844e011c1608cb30a1e12748a1908308be17742f28cb10d8612a45fd9301183a04b43f68c7d14db089c031825301320ec44d347ed8c0609643118646830307f4142803b058232cc301835d04522044121880f0fd6089c28c87c112f6117c24e850f030226d2160c22703fa0a142879245195e00fc30782c114da310c3a18cb90a3226d41ae82291022090c3f687c112f6127422f8181813e3a3c0d98181018246c45fd4a6d8582089c2879245195e183c01f81fd050a14540df8043032e027c1a4845f045232c44088243094a10c2160c2270a1e4914657860f007e07f41428219023641ac5fd92d3188629b465382c106ae05241148c1d1962204405284a728b929b6658822720d64b4c6218bfb0a1e491465781d70b22160425384b5180629b41be94d6a5a7143c28a81bf0086064a835c22703fa052c06e906b196129ee28c87c112f613d453d506b844e143c9228caf0c1e00fc0fe828504320b0c2528c811886300c1a4837d045232e440882430f81300e113850f248a32bc3a193ab19712ee660e89bfa60204e45fd499b88be027a113c5910a92160429f8bd729b232c4a6f8c1d0252089c4cd8613096632bc24084a508c626fa4cdd4d917ae266c12b8c7d0c5a084c11394d51942536c3698bb89337089c6588bd729be307409480590a92164426c803128c6266c4ce881109d24b4a113ccb117ae537c60e812900b200c4113845f20d6300ca31506ba9b214fc2a482270902184c0fe94d519420c5c2c894df09b22f5c2c985130a96095c9f58c7d187241ac3ce86ab0ce1089e0fe94d519420c5c6588bd729be307409480590a92164426c94d900620a142c9854b0e92089c65784631ffa095c63e8c390f3a1aac44c8cb4844f53643a18cb90c1a537c60e8bd70062143c30993fd21c2196c0288c7d0c4e310c12b8cb506ba089aa6fccb129b253546508bd7006221ec63e825700b6518c40887d329be046c0a3807f010606d422f8463188632bc0288444a9bf2f5ca6c94d5194221ec63e82570062518c40987c91022090c65881fd050a164c2c885130a22143c2a4831f0da632d426b86710c1241049f894370c9e32bc24e9064a9bb0ec49e754dba9aa0c7c65054d997ae32cca6c8cb31962536c5eb803104ca518c40988af0c0604a460e86c326d6191c63e861f2069536e5eb803104ca518c40988af10221f4c3018cb108ce020c02c805b183a31f481a92630c3e32d435e8646a9ab2f5c658803104c2518c40988af29aa536c65954d597ae32c4018826128c620443e9824305f207f410c850f0a2a152429f82c5208232bc309804d29aa11248d381b301ba064ca7154db84c21b342338648a8c707f414290110c1a180c65c874319654fae5eb826529b52c2628c84ab16113206287851506f6504a0fec87729ca537c3a48cb319621b0ca7394e10b2a153415482ab194e2feca6e93eb04b2099463e8bd728c6052c64081eb076e07f29f5c60d18ea4faaa73c621196a))))) (q (q (q (ReplayFast.packedGroup 6 0x1c05d82150cd60cc41a4854b0a9a499c29483af06660a841118c8b1882320c60c803503ba0eec177908484470a8411182d5061d088e6148d030446097496f85fe85ab077416a8c2307760e4452442d585aa077401a82a1210a1f7482a886710760fac3e683bb04ba337a199ccd519e6312c6778ce5184a0ccc64345298cd6085428985110c6617e411692128667056c1c8825d0bfe21049f643318a26144431386150bf10c3e60a830f18a9088e6728c4d044630a2187c1210d8a41a2139c4ab18a1001e003836904e50afe01b8035187d0a2e2fe868084e709cc003c007051609ac17c8c47057e33540ee8cdd017a16442c082c70972306a15fc0350516029c15f834906f20df46328ce10c1a08a214ac36b187d09e61d1839484e709ac17c80bd06d60a52003c007077e0c3c14580a7069209e4620827305a60b4462b926318290c3e14580a70692077450c88ff06024ebc177c2ef07d509e61a4828b000e0efc05382cd04e709cc41488672111001e14580a7069209e41e48007006e0cc46258c4d06fa316430682291012202c821883702f6315ca388c4104aa0b341874331800e00dc14580a7041a0d240ad833102f6209c415904910860884114826304aa173c2e8860d06661f141c780570b9a0df429445cd990e2cdc67745299a462cdc64d4331800e14a401b828b014e0d242e680370516029c131825519261d0c1988c9a8a53001c01b827907920a2c05383490a5233941be83311a1114a600394710a51173615f92608a5300dc14580a7069233c41be8d250663183411482bf857e2042003c28b014e0cc429485cd0cca05ec413882b20aa0a2c053820d0692143c1bc8381189633cc01a815b000e33a48b9849d019604ec67540078dce210c211860b0f8a230c30f80068b9b09e41e4837919ca51c46784529866209e41e4828b014e31ac1d184190a520b4c1688c77240e305a294cc3918e61e0c1d185290dc231da294c66502f61afc310882d10de1a4a198c33118b630fc01a828b014e14a4166828b014e101a1c3c25d18e50cc61bc826b05f202f4163828b10ed09e614580a7070e09e419883790702312c6438cf3059a30ac4be82728663316c6338c3f059a0df41398c79104e210c61542798516029c1a48219006e09e40ad8330870f0e1c14580a706920cc401a815b04f21734633882706fa210c6158c788b9b46fc60b926302f631da13cc5cd207a09e2198c28b014e0d246258c3f06fa00dc62c860d04522024821833102f6315a1c3c38706f2312a1c3c28b014e00d41c3815b006a0a2c0538349066a175c13c8529857e20aa1f8c37917b90cc682187bb04f209cc8df85d7059a0cc419a838f02b630549038c40870f211415fd0550a5108c66438c9b070e316a0c0c0bd0b0210b42c884bb0a1e2c245e6417b85a64a0a05dc0bb18be05ec1f8818106f24f220c0c0bb18be0fc40bd822719421644289850f0a2a16046598231195e06045fd94bb197232041bc8c430a3212ec2558ae716aa09741aa8c7d194a0e741a142318176317c0bd861b0d0a0afc11846bb8b22160425c43f182f6089c65080bb18be2f5c1bc83f103661aec659826703022fec09986cd20f232ba366c4ab1e911aee05d8c5f02f60de45eb82271942164428785810c2a1d0c9e38cb920da41e4960800d17f632bc25d8c43095614645738b5504b60d5463e8ca5073a2cda1f8c0bb18be05ec1bc8bd7044e32842c8850f0b020fc430a8743278e32e483690db20f24b040158bfb050a32bc25d8c43026612ac28c8a090f822d5443e816f0fc203421f8cbd7044e3284659826703022fec1f882850bfa1b143428caf08ca4e34255824311b223342e586468d0b02ec62f85e58b22143c2c0819687e332cc0c080bb18be05ec1bc8bd70a9214fc8628caf090a11946578bfb044e32842c8858109760a9458341818176317c380817b8176317c0c0837f0176317c0c08ca70b02164c1c0877f19720dac652817b18850b061dd8b7c82f707641138ca1194e05ec05d8c5f05461dac43b860503020d242878aeb07e232bc43691730f92127406e868513260c34511417b844e32846538bfb0542060405d8c5f02f607f6115887682f7143c28a817b0326329c5fd8c4303ba16040c080bb18be16442878381197207f428c8a5c82f7089c6508ca717f60a840c083490176317c2a6853f03660b04621803503ba0dac652817b0fd61f748428c1d038a00d41138ca10176317c10885110a2a017c01480a30a510b060c080bb06fe317a0c0c5130a2a0d146528ca70582144c28a8345194a1aec5fd818117ae02ec62f804b044e32849e38cb304ce17920c0cca70582329c05d8c5f0b26143c2c094bb030241e465c877f188632bc3b5851916ad1aee05e85130a2a0d146528ca7044e02ec62f82c10d760b1c9dd46bb844e328465382a1017a310c0ee82c7144d179665980730176317c2a4853f20f232bc24284651585089e05d8c5f0a261454113836b0689089e05d8c5f044e0ae465382bb17f616442878581194a17941bf8381188632e40ee876b15d607f22f2c0bb18be089c15c8ca7194a0b0415d8bfb0b22160483c8caf097612ac5a342c18176317c1a6834f18864af465c42278176317c6d38cb9044e02ec9dd8c5e844f02ec62f850f188641346578519044e32cc30a8c4f21b6) (ReplayFast.packedGroup 6 0xafe3c981ec856b0bc41728e4b1f4a3d8a150cd81053b097c7cb429584ca3aca111c5152869083e64f8c7b04ae2fc2090c609199a1a02003c349000e048415f82a5041e0884405883704464a52139c75503964bec1e9422384461ae43658d1a846304cc068420f8242088c1078c73054a001c63b86bf0c4217f432f87c7119222c434084a918e1083e0908c3f03ae0be409082a50446083c15f800718ee197c35c823118f621dc1f9837d18f21d9c51142318e7a31e46388605027612a497e80d0841f02f4197412186f202f42c085910bca12ec0038121189633a425581d71439048605e85e50242060625484ab1a1d048605e85810b22179425d800703b62872003c2a5000e096c12a822305f202f42c8850f0b02060461f833318ee2f3c92284bb18de181c255812111aa41443e08c7906fa0b2c9b78c6683030604152800704460dac1c080bd0b0216442f284bb0b260f543bf820b041e315c6288c4718b2189432f84230c0e04843739090841f07741078d251a2a0b642558a32841f082c3b58605126629c42558d1319b6189435c865f0dce424a0c0c0070416088c05e8379189633c41b583810cbe18942f28cd519e633a437386050a32108c455824307dd001e0038181041e0a841bc8c86841f060405e85910a1e16040cb80070302086462080350446325c64786070956048446a88d920a241543e0823103ba04dc0684181800e143c62d829d04c609846498bd3248a323c0c084a7192106061a48c5b188200d430782291022090c3e087431935048635c865f09561a02003c2230692143c1398035000e060443d82a5041e098414a92450f120ad44088c331a26415405281210956032a15ac50f248a0d2430487890d72197c408881320aa1f2434084ab13a230b214ac34917da2f2c09082df0f121ae440588370625083e152887b18ee305c09082df041e20ec35c8312841f0484052803520aa083c6378295054a032a14ac4a718e1083e3f182df024202942879245179e016407f84c318e10606003818107664ab20c0c18104c609845f44181979e099c6394007852a4ac4160800701760e041078bdd17de0ad4152904d03022f8a107c2c1070209cc1338379006a02f46798cef06d621ec2f28cd5184a33a4107815b014a016421185190f7221cc1f742c1800e02ec14a827304460b041c081dd07aa08542c985810efe4ed416a8bed17de1dac81a8a3b05be2f2a16ac5110a2a011493a42c184ce0e040ee82a1006a02f41608d2306d621ec2f28ce1186e3454107815b014a0164842842320c50b062c0859307aa1dfc0ee80bd058221ec2f281dd0a1e0dac16a8cdb0ed62f6216ac13300e6077401a82f9017a143c107815b05aa14640a689b485ab0a84616876b014a0164842893320c50b0617c8d210d721dac36e8a82852b09cc111861f0c5a0a541338d2106d60e041bc8cdf1a4633bc10786e7054207746778d230b2616043bf86b90cbe1dac302867f1266424214ac62d04e6088c2c98581052a2fb45f483f107aa0a840ee836b07022f6c5f7820f0dce1dfc3b58933207d0a5600380bb0bba011411b85110a2a0854031802911a602d415a85930b020a54612836b07020e8c611877f186e30a43b582c0852b001c05d85dd008a08dc15a862d04e6088c17c82951a4233bc35c82df03ba1b7451c4295800e02ec2ee8045046e144428a821500c600a446982b501460a1430f8273044617f41c7834906d60e041d88dcd08be0a546788cd519e6197c16f820f02b61b9c9f68847128e231a14ac5fd0d8a04849d787db0fea190a139c223000e02ec10a83490b26144428a858118ae09cc10c82d50c5a31541338295179a0e041bc8c47008a018c62c8c4b041e1b9c01482a1016a1dfc60a876b05be252c81f42d5869209cc10c822318ae164c2c092b1179a099c14a8c5507020de4623887b18b2312c60a82df0efe1dac61c8b1907763132139c50f057e30fc14e826304c231545e6887b248a305462880a50242183c114881120aa09cc065422384460b5461f833104aa098462093f917990cc600380bb04460afc16a8c3f053a0e1c60a83490442202c41b8331061e310216ac2d5070f001c93380ba866709541c342d585aa088c15082f9017a0cca1c8c25d0bfd0cce1ea832f859621da16ac223057e143c16a8285065e082c1998c1718ce0da463280a5024201740ad839104b609745e78c73248a31bc21184ab21310e4605283910fae27421c8c05d041641fc3dc85d51bb50cce142834904aa0884404880f10161eec5788837066230941b4837d184630dc304815b0dce4fb41c78391185210643ca8c3b0ece1bea198c2d70f990cbe16a82850446001c05d82f9017a0b2c1be830f18b6326c60c80a51d3a204482a8b0b19210c3e31993b50d590bbe31993b523650b5600392130175088e00380bb0cd60854198836b06f2088ca3882d519aa312c6778c87041e056c01a825d0c46499c61280a505ae01746ed881712721ef216ac58106f20e0400380bb042a19ac198859305aa0bbc62a8c5904ba1dfc3b581db14450bbe1bc8381042a19ac19881dd24ce0bbc2c985810efe499412e8c310ed60b5c51d42ef986e348c16b825d14290b561119471000e02ec1c08c4124ce077401a82a1069214a43568c9b1832028c090876b065d088e1bc838106d6)) (q (ReplayFast.packedGroup 6 0x52424081470b22160425a83170bea21dc11385c703022e5a113c2ad05320aac675822718e202d49d845f583021f7436b85f51a1e2f9468c8465170917d62fa8be31a22119c5c247dd8302345c5f88d1d0f9b118c5c245f5970a118c2308be88be7156c18b904d028e4c542fa80bb053217ca2fac50f028e16442c084b9062e05242fa85df0886196424345f397ea0a4c43b441d8b86170435543a58e061bba107c14723cd046636985f30232184c36986270d9a0c6c32d820f20f20b3c1d286ab021210721d2c5e50f3240e40f483a5082d083e08c86130da6189c32d84730ade0c6c366814910f61f343559037191a1aa42e1866910d607a420a90391196160425c91cf038a2c8c1079383274e0ee2107c20f1a3a30442548abc8f9b1b34084886a8f8f4e0c59147c58ad6156a3cbc44909a716cc57741198232170426a8b230d9a134c91181090e9253143e287970f8e1d0c3a687770b02105c1d2855a8f8f1b4c9c194c9096e2c723e2c11909aa1b340a487bd0da6189c86a86a68ec316dc25a46cd8da60c7a08ccb230232189c3698c8d0d52177c31d868701da0be43b081150292051c366865b089a1ef62b784808ec3046436986ab0b86323481b863b0d0e03b417c81e90f2612dca648b31165a1d84277844d089e34742ad856f16551e4e36985f282331b4c08c85f3828e0c7a2e8c77d0b6e038a08ccb230c4e1b4c35586a90bbe12dc2f78c8d12922c743c9831b2706046420a92bf03660a1443d865b063e4e9c22f9095023605241a0874325821de41ea85d1095637ac69c8ddd00b6095c7fe45d1850a3bf46d58f4b1fa6389c02d825706a62faa08cc6270da61aa42f785f30bbe1aac08a85d10292196c2b7848108aa0464007924b274e12b40cc91188f2713ec2718b328d9b12dc36687930ec22cba3c9ce2f20011d865988b2d09de23ba366c4b71c5238bc58e4693851a049c1689087237a0c422e7d1f91b3d1736161942510ed14a68fa8194898b165c2c29246880736743b38d9e86c33f6c1b08fc687e31d843b190b123d10f261928332870f00348b0436187923dca199c401047a43ca15fc0dd09710ad62e682bf0b9e1d843ad859b07ee14a43de82b50f260ccc1c7834116220d8484e8aac86c31e4c1f0832516221ecc3d2859b0b2e1d441c5909d15563efc557850109f62a94a228aa686670ad43c985290b9a0ed42cd8b6903f2427454f42b58f7a14a43ad83f70b9a0afc2e783e1056a0ed45b4833303f22a7a199c953076a25542b987270ec21d8c3ad87510b2616142e181a30ab60ccc5b5938107162d9c30885f90c56114c7f78b610c822b1a199c5930b8615cc39381a30ab6254c1da89550ec20d043ad859b0b0a444447c8637158e2c4c199909d0ec6164c2e1879706c20fc41a883871d363ce40df82571b310fc67778eb305e20b9471e8fa51d810e1e1a8826504b239b40df8d6886c33f043498eda856b1ef429485730e4e1d6c1fb85cd057e173c1f087610ec61d442c985c3071e0c941a084032966068c262838707fe1e5c8738fc307e2217c794884b056a2c944a2911111f22aec3788fc104b20d82262c5730e4e068c1928fc7071e166c3d6909d0ec6164c2e1879707e21b32201c5cd057e173c1f08761071e0d043ad83f70f7a0c9466b8cd30a52072c2d885970ea21f140fc84031622439c3cb88611f86201445393bd01da131426d8ba08f8b1d841a08fc70ae61d6c2c985850b862ab449a89370f5a2abc88888f915163f043498edb06674af41994295852a35a23dec5290ae61d6c1fb85cd057e173c1f087630b36164c2e18b4d272623dc0d18d7f213a4cb44828b3f0f261e5c1418ac115f62c3ca20823d15f91ee633b8bb08f1305e40b789f88df7003c8a746cd96d22c8c1928fc3056a3ca235fc1a3265a279a2ffc32516d1173e15f85cd16820f9c2ff8b7b0eb60fdc3d98b790402080c0fc89f10b9e15cc1da85c7159651dc5ae8b17047a3cda308c56b0c2117fe5a085cd0bfe1a160fc8b788bff17fc5bc46118baa1c443a745ff857e17341f382bf0f5a173410182010b9f1d6c2cd85930b860fdc55089ad13e235fc99681a3213a15cc5ae8acb15f61e4c79f823d162d173651e82bf149e0f6c2e689d3126224b43ad83f70ec21d8c2c985850b861c9c2b98a1b0b9e17fc3088a6111f244441da8a4b064a3f0434285dd0e3a1a4c76d91f727591a4e12c86e51e511a162fc8ee30c323ca412c8eda8c23173c2e689d3147a0afc52783db0eb60fdc1da8a4b064a3f1c305c7ad14bd173e2e689d3147a0afc527875b07ee166c3c985ff076a173a2ffc761076a0d022e7ca4b1622427450845cd836614a62cd84ad1afe0ee21f5c6290cb505d60ba8a5c857f0afc3ad8a62857f17342ff81a30b360afc294875b16fa0f641fb85ff0b9e1d843b1875129020d045b683251f86182c1ff889707d62c9a305c5ff070e17322ffc75b17661d6c2ebc1f9156117563098611217517362e6875b13fd174600f8019233604622e7c5cd0f2e1d6c2cd89ff0b9e427455845cf8eb607e45d945cd84021d6c5d945298eb62d42288c011013510861da84ac87e323c421043ef95920c9456643eb856a51a214ac2951e710eee87a81c4875f481c79f43878b364272199d0790c324eca198c04f278d0b5617182eb1e750b0678f82f11f31) (q (ReplayFast.packedGroup 6 0x152c87694c509264de42ce81d104f505460a882c496af0ad46514b558f563c9259bc4df1111251e3da93530dc6443424989469667035488e4b31840227e2597c9f904022972596cbad0f5a2eaa595c7b30766225a588d30512252bf65888afc96372c6c77682ad1bbd2c6e15482ab1c2d2c668b0809c962341740ea4b098ace01f46ea4afda3ee533495790bc8f13012c9e341758f1205d44e94af196822d441f08a3c9587372c14c8e789517367c77982651fdd27a670e82991ee5222e5788ac302122854552869f0d3a1a64545800d00262bac18b86d30daa46cc1278a8f15fa27a443b895d0082036c583888b1766239633e8b969117171c57482011116286c72b88e4960f425c3bc4afd9b6a012c0a749e995fa053c4ae804722b253244f44afd8082036c026848310ee3dfc57e8b4d15ae4a4c52f4afd95fa13d44fa820114b12bf652b820113e52af60d781ea951f0124021814e95170424545855709b216640d78aa50d3e10640f74a8b821228545478aa50d3e2bc456181eb03e216640c890c108322af40aa86d51a0a084410b894d12e225dc545896a95e304240d18aa503e21a7c8944ac3821228545628ac3151e2bac18b83f495d70554020815295d328049b489fa95cf4dec5d44acd95ba1ea456b4ac9a3b612445294ac58d3e2a92561c1091586053c0aa82bd07e92b0e56181af03460ee2561c10903d607c42cc841921822af6009801b076a0272552c10909b613742cc9398951f042401486892192476a545c7a927ad2a265809404950f070ca0f4a8386ba3e32422c3ef15120c944224a7d88ca2922536c0311491294e006801701d1292602d862323ad28ee2a185450c7128ce7b882df1c8d28562158a14945b10a421584d7111128aea128a2b05460a5c75f4a2b85525092513c7430ef11cbe058872e94470e04a334a19992a053250bc5a921dd0a6e36f86270dc50a3e7568eaf05123aca143c28f1e2a0a1c78f428f85360a3c7884a15885213644444021804231b2504c5bb25a905460a892670dbd281e2cb9249225d280e6f982a3054a0a346fa49e3803e0044074472f808203a22fbc2d71e290cf62fb872f00520cf437749df808a05324eac013004a06624e8c019001a06624dfc04128763a4a4cac27b278a264e05b81ea8b7f1d5c1368409267216fa4bec491249125ee2da852e9297003c90749478c9a425a49fc619234124e62bf858d0eed24de02693fc92670be414f9214924f224493181f09233249c49f8203123123fe00f922891df16dc3bf48c3809e40b42f0823891571c9c3ce48978e4e0ad43ce486f81ea44fa425c60520e5211e545926f143521165438a169083111c296483b8ae2429240bd2f501ba4c74163904f01724cca407c4d709b21a1c076901f0f1d1fb69e89120896b16642c380db021212d4023814e8fd742cc2f947dd8eb61ebc3be4785a3ee08ca35dc607044e1f0c34143ef87de2b12153c2ab054d17ce2b787270f662a3a253c375255d110e3598b1a844f181c01c843084431acc8a84197816a044a042c56f07720df43a7402b8ab616442878581028e089c253802b010a065c5fa408584421aec0a38149179201445f981b50be6110c43d808504ae2fe2221cbc91812121c60586c308ce281a042c0310a1e21ec3098bf90886016c22f80850f9e202c52289e30cf6277a35dc147029216442c084b90fd508860a38149179200c40d981c500a2111422f848710f62fe402d8257010a1f3c405831b0a1e1454142822106920662015c55b005617ce0a386ba8523180c13290108057129c2ad814702921fac02881c50056052414885f3036a075c4e945f38952314a148c4a917c900ae2ad8147094e05243f58051001e143c8b98227005629643ee87ed052202ea015c14702921fac028802b001e046c3c285f30fb603443f6c1d703b652ac62547dd83ae30fa2f9c785028e05243f58051038a00ac2879173023641243e88817101e110c2ee8613206a1f743f685f2901f143c8b9845f090e21ec3ee805b0fda203a40bcbcf179a4e3c0eb8bdd056228aa3f5c50f234e11123c2c11b029202ec0a387eb014e143c8b98817179e00dc06587db0fc241243e48784902f046c0a4850f22e602ec0a387eb014e00b406587db0fc241243e887c90f0a17cc43d861318b6110c8e7805b08be203e61f81b5010117ce638848718e6119c2f947ed80b6095c041901108be17ec22147858c124f743c282288fd7143c8b982c910ed199633282e504ed1f765e98c41036a075c4ea45f58b8e2f02253c1490ab6129c5f28d0f044e17d40a385910b0212d424087eb170a119468c8b9902922f9443d8c911a1e00e40a385910b0212d424087ed101e346c35a87490fb9203e02d811b0c4e44ec63882570556506440890550fa6034403fc20100fd1fb643d8c9102922f943f68627227631c412b8ae88fdb164426b8d1b177a1a3c59747eb8ab6089c0c085f48f9b4c2c55244a78ab6089c2fa81470b22160425a8149090217cc253818102922f8c2338d11028e16442c084b517321b1c3a48d16894f05240a385910b0212d4253846308c22fa45cc81490d8e1d245f845f5828e16442c084b5029212046048bc9180e118c2f9cb85171613ec5c642278ab616040a381490b2217cc24084b5044e30245e48c07094a1f32113c55b0be6) (ReplayFast.packedGroup 6 0x2c8c5bc83f71742102459881cb091a493c5d88537121a0c5c07687bf15d607ac9d08c488e6b350c5cb8b4d17662ed43a98d13175215ac28785c512de25ac5c581ff136e3f0c5b481af0e5624142ad8b2316f20fdc2048ccd1742042439a845903d6161c0e791f1111600a43db8bb123ee1a34a638ff09f872c8c207912d1f83243c42a8fbfa8f62b5a6a1cbb51a862ec43db8b4d17661d4c6898ba903fe26dc06e8b2307ee1a347f884d30d553e36226844f18222e826a1cb4d17661d4c6898ba91aee15ac4b7896b1f1a149c21b8659288a1c1423f84931a853e360ff89b7062e0fdc40b4f83881233327bac30327713d8e34884e701ea43aa7a4d1d313553cbe3aa88a29e230ed45b44efd994227da75fca9f23a62aca73cce791d270ed44fd4e79969a2da45da91d316f139de9e48d9e9cc319dc4fa4a91835e10543998a90875f3fc41d78e549caf413425b4e4b9f1e0d4476c47599112042450a433783060cdc884450b828e395226fc4a50a1505f601e817c885742540c2901688531714214842b111248bc08484df0f3207c2138c75904e20f4a5e5d01303d505465e580dd02a111ae8a6846a8a67138c2994d238f66348a717c625282d1bf601e86fc9a331d5c68c479f945a1e7a714c0d520b5110e2fe8442913300cc44c4e278c0251fa153c0a5054d2c2e1558b0a9beb15349d248c384be4daa1b9c37311850a460188290844f12ac11343a58e4a0e926f9c1452875376e2d693f69bab00cc8204dcd8c0639826d5c69b0d2e1a7c44485f89a4b45e434b869b276e222484b46298bba18a20e0c1c128dd348e51694429a431ecc8884d19880a4592044c4e101112c2e0528b0a99cf158c67345eb842617aa68bc0731cad344e2b092d6844318841104d119d36075c70b4d0fa02e121a1c4d08f0712149a684c2eb0af1337688483ba8e6b170439a934c8af3123466e43bb834624141dd44c58b6a4434262829b2315133e2bc84ce966f10a42158b369a071ecc8888cf18f661c9c38887150e0a42c45ab4ce5876e15cc1a086e9279a41142f0809710834d9c42043eba0720faa66fc70d0f5e4e8a388c56b0e22194c3a74cdd89c2451266bc50f2066411a640c659190132ce34792f68f7b11443de4ca78e1a35dc6534c558d223152653ccb322190dee653837a99471a7c6514cd380d613540cb4ca99952222a666c691291a493a65dc05309050dee3d7875b0e4e1714287856b0b6a1c3486b924b240a1dec3a790b506f640e40d18cb0997348cc2e64cb592ba21da659c75f21ae1c342b5850f23ea4cfc0ae912f219647343a74cb1856a32be4bf83b8995719649784ca78e1a1ebc9904ca58a4e196a264c55f09c21322650c5bb2311325e9f0888a9903025c9c546498ab641c436d410d834617148cc810d190200a2043c64923aa021a4b0c69112c132567f28eeb04b23cda649c6590dc5324632c8c8b8ade28a2641c5b7231532066118dbe98fb12dc25c843922a931e62ad88f1281531de309865a9077025c3a4883a98eb068c0f585870eed31ce34f902298e30dfc164489f889e138444f4c6f84fe003c11b4c6d821247bc8604c6b9c92430c7ae42c18582392262fc5830ce1316e0208e8f01c5264e35692671325315e1da88890ae61ecc39385c30cb21d0c47c91110a26313419f4c5581ea50f2628c2c30f120b1a626c0190342465a621c2c321ee0b1a595c415165530ee3638f949867431c8bb4c3199d61b0c6774c29847a51b47344c238b2a07aa247c58703d510962478424983b03d49264c1b8ade1d3a60cd09f063639da60bc10926b53046084906e981719043674b0989d62c22604c74b0ab5300e2338a4897f71a3c263410da33204340144b31891a13942d7868d0b7a072c8ad875716612fe6082807097a72f4c5d44bf18ae2025c9734bed808641f404d4beba5d605525ebc4530d5d2f3e00694509663243448887bf11264b3a29bc5bd091a1a44927890d0a6e2442503c72122f91cb68109211140d0fc61f8872c965b4ea48bb48a19142456a4b3ccf90ab516fe2df83b516611c6618b80dd02ae06fc5e745bf97a62cc45bb8b950b7e1c649a381a3175621dc10189b517d62c844ca896704da0d241fa8f6c92cf0edc5a547198b7e2ddc5e98b31172a2eac5968b6712ce072c5eb871897d714042778b8921c62e7a5ebc75b0f5e0edc398910d16422d2c56a86e9064a08f4798496792ce25940d185a717ae2ebc3ab91d30e422d2c8f98b89040626d406e8905212a025c0c48183226a053a596cbab16ce1e949c28b2d0eb64e9c8868b4b16421ba419287a50e622b5411e87430d823cba2dfcb7717a62cc45ca81cb16ce16fc38cc71917d52f3e18b92f5212a2f3a5f5cbad16422b541db875507922d2a2dfcb6703962fac9a38bf110ee259459085bf175e1ec45f693428b7f1c842df4bf18f4a2fac43b934712ca2d9c0d185c716422654200826d1eea3db420c8bed8e120fd25f5c20317d626d43d880dd26a610642cc909c97d7080c5c089b497d316148b14bdb801e0a0a5e7cbdb179d2f9602f92a297b7055c0a9924517b3499c36e4bd7880a2eba5e9c1f915552f3e82782c497974bd492286e2979344bc8544bb987ba4a5a5c0d2f501ba0c5c371924502ad1c661f08bac8e134d0c1f993230e121c643ad85c3033616dc7c1872d2162)))) (q (q (ReplayFast.packedGroup 6 0x127414f91c1102241542e782311c39173e072849d1f3a3bcc304829f1b3e00c413091c110261f249fa8ff11fd21b2c0a086810cc23dcc73180dd131111e68268fe281cb3fa40728e1d0952296207fc285046d039652f80ff08f2051c0a58fe91caa367c07282bb29723fbc233904d1fc6120c2528a6681cb367c77980e5050a0a4c7b980b1236603a47f8804d11323f8a23cc0ff14be039c15982bb1ee63bcc23c91f90082038c62d80b31fd2173c3498fef04b2344c41246939fd2297c91884771fc613642528a6b09e2263a2e7c98909fa287223cc0e705760a140728fe881ff3e7407f91f91caa11e408d8fe90d96173c7798eb91ee632dc41b45cf9f3a173c13182551fde4aa479f45cf9f3a3fa436585cf0dc628822e7d2311fc6129450e447981fe47e472a80411f3a038c0588f7305a23fa42e7898a81ff3e746cf84791d723dcc65b804b01fe3fa4365811b0d26096c79f880b11bf395441bd08705a24aaa405d26310151a4e7ce8d9f08f23ae47b98cb7009603fc7f486cb02361a4c72a880b24c63cfc02d82cd138e0c4422f8839106a1f4482180830006101a405cf9d1fd21b2c7f886df05a628e207fca5f01c6028c0568e55024e016484382d1131e20ac3f180ff09c63fa223ccd9f1f3a3bcc130829f148a202c41b8478904b180c7f48e55002e33e467d8ff109b61af426182eb2036238446f87f5104a23d474782590436026c90d8f3f0ae206f457d812d076226a2747c6210c8e117c747469589861a52506c431007a3a7a4e5c4a52339271e82e904b1fc600cc92a8dd49197272c4e344799f3a3fa436581410629090e359927c81cb3bcc6cf8cfb04863f8c02680e51516095c506847908e63cfc8d3862d1bea1cec46540e5809a18246cf8031148a204440987d30f9222bc072906f0bba184c7f784671186020c79f8057049d41be0268d9f22ce420c22f85690106015c02c805b1caa3cfc43d90a5041d039608d84fd0a0e039482dd05b0d01090e77986091b3e00c467c8cfb08c612946ea919d04862a2c12b88d910223cfc9f882290c5a3fc46fa86d3186a093c1ce806f294a35ba836c1351fd1416605386611d3e1a0401a9058a0d704e47f44f55814e3d5413b8f3f05a218b481a8e54a0d304c406850638c4e44ea82dc6611ee5415e068905727e103262fe84ab0191411e7f486e3094a411a825c46708c63fbc823ca0d1fc529de2618a76a08309647f7503f8e763b8a81ecb69164608f456b503795ae2ec41818b22a0672e5c5d4842f171540864db8bb1061a2b5a80fcbb508222da2571ca3115c6293a7eaca5914ae296c9a48a5c9f4b04a47f44f8d84ae2ada502c07714093a6e02092ba9d334d145324e79949e29942028a4a9cef096c4c44db1949e28c42008a4a9a8728c41828303131119b63368fa48bff17fc5bc4ae384da21da2e7c13b025e05042e74a3584ba095412d8fef1cee3bca502c07915c503ce4c1807b140903c607880f31469344e9fc8f3e875f0b3416882d3075d33065188a4f081229924aec33d1765239622690b68f7331244c046fb954e19dc55845cf9caa173c70e433d8f722e5a0b7c1710b5a1fe498c8cc082bb2d3419e88dd02ba239473c415d969a08ec46e8e7903660cf41428d4302de065437d85b502ba492c38690c5050a1dfc80c8a2a82bb06cc0ca85b50df60a14925870d0ad6431402891f52742057465e82850efe40644ae4cbda84e12b20b7ce7911ba08ec3da8bb102de3a6436187491d3508ee5a6833d1cf2237411d88e582de3a7c1428ad704364eec779423b84762d32267c73f26cd08ee73c816f067a23740d98bb3176a1edc2d887531a262ea465e84ad11ca1beca60896f12d60a142d98d77047636c405e8049274244dc7de83ff03d603b4084814516462e84655924f0d222e2c48689111f1a1fe444984cf03bd36c6142895d15fe12e265eccbd1b62397265ec56b050a431465e852d172e24fc7ea4dcb9cba0aac6e5501384b63af246ec8dd06794006207912c9f8743fc3c64db184362b5a66bc1791759333666686790cf62e6a666cbb70cfa2e62653c3b5153d2e065a3842f16892bb605f80c51361237614283f4867b0cf40fa8e7890931c847928859220114de18b80dd02a50cf65a688770a6e39e40d98aad176a350c1dc81af194e2ea4395833d172e2de44248ba111ba2e2c2b7941c91bb04242d6816f20ee36c44528bb10ffe0c5c7e148498eae072c39585ad0a1a328444e93410de22bb4591433d95ae1cac5d481af0b7a17144b7896b0b6e03745bc81cb0eae33044408b81171615bc25c92f5109216442cb8493092a10ec97488dd212e0cf42fc4b81a6622e845848bb10f6a2e02660c5ad0a1a192c3df8ddb09164652653c1b3077206bc2e28bb50a1e16d4395856b0e1a156c8fa8b79039e2c8c3728ca7172e2bb48e28ba095db10243ab8b31199a2ec45768b8a994f492c83c90d7070e2b5c386856b0e5616d44b793772662329c66b8ba108ba1d24348863119813f0e0e5816f25f2077a6d8d077113a42ac8ad8b229a8752fc73c4c499892266403e89ae989301e403b8ace91f735746d883530011222e445868d0d162c7a445cba30d222c9239ac90f10aa23ea29bce79036621dc5d98b4d155a2ed42d8875302de16f46898ba91a862e5c39a94c11f862da40d7872b2536) (ReplayFast.packedGroup 6 0x43698cf919f61b84127806f00da35aca6587330e9a31e2104cd9f02960c820acd05120920824211860f086a002c114851702b205b41a494131d3d04467f8800101ca127432f8111050a08841058f73041a0a641498e1d1de652e495c8db5183e3fbc7f9904d0bf618841888fe284170a1432f849d048630846da8c1f097a41347f785fb0c323cfc7f186211fe6082c188c423032f4eec1b581971d3d090e77982ab27de3872110c111050a3fc432f800101ca12746cf822104863dcc10682991c3a012ca5c8fef0bfa18848268fe327aa00cc8cf92b904663fcc1b586e71f8d090e6cf800101ca127425e8f3f06223fbc2fe825f209a090a188c00101ca52e472b422184423bca121cd9f04863f8a110c111050a0a4c7b982ab18ba3872088cff10002039424e81111fde110c46888d52086414411083111b3e0cdc79f83911ee623d43328e55014e387415d8df28723528c15786190c363fcc7f187c127763a7a19bc04519f233ec25e80631ee623d472a8149206a4aec04d92ad034e15c4478431184423fc4072849d0886236482a88d520a21fd47bb8fe306223cfc4618fe886230004072849d097a41347b982bb1c3a029c01680ce84433fc4072849d0886236482a88d52092234482180011de60a446cf82211ee623d472a824504623872122c037141508c602f820f26aa2722110c0e5093a110c46a90491de60a446cf88d920aa234483f800104423cfc12c941924f6387472a82b31be5088677982911b3e0004072849d21164ab40c68e1d006e47ac06780a51caa0e74a0d93d6831b0acc8d741119fe20004072849d022252e430a8e1d0442367c9e494a31ee6029c9548f3f0cca20ac82a80cf019a00d401c811b1d3e3f8c95e924508f616cc0c6809e84430004a5c8e1d1fe2039424e802d0442185432f84bd055e3cfc11b90db209a082c312804f1fc63a7c211860707020dac7f981979f8e1f0437385da82233fc400080e5093a3bcc0888d9f03a6387401b819704433dcc05380cf0fae410c47a84071caa21eca20419781ca00047f881111b3e074c70e92a91e7e065c72a87e51fd1065e0a4805f032e4d548ac809a83a73bcc304849d27de3dcc11086091392117c23d8fe91fc64fc401f87c30861044677986091fe2044470e823103a63cfa118c03101ca127412b925f1022415483441d39de600c430480e5093a21ec72a811d20ae3fa2088c6091fe203940888f7304623cfca20805b04ae18940e982448463182424e887b0443395447a882d0f924fc47f4411180020acc0888f8d1e7d044600082b310f6395461a83a31fb60bcc512400184623e74072849d08fa3fbc3628fe90dc6000470e82a5027604447f893f91e7e097451041118bfa110c82b88d90006415406640019fd211f47f785fd1f3a1b14000823101ca127408893f91e7e09743118221050a32dc64c8e550722206c457864708c211e2110c8370fc239547b982b71931044623e86e31fd23e747f786c504623fc432f8111050a32dc1108f3f04ba0b6434a828b9be63952110cff11fd20394a58828a82233fc432f8a2d08fa1b8c7f48f9d1fde1b141188001008a0844072849d0b9e110c056814500be23443e48029115a20f40888f3f04ba0b64717822109da0c42088c05f1fe2011424e8cf919f6026c95d845f26aa15c40d0864f02222bec7f1833720f1193e2fe844311aa41440df8a0c88fb000411880e50c2a4f2423e84b7104a491223ec2310002308414286151f3a039424e80dd056e3dcc3308fe90d9652ec960847d1fe642fc74f8605248a1a047f188d520a229ea000cf9d01ca1274779829f1fd200047f7864f1c3a04ec01b90611b99193e7798f9d00023fbc13186e31fd21b2c14f823101ca12743278f3f106e39540a286928fc3198416691bb27d11a4e0a189908c9f3bcc7ce80010dc63fa4365823101ca456414f864f0d2619ac66c8e628c9f08c40318f9d1fde098c7f486cb053e039424e8ff10b9e08840a282cb88be026a000cf9d1fd21b2c779829f0c1208c4072849d0002387416584b7027600dc92280d120ae16cc3f08ff109721f2424a86810cc246cc7b940019f3a3fa4365823101ca4564779829f0c1212744058f3f04aa00047f888371caa193c7b98661059a1a0446888d52086412420380032381193e3278c98906f1b2c09782d719120c4451f85ca8c9f039406e866b016208547ce8255046233e467d805f19a64b2ca30847d125228844e492bb0ab600a432781bf0dd64422000c255053e18249f882d911a2235483f904924e200048e0480ba55208c2349c2c3145d173e7f88fe901ca0a2e72a935b14ed08c61188d9f1f3a039424e85cf1c3a00b4152813301a21f6c3f087f50f923fa425b86cb00a6172c349828b1fde17f4133928a85173874152802d01ca127409980d10fc21f243eb87db0fa2410c1458f7300a6186c4058f3f00b6096c041845f209e4f1c412d2c128a5202e3358627276a0a0a349cfe91fe24fc430293ad1fe50a2e15286611eaa3fbc362828a8b9f08c47ce85cf050a32dc7318ff1209a3f8c3038d9f01ca12746278fef04ce090e9ea8f7726b2090a2e7cf9d1fd21b2c2e78a2f0dc6313c11845cf9f3a367c7f481410d9608c407280dd056e26447b986df11be367c7ce92631cee3cfa118cd9f1f3a3bcc130803101ca)) (q (ReplayFast.packedGroup 6 0x29de9d4879a947f3bb41498f6e947328e412c825f1ab1270671e82931c8d1f566ba88f51a8103ce07987d500fa48f44e040f380f601dc91e80f2945f35d46cd82eb1a8127861728d68933b28fc4ce8a2f13c128fe4ee8205133128e67768d9904ae3ce23e2c50f0f8928ce7ef8d9504be3cd2517c20515ad1e86a3a85c325661e842a2836c944b3bbc1788e3c9443379c1558eb2943b38641788dc0941b0b2465a4a0b9dd60aac70a4a059bce048c7214a03a5b612a42528e1293cb3cdc6b481291c850b5616a8f3b1e2a0bac72149cb9fce3db417582e51c9e21ec79b42d593960b541728e5293973dc41788e46938f3db41498eea93233f9c1788e4e904b3acc1498f14848b09144128001187629823ebc6e11e3d09164c886e3048a24a445689c70fae17424e3c69b0d3e222432986970f860fc43c449a981621ab24c8c245000224c423c86e311b31de438786271187230c46c498b97361eb45cb498995b2202411e8b6a930f095c6c049858d823e5a412c0010d92298441286e291b323643bc4983a55e2f6c62140238046066c0714825944e2092494c211042a173247cca5f11c31eac53248df8e1e4aba46cc5cd1886519a461c2150cd62c1a305c60b14c5209641280010d922982456c5cd0cd632e243ecd4314c11bbe10890cb0e0e0dac377483d8956379a412c825048a000423c8a31107a0cec37143f186d62c0219dc2111986194c1f887d70422330c34d8653218e23e434b85d10f861e246278b0106720cec370841723e20414166483d800211e41228697197120965188a1b0602263240dc81b04aa0974776481b9d66098c79c480b9e6e129479a4809a7062ce23fac2851b190bf617e830715751f869d685f28faf1a7c44482110ca60fc43a186ad1602007c1b593da8fab261c4c287a913051f0e108870721ed14d62e285348f8350fc4dd45f7802e09fa166c5f71c8e0b3472145f785a217da3ddccd1156a309a122c6df048a00047cc86b514c11e4e50780f113151b3683c85b70ef21df487b916281a3014c25d40cd819a000c06846959526414a349c5430a8a18e48d14665876e027a327d23d1715191e5cd8b9d0f522e5a2edcf3d1e6a146473645d39a6a12ac6ca45d1858e280c43b45cf8136027c2b98dbe88fb0ecc188447994be298c3d48a64888709746b4443584ce096c79c4079886a281403c87a915c910d64f087a913c9101e6798ce90a32312a19bc7671b390cbe95b8b26863b04f491a43118c5a1d3481f429194660b4c1688e52848b00043648244851720f418942458dbe2982112c2251ab2099c776422584c609846cc420ba932098412a8d68832f171c5d8415988c2272a08bc60924b62912087c11b021d04466eb832e8193032475940e5a25e1742064c29f1e3d0296020814b28c100fe22f865a8003044400080e5093a00fc7f785fd0106387405280c91b3e3fa425b86c30c364134a5192c1050a41647b940c9819202940728001022200fc7f780831c3a1274016825f1e7e498c25e94711caa3dcc7ed82990622417c9fd40c9814a03940008111007e3fbc04185fd093a03246cf93f9008a3cfc3118fe9096e1b0c30d904d29460a147b986610fbe1a0472a88d50292017c3fa809b08be191a064c0e50002044401f8fef010638742fe802d01923cfc7f486c3026a300a064c0e50002044401f8fef0106387405292630dc212f472a8f73015604740648fe3076641e2052c03f1fde044477980a51516096468940a581ca0004088803f1fde020c70e803705561274a0c881120aa41ac06840838bfa12741108f73041a19840528ef300960aec04192b9046641347f98fe30846033c6cf93f91e7e188c0cb40cfa09a3f8c12f8f771e7e21cca3893bb06d61eec74f8fc706c230aa041c0a51de60aec1108f730bfa020c6cf814b27f23cfc8268fe3063a1ac47f48461022e0a2a041c0a51de60aec24e80831e7e3fa446188c910ea3ddc23c408380e618cc931824f209a395402b8fe327aa3ddc019887d0faa3e9404140a584423dcc330849d052602946cf93f91e7e09649fc8f3f0c4608847b982930cc217f43ef8e551fd21b0c34088d52092470401d941b1d3d02962fe849d0522204c3e486810d863fa201fc11100020394369862704163cfc0ac8e1d007e44ec21a80010222185419b8f730532029c33086270da644ec22f80e5093a33e467d802d06221f6c3eb873b20a2410c1138815080e3f8c72a82e120f240e47ed83b303d2105a01fc22501ca0004088820b1e7e056470e86d3093a3bcc15582571b3e00fc7b982c90cc209143eb9043102a39540a4831c807f082c79f82251de6095c6cf80e5000204440ac8e1d006e0aac31386d3093a30141218e55204a0174052865b019e184c3ed803f1fc5090e0a4831e844b0394000811104163cfc0ac8e1d0c4e1b4c1128ef30c2a44ec19b8f73048610d66cf847b096d090e072849d00b600b412187db06210cde157866b18dd0c460538299019d090e22f87d129863fa2112c0e5000204441058f3f02b2387431386d3093a0aac01b94191022415412280d11ee630142698fe9096e04d49228d9e82b352e4779822504ae090c6cf403f807e0562121c14b0d990896a5c8ef304423dcc14986270da61e4c72a85d3101229141128d9f1fc611ec63b42218cd60632105c1110c4e) (q (ReplayFast.packedGroup 6 0x1c1c1f84077802a019c50682111a45005600a8067141a11e43e080770da604c417292c10c360b5625b883c8263379c6b481351e6d01de19789e100ee2ba41da8131040640f46f3401580ce28343bc94bb00ce28343bc8619045a084416a86d30e1e41e411c8483001a003c00a90710226125c34e8b0685cb344412f8d3505c3075c6a642d58c062784172813f27e508b618c8067141a1f7c116862f0d260b5462d82e10f32170c02287e10b9d0fc666182110c360fc483c46938b860114108894928461c9c3f0949f0a7e173a317c06706321f7c1168a0d065e0b5462d82e10da61f0402294bb0f76106439585cf0ade527a116c285141a08443178949065e508c59189a5045a1a7c0918b1f09e23f9412f89e4845b08445ab836b045a0e043498d208fbf0c641428067141a1de430194bb0c5f1ac416a86d31cb218bc6f38f1513ca35a479b85fd005a029c33084a925fd18be12f8c2a8c0728c42f1cb23040626922e5c6150db10fbe0e98a0c841334d46e081291c29074e511877880cf019c15983ee80cf019c0e985cb1e7e3dcc0a38e5505c6052c6cf85e31de60aec95c820910ee1de466645e384ae2aea2e5c1d30296019c1f782bb0a86033c3bc874319a22b622a1cd8d032e31fa1f7c067063508861db84ac8413127479f94b9209a3fbc7f188bd0411074e033831e819f39dc56c408395b22b5c3d58adc80cf019c11082b3019e3cfc7f88083028e39547f48aff05e2130c26d8b1e819f019c1598221042a033c0a3814b142a1b6457f94b909b608bca04832f159a26440e98d12845f289c36c41d38b8e2ed43488ba0819f019c041c2b30631019e03394b90576012c95c904d046640540e98f3f1ee63fbc7f98fe31caa0b8c041814b0db23fa46cf8abb094a033a041c2bb29723fbc07380830db1074e03382bb009608dc2f192b90ef24054119904d297208440e9814b045e1c9c1db874f27760dac25685430a8e442403889e6845f120c566832f0c9e28cc72c8c8908ca08ba0e9c06705760c62033c1d30da6019c79f8f731de63fbc7f486610c460a4c12c808302b22adc3ef8fe3062e47ec72a406783a61b4c3588067028e052c18b829510ee271c30185c7157d019e0e986d30d620c64142862f0b861a7c34d87271796037c03393e30b962aec62d8ae51cb202942e7856f0ab6019423a89a3037e0fba2e5cc95014a265c2e381eb2982161c2ca85990ae636fc2ad944b08b9019e18c81d30c5e1b4c34b869f0d362f2c06f80d700cd0fbe2fe8e972022172c4094067852a1c9c66185c306320a1448c9437022604549e8806700d62cac3e283ef1ee21d3a1f7d38b0e0e09448c083ef112d246614a8727133a15cc4cb89190e9e0edc0d18cf1038a07ac0e7819897971a7c3698bcf23ce2f2c02089a328720ed405283b703d6105c44b4bcb979e479c14a899d0ae6265c0d18bcb038918be0e986d30c5e11e45668c95052a1f042e3812d29820ed41db81bf207a23dc7218e6d02f227248fc8bdb086e2b9a317c3190da61de4682870b1eee035c06f90a90b6e3b6c0cd85930b2e1d7c2b78bd7289618bc5e486af0036350c4d14bd78ade4e2c8528bd69eef3d5414a80a523f25342516cbc9215216dc90891de83a728b4a208f3f1ee63bcc7f8829315762c8c43b825704b20c5c6cf8fef134a074c7f484fd163928b65168147062e0b5443b89c70b8e2c8a7b8c573133928b651686d91ee22d5ca1183b7128a0b942e394c09ee31b6432c8a27065e2b3432782d513921f0403d89e09eab286c773cad70406266276dd0a90ef21c342db8597230612ca760c06d1ad53a3e9c08b689cef2b5c3d68ada9ca3280c31386130cb649cc3564e2f8d821ad47f54dcd875231e26cac14b008249b26c6c6c718fd19a631386ab0d4e532c334914b20e931fe63f8d9685cb3cdc7b682e51fcd350e0de87371281344e79d8eef04ae366a668c6c70d823f9265ac6c70d6a3f9a317c5ed0c5e52bc03092c90131322e248925c93c335d44f08d9a98ff3bac12b8f3696733bbc1498f708247365c69a81231a8126464c88f3681e703cc7f58e5105e63f623eac7d51b35083e034820e95bf3dbc14c8e1694fb32247ef84671b290b861708b38907b20f451948258d6229f47ee8fdf1c263cd46ca8a33104929f63588483107a2b3434f8adf1fca08bc79b8e150c0200b453e4adf99122b7a41ec483107a2e146448c7f1fc9322623084631b3131fe117825f1e6d31de9338a051361300e88284a914d928165028a6d0246394412c8e3c94db376412c8e16904b00b46014603904a270472c8ae505c6180c6ba812908ce29b2637cfe51dd609946cb48af8296027a2e5c7c9115e1914311880b0b950fbe14a8727082a31bc7758edb0b8e0fba637c99d0ae614d46758cef02b233a262dc0bb184a0b8c6434acd959a2b6a615cd4105c635d2170cc2b1c860b847234c2b85da0b9c78a4c279ab20a4c6ba4bdb9392322c9f14b399c9a3ccc1718f6895cb3b0475982e31c792a4e7b482931dcd047e08f81311a8120f65198a9310792ad670982991ed52a4e51985d304be12ac70b499f8ae60ee2079c0f304ca366c6a082f31b2503ce7778e3d05e63b9a03cc0f3133e01e456d4a398c46180c32291e324b10a5651c829494f737041558e3c944b092c126801718fd287650e82ab1449) (ReplayFast.packedGroup 6 0x30849e492c1059e0dac32c874d0e760edc04e801d00c2019469087c50ab649142038ae6846f005403380bf05160954088881b028a1b7c7758a150b8e1d0c46c82371de10a2e371828b29763e6c3b3877904122eca145c111028a082436f8a150e8623647cd82378ece2eca104c5c71f29074e0eb8e00817f019c00a802d125209140e9825d04b636643a18779066e02fc029804b096e174c5cd40bf9766097412d8d9912e625d43a1811b278e02fc1db820115d1074e1228d8104be3e5c30a86590e9a1d0c9608f9b0ef239fc3b38b8f00fa27fc1db907916a214b466b40bf9b3a181430a86b1278e08dc1b582851b162c043738d9b05b2197ca4d828a80cf00541228067017e08246b494bb0ef2074c79e4209802a02fc78f84350cb21d0c3bc82091e7909de0eb8de6817f019c00a80bf0dc64f2432c866483a71d9c5d98203137502fe12281d3017e360412f8f970cb21d0c7cd877904131d9c4dd807b171d074e025822f03a6097412d8d990f120edc9d68337139e27fa0e9cd8104be3e5c3c48659076e31244f9807b0f7102fe12e825b1a6a366430a92c105c101fe2c3948680cf005403f8f1f00ce3cda03fc015256a0444708802d008201fc12a8cbf1f2e1cec32c85ce80ff3b3c77580678b8e050c4db402d8416261c767401580ce005479f8e1d041202fc13b82a71de6046c56c8ad703a60a141578f731576029c1718e550292367c7f4802d00fe12a43ec87ce83a721dc0e9867915b50a9e01b941910221f4c56b807f1b3e052472a82a71fd101fe08d800100b601fa13bc209002a3b9c00040bf8412005400080671c3a02fc18b8877055603147798e5715a102fe3588209002a019c70e8f3f0a863bcc1f782771fde188c2fe8645119222c443a89990bfa000405f80c10722416a2a1c6b1055628e47f7865915ae26647f48503159d0fbe70e8d9f20da2662104c067002a387479f80010412150c6cf83ef008a17940a48e551fd2075c3f28e9f1fe20dfc0df92c127420ee42568d7f2995179670e85430bea367a1f7c0151e7e019c70e82090a86367c0008ef3055600dc30482591fde1d0c18f81491caa3fa40eb8b0b1d3e1f6c54781bf209208a41a48be71add082603380151c3a3cfc00083ef0bca367c10483ef0beb0114a3080450002075c4cb8e9f28360dfc0df93a103d5179600085e51c39082618b82088a87000412b825f0a863bca104d3bb041109de3588f3f0da618546108fe91fe2528c14286250cbe3dcca2080a704ee2694591882d09e24a322f2c25f0a873fbc30a92c104110fbe79f80011de6095c12c8d9f1fde1b4c7f48ff10fca3954a0d820983ae3a7a08fc11f041108be46f8778826341e438d9172802b019c00a8131045e1e9c2a185f507de186c108842700a61c9c349949f234a179483c85c3196a41d481c847b076e053c0f484ac87df005411781310bea186c3d38211084e014c3938693293e46942a183ef00ce180c33691768d2715ac2b7904e8cdb298430d87a70e4e170c2f29075207211ec5d8814f03d2191e0fc8aae8c07161484045f587de019c25b4543802a0c7a1f8c20317610fbe00a822f019e04c403383f11316280c83c83b30f8e3a3c11e83ee87e3019c00a8131045e2e645019079076626241f7d1051e6d08be098801500ce1de438786cd20f208ba16acb2516521eac591422f8e8608b66688a03173104c6116801502621e9c39380cf00ce283425b822f05aa33440cb8c9485ab184c83a847b0a8508be3cd80b90b0a12e2116c015063e04c40678067045a334464a8c03173108b63d38727045a28343138c05045e0b545cc422f941a39444c5422d8f4e28343cd8cb50cda2e64404822d140626449188c028263019c5068215002a1de409880830eb645e4335893d15b2425c4a18cd0826301dc3bc870d0e860fc466885f51929005600a8131055e2fda098c131002a08bc18b9213165908be7aa8131002a08bc18b82e5842a484c691422f845e04c400a80670c5e330c10a94231a460a548ac926728c25342117c131002a019c66182152846348c64a8c0318ed04c6117801500ce0b94157904d02610b961178479159a00540338603062e2bfc197887714420fbc25c85b30c8e1b4c8d982e51636003c00f83b704b2064c7328e5c8c8f0c5c43b8a21278a28721f7ca2108f2191c1f780c50da629b2301c067045e2b343e080150c061b4c64a92671409180e1178067159a1f043018319096e1b6432c864f0e861a4c922809f0b660edc9b1469380f60cdc63f8503176518be2c391848c0711e432380c11bce29b436983ee845f00543bc822f055e288a117c22f0ef200540338a1b0e1e1c345608ad502f23d5418b8aff10ee4d4c6e58ad1107e280a1f8ca03045a48448d542e594420c5c36991b31636252c12c8e651b9508be03382e5045d0fbe16a86d885cb1b4c64a80771806171c5cb42d5940648c4116cc7f220a08b412b84a91bb108b62548d3480ef42a42cb9352802b019c00a8a0d062e413425b8877156a046c10880770262330c393942315be180469188251406307c6da8711076e2e544fa8a59277605c45614131896e280c3234077802a0c5c03383ee802b3d541168067141a005402292bb00be026c2b88659293e155423f83b720f100560338a0d0422005403b86d30d2e1a6c66182d520f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5401182130c5a21ec9548cf5186a2cdc006801700de4e6c3d3877921a204a43868741234e438203cc31b006b0054011830f006a01e2079c3a301e500d601182b3062e00d436c41238e561f1201ac015042618b443d92a919ea2cdc00680190f3e048c01a833721a24724094922b140626c2091cd971b36350409184c3136501e600a802305de01e436c411d8bba177c2fb824e80f3008c00a8cf5002e09ea011c0150262498c370807900460b843d34023802a008c50681310c66093c006822e80f308dc08e8015004628340988633049e01bc00686e124c64fe418b86d3045e01e211bc11d002a008c50681310c66093c036806f0dc2498c9fc8bdf1aea2f746a082a705b23664360823716490b6630a8d6a854f4fe49318d41062e048c4d2823785ce08da08ec0150046283409893f910ee41346008adf023a2ad42328a03096e120c5c24131802a008c50682a705b20c54717832115b204c43d391770e4e0ad4115949f0ae615bc4fe807d171904c6506877900ee04c41164321854e0c6a16cc2a7002a008c50682d91c5e2ec41908063008a4ac431a9053293d0b661538023141a0c5400a42a7854e00540118a0d062e300436c42a7863e1b640118a0d002a18b418a82d925620a9a18ac2130c5a185443d8b3718661e9c8e4912f18be2c1a16cc01510f62cdc0118a0d0c2a18b41098cf5006a003419b93c70ef247248978c5f25c50a9e00a887b004628bc09189a4825316dc8e440238046005409493f9054e334416c42a7802a04a43199035025200549fc86330046084c18a8317049a093c006806f14a62b24153833b187a08cc2ef86af03e60ec4256433b90ee28fc61389c708ce0b849c5864e862b04a4358801527f218cc0118213049a093c18c801d00de2f3c14282bb093a28b418a807980f207cc4cb4079876a4e2c03c4315a7f235d46ac8d410cc2182434088d120864a3c11bd4711b2504a601181291c5e2ec418a814b046d0c5671782d995b22ec418d82bb032f171c63741298db2008e00a862d2562005443d80230d620cec65a402385b221dc18a801510f60e440948e4700460c5c0cb8e4e8047005443d8e530c5a084c67a8c39001a2f3c3d08e4d00460ba41974391802a21ec369833b8dc219a4170c3b503e612b2094c129062e0b845d885c7139504a618f801510f62cdc316821319ea00345e78023066e04a44e59423065d0cdea0487c0862b0c543698bb10643171c6cb4315a97235643048d750cc20b6443b801510f61f54517882d0f921a0424e82e1179e33d2170c31716490b66a5c8015050a0b8418a82d9184d0c560a58d950cb20c82170c6d306350b66a5c801510f627044e381291672130c142887b05b2171c5d08ac919e90b66073935b13650a86150931a859f07e41008aaf286627f2166c20113010a9e67e8a2c85430c740928e4885370aec8d04237846e26e2145cf6d0532385212ec1d7137108de1018a6084131d6c85441d787e2298208ecd35053235d2032c823298100c60188c13148900d601a8e15023a393a01ac1350252370200ac015006a3cfc7ce806503ae3fbc362825d15b1075e00a80351e7e01947ce81d715b21b2c7f441d784aa096c51a8ef31b3e0d2430a94bb25820dac7f98e9f1f8e1b9c0eb845f08f61bf47f140658dc63e7432c806503ae2adc1048d9f0dbe3fa411b8e1d058e12a441b92671ca908de7f48f9d1392395441b849d208d082632c81d700ca1ac47f48141062a20e48249051148a37547798fe320ba413c83c871506fe4d9a0ebccfb19f2095412d8a351de6367c1db80450e9a1cec05fc09d00cf01848184065850a0a9414f8e1d189e3bca01ac015006a019c03280be83a71b2461d4067802a019c37140cf859a51e2064c045255d02fe56c86c91309019601a801500ce019431380cf127a1de438788c280cb019456c4067806a005405f80670cb22b5c49e8acf11b22b3434f8ad3157613a47ca833b115902fe00a86de80cb1b2403240679dce0912011d0d100462f2201ac015006a019c05f8f1f0d92074c40d94bb0191074e05f803503a502fe0338035002a075c104825d0d92206ca5d8779017e3fb2104cf970d82082470841d780ce00d400a824503ae4f2411b83b70d9209de4fe8201176108de03381d7006a005461d8209a9761de405f8f9a83af00d400a81d704aa1b243a187791de21d9ca748eea83af1d0c3bc8f9b0ece08247ca86c7178d038614280e080cf00d400a80671e3e35a421a81d3802a3c7c364874301931de479e80bf8ece2eda033c035002a00b403382a104ba096c6cc4067848a185496080bf04b63534033825b0d92012c9d68779066e2eda05fc6152582091473f81d300961e249d6822f07663e6c7478767047a2c9a033c1d71a69019635a8f98806b00543718277002a019403386b11252032430a93c9069252ec05f92c106d63cf42e88de71cda3ca43b380350dce0a6c36f82370cd648c425b8603084e1bbc2fc40c9822203240a288770a6e3cdc91885c710162e5a13bc01500ca3c7c0338d69041610d430a92c11cda005412286b1017e09da11bcf3d1e6a176c2558902817f1854960804b189e1e2415b80dd275a0a141a4836b1e2a3cf479486610ece1814373867f11aa23cc37f85172106176a032c0150dc602fc11b94bb0ef2011400a89290c2a) (ReplayFast.packedGroup 6 0x22cc45a882f10b6221c325890107a609c4245876d04de18140bb89f7204a1144860809f214905de181855d123e248c17b80cb01f203d431e90e5130205dc06e851d085a371a205c6770a1a277448f89f30c8227ac2008303014d0df689984a885630fe401d872707aa159420585a505621ecc04282e90402292c52e8a1b14ae067403e8205131a2b1452d84e92486113c45a88b71202442c3f8876d15ea11b2174c7150ad61d3a158c2b10402298450d83d50aca19dc52c8a4b14ba16941bc837d258636c411e8303084a295c0dc82e9040a1724285c98d09de438c52d42e98aca19dc52c819d125e24ac2d28285116622d445b88510c9624043f8839307321db410286e70e461814339898d0caa231c06e9055102646a4066851d05d23a743ca8ddd1bbe1af46f0442580fa42bc3208269104222fa158d13328a60804530867714b108a633c89fc819713bc347922c814f072c3aa85a50b72140485788b3116a22e433a867310b60e4448088eb28220f4c3b68cb30d9e1b9c137842480770fe414283490e9a0de4899836906fa1d2405389ff124a24844f789dd1a4227f433b8c3513d608f41818ebd1cea3d6c793803b0c1a08a415882bd063e204478d8df10236415406544a9a8a60b82053c3f906d20df41bc874d0692029c100892d12623482213d4530a5a109c22380131a41029e3a48c35258608045258a6114360c0c11e8ebd1e4e0ac415e831f1e3637c408d80a688fb080452741d38402074a222c56918f110d60db90cd0b91102e1008a62859b00b4166898c87e3140c27e8b8487df484c4ca855914ed0eb61b48a8887231d540e5888686c705a486b817486c309646b8433b885e05c46ed9027241107360e68a4e82a30fe418b92f5209e054219cce9914c10cde3ab83d286432ccc25b431d93e2447c4f743158c82220c584431383922a82187c7571f0504de09b942f1a7d04de09e812b026e34ba177c88b174d0ba671086c31c3d0b8673089fe85bb27c420289ee85a30b4454b8b6e85a3102c16842d993ea0e244f942d38eae2282168d29d153d0b3e1db8a0085930edc4f742a7876a292a148c3b713f9029e0538b5e84ef2a440d78415124d09761928362848b35746a78351001108de2d490a2845f296c4c684e714b1065e53e8196845b232c4e64015802a13d42718b86844b00cc713420b89ce13f45d041f3812e12b20e9c60b14c1070e0a293e28197029c06541b98e4e306a032c163067d00b60168064832f3f946cb84651fb9027e04f92bb0ade011c23f417b8f5225c2098d375136d0206008833e80f3010c58c406f88f6011c32d8445037218a2016c2052981008e0d18996802b2e2c2708ba0800b00b41058f1e80030054002800100460c3c25e8f9d1fe21ae40378b2505ba0b7c7ed82791ca901be25e86de80030054002830f000100761558e1c8003008c7f88015000a000455d801d0d661a347f78add19ea30d400b939a803b2b6436c8ff110f633d472a806f1fd213742618ad28003008c7f8801519f633e400086b3003a3fba000c023002a000467d8cf900f22a2c95892ad0c6a0e9c63c81c30db209da03cccfb19f200763168c351bea0202002c00500463dcc00a80791fe218cc127801d001a498c10994711caa3f6c81782e7022f078c54a40818e9a373203cc6b71fd100d601a8c34800b008c7b9801500f23e7465b800524c639541689087208620d4189812f1fd1001603c8023000232dc43b82c71f3a3dcc00a8ff105a6045c5d88131023603741898b99107220d43e8904302f6421c00180051caa05147f48d9f040213d404041318046005403c8cb710ee097408bccfb19f21b6c23e8c5080f3008c7b9801500f218cc931824d1caa51c41ce8fdb06c20b9c58b407980f2008c7b980151fe204c472a82eb164a008c7f882eb0002045c70e829910ee0c5c2f141319ee60e5413c839d1fb60d841748b16822f52e436c407980463dcc33080151de60a4c43b82c9058601e431993f9049e09346cf8117151651c41ce86d306c22dea03cc0231ee63bcc149887705860b243048661002a3fc403c8681093a04c4592831f05d6142a08bc87715b2045c18b849d179d04c67b98ef3052621dc16182c9062e2f3c67a86d880f33fc414988d1208623d472a814710f61b6418f40238046074c0988023002a01e42e8830f190a0e8c4694079832e04c400a8079056e0c3c596407980f2008c12281311762005411292630dc207cc3234225990a2c9413c80f2832f04c401181110b9a02c435691770ec632e2098c023048a01e45d887a7002a341410082cf13fa01a41da824a8253179c2f88c3281e70a4463540e5844a3b3c6c082651f2d01e601186e300f2008c00a80e5061e1742072c01500f218cc011821301ca1a5c6618cf5186a0c3c00685cd278e18548638dab0f860ce2072c0791352005403c92630c66008c9588155002a33d400e801700f218cc95880230b9a012c32992630426039456687c10cb20c74327807b1b0101e601186de80ef10245da40358c5a33d40378ec080470054011830f006a005401184bd00f204a4717831f17622b6403b8149032d01de7178ad9002a008c59282b3097a04c407980632562177431a80770b861e84a3a939b075a31e4007905280ef1e9c3bc870d00ee46ac1164131802a234c0114129806a)) (q (ReplayFast.packedGroup 6 0xc6c43b89fd13ba27ac4f789f102e60c2411e83dd0fae45e2136c87704da1054100817382e627c2136c31b0076080443b89fd13d627c417f826c884b0f745be426d87ba09b47ae842524263e62114c20110ee08a44ff446f83b637a2212c425278a3d72213c09f07d221da212cf9105e63922177c6b105dd0cae19590a882fb0d540be43fd942a1a221fcca1511f90fde3ab926887eb1eaca48402d823600b217ec28505f90fce01d88dc875b15bc9b943a5828a3a6a1c8c5531be90e3601d90e8871300ec1c6437d80760ff21bcc03b07e90da601d83f6867b1d741d2433b8c9a315a19bc3491089066e0cd84c4865b4db463e427387c209ca195c19b0e590bee28a8c4c85ef097c52442dd862e205a16cc29928290a3e2078c54850f0a1c14742d389561aea167d0fd1ee9027e3d28000807700ec04f8a5e84ef12448ed90f903a2073c25a802884d3102419b403b876e00ea044c559285a1e7201dc2690076027c5bc81cb07e621dc4b5896f07aa27ec04487b10e122e5c13b8ba906761fac5c5427780761ec43ad809f12d625bc38d85b5240a43741d640898076027c5d883f310ee022405bc67b172d0226044803b013e09a425689fb07e602dc1c48ba902e221dc5bc8b2304da2ec417f8c18811309a42568277013e2e2c4fd809f01122de2134c3b7076612b401d809f07e62ed45bc8b69080a21dc5918419207a291c136826885931eac559417382e62802158c2b10a022dc2158c4ef09f62dd48718b728523161c8e341efa40207ba04fc3b7013d074e2488aef23b62cca05bc75b0b8a2bfc1f7899504f602dc3b98a42813f074c1d9803b059a12b4148820114ca24c449691790d0e0ac448593250fd6027c7ea42b18076074c25682cd07660a441008a6507e61ebc1f78ae3149628c443b873106360bec50d429180760fcc43b8a0113d627c44f787af07de09b4148890b264a27dc4fa873113ba138c11e8f18852300ec4f883f310ee27ac13687af13de27ac43b873106360bec4ee41d380760fcc25683b30f06106452382cd0eb20a44100892d198228c45718a4b226e003412581d314350a4601d83f30f061064523875910ee0b744f5892113e227bc1369137001a092c4ee81d3847a3c5a0b9c9fd13d6274c3d582d2807700ec5d983b713b200ee0e9803b02e62ed20e9c3b703a509a62f58f1683a7074c0b994c083a712b40b989fb07662da43a987211646103c0e98fc10f1d074e3438691154a2e820b9c3b703a60edc0b989d30766292c3d48a31081e44b4487885504d105ce98683b7095a074c0b982cc84df0c5c06c94ac82e70ecc3d483f902e600ec1ea822b0402292c88f890f10aa292c5188269a8f6286a115c3170f52248449282dd13a60c740e5890d21e20cdc135822b083244da115c22b01b20b120b9c03b02e62ed41db817316f205cc01d87a713f62ec4591915b121e21541d98fbf16d105ce0b98a63076e238a0b9c3b302e5074e01d8a65040228020b9c17303a6293a11bd0ab16aa28c20e9c3b7261905ce110803b0f4e074c0b9829083a7074c3aa85a5046e39e4525912d0e42244c8f988bb14ae19dc52c838914ba3274283850a846f08dc10082c8846f1d542d28721223e10141008677122647cc45d82370aba16fc1db82d8846f16948f983b703df27d413789f283a7299410082ce82e70804530403b876e00ea0b5d34f126905462ae92a481f32a7c11e8a9481ef080c48d40c7a60e16fa01dc4ad04ee00ea042c50f0ad631e201dc4ad00762de401d89fb0e4e031c3d9809f010a52fc56b8b8b00fa1ecc5b4819d17162ea452f815102e252845cb40c780762ecc1fc94c1018e15bc52f8bb116d227ec56b8b23080203dc5d480f9067a15840b8819d01ba180c25b9177085a376c44e88a5105e1e040db8073029e1a1c0768f7481f303e45d084512182042426e85990f2a07ba07ccb6915ae14345918401207a16c44b7896b0b7619dc3478b9701ba03e425b842d1bb62274417839109820bda07cc0dd0b8612dc21d91370f2a346c1b68f4e81ef0e2433b8b96818f297c4fd8b8b01132ec456b864100fa159c5b4819d164640f481b840104d2207440f88510fe622141cc81b70a7605a40b8846f175210b4a5a403b8e4e00ec3d280c713de2eec04f8085095a27e428689f313fe16945dd89d30f4a16e41ea89f113d61d540e5840101ee27d41018981158a27dc044848d141209cc4478d0881ef05449ef40c780761e9439381d3013e021425685650f4a0fe4142820114ae24ac4978a4b14362974518807d033a08144c68ac514b6054452c84c9294208dc07c80f702e605ac06340858cb202120e9c1d3007700ec256409f8f661c9c38a856b0e2217cc8998369084d00ee01d809f13e105de28084ef02ee27ca04fc47d007700ec39383d507f20a1415889ff1246247c4f789d313ba16943aa81cb013e27f43d9808505d227ac4f989f9047a1434195837d11660cb4650837886fb490c1bcc20313ee2b144c0432d8802072c45988b510b62404a0882710eda0cb4425432b8c3e18fc1268f56813f0ac44e981cb13fe1d542d289dd13de0fe401d83d506fa27e42ae867713ea102c13788b512021db43798379226627ac11e840106660cac04f426f840617244c084ef02ef438c4fb409f8ade19dc4fa850d03961d542d289dd0b72) (q (ReplayFast.packedGroup 6 0x2d845c791d322262e42262cb631736474c8898b9c85cb0b941dd44c192b644f44af44b582d205e4172896507750fde05c857303de22240d185c5093a1c642df837902f20fdc4ea84b50e4e2d5c3d9842912cd12d64ea94850832161c2cc81cf226e482c9f343f78ae622240d185c505ca3a7c0e28c4b07761ce42f68a86879302e401880a703de0e2c0d185c50b4e253c4a68b3f168a15cc5a48ac1248622cc855911f16a61c9c5ab87b328ee2c3c214823d193e156a018c03107ee029c1c580b9034615cc10183c911ed12a63a488ce879326641ec89ab1372072c2f1831d063e0c0c1e4823d1e4e1d543d789ba87ef00c405382ff07170ed405c42ff840623dc7a489bc814f0edc05c405b8052405c5fc4031814e0bfc05c85a70ae61c9c1db94b70f5e45e466f947707160f6400083790062254c4a2893b12ca275411e81791ce900c62d380b90ae61c9c1db94b703461ebc8bc8cdf28ee0e2c3438d51023606cc2e283f7212a025c0b4904500620c942548b6a80630a146718f311b22061c4a0805b0d52177c9608ee504ae00c2254c727120a2b1c5898b670606157425481eb02122d9427780cb0b9218ec45a86f7037112a62e28595039e156c4a09017089a2d94a2484ef11da2d8a1fbc6870172068c2e285a70852156c671832507ee2daa214c1a3120a41c40f581cf21ea0eec905814e87ef2b1c5898b6106060cca1c5c6870346171459f8b4f161e2b045a5823d0606327c2ad863106662d1484a8097128235c45a486a90196177c13292c11d790cce85785010c824ca217fc0b905fe25dc4a991d306650bfe05380b9034624142e285a70ae60edc1da838b07ee52142c38595039e0cfc87a83bb05fe10a48e9832515ba12a46c88ee504ae1b9479844a98e721d242ad86371b1e3b84758825f1aad10a62d380b9076e0ed4a4281cf0b320e2c0d1890521ea16542b985c516de2dac2148b61030e43042548b650e861d2432b8d0d190612345b144a98b8a42945b28d0d091612345b184872912120c2a48453039e10e48ae442996de169c85788b32156456c58943f7967e2d3c5a9911f0e4210143ab891323e622ec5a283f71692102e084948e87ef3434277848d193a2d1c9bb8b4a871725544bc91d3129d029e05c81a306d20fac0008573076a0c740538b2716da2b6c1db823d16a20c947949045067e425417240a78172072c3aa80a71276254c4a283c906670edc4a640a78eaa02e40d187b7076a15cc18e872708520da40e583b70e920fdc1c5840b07fe1e54053832509520ccca148ad8895350a459240a78172068c48285c512a22dac5638b1316ce0c0c91c87c508562d84320867719da029a205d1d928e60cfc5b38b2128d62b521fbcb3f169e2b045878401047a321c7998f390f2a190479d8b450d1e25045a443eb87c20f641db8b5087a7327481490de875f076c71b438d8d663eba18ec5c5072a308c1b642ffa57a41e4027920c85cb068c2e281cf221207ac1a081090bd21bac17d41878e522bda05cc0b90599048e34e8699160d02e605c8123056a061c3d28cae830f02e41dc820113e217140d781230e660b94a5b89ff0eaa0e2c4fc87c501720ad44bf87b313fa24943d1867713ea10540d78733265635fc0f8818720e10b9605c82e4824702e409183b885cb08044f641238402048a170c87706f20f8c04f426d86d2027c57883e704d30f645be412384d21cac57480b913da0d8c500892512421e9409185a713e2072c3ab83d9013e0de418b8c9313e609b44fc850d058e27d483b889d03de3bf2163c31701ba180c4a3426d862e324c38690d72496066c38890b484d3080405c89ed13e20f6450087570396048c0f789f713d61a44204878b0a6624344fa90f107ee09a443b826b062e037497692f483df07bc2ab81a9195107be0848905192d048e100826d140202e44f6812313de474c4f8412382464c3c0d789eb13fa09b450085a722b61cac48988bb03de42bc2ae89f313f24ddc94d89f5166227da091c1af140209b405c89ed0b8a27fc3a9838b13f2048c05c89ed13fe0f9c3db89fd140227ac346826d0b4e27c41b4915b1fe2244c35584d1117643049b842738e42103ca2740b9840202e20bdc17b12ed063e5cc81738f562e7205cc0b902e600ec04f87a513e20f849d389fe817308041d980b902e650342d38921124a27f4139820303de42bc4c0855d13e627e42da818f226e0bfc20c4273916642ac18e8a010f5e4e9a115c61307d502e610080b882ef1a3c5ba40b993fe0ecc05c89f113de27ac20083e102e600ec2d385b9059a0c5c16389f502ee1ecc5628cf71f3a27dc1d7848d04e505de16683e102e608ac50040b993fa0b341d989ff05c227c44f789eb08021d540e583e102e6169c06e817705ca09ac05c83d310c222ec8578c9d13e64c0c4fc42e582e6037401d82e513f231c4a2942e582ee27ac4f783e1007617144ee840b047a15bc79b8ceb06d90b1e18b82dd0a6e0374163865917b107be85781ee82e721dc01d8173013e0f749864173807621dc0b9838d0f660b9410089f1177227aa23ec759123910963da8d0a871b080443b803b13d627c450083dd07ee1d5c204809f21e224343c5924f0d0e27dc55282cc8613161c869426d93fa1eac500422987d210920b9c26d045200ec100817285ff1d6c3d7838c82e7) (ReplayFast.packedGroup 6 0x79c1ff8687162e05e411e8b7b056203dc04b909508164f345ba833d1ea60b840c18b7302621bc43a181c10a3e2392098c7af0372195c9608f2d1ea20d4c75b40f78036029c5bf80b912ae0edc3d7895922f215cc39381a30b8a10a42ad858101ee1f72085c0b9003615cc0d18b7d16ee0da41da83b7063a2d741368b4115962c5c37c83e7047a3cf439f8f3e814f02e43c180a7021604c43d2823e8263080c05c87830216006c05387ab12ae04c2085c0a70f0605ec08540e7850a039a053c2030036255c3c180b9014e145c0a841318f4a25644d68b7b0ae60ed41db94851682073c17083bb033209bc098425d859e3c92053c0b90ae6029c085801b034625644d68b7716820ed40bc948516ba161c2ca859b039e0eec0cc920b04ba102c13b8b71227a2dca12ec59916ea09745b8944916e6281c58b425da27a4d4c5b9410b8216029c136410b8406006c0858b7e840f13d4920410b814e02e400d810b02a311f44d68b77076a1064a39410b803615745be91b51681031e2b98659214a02540478029021612648a5401b818e084c10b801b0172254c1db826d129a0c940a88cdf12ca27544a281791cd608f449d41518172031c4a9801b076e253419283d904da0ed404282850f4a072c4bb87ab0eae4364a2c885f10c2218c85087fd040e1c342da8150840f253448b82070426085c2d385b912ca2754286855d02f2437c28e857d1cd6077c37a84a10cc6189442540c784ba006c053826d19be031a12ec0b9018e006c3d283b704da08fe2da870d076a05463bb859b2909031e101801b014e09b43d280b9018e05440f3c5731a4a1c9c9db833b0e9d063ea2a857b113d054600d8085014e031c3d280b902a219641da8189137a269c4d594590d0e1b620c4c3171925054600d8085014e09b406387a5039602e42d385b902a204c44da89bd134e26bc286875707b205e41da89ab21b2217c43090a10ffa229c28e907703be122c21689b1017a1d82098c5730346171418b81ef076a2224a4282e50b0e16542cd81cf037e1ddc90587430e6e19240a640c780361e9409880a7056a25fc063826d039602e40d185a7112e45e41ff87310d0e063c84a840b031205a404f90a907b22b045a78b4b167e2c3c11e83030a1a09cc44e90df0de21de20c7c9b51372269c4d589a513320c7c1818179064a30a20c4c01b014e09b405c87a5018e04c439382b512fe1cc42b880850346171484a8097208a0cf40c1818917562d2c5b385bf16422b5427d832524a5062600d87a504da0ad48bc80b903462414205849b212a05a404b83d50d0e225c1ff897f0ae2072c2e285a70a1a15740c486f10eea1d0c41f90df090a4f4c44e844d0a9240ac44681cf03ce482c0a682f9031e08fc139823d04ba2b02139c851105e0e4c17a832507962d1c6508b48847f45bc5b1418f961e0974589418980361e9415a897f208a05a413691790172068c4c98731112e117c042828503721ddc32b85872582473c0f5818915822a345638abb064a00247968fd31dbe08fc7fe418981da143434383ff0396169c0c4818f04e608f41478b4f17460c9485c428f847a16e427d8f751e323d2c79688330796127c45342738aba169c5b58b652396223c3fc864b03be12ac28e418f964a2c3c589811909f60c943648f8883132e645a38b6317262c7419284ef24a5060e2db80dd25de053c1968453005504c605c80c70ae2006c05381a30b8a04c41da9095010652149bf93cf0b0e16542cc81cf15f6482c0cc84b900a2063c16a8419080208f46f484ab1e81031e00d87a5018e029c15a897f04da02e40d185c50312060c04f90a9258a0f645a5894f17022cfc58785730e4e45e43988ac1085208f4647855a8313006c3d280c7014e0ad44bf826d017226d44dc89a7135e26ac2b988970e4e45e41ff89a503124434a3889b12326266418f842f060608f47904189a2f21a1c0bc891d0de21c2c38190df297a22744d9885b111a131c2bb90e68307006c3d280a704da02e407bc2b512fe068c2e285730e4e35448bc82e5085206fc2ad859529a607ac0158156818f006c053826d01720ed4a42859b0b2a161c9bf8083034615cc3d285c50eee1cdc2ad863705aa10642e38401047a3d0a042c379268e027a018c28f21fa09ca00dc203003600c405c81a30b8a031c4da838b076e0212063c01b0716157448d891d018e00c405c83b7134e0bfc79787eb1375031e00d80f7014e006c01880b903461714063838b040602164d389ab07b2474c4de87b319be1c9c4d2808513320da488d40c7814e006c018838b05fe080c0a889a7135e26d47978179137644f49be89b0810f419c94081f0803702e4018801b010e0edc0d19239012e42544828c810cb232ac2158483107e254c4a685f323a625da043c0b90036021c018405b812e42542b881a3120a06240c183b1063a016a043c097212a332c22f811b0d6206cc1da83b70cb22754241805120f244dc20c87eb0f660da41f58d9f1fde2a2c043401b817200c406383b703de22240d192390ada17141da8ce5003644dc68184188037006c2f68953129a11748e987c50e4e25da063c38b014e0f241ec80b9006207bc44481510b4e15cc1fb84b50982031c5b38b890b7e2e7c2e491d311662ebc446931316ad130605c8573006207bc4448f2f09820b9482284c5227a)))) (q (q (ReplayFast.packedGroup 6 0x1804190483580362eca418c82f0eea1fe425b482f8202041410887a100a600a4412c60120f1208e52e8a5f14ae28c452d896114c9208652783df14c503462e291d1042200a435d80d0903f00a4300c37f06d6442217bc60108ca0bda40ece0f1ba20d5471c481b9d1a3e3c1aa8fba902f4c5c5534813954e4c5c5cb45d79766006c2eb48118e52188c3bf480b876a4112379c285155e07e45d842858de629820eac28503a920261428da68ffb0a148d745f1850a17c22f2c2850bc9150e14285428ff30a1490c42e585ca21da07bc0f710ed0f2614283c8810b0a1404246cd8d9a21da15fc2bf10ed06260c4887685c30a141704427850a109a163c2c710ed0fbe14283ee8fe70a1488b4235850a08d208ec28502391cbe142872e8fe30a1453b47eb850a30f23f2c28514491f86142932e8fbf0a148ab45378a6e21da3edcc4310ed06c614281b08fb30a144f14021850a00823ebc28514a51f56142893e8fa70a144ca47d1850a37ca3e7d33110ed0b7616e88768f8f0a1452347c3850a26fa3e0c28518b91eee14294b08f730a149e247a3850a4eea1c2c28507091e8697a88768f3b0a14a3e4799850a519a3c9c28520291e161428c1e8eeb0a148624773850a436a3b3c28524391d8e14293a88eb30a1457f4755a74e21da3a2d31d10ed1d0696e88768c7f18fc43b4735850a3082396c285189d1c8e14292128e370a148d94719850a326238bc28523211c461428db48e130a148f64707850a398a382c28520991bfe142887084fb0a1413e46fd850a406215cc2b910ed0ade15b887685770aec43b42bd857a21da06fc0df10ed0abe157887685670acc43b40d781ae21da119c28504650c66142831886370a1418d427b850a09ea074c28501d109fe142827e858b0b1443b437d850a0df21bcc28506f1034e069887681b3036443b46f7835e4ba206ec0dd10ed1bd65d88a6103f2298455786f380362ec229dcfb11d0a0d7476a44e789ce3d8c29d886e8ddf508401441d583aa1e12375ca55064a2932373c2971ebd17c682692190be11b96775829f1f29144633585f88613144418440f78a2203da367c51119b91afe28886be8d9b1444a0040c78a22031a02dc51100b5048e288812283a714440e942c78a220b1a29ac5110a690eee28883ba8d7b1444678410d8a22043235dc51116651aa62888b068d27144486546898a221faa33ac51128e519b6288909a8ccb14449df46638a22320a081c511020519262888fbc8c8f144469046458a22508a0b3c51102cd18fe28891f0835714440d546358a2247f2316c511226d18a6288902e8c4b14448cd46238a2244ba30fc5110e0d18762888ab88c1b144484b45f98a2217e2014c5110051182e15482971d8d17de2fb8a0a8c133f941568e2a8bef0aa41568ddc8beb052c25b45f197d2470a2f6c5ed1dda0a7c7cb45ed85520a8c76b43218a220c820c8c191032a0144a5343e587ca298a2f2d1b31419178e99b8b8b174213ac5d842cd859a53022edd35f270e26da2eaccc511d2311227fc2bb2099007600e8ef3055a378a00ec2a9003908b627f85d5045a139c2788bc0845b08b427fc4ff0bb613bc27989c48bb713fc4e18507177917565e188cb09fa2efa2e9c511030e425a2e7c04326951736393872b08310986192823d037e3ac41c98d6704c220c442b416b92d605ac2e4c01b125905ae0b5896a8a5f4ecc29745bb838e34622d4cf4d242e399a2bed3d70e7e396a161c2c3145621da2bdc58523bd159e2888215236d154e5a6801b2725150e119804b0ba10dde1bb902d0dda1dfa28fc09f1fb514464b788950eb22f42285c56323fd1376a06887689a311846d244c985523b62262c75b0f5e522a254c4a9047513062d29278816f02dc5d844b5a80e0aa414b8eca89432e5c2728ba0888316d438b85d50882187224dcdb704ae3d5a23ecb4d07b22de21ebc3e307ae293a21ac0d5092a4d4a1c6c38d1f5a1adc7da438d8d860e32215c6cb1a0d009e68b8dad004e3572214c25f1ba5104e00d815c87ef28c4532841314210fce14b8e3a87d70aa41568dbc87971d4c29943c99bae41ec51543ad9aee32921c5d0af2402299a07bc0dd0b6603da19dc565247d0cb61818c0a862f072498440f18f2603c407a8a128613164c2c691cd225d0bfe2b6907923ee4abca3242f58d863e5a172c98319b1061e2b7818684bb103c346825c859f0f541f942b18b4a159421a406d84960e5403681eb063a1d14184408181024792147ca1f150229fc5268a3702ee275a13bc17b04ee2e0c1ec8b5884ef0f9c1f08b4284e7136426d8457211908fe1bf90bc847708fc11d93d9202509be4e881c484db093461a836d0bba1ca49cf874e847f08ec6b182551ae108ee6c493d91db1073e025823883831bac0b041b9849a092c2f480190685060ea309031013105ee04f815c82ef51ec2078859225905460cf8735214d04c61f3823a82170a947ca40f7886e149c1d6870518f902e600c8510814f0c341828aba8037080c053801b017203dc28785730346255c4ac89ad16fe241491c9473076a0edc393831d19ca14d45ae8cdf04da2d045658b1719ba2df41b483e7047a061479f80290f661e5422c8b7b02ee3cea07bc10b017215cc05381a3003617142d3895716ee26b45bf83b5076e1ebc3938b0322f251dc5ae8b411596) (ReplayFast.packedGroup 6 0x240e5f98519180d031628780c5175a0fa45ff48f391e623f20eecc59181e077467948fd8a7e152424048f794c20c0c51848f597e6303c1aa8bfc91e7152429f93c908fd21f6810801b10f923b675d837f279d23a62c88581096503462ca85930b2215342c082cd095a24140f5810501a1239602793c291c7027c7f948e1978a109c53a43898712396c2a9439f8e9a156c1cf806491bf05644cb48dd88ce118c71248d99b320a5c6be48cb85523c02038c54d0a92145403848b191622a4a1f9c9c105520fca464c9c7052e0aa476248c7852e354a461c297055a37ea45fc60b147d03ae3ac876301d609ea1f5c3eb14f522f614b8eac91630a5c1548ec2915b00041568e0a8657324432c856f214a011c8a4832b264d22ae3da832a91531a1c3cf45538aa628f234ec69d0d321832453c69f1a4522863d7820890834424014445d8ad611723d4c56b108113063d484c081e3046c0784875a4660b0a17bc03305ed0f961f183e48c8f13ac88a44c5842621d21eec21507b90e862da84c483830e840e041e78eb61ec44558d250c8e1de401d839b03ce0ee218ac4eb0629227e44e876b142d0cde2178336912f22a428e489581760a5c1468cbe8327064c1c4488b87d20f8c5a84131869204c2038c07100510a7e14f8c610546319a14fc2a9053e32fa149d4cf01760a4c633440388061dac3b48dba910b222c4428d5491170a7c1518d5891130aa476a488585523602441c2a31c0921de00d8a1a90eb02b403480288a230a346fe44e1a3ba26821eec6270a210cde270900285ab0f5c5a083dd147909be5b4801b149505664db801b131901be309806e81230ed42b983690e1a1dc43a18417012205641b48b0305a209bc16a82b9108e0cdc6d28ef704ae3d1219bc6c123590b5635882d10076211c6d482d506061b047d0426f8dea1b8c98a899682b300ec12581a504dd02461da8369082e2c0c16892ad037e00ec064874306d21dc438683b50dd20fd49728997012e02448c083371e563f2476e8fcd04b205647e54337932e0fd419b88751d6a3bdc90f86c1262a1bd243ac3511d4209647374871876a21be4cf874e83730eac0dc409d88be0272431c8cf037e0ee237bc5c50ded0d4e7d583531f0d033682a80cc90c3218412c8e8706a23e2a430cf1d06a239a242fca0714b50f2e5328a6314b2297c1e58a5a90b32ac455687a9156520864108e7d06a63a2a410c35115051e2e410878a90af0e740dc48538ae60712425c2b512fd21161fa803b19c631ec1a98d2a907f13dc5c542539916094a2dfc5bf1751059601d8165067d1b267258e8c8b5316a477286c91fad20de168841b1ffe3bec1a98fd09043208477c83551db920861ae83511f9d1e2e7488e5f06a63a8a3aacfff1df60d7475246e79e0a402c1ae8ea68d930d7474a46bd96d22de41fa8a5f13f6214c5da466783f22aa2250c4a10be31ac42f845d38ba612842f8d28709de2e4a2e9cbb1250e2e62291caad155213bc55744938d8e3c8a1fac03b07ea2d32247cd610b2e328a22ec6bd0c8d0fd601d845d07ea006c51e445d83c200ec9c943f580762a6a1d7c3af05461b9a1d7cf69051a3e421beca630f5a298219ccfb10d863eda139c2291041061e04f808594be2de41f08bb280b70c8402d80850212124460891db0aae115c13986a7106e199c24780d0810b0c84355805b830e0c8437a805b00362ed419c80850f4e0b3c2498ff107d203741d743398d0e1a2c60b8ba080b70c8402d8687182e0ce202dca6509260c8437a8187010a1e9c108805b14be0df435583f514b50df652f86f50f4e04249ad849104e6430422e8a5701ba14041be8f7e80b71e9c52f85b30dea016c4e98a310a6e148c45988b52156192c8008d6d14960ecc51e45238b3e160c857833b14ae13bc8608a5a80b716cc2cf85870ea61bd40d1909d03d60ffc07681090f161aac48689130c9622ec857805b14e60fd6277900880b70fd4534909500b605a4a4e8a4089270214245c83514c5117657786aa8857181c2914085810a117452f82cf085605ea22ec42b0b6e061c2f8842b00360c842db80dd0f9e41e425d848b2496215a215c03b030e342a042c3210dea021400d88e0810b061c52f842b02f61d540428b7888570c8437a8bb514be061c01d8b4d06f22de43e782b917421a2ca2c8b69035e0ed4395836308561aac1dd442b842206546bb870d0ad6515c184874e87771b2474441878642061c02980450f420c6c9e042bf8ae60eea0c3c3210f6e10ac0c387051089061e2db8321042217143d080dd0f9e0afc21a861b0c061bd42c884930c921a4c2e98187207223bc35282b9071910ae21585b7109603743e7883f097616442cc8495042219242e282390bba20bc082845d0c5a173460448578dea14dc5278a5f14ca296c2d08d0c909710ac422c233107f16dc01d870f0af61dfa417c64903d514de52e801b175110ae190904f08561eda23ec45b107910ae38693670c364b021c6c38d0d8a10aa0bdc01b08fa05ea190c82f064214da41ec6930f8920e65258a6513a628f48678a4e906316dc38280ff0e0215ec92b432190621c14190883900fe509a41cc705096d0c863828211035a06a4190483781aa07449b24831905e20c406a81529063084441788310c9207ac382807e9063012c4ef482f905e1c1441881050422)) (q (ReplayFast.packedGroup 6 0xfd401d8233070a0dc440e407580ea05720fac88b07ca28f20efc34505b106de1c686f482e71e743ea85d081534e248cb408381061eac03a8a648107297c03ac2c90d621e9c0b7870f03ea2ab40bd82c90d621e9c0b7870d17521bc40b989fb268222943ff889d2156216c3878b4d02f216b42868bb50b7a0f545bc81cb0eae077c44380a916461024346827107a21e3c19483270a7a1c7c16486b10f4e05bc3868ba90de24d044528781109e15843878b4d02f225b44b48367036e020c10f821d00e905ce1da82c90d621e9c0b78bb516d21c3c0b9416f85922ed40b783b5076e2da40b9cb4d16f251643468b2282df0b243d286b10f4e07d4556896b02de0b845d481ff13f615840b881730b5e2ed42de8b7903961d5c28684ab0946225a170c50f0ad6492c2da90d7072e014422387790d7a1ddc37b862283ff0b244fd816f02e62ed435887a70f4a05c428685af0b7a1de41ea8b7903961d5c0ef87f70ff6221c850849e82df0b240b78b8b0ade1e4c4b58bb503ea2ab435887a70f4a443428b85930d7a1cac37b874f0cae188a0b7c79307ea0f5435887a70b6e0b245da85bd12d607d455687a505c244345bc87510396145c4fd86bd06c606bc591868d061215ac5d4816f110207fc0ac87cf17422c2404143098e561e94886875f0b2e00ec35894af0e9e18ac18486a7075a184c3b08195057a0eea28bcb7907ea0ed45b486b528b10b863c982e107e90b260fa801b059107d60fc81f4872f16d4925861124221cac35e41f5872e07d44fd43978d621e9c28b8ba9076a2da40cf8397176914863e78996872f0ed45b485b5289a0e5c5a6451783ea07e44fd8bb50a4205cc3d185310a2e2e8434584e5216e1e84447451783ea07e44fd87a30abe2e2c29083b516d2407c28b8bb50ff220043d0d0f10f411fe60f08317132e03b404b8bf10f7a01340a747a383f22ed40fa89fb0f46227442d87a1876a2da41db87a116991e8e0fa81f913f61e8c1db8b4c8f4714840b981f903ea27ec5da83b516d216b40bc90770a3a07dc5c5842d11be025c3de8ba10d1651645bc452183f21ac43d387a303ea2ed44fd8f110e1e2d34290885b0f4343645bc452182f21bc42d681c903c21fdc44e8521085a12dc05e81df132e0f8c3d047a383ea1e4c1fa81f9176a27ec1da8b69033e0e5e1cb8b788f271ac43d387a50ef105ce0b98b9683272fa48544013842e004c01281928dcb0c3446f466b8422085416145d594c229642728a5a8a7f1b941518888893f127c6ed4537808a32ea27cc5530f320f92262cb39052e0aa4764422f984e0aa4463420b845e056400d820b172d030e576898d0186296225dc3b30aa5121671a8de304b237c2203c41b080d12062b88d0e84bf0aa412f88c6885715bc3a792890c3d0e0e1c1874e84bf097c45e440785a237da1f8c04b10610f6e1f884f886a33c2c75e825f1ac50d1614c881c85b33d9c73d83551f010a260b5869310e1089e43b8ad6844b02c407441dd83ba0894623835718c908961a6834b187d088e43a866b0585077666a8c6706a2312a097c3db07ce293a093c05f005103461da82cc818b19ac36d40bb90ca0fb201ec0c50576012c3c980c50576012c07f85df0e021fe41b587fd01761e8c95c94b90a1e001c8278297080e33cc66a8c4b19de30940ad8ce902fa00f40d988af17b900f6211803d044a21e443940c581a2031415c94a90fc20fd42898515068a2cf447a829901750316068850f0a2a049c99a80c4824f164c2c08619273e1cfc3be40c581a2088c06240d180760dfc1b58381018b16042878007209e164c2c884bb0efe031415780bb01a2089c16c8cf303ba33841df8a5081a3143c003904f17362eb45be8fe1080e0efc66d4007800e41e41db850f000e03448b9400791e60dfc4798381000e10ac0978127000e23f466788f3007634542118c59007a012c1448bef06d602ec679851519c20efc0ad8481186e131464d825b1595120610680ab210e0164a014289825e049c00388fd0176333c479803b19e608449808c3706d6338409583bf135904be00388e90a9214fca5c82bb090a052c073412791e6049c2ea803b197e164c28785810efe1dac5d64127800e23f405d804b11e600ec10885930b02049c67482890efe18143b58905090240744689043210e04bc616448193760c3456d412f8a2a4c042628be31216323a093c00711e600ec0938407025e10ae10885150a9214fc240847f0e6a240a097c8f30076084428785490a7e26d42408ceb260204bc6124127800e23f405d804b11e600ec10885930b020a2429b877f0a321dac482812726023054843882d0f9210ac2528c52824f14545e689bb024e30542628c411217096c56d49058a2a152429f8903090123f64748eb88a6f001c108850f0a2a23f448189b50a6e152429f91b89207023431f453795aa0c345d541818a6e2f4a003c8f3007623a42c9850f0b021dfc00381dd05b22eb45cd818112050b6628782270ed6101c5ca40078a1e001c52e4227844e12ac68a876b19d1089e5ff876b181d001e2c9858111e600ec3bf88e9080e117c06280070ed6298a01cc3b70599001e01d84071a2a303c01c82270c0e12ac00382d90baa0abc05d40c5818a242c2038905055a303a485c50f14b903162c985810efe143c0ee8905018a2e52482c407055a) (q (ReplayFast.packedGroup 6 0x8b47d3408381061bd2054c1b7160600ec0329079249603641da8b3d010202a415c8939052206ec0ef823b82ca0b420efc0d907ea3ffc7e883551d4906ee2b980d9007606ec47289d1213a2bec1688da9059e286a0dbc03b00ca03641da81b70662173443741b781b2019459e803b076a020405482b907ea206c20c811980ca03641da800d0ae61c9c8bc874f036e418a054c70101b20fd401d87e103bd02265328a4b08222842032c00d01b20ed42b9803b00ca02a4393917916061d6c3a7868707fe51c4044841718ea03b41218119279a07141fa822704762de41308b688477089c1fa801b149e098452540a9815200340b7406581520034032816f82de1bd2032c00d076a2c0c0328417206e006c47b8226836f105c84a887c80cb03643ad87770b0245e42b987270e9e443400683b507ea00ec0db823b10420d0403285e120ea25042e9853a847706dc1bc80d90eb61ddc2c091790ae61c9c3a78627221a2c0ca3883b50076337c1488939015200341fa81bb037e202c4a582e10ab60cf41a9860f0476195c1ee82c5082e403c08d81cd1992359424985c709bd08ee581823b22f106de8bc8b0328e20ed40db8eae847741c4a2f41b7839a105a054c37901b20ed4422800d0ae60fd401d893905f602a40d185a9067e0d0437685e10bde1c9488682890cb6250484a822d0dcd02a611d82fb01b20a4449c83b5108a00342b9803b0376202c19f909d03d60d142e680a90e9e195c0db42fb876a0bec20b8b02868b06ec0f58109063d06de15e80d902d60fd431186630eee16d48e7865b12822a74a648b971026006c0db433f8ae6036401d85dd0bce4734144423b81b20a4449c83b5108a15cc1fa823b0b5206ec0df8271095223c406c83b5108a15cc8bd8ee303d61c9c17d423b81b224e41da8845001a15cc1fa803b06821bb440585e10bd217bc392910d05120e7c771865b08a211dc11d86e715ae17c456c400d876a15cc0b581e706f2003217dc0d9076a106c16883f5007620dc4058754801b106406c800d052242720b2ce79003609bc5da840516f100364cb80d9127200ec0b5857303ce443c1da83f5262a00342f08513067a1c943ae8ee302ca0204405833f0eee48dca42801124560b4420d884705f63b447d1835d1d010bee17d8255068a3d047a385191cdd0bee77c8ef51cbe14641a2400d81b24c5437180d9076a00ec1a08189262a24e40b5857303ce443c39d861d0ca616042c385b50bf25214168841b07760bec543800d0c7e055a006c3f5007600344e893c70f150eee34c910682df05bc47c436f8ac613020c3c18716062edc5bd8bb106d2027c1f0837c830f2c0c0c387ad06de2ac400d8a6286df1eb41b7418796060da45818186875b0eb46d18ff508ca3fe21d6c3ad1b42119c7fb43ad88c613421cbcf9b054a386a1c5c2a3055a34ca1c2cf61052e3e5217ac3850d960bd21c2cfe50d8a3e521b1c72109810d7e0ca852700f10c5e0ab928502a50c566bc82991a6d036606c836885b309bc518885f14c90a9e2ff83f484332da45568551207a40dc07d840d10060c5a086c499005103661fa803b07aa1e941bc80d9021a1ed43d7841314ca293c13583b5043109ae1ea803b0826293c52f86f514ca0be410e8565143609ac518915b0d1a244c45d920114b21f3c52d84ef062a327452b937714b909ae10e820502b106de2f88a6b14de13c498a898e821b0fd41ea87a503961ebc25683b5021a0d7c527410d86c612b206cc7af01b212b406c810d07ea0f543d28a4f14ca072c68c82a682bb1ed437a40d98f4a0364135810d0f5e057473c83f507aa293c1378a65064a0b6488f415d81b206bc4c987490f6a06da086c03b07ea0f543d2810d095a1ebc0ae81f915422acc8e98ca6821b00ec1ea87a50f5e104a06cc0d9021a0d8e3d283b50f5e0b3a086ca4f01b20fd41ea87a5021a072c3d783b506bf299468c8a4a82f309bc52783f507aa05e4532410d949e03641fa83d50f4a1ebc532810d043309bc0bcc5bb290904361da80d9821a0de401d816b07aa1e9416684ad01a6036406e862d043a19241ff87af0826297c5278a6514b215943ab85a314624bcc52d81ef08161bd49f2838a821b04341bc82c502f21ebc10c87a5076a0b3e01d83d502ba104c1fa81f91d7e2a8210cc21907ea0f543d28a4f0f5e29941da8a4b064a447c1af890c82f304341bc82c502f21ebc01d84ad0f6a0b3c01d819520f2286c166805b11ee29646e484ab1d050b3e83c924a82f31e940bc82010f5e0b3a0bcc21d1676276a086c3f506c61dc40b4852b0f4a1ebc1da810d14ba0fd45b38baf23a62dda086c3f502f21ebc1bc8e7900761ed437a877102d20b143a48081070a043420d438582d23fec3628fa306aa3e12086c03b0f6a1bd42b987af02d61d240d19109038a1ce40228239021a17742ef86a507190dc600d8a5c86cf37fc70483551b910d9627d883e80ef2c8c03b8b78868b4c7c55543298dba1bd2193c551141d0c4e16a809e843b274c00d89fa82bf482c0af900f29261fb20e6c227207a006c10e41cb839a072c18941cd839a2842184c3f507aa0d9442690de85c3184c5ad42d990ba0f320d4c1a9034614a2164d1d9095906d60da817c84e32b5c50d8227253d087e81e821d03f203e210eca4b047a28c20ffc933054a14441518e1d0f3a) (ReplayFast.packedGroup 6 0x28340128281001a05ac36680df03321c340d288ee854f006c1e98a5c853b17244b54281876e003450680dd059906963af858d03320a042b68441034a11f43114291947a006c5a64025801a283406e8997001a009400c8a0d01ba0b0c33791e7063e0034455428b801a1d0c3a4877885134914a29923084cf36c400d826f164610045bc425b8512003412d82670885096e006828b04b63cfc3688f38851700346cf86d11b310a260068f9d1e3e3604368829c84d71ecc0004269801a4104779425f801a38447cb82551dd90016006800482df00340b7424f80760aea104c45f079d07fe39682b683f700341cb41ef801a171c46441c78e3205520c3c00d096a1c1c00e412f825e2bc2048c14b29721c14241406d801a020c04f81870e1e07bc048806d082e28440fd83b513a5024600680830e1e027c0c381ef149e071c0e583c1078a10543748083030e10543d2875b22ee0ee40d194331326498c0e68f1280db1c3c0418187082a0ee4006809f01060e840c3870f02d61e943ad91770e061c2c3128209279607bc52c8a3d14c2293c5188a5b082a1ba41378325091a297428681a30ae6264c0ff86cf258206fc03687431436073404841ff8b72237c60e8f65111e0f1c3df41ef803607e455083d91535077e006809f010a0df40fc837d00362abc3d68ab0835300343bc8273013d066e1f48834832309ec3fa801f2861063e15482ad17e90596006825f117d057e006831902be0b0c0c780b10fbe05920c7c00d02be0c6416187070db9059632c865303361d34296804d0f51057e00681de82331d24396873b0cb2063c08c86d3028e057c3f88164831f00343a480010e5a12d405881910e36063a0c8c00d096a1de434386df028e1d6434384db05523c3c7828e410ed60642000c00d0001066e00687490cb2046436983190296051c0cd809f1b3e39547f88fe9113224dc7f1419b8e921cec08c86d30e5a196418c814702be1fc40b2819b05521dac787419b801a1d2439681190da6196418c814702be1cec3f88165031e1d6426d877905523c14720819189862e920c7c2a91e190596006815f0eb2136c3bc864f065e05945d28bb3150a13a40ff4165801a1de4213847882bf00343bc84b51192027c2e381278ed22eca08cc00d0e921cb416180b10e1103660068a0d0ee6174410880d90c8a0ecc20c840702ca37da06cc00d06361742054c297055a37f2021c0430231021e8bf8081a2e2142a03cc041015a049a03ad43923f250ca01dc14b0631003600684ad01b200ec03a884b007600341dc4075801a0b340408075003602a42b585c5001a00ec1b490d70e1a16d40d48079010620e4395808680f30da406c870d0b6a1ddc3ae816b0c3a064203ac0a90ad6020401d816b001a03641ea8a5f00ea2ec41bc8227262a324c1b490d70e1a16d4925819b070e01e48878afd216a093c32988ce8153020400683f50152020c0ba826900362ea4166815f003600ec0b580d906f20da41638c93172e2e2c0c781ef174109a600682cd0152020c1fa800d0102057c52e847902ea00ec0b580d906f207bc163818914b629640c78a56815300ec1ea80810826003441c80d9001a00ec0ca826901020b341ea841319823a941bc8a3101523a3413083a303de062473a82d7104509a6006817507e906462b5803b001a036486b870d03221d3c2e691d884c323dc50d412f825e09a453142438bd2178431188ee845b15148c7422b8e923c120ffcfe705523c0a0efc319022106ee39592d8818b03142e841b783fe22b20bcc28b055a0a5c6fc416f8f621de20b3d4471ab9057e01d800d01520ee208cc56b0d290346a078591229502a600684ad06f2034498a8369001a036401d884b010609aa043c00d01b200ec0ca850f0ad6492c386874f00a208aa040c4ad001b0ed4040800d00761ba2040c00d010202a42b9803b01924af401181c481030da4043800d076a05ac69280810832068c9cb81ed0102068c2e28087015200343a187370ae605ac06c859503a2156c03581130d3a1b62043c0a9063e021c1bc80a9001a1cdc06c82c502be04641b4876f0102068c0b389930f35059e06c83f501061bd437286c882bf021c1bc82c5001a1d0c1da81bf11a6233c08cc2270101021e04380a9132d021e1bc82bd076a00ec1ea8119010e020c2098178810f00343a180d90db6068c05483b5001a15cc01d816b06d21c343b7869d0832427404381f120ce16540af81c4823300340b583691a4a0de415e80a9001a1d0c39b83b50ae60da48bc86e110fa089c2e2803b02d60fd446788630082059c8848861286631840e88067005102a61b4800d0e860ed401d816b0152349420c816f257a0de404093150bd6218c11340a9801a15cc0b580a9257a0462054c00d076a02a420c874301b205bc0df80810106089c0b291ac82df15cc0b581198d9e0202054c00d0e1a1d0c1da86f10ae605ac1fa9179160651c420b86cf02d24af40df822701520464527816f064a09ba0b7c0d91b1e3b941848ee10d822eaa08cc3f516d22c8c375823d012102a600d81cd054e02466c78eb0810300341bc809080cb055446f400d86d200ec03280d9076a020419e80a920f21c0400687650ae605ac1fa8379057205bc393917916061d6c3a7910d0c4e185419890630bf2189408c845f082e19741b386cf05a6))))) (q (q (q (ReplayFast.packedGroup 6 0x62a113c69f1121062e15c8261050a0dec1308227050a01b419b828104e20c7c320818b195a0734956832f0e9213221bdc28104e21904181837a83170a1413886410916000439f874903160f421aac35505e21442130c281066e122c11385ab07c2021403682850a02158c91f88b911d622dc885827104c20cb42ba86770d0e19d43538c1722ea05642268468844f0cdc1428227021205641828647010a04bc10283b70439191e140810904e20a14320831f06f700043a483cc844f03b403682850502178c33a868f0c8e2234473832d044d0cde3d7837b066d0dc6819842f06e10cde3ad869702d645dc343869d0bfe0cda34dc2b90eb625fc1388731039a0c0c79343378cea0a1403682810ad61a9c673833717511a5e0b5816e8ceb009452d45ab96f2006c527431380fa0cbc956831286f308f41384325864a0de22bac68f09d20cb419988e70aea22345fd44d18766079a238c0ed04ba09c2140cb8b05021f32091c7b5262a048c88344698c8214142384413876e079a17fc7490001062e113807d043a1a5c17f874903150bfe03e821d0346027c23384690f661d2c1da83b7038a09bc0b58553082605a452f8a650b4a1d4c39085ab121229741ff86748317027c11383c709a2068c2e287b30e961ce41da83b7038a156c0b58553082618dc37c8a5d052a0bfc0c581850b0e1afa34bc1a3044e00041428573076a19043a481cd063a1322202c041008a04421eac3dd0b8a0db40e683c084c7097c1e082630a210d7639f8388856b0f541ae86bc82bf0ad41364119822204640af42b586b20d5c755426d9e1e10141ad8e6683cf05ac34b81e70f661a6c2e1826d056a04bc988809f039a0cba34dc3b50d911a5e2b987b3196212b20b7cd2502dd187e2f9869b0d2e187a0d3c1a703420d0a353ca5900362e5a1f2c7b507c909261f9865d098613120efc083049212d2041c273013d01b60ef806d0b6e1e94353808280db01b40ef8a5f0f4a027c5bc83d90d6a2d32036c6c114c2296427d81df0f4a01b2360c1f903be1e9435a801b0d822a6a351d1790bff1a8435185fe8d9b0ab46f546c9909612b2360c7a50d82171c036c06d08ed1b161ec801b03f22a82360c349025e027a0fdce09054607ea073c7630a56039a169c2d30001090e1568dc2801b003412142c1801a0b020cbc00d032d0bd600682f4836f00340db4385801a0e12062c00d018913e600684f88d7b003447146b5801a342a335c00d0cd5077600681dc852b003414a4223801a088a14fc00d053d05e600681788d5300344704377801a0dda0c9c00d03250e2600683888d4f00349504293801a0a4a352c00d11291a7600688a0865700341954699801a2362117c00d045d100e006840287d700341f544c5801a131234ac00d1109198e00688be8cbb00344644653801a22c229fc00d0a7d05ee006817a8c9f003440842dd801a0b721d7c00d075d191600688ee8c4b00343a2401d801a00722f2c00d0bc9182600686088bdb00342f645f7801a17da2a1c00d0a8515f6006857c8a3f003428f44b5801a12d2172c00d05c90f2600683c884ef003413b4123801a048a04fc00d013d039600680e481e7003407942a1801a0a8208fc00d023d188e00691268c3b00343ed4611801a30c2307c00d163517fe00686a8850f003414345ef801a1f722e8c00d0ba117ae0068d048ba700348a440cf801a033a2e4c00d0f3116ee0068e5a8b530034a14456d801a4f5a088c00d022115ae00692c48abf00343a043f3801a0fca2a2c00d1da514f60068be08a770034953452d801a35ba295c00d215114a600691028a2f00346a44511801a3aca286c00d18d1137e0068e1689a3003467744c9801a3ce2260c00d1e7912ae006877a8953003479944a3801a384a24fc00d1ed512660068f92892700343bf4477801a1de2221c00d0ef911060068e4e884f00347f34425801a3e6220bc00d1c3110460068ff0881300347294407801a3cea202c00d1de510060068eee87eb003477443dd801a32fa1eac00d1d3d0f4e0068fe487a300346cc43cd801a3e5a1e3c00d1fd90f160068f9a8783003478f43bb801a3b3a1dcc00d1f290e860068f36873f003470a4397801a34d21c3c00d1b2d0df60068e4286f300347944369801a38021b3c00d1b010d560068e3c86a700347b64345801a3dba19fc00d1c910cf60068fe8866300347f7432f801a3cfa189c00d1b3d0c260068e5485f700347ce42e1852e0a8c6b9410b801a0b840858e1485c30ab444142d385461322054c00d015227a2161c2971c890a065c5801b14ad009600d8ba080270034009849105862834163870f224e0a0411094270aae488a009c00d0b6e0b1c387877f224e0b0c50682d3004a23242bd804d04420c6406a8147284e50cc32485e326ee004a169c00d084a0b1e006802506260572162c49126a1057616282c702b90596006816505290b1e16382c4859f003450642c7801a009446487490d8622fa162c00d096a009215ec00d05850a0600682c30632009210bc00d06320b0a0f6c29d132d009600682bd224e0a040128a0d01be035c06e8389042e07b215ec73f001a34141408a0d01be035c06e816b03db265c32481ec85732c8c00d8a30856f2a841ec8a108503003450680dd001a16dc3ee91290599069646b83ec83331b546464025801a) (ReplayFast.packedGroup 6 0x3bc1a68dc50aa601a421f81fd108106e618c81b9069207f412342bf9086083433084df034a38cc95e8dcf069a056c4608335071e17649568395049634ec6e28057005e02ac005421389be0efc1a4829f1052219c109429fa72a4fec71892631b89091e18c82bb09be0c4c6fd84a71c661dac302829f1c420ef41f6886d0f92091c80e429f863220341d5831f0c660e543588e3114f2371213dc3bf06d63832128c3190576237c09f8e2a82ff0c6415d84df062637ec11c92af0bc217ec719876b063e1ac42a9901d06b60d3c4688b051c1a41fc821839d071e0e6c6f6817f1c4108de414886709be0d24109c21307d9085e26f83bf1c1a0dcc2538dcf292a38cc1b5835b1479083e33084df008a20b43e4820f019208e471985fb0fd1083e26f820f04271dac1c08e32841f0d244148867105a1f2433084df0d060fb430283bf1c660dd470641df88ca0a020e2c573285a156a0dec451050106961a786050ed6069433f41a780fa1bd40f3829d025319643d985f30e4e15bca3b861f0e2604a42154189828e083c248831f249240d20b0c2bd02960b3a062c19702f2230c23084670629004e009862f015e1c1406286dd0e921b7a062c707057902be382801302c202bc02680e103121b5c0098161015e01340a582710b1e16542c387390e96031407581648313058400985eb03bd0586317801282470594138401380261c1409181110a52058436b82cf0eb212e42d981a70312177c3fa41a784e245640c9c6ff0321062613887050dae183c2fb82cf0daa0c6408d849d0d62112422f81890aa607d410d84010bfa188432188cd113614241f581490f760a520c4c3b7059e062413d4191852a0aa414a860f055a10a46984189a4420d741d9819082c3048c29487050026020c00e41238026180a05cc5250e3901c62b7942a802712c402684af00e202e4714870500261bf415e40138b1a164c0a386fd0026197409186d70da612d412484db0b8e1aa2091c65d029608bc13881650cc6119c140822d018a151c2b88cbc818b084c1b681ab18f102e6382804d0792013481d821680e302e4003829f063202e4003829f0a9a12bc2588541284e01c2003c50f000e413a038c4b11c52162428785150a92152c2a6804d053e0a4c015814b042a09fc03886bb0bbe1f9425694dd089102e625784b10b3a2c542a9877504e2086c1eb850c806300c416693150f6a11dc26e828b018a0b92018c7b508ee1c2c26e816b00624c540918111257a08e40648011057e2862018c4dd11be09c42b987b508ee1c0c2a9853b03120b3c018828100f602e40b0828b076a069c0ee836d0325069e0d381c483270a546808d57069a352a0b0c189059e00c405c827109ba237c140807b0f6a11dc38687030aa60f3c4e8819305160ed40b0824b052a34046ad8237132d02e63da84770e1a137405c8bed0f6a13742a9853b0ae61ed423b85eb0e6e0a2c1da81bd04a207744cb855b03d6334c36c403191be1ed4018418989ba1ed423b870b257a08e4064828b031241e427041898f6a11dc95e84dd019209c446f870d0aa60a04827819307b601ec12240318062265a0c3c1870d6a154a0c3c3490312196436c85c9030e0f5c04f40318062082e1da802c80630a741958675057203d408d868907861a44137840f04e200c4a1e8751106614a43e586a7041644e211bc6a706e20a02103cb11249d022611082711422265c256837b040e022465342078bae0ebc138899707321e9455684ad082608dc1408207116642ac55983b5153e400419343af8df61bd211bc399076a1e9411b8a5f14ca2844525883b0cea281c5184237876a1e9411b8b69155a0edc0448365891604c4148423787320ed43d2801b15662a7c41d8aa9140e0c9a044c7af075e022459a83990f6a1bd41b283af253a08da1b2c36509f6139441d8ba0846f1c841cc80890b5e0e3c3da86f50f4a0ebc11b848d0d161e3491d8218846f02241d78237155207e45d042378e420e6404485af0f6a1bd43d283af10760a0411b8aad0ac642b43468326846f1e94424855081130e3c3da86f50f5e0ebc1cc8a5f14ca0224390823709f61e94901850b0a620a048b4883b14b50ebe1da83b7075e1ebca42873f0c450f0e532801b17690ebe1da81a3073215cc1bd83af012e4254205916d0baa01b40e6831d1ea50ebe52f83b504de0a0403e8a65075e01b4530850b046f08dc45943af94be0a0427a816b076a068c2b985d30ad629740e6831d085e3d2a1cccb9707271a9c40b437b8aa600041ec837b16f1086637985510d1e08621bdc5530d8a000219dc09705010cde280828086270c6415742e989060a02158c2d108360eba130c7a50bd5081630684aa831731cc03e40558b9e01520acc491231a0a0203ec31300360cdc24585a50b720dec130826f04e2062c2d582810e4e104c3d9821d04ce07340ce807d040a056456286750562027c04182dd14b2123419d887f113e44c452e863b05d10cee4288399072614e41e142b186260a040c583370916169400d892d08260874130826f04e206741028159158a19d4274844f00fa07342d582670ac60cec15888b3116a22dc428890122160e4c236832308ba2cbc21785190d4e1db413982dc862709c4130818b066e0a04042809f08261ecc10e81cd06250dee0f3818a85af0b5c203426189a2)) (q (ReplayFast.packedGroup 6 0x102467a82d680c71a1c36e80f319ea07fc160835504aa0b7c1be4049834600aa002c02304e20164002874900922be403180dd22e600ba031c705005d01260118271017e001402c8049076e08ca024c02304e202fc002874918c619ac02c80dd01a612042af802e800b001407240438e0a1cb4017402380b2026c0118041132e010c03a81a30daa171402081ed0ae608c4a19802b0c5216542e68066808701644cb802304e2237c04d8043139215c4024865907a6050c1e64049939219ac03c863b0dba498c0e18263104a28a2021c8df0092010c1dc4049828604b419f402380b2018c024802310a5018e13888df00b2026c4cb81ed0346018c07180e100d2013c36b82bb03120a52034c8df054218a436b82bb052a09ac1d1841880c7005c056802a80b3018c166404f809e0162031c0a304e202ac05f80bb0cd6026c3d28063095a1b74316806904b609e40aa40698e721d2c03440638146018c13880ab017e02ec33587890192055425681050c0218fa064c0a304e202ac05f80bb01a619ac06486490959032605180630156026c13880bf017619ac32c84ad074a18543688eb90c5207ac03e84190b32166c338866d0e8e01a2031c0c904e2028c05580bf0176034c33580e500ba12b41d280630c9200aa064c271014602ac05f80bb000a1d1c33584ad0e7201a2002c00510f6055205fc40500960394002887b15d502ee05180ab01761f5c33580e9036202c415e85430d4a1cb458a84ad0056151c2ab855917d611fc05f40bb8e0a013411282bc815709c404d814b262a051c36a86d700421f5c3ec802f09fe013414a80e90f3e092c1d180b10c5a194c1f9824903c62aa2051c09b059a037406a80db095a004c03f83210146052c36b802e814709c433582bd0c9207ac3e887bb0009026e3a4809b11be075c18f82f481371bd43a4827105ea026c2d48611005e13fc14a87390e9618cc1c8841d18f1026e0a582f480d3051433780410b8a034c31f86491846019a02ec25f04c6132202cc3b9027e0d9a027c143027a0e1a021c12b088100ce1dc83cd08c21262017c483032e0a02015c66f0ddd0046518831f063609c453082f901ba00ac14080110c8201b452f86870d1e14042b18a5b0f9e448c531844d248222dc885846a80571a7418d831f01ba297c017806d023628c41388a61125a24ac49782f914c600ac52d803301ee2972015c5c3063e24b4812845102920424393856f0f7a00ac21d8103034212b201ed3550d4240940a484510b861c9c2b790a50056189c3c887bd0e7a195c2fc843b230e058c08140338aba127427780cb193a18f445a864b0ce612dc216851b0ed61954066839e805f16848a08a5c80232984140806d14be15d41998a5b0b4a1f3c531400b94b613bc52f400380060c64382800b0296120c1408197002200bc231829718c63de2017c0030e0a0c64005814b09060a040cb829718c63dea008c0030632002c0a58c630d31002e00187050632137c712800b1bf6004469d94a30bea1c4430c86091c6612943b58e331c4a137c017837f1b9d00be0b481d90a3229c44bd8b948023000c26f80110fc21d9c6e78e3306b6525451e401186d6000c3828e251c1a0dfc1c08dcf036a38ca005c4df052e000e15d82af1bf6198401790791c4a000c6e2800b1a76011411c8e2b0bba12949588ded041e2052005c2af057637ec0018dc5015600bc83c8e250846083426f80590066004470683bf1f8a209c414800b10ce056c6e792bd1c661dac1a783ec80230aec0018dc500b200f408d82af1bf602ac017866109be0c8c02181a5002237b4957823905c6205471985e110560d6c3f18b0501fa0e6c0f18e20808700bc2a94011809e373c00884df06b60fec719403d855e0aec6fd80031b8a02ac01790791c4a181c2118661041a137c46f80691bda028c171805d102a209c40c9051007a34ec0bf80330022013c0058dcf02da0d6c1a684331c66383403d9227071e090201ec2bb00d237b4051802f09be303401e8045019238cc1a7835b1c1a373c0e081bf0086060a001c02f20f20aec05d831f05761ac471582bb005e41e405d8e250c0e0abc6fd8661094a1a0446888d5208641446ea8d3b008a017c077809b1f8a117c00184308177052471584831a762374140402f857606e46f68069262a00bc6e292631c5638c402bc6b70de900be15d81b91bda0d241578dfb041a137c05580bb1c1a0efc7e288271052210c43383ed0ed638cc95e8dcf02b6230419a838f0bb24ab41258d3b00ae00bc00540bb857606e46f681fd0692137c1578dfb094e38cc3b582131c420ef405d829e842720341d585e9049600641a341b9855e0aec6fd84df04f60d240519315055e0aec6fd8661046e205413a92251b8a38c47108e2b0372084c71a86c70de9084e6468109095906e637a86c71c6a32343ca83b10212107a051c55303fa0abc15d8dfb0cc208441288d3b01de08dc40a8fc51b8a028c02f881f258d03be15d82af042e37ea034c3190576137c1898dfb00d238841de80ef1c1a069412381fd1681069670684df06920694719835b1b9e0e7496085e1160906961a484a7073a4e42077cdfb09be38841de821316820d3c1a68e33257a373a034c31905760c4c6fd866109be084446f831f0d6206e470683bf034a0afc7198827257a1f9c7e28dcf0146) (q (ReplayFast.packedGroup 6 0x1c8c1c6402180da1d2416940158222005415e80b1009a03a41e480bb0dea00ec021802080770af40888707071900860888015057a02c402680e90a7e0f2405d86f500421b0c2f640218e9206a416940158076008403682d30e9201cc00780150bda120c0ef402180e6003c00a811926c20082021c06d0e7a0b4a01dc073001e005401d8743090500ee14084650e8617b2011c1f90111008614084650bd90056151854480074c5401180450dae008401d8003059e033411087108007008c25680450daa4c543ac8003001e052426d8043097a008401d84b70046025c140886b002a110421382f10741000e02184bd262a00ec01080450dae1b5401186b10236000c366804f0292090c1568e2d05e221aa027c48305020ab404140038076011436b802300060a040f984828007010c98a80450dae013c1568002809f4c543ac8021008a00ec25b86d50046119c230808b0292136c00ac81308be0052021d3150042011401d86d7004617dc3078043095a025c14084610f6a028c1db81f48087183c2fb800f09060a042338461011500ee01080450dae4c5438282cf007605243dd80748077011498a87050042010c0c7853d059e004c36b8271007602440c887e500c6013a048c021262a011438286d5059e1d6426d85f70026008c2568097002a0e62021c0450daa4c540108705059e1d6426d83eb0bee008c02184c315522e840fc8a5a80771c1416780470325008602286d70daa4c540a380050122004c0598147008a1b5498a86d7007600140488705002602f4140822d009a0a4c01090830ad2121c2ab854f18f2048a010c045262a1b5436b8147000a0244382803b0042177409183a3049902f6026845f088e177c0c6822f0cba119c3054091807602f424182810196032463180910005032e01d8483050202f40658c6300060a5c6bd40cb89060a0446582a902cd0326064846708c20aa46ad40c985523bfc7838d5f113238fa048c46708c20a5c6bc4021808a051c98a803b017a1b5c36a80230122008424182810196032400180cf022e0bcc69e82e708ce3df2067c4830502351c23384611a89032e3e09314804301140a386d5262a1c14009804d004103261f984c503c60bcc54a40218fb20084074879f016209241f984c505e62c7a048d3150076011436b80910e0a194c05d80b3809a0892048c3ad05d1022e1568d368107000c0418d3905ee388a041c8dd08c234da022d3150116020c0118089262a008c02280b301220f8c1108552818b07e45b44091808a008c048841f1462292c2068023095a4c54045808314b224b402280b304e2174c0c383b714ba0a042b5855309f210bc10d8ef4812324b40b7808b8046022c04840bf95620fa450840b384e2003c04f92ad043e0cba048c04504e2008c98a841f0122003c04f851f02924ab418481e301f20cba048c04500464c54114827114ca298c5088a31149611e40a8408b882612b2022c3b50089020e009857b0a5501162568023804609c498a804501061b5436b8aa5012202cc2fb808b0322052402180bf07d502ce98a87c1008902463f281af0fa5022e98a802301061b5c30786d5154a09c40c88149019219d2041c045262a0fbc3e987c7035e1062022c023262a0b3c0b08147045e197402284b503de020c14084670cc61b4c55282491741020e0119315008a12d40c38082808b008c98a82cf028e0fcc32e8161045e09c436a86d7154a1314124866302ca2c7c132846705d60bcc1408ec309060e8c05d87d70495008e98a82110642008c025824f028e1fac04887d701d200ac024800f0bba177c03e80b3035e18d435785cb0f4a1ed40cd828f05b22962011d3150e0a008c38882350ee60332011c02302924c54382936105021ee406c80c48047084498a8381029e1e1402287350bbe008c01580490196525a011d3150e0a005c0d6827f03d6188c139800f011a008c045817908c20a02066c483018a0a02065c5570a8e1c1439a847e819317dc1f584c3019209641568de08193130c1568dee817f130c33a40bb80261892057cfa708ca3eb2055c14f11bd028e25182ab07e9003e00782ff005d022e2518299093d008e1a2829909bd003e011800f063101a605886fc801f008c00780af0e0a027c034804d000a089425a4069813e008c0078705015e0b3c00e86d700d2013c03ac19104e101a6138850f0046003c382809f003a1b5c29e82cf015e0a543f286ff00c704741d483a7088a111a027c6ff023a420a007c075009e018c38284770dea1ebc0348645092602dc2c185b50116183c35980430bca003ca65922a811745ac832800f0bee11cc2f284d70be101a6167875f04fa09c43a4819080c71bd46668705059e17dc36186b70c1e010c30986270bca301400792730f2d013e39f80008087105c15584008047008c02788de8047010c37a82f50046071c034806280f30ee429f828d1d720d4a021c0630086001436f40438086071c15e40438086018a03ac005000101a639682bc80c7055c46f806300d20ee409a836880d30504099839e80c70d9c1c3813b072d01761c0823e80b3053409b88de8047008c36586b70849008e1dc86b9084d001604d8023000a052c98a86d7005e004c05540058046016404d866b04e202fc002814501160124435806300d21b44948805d18c6033a034c6dd084a) (ReplayFast.packedGroup 6 0x11c956801f0a2a23fc29a87391be100e6010935500721a1c7e1402580460a042478024813f09bc54f402580022e8401280a28047008c04f8055000202ec2098bb08177008c04f845f01360004051c6f303f22aa449a88a6813f117c59a809b80fa0f0a011c0230105024600e83b706c9008e3c180230036008404880750262154c1db805481230004054408980061992011c45f01222ab4044802300ae1482044ca9f081e1e0c20f80010dea02244cb849105ba492405f825306f212a2048c0010dea01540fc80210f06007403a81310199020e5d080250ccd01560108055095a00040d383c280ab000437a805500f3007403a407388320fe202ac4ad04de015410e406d8cfa1a9c02d801480ab05dc138403981da03d481286748003000400d802100f200e41e18f25121e215456b947b04ba0874076939c807300e446f8305000201f42b7801b0d620c7c1ea808500421ebc34d4039800201f42b7801b00f200e40d18097076e0c745bc93cd039a0a441ec83248073000403e856f053a171435880390a1e337c0e6836d00aa03dc2d984370636026c075828680ab006c358895c8073000400d89fb175205c42d68079033a01545d0868f00fa07340368039186a020a01cc56f271611fc039842d007101b60e6801b0d6240dc4fd8ba902e201f42b78727004218dc036819504ce020c1c187af010a0f542548199080d020e0108749065e0a2c042406d80da39cc3618e7080ab01f42b7872700360a74010810908a2430481180d10b06073437081a307fa01544fd80930b9e2ea40b890a500db1d2473a4001800207e40418079000210340cf81c900da25ac5cb915f174202443d786a281231ac44ae808380f2000403686b1093a020c2df81f9132e12b434e8075004240f410c8ba1267a092c1db8b4d0df20f9c260873f065d022e23784a881071a7403a808303f21c5437885b1081a07240108b4d120e2de2041c40d033e149c0fc8083095a25ac9b385b3030a074c4cb4083850207243588ba10bc62bca01ec057010500060448aad00da01e435889970d3a09c4181823d0402276c000831b017e020c95683c0800303745568001029e054c956803d03b6024201ec14f0742025c19b4001926a2ab43588395011602440ed83a10a02148c140803d0001024649a80210d6237ac6f885010a4600f4140408b8782076c6f24083817e003a036c07900da2acc0448021155a3c9448988bb0402276c10188df0b4e42bc14089350d6212748a385bf193a148c238902480db107c01080790d6207240cf840d00da2b847928913100a07e44cb81e501da03ec5d08491204a476c26d8281058a4b34a65865b15ae40f43208f4480db2b840108f250d1a244444988eb03f2204c256899725a22e8401080830502028c036408390760edc1bd407984de031454f405d80a6186c8b9922b00ba41e2034c2ef0de9015e04f805700d2044403c861b0f0901e604f80690222015c202809100f22fa4249861901fd01e602b809f00d204443c2809f00d2174404881110c32124c37e808b00ae01e446f80bd04e2486c18381b30176030c04140bd813e01a402b8711022102ee0fd82ad078901a602b809f080a01e41e480910bde027c02b8079017a124c03480bb076a0ac40d187c2817701e4166405780ae027c007801505a9015e05d801d001e01e446f809f0ba20e2c0648719021604d40a080571c0d032605d807911be027c09b40bb8192027c00782e100f2237c09e80c9013e003c170804b00f2237c0928717058502de01082d2815f120c14080b7017602bc6c240bb88c2119c6c140b789060a047d68d8708c63ea204dc56903a901e605d809f016e0af4025809b01d201e405480a324e6128205bc091016e02ea04dc09f013600541f880ba813702ec06a80cf0dfa026a067c09f01220af40b987750af6124a04dc0bb0122110c04d855307ca001204dc0910176110c16a809a8177027c2e880cf01221d8c05d40cf813e0442066c3b70aa5032e11582570e923d4a064c3f11d7102f63878766816f02c437e80b68177202424940b788861cfc24940b394b213f452f408b811602cc152849881670ab404540a9803a1bd2051c281267613dc5cb409f813e0c6203cc0790a7e3ae41518384813f000c18d40918b6e007437a80b70cf60e4a045ce030546128a041c36b06fe37fc0be8dc880eb175c531406d865a09c2031cecd069e0eea01cc5610fde1472018c02104da057c15a401d80c61ed414586db003a00c401c870f21ee088a031c7b5003a00c401c870f0aa61c3400182b305760b1c01088ff24160fec2b6401d8f6a00e4387802100c6000c03680a9046a0072036c7d501ce12d2031c02105a61f540db40398f6a11da010c06300da00e400180210f4a11dc35a807501a6020c3569106810700843d286b500c600e4036800308ee187403ac7c10faa0af2031c06d0072000c01087a5006211dc35a8767022100e6031802104c201b401c81e7059a0ed4a4240638072154c46f809f056e2f541ec8684809f2b8455940458236265a01dc57105010086036802103ce0ecc01d86b1034e12b2021c1e7025201f201dc06d082600860108127013d00860108859003611e2010c1f908f1005615e8111016219ac00a8695080a1cbc3e887f3004202ec03f882f0441008615e86f50042)))) (q (q (ReplayFast.packedGroup 6 0x149408b807b11f606fc1af40a584e20134001897d0aa6179c2ee801d02d602e4048811700f6035412280a508fa038a05cd0790aa617a42f385dd02d61c7404b8031071200e436a88570d2618e2050c063000625f42a985dd096e41e405c86d90e5203c40508271099e215c31c8039012e045c8ac802681e312dc83c82cf0bce0a0c00fc4b7003e1254999844a8173018c25b90790042154c00e86d501e217a42ee856d017214b2078c4b720f20b3c2f488c50d59018e03185dd0c9a040c319897d039e000408182bd0e0e03241388a9914be13c452d406380c612da00ec01d0019035600085c501aa03c4617411789da045a031d07902210036006811b02460004006811b04e228f401086f50b6e015c064830d023a19141bb857b20f20574159874906720bd41ac8062823b003439f811b80ae05ac29584770ebe180c2bd870d0e16183406f920b04120654038869303420472006c001147a008402b816b21ae003429584770ebe180c2bd870b21ee183406b80df00e21a4c2b6811b012e0472006c123000228f40928057019205ac39f800d04160d02092c73f0c8a16ec83c857a82474d4c39f809e81b706fc06d411d807252ba08dc16b02c606ac91341198a2e0f1c75483571e11027e2c185970925000600082b9013d045e2818ba0822b189c01f41139646000452f4109807e18ac3139122820f0304032406f80de0a22082c6e30de9040e1c683288203022437a40ff89220392075c6f5011203aa07ec1e70de903ee5278001162d003e04d800e81f3015c064935281ef030401540f5817e00aa079c617012d03be20986f481d706f404940e98072024a073c025037a0252072c1bd09b1038e08d82ca81c3046c07040998236026206ec11b0225036e08d899a81b3046c18f40d582360452069c11b063103460ab88de819f054c46f408d811a237a036c06d11bd032e19d88de8193037446f40c78296237a062c10511bd030e08388de8183042446f40bf8202237a05ec14911bd000e00188de817749dc0e240a38196345a050c0210af9010e5958042813f00042a8409b80ae09ca04bc45f089102562438280812711fc1404091886e0a02047c43b050102360498280811711d414040898cb20a02041c43d050101f621c828080f31944140407788f60a02036c08d0501016e047828080ab0254140403d88aa0a0201cc453050100962b7828080370d4424d826506c1000600083b5095a000400d94b700da000200dc00100ea00e400d8ba1004206bc0128291026201f420a8c6d00aa006c04280010e5600f41428039174206bc46f805b060a15bc1ee894080ab006c042805480b7008403e85db0f6e0cf202ac0010e5600f4142803900362e8401081af04e20c7c08480d1050201f404d86410f6e1a341988669082100f603a803900362e840108001044e020a01cc001097e00e402d803d00aa045400d801d076609da02ac07707fe01e401e805b0072237c07a802100aa006c1e1869116f21d5c27386a701160224204801d0109022e010852b010a0c22044c05b00aa01dc1ff803d078600e446f8021003600045bc875709ce1a9c07a869128b6244444984cd0502243432581af097e066436882230a6e0a7400d81eb0056166403f9445085a2ea44768ddb13f501de01c899700ee258c0004077807a00e425f811507861a4400d8001035e237c07a802127fe419c2cc8b7900ee044c3ab945b09ce243448886a70c96224c2668281288a022c03f40798b36165c3a88585007a00e446f80f5004212fc000807907fe022408a801b07861a4492784e7121a2444353864b1126133414084b9288a15ec8f3808b975210b46ed94dd13f502260008abd00a901e601c800127fe265a01ec03d00b700e402d88df005a265c1db817a80b7016c01c88df00021d6c03c808912fe07dc55640898f5e016e01c8997007212fc00085c5035e006c142868f010a016c399807d082a35fc83381f10b2a15bc0508112807300e403cc01b00a900e64b580390dea1a3c25f800100aa01e403a80850cee016c5cb807d082a35fca24862c80f3000402a94b700db0ecc0bd405b80421aac3db841080ab10840004039807200f62688000807300e402d85a7007a0a040109243116642ac44684e9000612fc34884cb098e15dc02a820680b700042108003004201e45cb808900b601d4098862500da154a03ccbb5007a0a04010830f16f100f601e80788113015c00184bf01ba189421a805b062d015616d82e705da3ebc7b0926b1e4500f601e804f8786013a01ec05503021d940108001007a020e09884ba807b1d4c3488021003607e42998935007a451c2564055800200e402a85610aba3a4a02ac7530042000445184ba807b1a9c553403987862cd2012c3b30001008e2759004800309c401c801b132e009404f823d0002009401c801b0b4e027c010802300aa104c20f8aa315661c845039153154e0a0404b8c81007a122406e808a80730094010800100aa2ab4048805508260002012c1c9018a0084000805503f2008c20680fb033e07944038915004a104c5da40258d22520a000c0010de5008e00086f500460a04012808300aa00e40f080888073015404f803901131144640899680730154138823d08a200842b8829d07860224390840f11be0c0401c86a701821964648938b018e) (ReplayFast.packedGroup 6 0xee49ab80fa803713541fc4011803a0064011872700fa001406b80df00620004282850701b606f407f802501ce25ac98080108033000c04b80a70001004e00080a70006007401080310026008c7dc86c31f65004e00680030f2a025a006c0030062040a001c001005a00140098271057600c40008003006a0ed41db8019049a003411880270226140c278802f0141003600983b5000600fc000939d0089000e0028013057600c4014800b034617141388021006203bc2b983b50dc2006c00680cd037e000c895815f03861cdc46d401380ba0002002c00101a600cc025801300620ba402f805b000200140b5804500921f4425b4033809a012c009803100d200cc1ef80fa80d30bf4000404d803a01d2025c0010616013428280710a7e012c0588384809b01c40008093009a02c4038809300020c2c1c280db009a000403480fe802314d4008409380020c2c00e8099070a13cc04981bd0cf22e9204cc001061600c40579159016201c2049c031012501c601880010206042c2e885050e3203fc06d403180be01c4138801d00ea00043a181010e9200c403d840280e309c40108001061a00c41da87490132347c7d98d1d1b6601c418880a2806306fc1db8743019a4f2401840998002141c0894097803a00840008fb305f6141c042407d8b86008a038c0012972034c03b4069815a038202fc02d0001010e02186f4805f00bc37a405d8d620362009c0130de9015e0c586f480ab229c37a4051892e1bd2023c6b1180900fe3d986f4806b1b5437a40298db21bd2011c6b10f6d0076000802d076e0072007c5c31a59002e0228000800b015401640038a2614540df83b7019a0ed41a181dc8003002c00780030052001437a82710c82000402c80a10d56008a002c005096e184c0078003001600fc00c8b1500ba003c001800b000a0c6c03b8115006a00a6014800f0006002c00284b70c260422014c005096e1244038800f00061bd400580050052011c0288271013a190426980f3037e046406640518e0a001a014c005015603040058aef09a6167c02b809700a200a48919119095900a60028aef0b3e008400780030dea0be40058687005209c202bc0050156008400780030dea0be400585dd0c3609c481a80270d6e00a61998112802b017c05f91d90051003e002800f00dd002e002801500de000c02b80bd01fe002c00086aa801b09a4197400b80ae008405e80ff00061bd40008069001a002c8044077800e12da02bc05702b200541388003004201dc174800700fa00040348f0d1b720994806407d80060004006c7b701f20034387809e80ef005402b8159000a12dc003807d006b1d240108271000600040348d291a4e00d47868f5904ae36e202bc27100061bd403180010d56013c07f8491018203b407c87a704ba12b41da8090802b003c001831a801f001425b87050221001602b80050192003c03287350029003e06487d1001d015e06480c7001d0016064805700ea001433c86f4800b032400186e301360012037c06f096d005600a82d5000a02da038c45901861362037c0070221019e7828f5304b2401a030c0610346026202ec61300de01dc9188019007d0166031868f0141014e05a805f01b9001e83c83b7000e01e4256805d00c60e64010807504e208441d9826f02ee013c02186770de9005e00186f4800f0edc2568059055e03a406480530422001c32481d1017e4d92003c0e90192019c1088053002e2c54029861b000e0844960860100e2514c014855b012e00f2033c0530422156400b8067018a207a033c21100a6156400b862f105d005e00b80f480b30edc25680e90192014c10880f1019e02fc3248007162a0324029861b00e2016410880f5103d016603380c500b103c625680c90ab21c9c39585d10b9a44ac16480c50acd03a61db802c81b7141c2798ba0816302c4070401190d2043a000c0010021002e000800a8167000405940d580020f2a05cc00107ed02960008cc08143000452d40918002292a044c00114b901e600089d280c70004518403980022842017c08901cd007e01280948033000400c86f50bd200bc25b9079059e28f41388729003e018c03c85bb0232231432080390d5a215c31c4079803a00bc25b9079059e17a42f385dd0e3a16cc25c84950505018e01780f0803f00bc25b85dd02d601e4031801f00a201c404b93c30b6612e42c591cd03562c32031c001147a00bc25b90790e8600c63a48030805f006437a801d005e19e403a402f8002006437a85dd0192037c11c8271061a00bc03186270c662a642838a5e80c7000400c86f5020601e43158505224628c49ae8a5a805f032406c80198c9a018c2a985e90bba00740508091053600bc052871d00620e2436a801901d2215c51d4019817216042bf80630aa600bc2ee80a1053617a400e8091014a1c7401886d50712179c0c6800312fa045c32e80df10ae09c451d80188173018c2a9802f0bba028414d85e9003a0244052871d00621b541c4800312fa12cc06985910b16037c1388857147603a408b80198032038c01340198bd2006422d81bb068502962f485dd003a16cc297402f8122018c001802f01b60292017c01d025e00ba052c0390127009404940918142018c2ee804d014a02440ca8097007600e40df80948123028403180a504e2000c4be85530122)) (q (ReplayFast.packedGroup 5 0x1627d800180020012001c3b500f1000600080b300050016000800b009e0084031800501421a4405480d4800b000403180090016013c1cc80210226001428588b321560032002c0010042044c1cc8009000601140d181bd00a2001490188b32156018c005804f001b02a41da807520020242002c1bd022617040b5855d01120014041883c801703bc004c02d0005001e00083988007000400783990122008408980070142000c005804e800703bc00140078002000c089800f012205ac1cc8009015201540038075009e0b4427a856306c50026001800f03460304004912a800712b4000811300f21594010800302d60e6400780170026004405080c1001a002402080728023142c45b910b1166223427a801122fe03b434380650f0e040a009c01700260004010816b0152010c08080d50d0e0ca2009c00302d6030400680e50cde0104036810c80070004001800f01220e6400b811301a2033c054807501fa013c39080130142030405c801909ea0dba009c001009e044c01080910732002e50380628007005c005800102260e6406880cf0216000c27a80c10031002e00080130036044c01080a103fa05ac1cc801701a2033c0768011003200540f4800a8037005c06780c10441006606584ac8027005c0884011810215e2007c42100020e640b5811301f6008400b81af0086013c005850b116642ac00780a10182003405280cf0cde516c02088a8801f00041cc830f00c5003600b8106801700040b58043009e0084054800d005e002a006c001009e00840b5806d011a03dc005c0a101aa1a4403140038002000a004c0c100ad001e065802e800b009407540038732138c05040018016017c002800d000601bc1388007006a01dc317802100620004a19926300ce04e42424007800e00340008271008a00b4007807b001245640718be5002100260028003093a357469c83871b5e002401b865f06960482008c1a3000a000c03b82cf0c5e0044000400f8002001c0228005006200b40d185c5000609c403b82cf0c5e056401d800f012a004602981ea801f00140018077096e00c42aa8549011631e4013400780020114001862f096e0004003935b022e023c007801100c207aa008c00100060074042811e801f13c405040078002003c0038158801f00140018077059e02d40188001022e014c06e806b003d0036000805d000a000c03740078a06044a001c0070002003c0188003020a00b400687952251001e0008045005a0014001800d0446001c03f909c801f007400080130032008c0088045005a15cc05381a300063e7c663800f00520854002800d0c62037c00d80468053) (q (ReplayFast.packedGroup 4 0x16042a986f1017605d415340018016000c02785550002002426a800d0eb6005a006c003009e1e6c00b80030f5e013a004c00b0002000c027855708ae05ac0f881eb0b0e166c00686a10f2a081400b4001800e00242268113000a0284000848d21f500260038113000a0084001804f111a22cc64e808919be002403a4001800e0284226855702260014010816b03d6161c00090b7010e223401e88b30056327400980890aca494403c400da2f2005a005c0070072000c027816b0042044c002801500ea337c3d791790112018c64e88b3111a00442ff80a08007001c2de8783003203ec3ab80790042044c2d18005001e028400181bd001600e405c81cb076a024420d8721223e067c67f890d25c2203a005c00701f6044c00780a1000606f42e080050b46008400b816b003201e43c181a30016024411d872123c2157404485b50e1a492c3e280830c9d002e00c80790346018c00380fb0226003c0508003037a17040028021001a244c45d872b0f8a32740444003800e03ec01081130b46002c45990ab223e000c048400f800e168c246800e8007000c00cc0070042044c0028565240622cc85580630042003407d401780ea00560048006800301640004013a4020002008d2d10001003e6868000801b456c000400ba15e0002004c6770001) (ReplayFast.packedGroup 0 0x5c00081130042002c00380050006013c39387af19be2c0c2f786b508ee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35410 : (runProg 6 (evenMask 217) (s35410,get4 s35410 0) p35410).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1857 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3935 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 57] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 29] [40] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 29] [40] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6581 := (m.poolC false [29, 51] [40] 0 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6605 := (m.poolC false [30, 39] [40] 0 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h16 h32 h54 h78 h84 h87 h92 h93 h96 h104 h112 h118 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s35410 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3462,(R Z7821 u104 104),(R u1 Z3 1)⟩,⟨(R u16 Z790 16),(R (R Z5020 u32 32) u96 96),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1583,Z6068,Z1583,Z1583⟩,⟨(R u49 Z2525 49),Z6973,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z163,Z3653,Z163,Z163⟩,⟨(R Z1093 u93 93),(R (R Z5186 u78 78) u112 112),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R Z1885 u104 104),Z6356,(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨(R u54 Z2757 54),Z7230,(R u54 Z2757 54),(R u54 Z2757 54)⟩⟩,⟨⟨Z328,Z3874,Z328,Z328⟩,⟨Z1207,(R (R Z5469 u32 32) u96 96),Z1207,Z1207⟩,⟨Z2066,(R Z6608 u104 104),Z2066,Z2066⟩,⟨(R Z2972 u60 60),(R Z7474 u104 104),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z485,(R (R Z4741 u32 32) u96 96),Z485,Z485⟩,⟨(R u92 Z1348 92),(R Z5741 u93 93),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u109 Z2314 109),Z6820,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3210 u118 118),Z7632,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3515,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z904,(R (R Z5084 u78 78) u84 84),Z904,Z904⟩,⟨(R (R Z1624 u87 87) u93 93),Z6124,(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u49 Z2576 49),Z7011,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z193 u84 84),Z3710,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1109,(R (R (R Z5258 u32 32) u93 93) u96 96),Z1109,Z1109⟩,⟨Z1950,Z6402,Z1950,Z1950⟩,⟨Z2827,Z7267,Z2827,Z2827⟩⟩,⟨⟨Z356,(R (R Z4082 u32 32) u96 96),Z356,Z356⟩,⟨(R (R Z1253 u84 84) u96 96),(R (R (R Z5545 u32 32) u87 87) u96 96),(R (R Z1253 u84 84) u96 96),(R (R Z1253 u84 84) u96 96)⟩,⟨Z2180,Z6678,Z2180,Z2180⟩,⟨(R u43 Z3018 43),Z7505,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4798 u84 84),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u92 Z1390 92),(R (R (R Z5769 u32 32) u96 96) u112 112),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u45 Z2330 45),Z6856,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3262,Z7662,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3555,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z957,(R Z5120 u78 78),Z957,Z957⟩,⟨Z1774,Z6178,Z1774,Z1774⟩,⟨Z2647,Z7081,Z2647,Z2647⟩⟩,⟨⟨Z262,Z3765,Z262,Z262⟩,⟨Z1142,(R (R (R Z5342 u32 32) u84 84) u96 96),Z1142,Z1142⟩,⟨Z2000,Z6460,Z2000,Z2000⟩,⟨(R u54 Z2851 54),Z7414,(R u54 Z2851 54),(R u54 Z2851 54)⟩⟩,⟨⟨Z372,(R (R Z4330 u32 32) u96 96),Z372,Z372⟩,⟨(R Z1302 u93 93),(R (R (R Z5598 u32 32) u93 93) u96 96),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨(R u107 Z2227 107),Z6739,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u124 Z3092 124),Z7539,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u92 Z607 92),(R Z4871 u112 112),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1472,(R Z5828 u112 112),Z1472,Z1472⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6892,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3322,Z7700,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3595,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1001,(R (R (R Z5153 u32 32) u78 78) u96 96),Z1001,Z1001⟩,⟨Z1849,Z6302,Z1849,Z1849⟩,⟨(R u54 (R u49 Z2688 49) 54),Z7195,(R u54 (R u49 Z2688 49) 54),(R u54 (R u49 Z2688 49) 54)⟩⟩,⟨⟨(R Z294 u78 78),Z3821,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1159,(R Z5383 u84 84),Z1159,Z1159⟩,⟨Z2050,Z6526,Z2050,Z2050⟩,⟨(R Z2891 u104 104),Z7439,(R Z2891 u104 104),(R Z2891 u104 104)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4560 u32 32) u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1329 u28 28),(R (R Z5663 u32 32) u96 96),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u43 Z2246 43),Z6790,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u109 Z3143 109),(R Z7572 u104 104),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z724,(R (R Z4947 u84 84) u112 112),Z724,Z724⟩,⟨Z1529,Z6000,Z1529,Z1529⟩,⟨(R u113 Z2508 113),Z6943,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3380,Z7780,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3488,(R Z7841 u104 104),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5030,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1587,(R Z6078 u104 104),Z1587,Z1587⟩,⟨(R u54 (R u49 Z2529 49) 54),Z6980,(R u54 (R u49 Z2529 49) 54),(R u54 (R u49 Z2529 49) 54)⟩⟩,⟨⟨Z167,Z3671,Z167,Z167⟩,⟨Z1097,(R (R Z5197 u84 84) u93 93),Z1097,Z1097⟩,⟨(R Z1889 u104 104),Z6368,(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨Z2794,Z7235,Z2794,Z2794⟩⟩,⟨⟨Z335,Z3880,Z335,Z335⟩,⟨Z1214,Z5482,Z1214,Z1214⟩,⟨Z2072,Z6622,Z2072,Z2072⟩,⟨Z2979,Z7481,Z2979,Z2979⟩⟩,⟨⟨Z499,(R (R Z4752 u78 78) u84 84),Z499,Z499⟩,⟨Z1352,(R (R Z5755 u32 32) u96 96),Z1352,Z1352⟩,⟨(R u109 Z2318 109),Z6828,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3234,(R Z7637 u104 104),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3522,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z908,(R (R (R Z5092 u32 32) u78 78) u96 96),Z908,Z908⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6138,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2603 113),Z7021,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3735,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u54 Z1113 54),(R (R Z5270 u32 32) u96 96),(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨(R u54 Z1959 54),Z6416,(R u54 Z1959 54),(R u54 Z1959 54)⟩,⟨(R Z2836 u87 87),Z7285,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z360,(R (R Z4128 u78 78) u84 84),Z360,Z360⟩,⟨Z1261,(R (R (R Z5550 u32 32) u87 87) u96 96),Z1261,Z1261⟩,⟨Z2203,Z6708,Z2203,Z2203⟩,⟨(R u124 (R u107 Z3033 107) 124),Z7513,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R u107 Z551 107),Z4831,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u92 Z1395 92),(R (R (R Z5774 u32 32) u96 96) u112 112),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u45 Z2334 45),Z6862,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3267,Z7668,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3564,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z962,(R (R Z5127 u78 78) u93 93),Z962,Z962⟩,⟨Z1781,Z6197,Z1781,Z1781⟩,⟨(R Z2653 u60 60),Z7109,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z269,Z3794,Z269,Z269⟩,⟨(R Z1146 u118 118),(R (R Z5358 u84 84) u112 112),(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨Z2018,(R Z6472 u104 104),Z2018,Z2018⟩,⟨(R u54 Z2855 54),Z7420,(R u54 Z2855 54),(R u54 Z2855 54)⟩⟩,⟨⟨Z385,(R (R (R Z4384 u32 32) u87 87) u96 96),Z385,Z385⟩,⟨Z1307,(R (R Z5610 u32 32) u96 96),Z1307,Z1307⟩,⟨(R u107 Z2232 107),Z6745,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u124 (R u92 Z3096 92) 124),Z7545,(R u124 (R u92 Z3096 92) 124),(R u124 (R u92 Z3096 92) 124)⟩⟩,⟨⟨(R u45 Z622 45),(R Z4884 u112 112),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1477,Z5954,Z1477,Z1477⟩,⟨Z2456,Z6905,Z2456,Z2456⟩,⟨Z3328,Z7705,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3602,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1014 u28 28),(R Z5158 u78 78),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1857,Z6316,Z1857,Z1857⟩,⟨(R u113 Z2719 113),Z7203,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3828,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1163,(R (R Z5392 u84 84) u112 112),Z1163,Z1163⟩,⟨Z2054,Z6574,Z2054,Z2054⟩,⟨(R u113 Z2928 113),Z7454,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z459,(R (R (R Z4569 u32 32) u96 96) u112 112),Z459,Z459⟩,⟨(R u92 Z1334 92),(R (R (R Z5667 u32 32) u96 96) u112 112),(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨(R u107 Z2270 107),Z6797,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u54 Z3173 54),Z7597,(R u54 Z3173 54),(R u54 Z3173 54)⟩⟩,⟨⟨Z767,Z4958,Z767,Z767⟩,⟨Z1539,Z6010,Z1539,Z1539⟩,⟨(R u113 Z2512 113),Z6951,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3415,(R Z7786 u104 104),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3495,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5063 u32 32) u78 78) u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1591,Z6098,Z1591,Z1591⟩,⟨(R u113 Z2550 113),Z7001,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z178,Z3683,Z178,Z178⟩,⟨Z1101,(R Z5223 u87 87),Z1101,Z1101⟩,⟨(R u109 Z1918 109),(R Z6378 u104 104),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2807,Z7240,Z2807,Z2807⟩⟩,⟨⟨Z348,Z3884,Z348,Z348⟩,⟨Z1224,(R (R Z5521 u87 87) u93 93),Z1224,Z1224⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6634,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u124 Z2986 124),Z7489,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4764 u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1371,(R (R Z5760 u32 32) u96 96),Z1371,Z1371⟩,⟨(R u109 Z2322 109),Z6838,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3239,Z7652,Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3540,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z929,(R (R (R (R Z5105 u32 32) u78 78) u87 87) u96 96),Z929,Z929⟩,⟨Z1754,Z6150,Z1754,Z1754⟩,⟨(R u113 Z2613 113),Z7028,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3756,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1123,(R (R Z5275 u32 32) u96 96),Z1123,Z1123⟩,⟨Z1987,(R Z6426 u104 104),Z1987,Z1987⟩,⟨Z2840,Z7400,Z2840,Z2840⟩⟩,⟨⟨(R u16 Z364 16),(R (R (R Z4152 u32 32) u78 78) u96 96),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1276,(R Z5562 u87 87),Z1276,Z1276⟩,⟨(R u43 Z2212 43),Z6716,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u107 Z3042 107),Z7521,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4860 u32 32) u96 96),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u92 Z1442 92),(R (R (R Z5779 u32 32) u96 96) u112 112),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u45 Z2339 45),(R Z6872 u104 104),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3292,(R Z7676 u104 104),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3572,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z986 u84 84),(R (R Z5140 u78 78) u93 93),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u107 Z1815 107),Z6206,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u124 Z2662 124),Z7140,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z273,Z3810,Z273,Z273⟩,⟨Z1151,(R (R (R Z5374 u32 32) u84 84) u96 96),Z1151,Z1151⟩,⟨Z2034,Z6492,Z2034,Z2034⟩,⟨Z2871,Z7426,Z2871,Z2871⟩⟩,⟨⟨(R Z402 u104 104),(R (R Z4473 u32 32) u96 96),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1315,(R (R Z5615 u32 32) u96 96),Z1315,Z1315⟩,⟨(R u107 Z2236 107),Z6779,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3105,(R Z7555 u104 104),Z3105,Z3105⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4905 u78 78) u84 84),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1489,Z5972,Z1489,Z1489⟩,⟨(R u49 Z2493 49),Z6916,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3353,Z7711,Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z139,Z3620,Z139,Z139⟩,⟨Z1057,(R Z5170 u78 78),Z1057,Z1057⟩,⟨Z1862,(R Z6326 u104 104),Z1862,Z1862⟩,⟨(R Z2731 u118 118),(R Z7209 u104 104),(R Z2731 u118 118),(R Z2731 u118 118)⟩⟩,⟨⟨Z308,Z3842,Z308,Z308⟩,⟨Z1167,Z5435,Z1167,Z1167⟩,⟨Z2058,Z6590,Z2058,Z2058⟩,⟨Z2946,Z7459,Z2946,Z2946⟩⟩,⟨⟨Z472,(R (R Z4582 u32 32) u96 96),Z472,Z472⟩,⟨Z1338,(R (R (R Z5708 u32 32) u93 93) u96 96),Z1338,Z1338⟩,⟨(R u107 Z2277 107),Z6805,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3197,Z7602,Z3197,Z3197⟩⟩,⟨⟨(R Z775 u80 80),(R (R (R Z5002 u32 32) u93 93) u96 96),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R Z1545 u32 32),Z6026,(R Z1545 u32 32),(R Z1545 u32 32)⟩,⟨(R u113 Z2516 113),Z6958,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3434,Z7795,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3501,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z883,(R (R (R Z5077 u78 78) u84 84) u93 93),Z883,Z883⟩,⟨(R (R (R Z1620 u87 87) u93 93) u96 96),Z6114,(R (R (R Z1620 u87 87) u93 93) u96 96),(R (R (R Z1620 u87 87) u93 93) u96 96)⟩,⟨(R u113 Z2557 113),Z7006,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3691,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u54 Z1105 54),(R Z5234 u87 87),(R u54 Z1105 54),(R u54 Z1105 54)⟩,⟨(R u109 Z1931 109),Z6392,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2816,(R Z7259 u104 104),Z2816,Z2816⟩⟩,⟨⟨(R Z352 u87 87),(R Z3986 u84 84),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R (R (R Z1248 u84 84) u87 87) u96 96),(R (R Z5540 u87 87) u93 93),(R (R (R Z1248 u84 84) u87 87) u96 96),(R (R (R Z1248 u84 84) u87 87) u96 96)⟩,⟨Z2175,(R Z6654 u104 104),Z2175,Z2175⟩,⟨Z2990,(R Z7495 u104 104),Z2990,Z2990⟩⟩,⟨⟨(R Z510 u78 78),(R (R (R Z4789 u32 32) u84 84) u96 96),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1385 u28 28),(R (R Z5764 u32 32) u96 96),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u109 Z2326 109),Z6851,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3255,Z7657,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3547,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z933 u84 84),(R (R Z5111 u78 78) u87 87),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1769,Z6164,Z1769,Z1769⟩,⟨Z2626,Z7036,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z239 65),Z3761,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1132,(R Z5319 u84 84),Z1132,Z1132⟩,⟨(R (R Z1993 u104 104) u118 118),Z6442,(R (R Z1993 u104 104) u118 118),(R (R Z1993 u104 104) u118 118)⟩,⟨(R u54 Z2844 54),Z7406,(R u54 Z2844 54),(R u54 Z2844 54)⟩⟩,⟨⟨(R u16 Z368 16),(R (R Z4259 u84 84) u87 87),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1284,(R (R Z5577 u87 87) u112 112),Z1284,Z1284⟩,⟨(R u43 Z2217 43),(R Z6725 u104 104),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u124 (R u92 Z3085 92) 124),Z7534,(R u124 (R u92 Z3085 92) 124),(R u124 (R u92 Z3085 92) 124)⟩⟩,⟨⟨Z593,(R (R Z4864 u32 32) u96 96),Z593,Z593⟩,⟨(R (R u92 (R Z1460 u84 84) 92) u96 96),(R (R Z5785 u32 32) u96 96),(R (R u92 (R Z1460 u84 84) 92) u96 96),(R (R u92 (R Z1460 u84 84) 92) u96 96)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6882,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3317,Z7681,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3579,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z993,(R (R (R Z5149 u32 32) u78 78) u96 96),Z993,Z993⟩,⟨(R u107 Z1828 107),Z6226,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u124 Z2671 124),(R Z7158 u104 104),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z285,Z3816,Z285,Z285⟩,⟨Z1155,(R (R (R Z5378 u32 32) u84 84) u96 96),Z1155,Z1155⟩,⟨(R Z2044 u104 104),Z6504,(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨(R (R Z2887 u104 104) u118 118),Z7433,(R (R Z2887 u104 104) u118 118),(R (R Z2887 u104 104) u118 118)⟩⟩,⟨⟨Z406,(R (R (R Z4516 u32 32) u93 93) u96 96),Z406,Z406⟩,⟨Z1325,(R Z5645 u112 112),Z1325,Z1325⟩,⟨(R u107 Z2240 107),Z6784,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u45 Z3125 45),Z7565,(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨(R u16 Z683 16),(R Z4921 u84 84),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1525,Z5984,Z1525,Z1525⟩,⟨(R u49 Z2502 49),Z6937,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3373,Z7771,Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z159,Z3637,Z159,Z159⟩,⟨Z1067,(R Z5177 u78 78),Z1067,Z1067⟩,⟨Z1877,Z6342,Z1877,Z1877⟩,⟨(R u54 Z2749 54),Z7218,(R u54 Z2749 54),(R u54 Z2749 54)⟩⟩,⟨⟨Z319,Z3854,Z319,Z319⟩,⟨Z1201,(R (R Z5465 u32 32) u96 96),Z1201,Z1201⟩,⟨Z2062,Z6598,Z2062,Z2062⟩,⟨Z2965,Z7466,Z2965,Z2965⟩⟩,⟨⟨Z478,(R (R Z4588 u32 32) u96 96),Z478,Z478⟩,⟨(R u92 Z1344 92),(R (R (R (R Z5712 u32 32) u93 93) u96 96) u112 112),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R u45 Z2310 45),Z6811,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3206 u118 118),Z7613,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R u16 Z781 16),(R (R Z5015 u32 32) u96 96),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R (R (R Z1569 u78 78) u93 93) u96 96),Z6046,(R (R (R Z1569 u78 78) u93 93) u96 96),(R (R (R Z1569 u78 78) u93 93) u96 96)⟩,⟨(R u113 Z2521 113),(R Z6965 u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3452,(R Z7803 u104 104),Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3464,(R Z7822 u104 104),(R u1 Z4 1)⟩,⟨(R u16 Z792 16),Z5023,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨Z1584,Z6070,Z1584,Z1584⟩,⟨(R u49 Z2526 49),Z6975,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z164,Z3654,Z164,Z164⟩,⟨(R (R Z1094 u87 87) u93 93),(R Z5188 u78 78),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨(R Z1886 u104 104),Z6358,(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨(R u54 Z2759 54),Z7231,(R u54 Z2759 54),(R u54 Z2759 54)⟩⟩,⟨⟨Z330,Z3875,Z330,Z330⟩,⟨Z1208,(R (R Z5471 u32 32) u96 96),Z1208,Z1208⟩,⟨Z2067,Z6610,Z2067,Z2067⟩,⟨(R u124 Z2973 124),(R Z7476 u104 104),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z488,(R Z4746 u112 112),Z488,Z488⟩,⟨(R u92 Z1349 92),(R (R Z5745 u93 93) u112 112),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u109 Z2315 109),Z6822,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3211,Z7634,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3517,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z905,(R (R Z5086 u78 78) u84 84),Z905,Z905⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6126,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2579 49),(R Z7016 u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z194,Z3713,Z194,Z194⟩,⟨(R u54 Z1110 54),(R Z5267 u93 93),(R u54 Z1110 54),(R u54 Z1110 54)⟩,⟨(R u54 Z1953 54),Z6404,(R u54 Z1953 54),(R u54 Z1953 54)⟩,⟨Z2830,Z7270,Z2830,Z2830⟩⟩,⟨⟨Z357,(R (R Z4083 u32 32) u96 96),Z357,Z357⟩,⟨Z1254,(R (R (R (R Z5546 u32 32) u87 87) u96 96) u112 112),Z1254,Z1254⟩,⟨Z2199,Z6682,Z2199,Z2199⟩,⟨(R u43 Z3019 43),(R Z7506 u104 104),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4803 u32 32) u96 96),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u92 Z1391 92),(R (R Z5770 u32 32) u96 96),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u45 Z2331 45),(R Z6857 u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3263,Z7665,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3557,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z958,(R (R Z5122 u78 78) u112 112),Z958,Z958⟩,⟨Z1778,Z6182,Z1778,Z1778⟩,⟨(R Z2649 u60 60),Z7086,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z263,Z3769,Z263,Z263⟩,⟨(R Z1143 u118 118),(R Z5343 u84 84),(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨Z2006,Z6464,Z2006,Z2006⟩,⟨(R u54 Z2852 54),Z7415,(R u54 Z2852 54),(R u54 Z2852 54)⟩⟩,⟨⟨(R u16 Z373 16),(R (R Z4332 u32 32) u96 96),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1304,(R (R Z5603 u93 93) u112 112),Z1304,Z1304⟩,⟨(R u107 Z2228 107),Z6740,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u124 (R u92 Z3093 92) 124),(R Z7540 u104 104),(R u124 (R u92 Z3093 92) 124),(R u124 (R u92 Z3093 92) 124)⟩⟩,⟨⟨(R u92 Z611 92),Z4876,(R u92 Z611 92),(R u92 Z611 92)⟩,⟨Z1473,(R Z5843 u112 112),Z1473,Z1473⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6895 u104 104),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3324,Z7702,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3596,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1002,(R (R (R Z5155 u32 32) u78 78) u96 96),Z1002,Z1002⟩,⟨Z1850,Z6304,Z1850,Z1850⟩,⟨(R u49 Z2693 49),Z7197,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R Z295 u78 78),Z3823,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1160,(R (R Z5385 u84 84) u112 112),Z1160,Z1160⟩,⟨Z2051,Z6530,Z2051,Z2051⟩,⟨(R (R Z2892 u104 104) u118 118),Z7442,(R (R Z2892 u104 104) u118 118),(R (R Z2892 u104 104) u118 118)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4564 u32 32) u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1330 u28 28),(R (R Z5664 u32 32) u96 96),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u43 Z2247 43),Z6792,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u109 Z3145 109),Z7579,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u16 Z732 16),(R Z4948 u84 84),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1536,Z6002,Z1536,Z1536⟩,⟨(R u113 Z2509 113),Z6945,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3388,Z7781,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3489,(R Z7842 u104 104),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z5032,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1588,Z6082,Z1588,Z1588⟩,⟨(R u49 Z2530 49),Z6981,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z172,Z3672,Z172,Z172⟩,⟨Z1098,(R (R (R Z5198 u32 32) u84 84) u96 96),Z1098,Z1098⟩,⟨Z1890,Z6370,Z1890,Z1890⟩,⟨Z2795,Z7236,Z2795,Z2795⟩⟩,⟨⟨Z341,Z3881,Z341,Z341⟩,⟨Z1217,(R Z5483 u112 112),Z1217,Z1217⟩,⟨Z2075,Z6624,Z2075,Z2075⟩,⟨(R u124 Z2983 124),Z7482,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z500,(R (R Z4754 u78 78) u87 87),Z500,Z500⟩,⟨Z1353,(R (R (R Z5756 u32 32) u96 96) u112 112),Z1353,Z1353⟩,⟨(R u109 Z2319 109),Z6830,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3235,Z7638,Z3235,Z3235⟩⟩⟩,⟨⟨⟨Z35,Z3524,Z35,Z35⟩,⟨Z926,(R Z5094 u78 78),Z926,Z926⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6140,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2604 113),(R Z7022 u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3737,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u54 Z1114 54),(R (R Z5271 u32 32) u96 96),(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨(R u54 Z1962 54),Z6418,(R u54 Z1962 54),(R u54 Z1962 54)⟩,⟨(R Z2837 u87 87),Z7292,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u16 Z361 16),(R (R (R Z4149 u32 32) u78 78) u96 96),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1266,(R Z5551 u87 87),Z1266,Z1266⟩,⟨Z2204,Z6710,Z2204,Z2204⟩,⟨(R u124 (R u107 Z3035 107) 124),Z7514,(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4839 u32 32) u96 96),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1397,(R (R Z5775 u32 32) u96 96),Z1397,Z1397⟩,⟨(R u45 Z2335 45),(R Z6863 u104 104),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3272,Z7671,Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3566,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z983 u84 84) u87 87),(R (R (R Z5128 u32 32) u78 78) u96 96),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1782,Z6198,Z1782,Z1782⟩,⟨(R Z2654 u60 60),Z7119,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z270,Z3795,Z270,Z270⟩,⟨(R Z1147 u118 118),(R (R (R (R Z5363 u32 32) u84 84) u93 93) u96 96),(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z2020,Z6476,Z2020,Z2020⟩,⟨(R u54 Z2856 54),Z7422,(R u54 Z2856 54),(R u54 Z2856 54)⟩⟩,⟨⟨Z391,(R Z4415 u87 87),Z391,Z391⟩,⟨Z1312,(R (R Z5611 u32 32) u96 96),Z1312,Z1312⟩,⟨(R u107 Z2233 107),Z6749,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u124 (R u92 Z3097 92) 124),(R Z7546 u104 104),(R u124 (R u92 Z3097 92) 124),(R u124 (R u92 Z3097 92) 124)⟩⟩,⟨⟨(R u45 Z628 45),Z4885,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1484,Z5958,Z1484,Z1484⟩,⟨(R u49 Z2490 49),Z6908,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3337,(R Z7706 u104 104),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3603,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1042,(R Z5165 u78 78),Z1042,Z1042⟩,⟨Z1858,Z6318,Z1858,Z1858⟩,⟨(R u113 Z2720 113),Z7204,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3829,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1164,(R Z5413 u84 84),Z1164,Z1164⟩,⟨Z2055,(R Z6578 u104 104),Z2055,Z2055⟩,⟨(R u113 Z2934 113),(R Z7455 u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z463,(R (R (R Z4570 u32 32) u96 96) u112 112),Z463,Z463⟩,⟨(R u92 Z1335 92),(R (R Z5668 u32 32) u96 96),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z6800 u104 104),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u54 Z3176 54),Z7598,(R u54 Z3176 54),(R u54 Z3176 54)⟩⟩,⟨⟨(R Z772 u80 80),(R (R (R Z4969 u32 32) u87 87) u96 96),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1540 u32 32),Z6012,(R Z1540 u32 32),(R Z1540 u32 32)⟩,⟨(R u113 Z2513 113),(R Z6953 u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3417,Z7788,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3496,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z5066 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1592,Z6100,Z1592,Z1592⟩,⟨(R u113 Z2551 113),Z7002,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z180,Z3684,Z180,Z180⟩,⟨(R u54 Z1102 54),(R (R Z5224 u87 87) u93 93),(R u54 Z1102 54),(R u54 Z1102 54)⟩,⟨(R u109 Z1924 109),Z6382,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2809,Z7246,Z2809,Z2809⟩⟩,⟨⟨(R Z349 u87 87),Z3885,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R Z1225 u32 32),(R (R (R Z5522 u32 32) u87 87) u96 96),(R Z1225 u32 32),(R Z1225 u32 32)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6642,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u124 Z2987 124),Z7490,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4766 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1381 u28 28),(R (R Z5761 u32 32) u96 96),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u109 Z2323 109),Z6848,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3241,Z7653,Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3542,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z930 u84 84),(R (R Z5107 u78 78) u87 87),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1755,Z6158,Z1755,Z1755⟩,⟨(R u113 Z2614 113),Z7029,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3758,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1124,(R (R Z5276 u32 32) u96 96),Z1124,Z1124⟩,⟨(R (R Z1990 u104 104) u118 118),Z6430,(R (R Z1990 u104 104) u118 118),(R (R Z1990 u104 104) u118 118)⟩,⟨(R u54 Z2841 54),Z7402,(R u54 Z2841 54),(R u54 Z2841 54)⟩⟩,⟨⟨Z365,(R Z4183 u78 78),Z365,Z365⟩,⟨Z1278,(R Z5568 u87 87),Z1278,Z1278⟩,⟨(R u43 Z2213 43),Z6719,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u107 Z3044 107),Z7531,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z565,(R (R Z4861 u32 32) u96 96),Z565,Z565⟩,⟨(R u124 (R u92 Z1443 92) 124),(R (R (R Z5781 u32 32) u96 96) u112 112),(R u124 (R u92 Z1443 92) 124),(R u124 (R u92 Z1443 92) 124)⟩,⟨(R u109 Z2360 109),(R Z6873 u104 104),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u124 Z3295 124),(R Z7677 u104 104),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3574,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z988 u87 87),(R (R Z5142 u78 78) u93 93),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u107 Z1818 107),(R Z6210 u104 104),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u124 Z2665 124),Z7142,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z276,Z3811,Z276,Z276⟩,⟨Z1152,(R (R (R Z5375 u32 32) u84 84) u96 96),Z1152,Z1152⟩,⟨Z2038,Z6497,Z2038,Z2038⟩,⟨Z2873,Z7427,Z2873,Z2873⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),(R (R Z4474 u32 32) u96 96),(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨Z1316,(R (R Z5616 u32 32) u96 96),Z1316,Z1316⟩,⟨(R u107 Z2237 107),Z6780,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u45 Z3108 45),(R Z7556 u104 104),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R (R Z4911 u32 32) u78 78) u96 96),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1490,Z5974,Z1490,Z1490⟩,⟨(R u49 Z2495 49),Z6932,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3357,(R Z7712 u104 104),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z141,Z3632,Z141,Z141⟩,⟨Z1063,(R Z5172 u78 78),Z1063,Z1063⟩,⟨Z1866,Z6330,Z1866,Z1866⟩,⟨(R u54 Z2736 54),Z7210,(R u54 Z2736 54),(R u54 Z2736 54)⟩⟩,⟨⟨Z309,Z3845,Z309,Z309⟩,⟨Z1168,(R (R Z5444 u32 32) u96 96),Z1168,Z1168⟩,⟨Z2059,Z6594,Z2059,Z2059⟩,⟨Z2952,Z7460,Z2952,Z2952⟩⟩,⟨⟨Z474,(R (R Z4583 u32 32) u96 96),Z474,Z474⟩,⟨Z1341,(R (R (R Z5709 u32 32) u93 93) u96 96),Z1341,Z1341⟩,⟨(R u124 (R u107 Z2278 107) 124),Z6806,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨Z3200,Z7604,Z3200,Z3200⟩⟩,⟨⟨Z776,(R (R Z5012 u32 32) u96 96),Z776,Z776⟩,⟨Z1563,Z6034,Z1563,Z1563⟩,⟨(R u113 Z2517 113),Z6959,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3437,Z7796,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3506,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z894,(R (R (R (R Z5078 u32 32) u78 78) u84 84) u96 96),Z894,Z894⟩,⟨(R (R Z1621 u93 93) u96 96),Z6116,(R (R Z1621 u93 93) u96 96),(R (R Z1621 u93 93) u96 96)⟩,⟨(R u113 Z2558 113),Z7007,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3694,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1106,(R (R Z5237 u32 32) u96 96),Z1106,Z1106⟩,⟨Z1939,Z6394,Z1939,Z1939⟩,⟨Z2818,Z7260,Z2818,Z2818⟩⟩,⟨⟨Z353,(R (R Z4010 u32 32) u96 96),Z353,Z353⟩,⟨(R (R (R Z1249 u84 84) u87 87) u96 96),(R (R Z5541 u87 87) u93 93),(R (R (R Z1249 u84 84) u87 87) u96 96),(R (R (R Z1249 u84 84) u87 87) u96 96)⟩,⟨Z2176,(R Z6662 u104 104),Z2176,Z2176⟩,⟨Z2991,Z7500,Z2991,Z2991⟩⟩,⟨⟨(R Z511 u78 78),(R Z4792 u84 84),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u92 Z1387 92),(R (R Z5766 u32 32) u96 96),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u109 Z2327 109),Z6853,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3258,Z7658,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3550,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z934,(R (R Z5113 u78 78) u87 87),Z934,Z934⟩,⟨Z1770,Z6166,Z1770,Z1770⟩,⟨Z2628,Z7069,Z2628,Z2628⟩⟩,⟨⟨Z244,Z3762,Z244,Z244⟩,⟨Z1133,(R (R (R (R Z5330 u32 32) u84 84) u87 87) u96 96),Z1133,Z1133⟩,⟨(R Z1994 u118 118),Z6446,(R Z1994 u118 118),(R Z1994 u118 118)⟩,⟨Z2845,Z7408,Z2845,Z2845⟩⟩,⟨⟨Z369,(R (R (R Z4274 u32 32) u84 84) u96 96),Z369,Z369⟩,⟨Z1290,(R Z5582 u87 87),Z1290,Z1290⟩,⟨(R u43 Z2222 43),Z6726,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u124 (R u92 Z3087 92) 124),Z7536,(R u124 (R u92 Z3087 92) 124),(R u124 (R u92 Z3087 92) 124)⟩⟩,⟨⟨(R u92 Z594 92),(R (R Z4866 u32 32) u96 96),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1467,(R (R Z5788 u32 32) u96 96),Z1467,Z1467⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6883,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3318,Z7687,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3589,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z995,(R (R (R Z5150 u32 32) u78 78) u96 96),Z995,Z995⟩,⟨(R u107 Z1830 107),Z6294,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R Z2677 u84 84),Z7191,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z286,Z3817,Z286,Z286⟩,⟨Z1156,(R (R (R Z5380 u32 32) u84 84) u96 96),Z1156,Z1156⟩,⟨(R Z2046 u104 104),Z6506,(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨(R Z2888 u118 118),Z7435,(R Z2888 u118 118),(R Z2888 u118 118)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4554 u32 32) u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1326,Z5648,Z1326,Z1326⟩,⟨(R u107 Z2241 107),Z6786,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u109 Z3134 109),Z7566,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u16 Z685 16),(R (R Z4927 u32 32) u96 96),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1526,Z5986,Z1526,Z1526⟩,⟨(R u49 Z2505 49),Z6939,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3375,Z7775,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z160,Z3639,Z160,Z160⟩,⟨(R (R Z1089 u87 87) u93 93),(R (R Z5178 u78 78) u112 112),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z1879,Z6346,Z1879,Z1879⟩,⟨(R u54 Z2750 54),Z7226,(R u54 Z2750 54),(R u54 Z2750 54)⟩⟩,⟨⟨Z320,Z3861,Z320,Z320⟩,⟨Z1202,(R (R Z5466 u32 32) u96 96),Z1202,Z1202⟩,⟨Z2063,Z6600,Z2063,Z2063⟩,⟨(R Z2968 u60 60),Z7467,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z480,Z4713,Z480,Z480⟩,⟨(R u92 Z1345 92),(R (R (R Z5713 u32 32) u93 93) u96 96),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R u45 Z2311 45),(R Z6812 u104 104),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3207,(R Z7618 u104 104),Z3207,Z3207⟩⟩,⟨⟨(R u16 Z784 16),(R (R (R Z5016 u32 32) u96 96) u112 112),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R (R Z1570 u78 78) u93 93),Z6050,(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,⟨Z2522,Z6966,Z2522,Z2522⟩,⟨Z3454,Z7810,Z3454,Z3454⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3465,(R Z7834 u104 104),(R u1 Z8 1)⟩,⟨(R u16 Z795 16),(R Z5024 u112 112),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1585,Z6072,Z1585,Z1585⟩,⟨(R u54 (R u49 Z2527 49) 54),(R Z6976 u104 104),(R u54 (R u49 Z2527 49) 54),(R u54 (R u49 Z2527 49) 54)⟩⟩,⟨⟨Z165,Z3658,Z165,Z165⟩,⟨Z1095,(R Z5189 u78 78),Z1095,Z1095⟩,⟨Z1887,Z6360,Z1887,Z1887⟩,⟨(R u54 Z2760 54),(R Z7232 u104 104),(R u54 Z2760 54),(R u54 Z2760 54)⟩⟩,⟨⟨Z331,Z3876,Z331,Z331⟩,⟨Z1211,(R (R Z5472 u32 32) u96 96),Z1211,Z1211⟩,⟨Z2068,Z6612,Z2068,Z2068⟩,⟨(R u124 Z2975 124),(R Z7478 u104 104),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z489,Z4749,Z489,Z489⟩,⟨Z1350,(R (R Z5753 u32 32) u96 96),Z1350,Z1350⟩,⟨(R u109 Z2316 109),(R Z6823 u104 104),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3220,Z7635,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3519,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z906,(R (R Z5088 u78 78) u87 87),Z906,Z906⟩,⟨(R u49 (R u1 Z1697 1) 49),Z6134,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2588 49),Z7017,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3715,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u54 Z1111 54),(R (R Z5268 u32 32) u96 96),(R u54 Z1111 54),(R u54 Z1111 54)⟩,⟨(R u54 Z1955 54),Z6406,(R u54 Z1955 54),(R u54 Z1955 54)⟩,⟨Z2834,Z7271,Z2834,Z2834⟩⟩,⟨⟨(R u16 Z358 16),(R (R Z4084 u32 32) u96 96),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1255,(R (R (R Z5547 u32 32) u87 87) u96 96),Z1255,Z1255⟩,⟨Z2201,Z6702,Z2201,Z2201⟩,⟨(R u124 (R u107 Z3028 107) 124),Z7507,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R u107 Z547 107),(R (R (R Z4816 u32 32) u87 87) u96 96),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u92 Z1392 92),(R (R Z5772 u32 32) u96 96),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u45 Z2332 45),Z6858,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3264,Z7666,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3560,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z959,(R Z5125 u78 78),Z959,Z959⟩,⟨Z1779,Z6186,Z1779,Z1779⟩,⟨(R Z2650 u60 60),Z7095,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z267,Z3773,Z267,Z267⟩,⟨(R Z1144 u118 118),(R (R Z5347 u84 84) u112 112),(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨Z2012,Z6466,Z2012,Z2012⟩,⟨(R u54 Z2853 54),(R Z7417 u104 104),(R u54 Z2853 54),(R u54 Z2853 54)⟩⟩,⟨⟨Z380,(R (R (R Z4382 u32 32) u87 87) u96 96),Z380,Z380⟩,⟨(R Z1305 u93 93),(R (R Z5608 u32 32) u96 96),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u107 Z2229 107),Z6741,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u124 (R u92 Z3094 92) 124),Z7541,(R u124 (R u92 Z3094 92) 124),(R u124 (R u92 Z3094 92) 124)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4878 u112 112),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1474,(R Z5845 u112 112),Z1474,Z1474⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6896,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3325,Z7703,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3598,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1005,(R (R (R Z5156 u32 32) u78 78) u96 96),Z1005,Z1005⟩,⟨Z1853,Z6306,Z1853,Z1853⟩,⟨(R u49 Z2694 49),Z7200,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z296,Z3825,Z296,Z296⟩,⟨Z1161,(R Z5389 u84 84),Z1161,Z1161⟩,⟨Z2052,Z6570,Z2052,Z2052⟩,⟨Z2893,Z7443,Z2893,Z2893⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4566 u32 32) u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1332,(R (R Z5665 u32 32) u96 96),Z1332,Z1332⟩,⟨(R u43 Z2249 43),Z6794,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3158,(R Z7582 u104 104),Z3158,Z3158⟩⟩,⟨⟨Z750,(R Z4951 u84 84),Z750,Z750⟩,⟨Z1537,(R Z6006 u104 104),Z1537,Z1537⟩,⟨(R u113 Z2510 113),Z6947,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3390,(R Z7782 u104 104),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3491,Z7847,(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z5057 u78 78) u84 84),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1589,Z6084,Z1589,Z1589⟩,⟨(R u49 Z2531 49),Z6987,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z174,Z3680,Z174,Z174⟩,⟨(R u54 Z1099 54),(R (R Z5203 u84 84) u112 112),(R u54 Z1099 54),(R u54 Z1099 54)⟩,⟨(R u45 Z1892 45),Z6372,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2796,Z7237,Z2796,Z2796⟩⟩,⟨⟨Z344,Z3882,Z344,Z344⟩,⟨Z1220,Z5504,Z1220,Z1220⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6628,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u124 Z2984 124),Z7487,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z501,(R (R (R Z4758 u32 32) u78 78) u96 96),Z501,Z501⟩,⟨Z1358,(R (R Z5757 u32 32) u96 96),Z1358,Z1358⟩,⟨(R u109 Z2320 109),(R Z6833 u104 104),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3236,Z7641,Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3525,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z927,(R Z5096 u78 78),Z927,Z927⟩,⟨Z1731,Z6142,Z1731,Z1731⟩,⟨(R u113 Z2605 113),(R Z7024 u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3739,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u54 Z1115 54),(R (R (R Z5272 u32 32) u96 96) u112 112),(R u54 Z1115 54),(R u54 Z1115 54)⟩,⟨Z1965,Z6420,Z1965,Z1965⟩,⟨(R Z2838 u87 87),Z7398,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u16 Z362 16),(R (R (R Z4150 u32 32) u78 78) u96 96),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1267,(R Z5559 u87 87),Z1267,Z1267⟩,⟨Z2205,Z6712,Z2205,Z2205⟩,⟨(R u107 Z3037 107),(R Z7516 u104 104),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u107 Z556 107),(R (R (R Z4849 u32 32) u93 93) u96 96),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1403,(R (R Z5777 u32 32) u96 96),Z1403,Z1403⟩,⟨(R u45 Z2336 45),(R Z6869 u104 104),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3278,(R Z7673 u104 104),Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3569,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z984 u84 84) u87 87),(R (R Z5133 u78 78) u112 112),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1784,Z6202,Z1784,Z1784⟩,⟨(R u124 Z2659 124),Z7137,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z271,Z3799,Z271,Z271⟩,⟨Z1149,(R (R (R Z5368 u84 84) u93 93) u112 112),Z1149,Z1149⟩,⟨Z2021,Z6484,Z2021,Z2021⟩,⟨Z2859,Z7423,Z2859,Z2859⟩⟩,⟨⟨(R Z400 u80 80),(R (R Z4430 u32 32) u96 96),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1313,(R (R (R Z5612 u32 32) u96 96) u112 112),Z1313,Z1313⟩,⟨(R u107 Z2234 107),Z6755,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u124 (R u92 Z3098 92) 124),(R Z7552 u104 104),(R u124 (R u92 Z3098 92) 124),(R u124 (R u92 Z3098 92) 124)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4894 u112 112),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1487,Z5962,Z1487,Z1487⟩,⟨(R u49 Z2491 49),Z6910,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3339,Z7707,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3604,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1044,(R Z5166 u78 78),Z1044,Z1044⟩,⟨Z1859,Z6320,Z1859,Z1859⟩,⟨(R u113 Z2725 113),Z7206,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z300,Z3830,Z300,Z300⟩,⟨Z1165,(R (R (R Z5421 u32 32) u87 87) u96 96),Z1165,Z1165⟩,⟨Z2056,Z6581,Z2056,Z2056⟩,⟨(R u113 Z2937 113),Z7456,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z469,(R (R (R Z4571 u32 32) u96 96) u112 112),Z469,Z469⟩,⟨(R u92 Z1336 92),(R (R Z5670 u32 32) u96 96),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u107 Z2272 107),Z6801,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3181,(R Z7599 u104 104),Z3181,Z3181⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4981 u32 32) u96 96),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1541 u32 32),Z6018,(R Z1541 u32 32),(R Z1541 u32 32)⟩,⟨(R u113 Z2514 113),Z6954,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3418,Z7789,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3498,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5074 u78 78) u84 84) u87 87),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1617,Z6102,Z1617,Z1617⟩,⟨(R u113 Z2552 113),(R Z7003 u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z182,Z3686,Z182,Z182⟩,⟨Z1103,(R (R (R Z5225 u32 32) u87 87) u96 96),Z1103,Z1103⟩,⟨(R u109 Z1925 109),Z6384,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2810,Z7247,Z2810,Z2810⟩⟩,⟨⟨(R Z350 u87 87),Z3886,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R Z1227 u32 32),(R Z5531 u87 87),(R Z1227 u32 32),(R Z1227 u32 32)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6646,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u124 Z2988 124),Z7492,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4768 u84 84),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1382 u28 28),(R (R Z5762 u32 32) u96 96),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u109 Z2324 109),Z6849,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3246,(R Z7654 u104 104),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3545,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z931 u84 84),(R (R Z5108 u78 78) u87 87),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1756,Z6160,Z1756,Z1756⟩,⟨(R u113 Z2616 113),Z7030,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3759,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1126,Z5296,Z1126,Z1126⟩,⟨(R Z1991 u104 104),Z6438,(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨(R u54 Z2842 54),Z7403,(R u54 Z2842 54),(R u54 Z2842 54)⟩⟩,⟨⟨Z366,(R (R Z4214 u32 32) u96 96),Z366,Z366⟩,⟨Z1279,(R Z5570 u87 87),Z1279,Z1279⟩,⟨(R u43 Z2214 43),Z6722,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u107 Z3045 107),Z7532,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u16 Z576 16),(R (R Z4862 u32 32) u96 96),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u124 (R u92 Z1449 92) 124),(R (R (R Z5782 u32 32) u96 96) u112 112),(R u124 (R u92 Z1449 92) 124),(R u124 (R u92 Z1449 92) 124)⟩,⟨(R u109 Z2361 109),Z6875,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u124 Z3301 124),Z7679,(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩⟩,⟨⟨⟨Z87,Z3575,Z87,Z87⟩,⟨Z990,(R (R (R Z5143 u78 78) u93 93) u112 112),Z990,Z990⟩,⟨(R u107 Z1819 107),Z6214,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2666,Z7144,Z2666,Z2666⟩⟩,⟨⟨Z277,Z3813,Z277,Z277⟩,⟨Z1153,(R (R (R Z5376 u32 32) u84 84) u96 96),Z1153,Z1153⟩,⟨Z2041,Z6498,Z2041,Z2041⟩,⟨Z2875,(R Z7428 u104 104),Z2875,Z2875⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),(R (R Z4476 u32 32) u96 96),(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨Z1317,Z5626,Z1317,Z1317⟩,⟨(R u107 Z2238 107),Z6781,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u45 Z3115 45),Z7558,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z676,(R Z4913 u78 78),Z676,Z676⟩,⟨Z1519,Z5976,Z1519,Z1519⟩,⟨(R u49 Z2497 49),Z6933,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3359,(R Z7722 u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z149,Z3633,Z149,Z149⟩,⟨Z1064,(R (R Z5173 u78 78) u112 112),Z1064,Z1064⟩,⟨Z1867,Z6332,Z1867,Z1867⟩,⟨(R u54 Z2745 54),Z7214,(R u54 Z2745 54),(R u54 Z2745 54)⟩⟩,⟨⟨Z310,Z3847,Z310,Z310⟩,⟨Z1170,(R (R (R Z5454 u32 32) u93 93) u96 96),Z1170,Z1170⟩,⟨Z2060,Z6596,Z2060,Z2060⟩,⟨Z2956,Z7461,Z2956,Z2956⟩⟩,⟨⟨Z475,(R (R Z4584 u32 32) u96 96),Z475,Z475⟩,⟨Z1342,(R (R (R Z5710 u32 32) u93 93) u96 96),Z1342,Z1342⟩,⟨(R u45 Z2299 45),Z6809,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3203,(R Z7606 u104 104),Z3203,Z3203⟩⟩,⟨⟨(R u16 Z778 16),(R (R Z5013 u32 32) u96 96),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R (R (R Z1566 u78 78) u93 93) u96 96),Z6042,(R (R (R Z1566 u78 78) u93 93) u96 96),(R (R (R Z1566 u78 78) u93 93) u96 96)⟩,⟨(R u113 Z2518 113),Z6962,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3439,(R Z7797 u104 104),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3508,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z897,(R (R Z5080 u78 78) u84 84),Z897,Z897⟩,⟨(R (R (R Z1622 u87 87) u93 93) u96 96),Z6118,(R (R (R Z1622 u87 87) u93 93) u96 96),(R (R (R Z1622 u87 87) u93 93) u96 96)⟩,⟨(R Z2574 u118 118),Z7008,(R Z2574 u118 118),(R Z2574 u118 118)⟩⟩,⟨⟨(R Z191 u84 84),Z3707,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1107,(R Z5247 u93 93),Z1107,Z1107⟩,⟨Z1943,Z6396,Z1943,Z1943⟩,⟨Z2819,Z7263,Z2819,Z2819⟩⟩,⟨⟨Z354,(R (R Z4012 u32 32) u96 96),Z354,Z354⟩,⟨(R (R Z1250 u84 84) u87 87),(R (R (R Z5543 u32 32) u87 87) u96 96),(R (R Z1250 u84 84) u87 87),(R (R Z1250 u84 84) u87 87)⟩,⟨Z2177,(R Z6670 u104 104),Z2177,Z2177⟩,⟨Z2997,Z7501,Z2997,Z2997⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4794 u84 84) u112 112),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u92 Z1388 92),(R (R Z5767 u32 32) u96 96),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u109 Z2328 109),Z6854,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3260,Z7659,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3551,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z941,(R (R (R Z5117 u32 32) u78 78) u96 96),Z941,Z941⟩,⟨Z1771,Z6168,Z1771,Z1771⟩,⟨Z2635,Z7073,Z2635,Z2635⟩⟩,⟨⟨Z247,Z3763,Z247,Z247⟩,⟨Z1135,(R (R Z5332 u84 84) u87 87),Z1135,Z1135⟩,⟨(R (R Z1995 u104 104) u118 118),Z6448,(R (R Z1995 u104 104) u118 118),(R (R Z1995 u104 104) u118 118)⟩,⟨Z2846,Z7410,Z2846,Z2846⟩⟩,⟨⟨(R u16 Z370 16),(R (R (R Z4276 u32 32) u84 84) u96 96),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1296,(R Z5586 u87 87),Z1296,Z1296⟩,⟨(R u43 Z2224 43),Z6735,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u124 Z3089 124),Z7537,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u92 Z599 92),(R (R Z4867 u32 32) u96 96),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1468,(R Z5818 u112 112),Z1468,Z1468⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6886,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3319,Z7697,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3591,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z996,(R (R (R Z5151 u32 32) u78 78) u96 96),Z996,Z996⟩,⟨Z1833,Z6296,Z1833,Z1833⟩,⟨Z2681,Z7193,Z2681,Z2681⟩⟩,⟨⟨Z289,Z3818,Z289,Z289⟩,⟨Z1157,(R (R (R Z5381 u32 32) u84 84) u96 96),Z1157,Z1157⟩,⟨(R Z2047 u104 104),(R Z6510 u104 104),(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨(R (R Z2889 u104 104) u118 118),Z7436,(R (R Z2889 u104 104) u118 118),(R (R Z2889 u104 104) u118 118)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4556 u32 32) u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1327,(R (R (R Z5653 u32 32) u93 93) u96 96),Z1327,Z1327⟩,⟨(R u43 Z2243 43),(R Z6787 u104 104),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u109 Z3137 109),Z7569,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z688,(R (R (R Z4942 u32 32) u84 84) u96 96),Z688,Z688⟩,⟨Z1527,Z5994,Z1527,Z1527⟩,⟨(R u113 Z2506 113),(R Z6940 u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3376,(R Z7776 u104 104),Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z161,Z3641,Z161,Z161⟩,⟨(R (R Z1090 u87 87) u93 93),(R Z5181 u78 78),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z1883,Z6350,Z1883,Z1883⟩,⟨(R u54 Z2754 54),Z7227,(R u54 Z2754 54),(R u54 Z2754 54)⟩⟩,⟨⟨Z321,Z3866,Z321,Z321⟩,⟨Z1204,(R (R Z5467 u32 32) u96 96),Z1204,Z1204⟩,⟨Z2064,Z6604,Z2064,Z2064⟩,⟨(R Z2970 u60 60),(R Z7468 u104 104),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z483,Z4715,Z483,Z483⟩,⟨(R u92 Z1346 92),(R (R (R Z5715 u32 32) u93 93) u96 96),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨(R u45 Z2312 45),Z6813,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3208 u118 118),(R Z7620 u104 104),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R u16 Z786 16),(R (R Z5017 u32 32) u96 96),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R (R Z1571 u78 78) u96 96),Z6058,(R (R Z1571 u78 78) u96 96),(R (R Z1571 u78 78) u96 96)⟩,⟨(R u54 (R u49 Z2523 49) 54),Z6970,(R u54 (R u49 Z2523 49) 54),(R u54 (R u49 Z2523 49) 54)⟩,⟨Z3456,Z7811,Z3456,Z3456⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3467,(R Z7836 u104 104),(R u1 Z9 1)⟩,⟨Z830,Z5025,Z830,Z830⟩,⟨Z1586,Z6074,Z1586,Z1586⟩,⟨(R u54 (R u49 Z2528 49) 54),Z6979,(R u54 (R u49 Z2528 49) 54),(R u54 (R u49 Z2528 49) 54)⟩⟩,⟨⟨Z166,Z3668,Z166,Z166⟩,⟨Z1096,(R Z5196 u84 84),Z1096,Z1096⟩,⟨(R Z1888 u104 104),Z6366,(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨Z2787,Z7233,Z2787,Z2787⟩⟩,⟨⟨Z333,Z3879,Z333,Z333⟩,⟨Z1213,Z5473,Z1213,Z1213⟩,⟨Z2069,Z6620,Z2069,Z2069⟩,⟨(R u124 Z2976 124),Z7480,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z495,Z4750,Z495,Z495⟩,⟨Z1351,(R (R Z5754 u32 32) u96 96),Z1351,Z1351⟩,⟨(R u109 Z2317 109),Z6824,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3232,Z7636,Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3521,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z907,(R Z5089 u78 78),Z907,Z907⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6136,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2602 113),Z7020,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3733,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1112,(R (R Z5269 u32 32) u96 96),Z1112,Z1112⟩,⟨Z1956,Z6414,Z1956,Z1956⟩,⟨(R Z2835 u87 87),(R Z7282 u104 104),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z359,(R (R Z4126 u78 78) u84 84),Z359,Z359⟩,⟨Z1260,(R (R (R Z5549 u32 32) u87 87) u96 96),Z1260,Z1260⟩,⟨Z2202,Z6706,Z2202,Z2202⟩,⟨(R u124 (R u107 Z3031 107) 124),Z7511,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4828 u32 32) u96 96),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u92 Z1394 92),(R (R Z5773 u32 32) u96 96),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u45 Z2333 45),Z6860,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3266,(R Z7667 u104 104),Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3561,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z960,(R Z5126 u78 78),Z960,Z960⟩,⟨Z1780,Z6190,Z1780,Z1780⟩,⟨Z2651,Z7098,Z2651,Z2651⟩⟩,⟨⟨Z268,Z3774,Z268,Z268⟩,⟨(R Z1145 u118 118),(R (R (R Z5353 u32 32) u84 84) u96 96),(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨Z2017,(R Z6470 u104 104),Z2017,Z2017⟩,⟨(R u54 Z2854 54),Z7418,(R u54 Z2854 54),(R u54 Z2854 54)⟩⟩,⟨⟨Z382,(R (R (R Z4383 u32 32) u87 87) u96 96),Z382,Z382⟩,⟨(R Z1306 u93 93),(R (R Z5609 u32 32) u96 96),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u107 Z2230 107),(R Z6742 u104 104),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u124 Z3095 124),Z7544,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z618,Z4879,Z618,Z618⟩,⟨Z1475,(R Z5864 u112 112),Z1475,Z1475⟩,⟨(R u16 Z2455 16),Z6902,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3326,Z7704,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3601,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1008,(R Z5157 u78 78),Z1008,Z1008⟩,⟨Z1856,Z6314,Z1856,Z1856⟩,⟨(R u113 Z2718 113),Z7201,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3826,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1162,(R Z5391 u84 84),Z1162,Z1162⟩,⟨Z2053,Z6572,Z2053,Z2053⟩,⟨(R u49 Z2902 49),Z7453,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z455,(R (R Z4568 u32 32) u96 96),Z455,Z455⟩,⟨(R Z1333 u28 28),(R (R Z5666 u32 32) u96 96),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u43 Z2251 43),Z6795,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u54 Z3169 54),Z7587,(R u54 Z3169 54),(R u54 Z3169 54)⟩⟩,⟨⟨Z764,(R (R Z4956 u32 32) u96 96),Z764,Z764⟩,⟨Z1538,(R Z6008 u104 104),Z1538,Z1538⟩,⟨(R u113 Z2511 113),Z6950,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3412,(R Z7784 u104 104),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3493,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z5059 u78 78) u87 87),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1590,Z6094,Z1590,Z1590⟩,⟨(R u49 Z2532 49),Z6991,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z176,Z3682,Z176,Z176⟩,⟨Z1100,(R (R Z5212 u32 32) u96 96),Z1100,Z1100⟩,⟨Z1913,Z6374,Z1913,Z1913⟩,⟨Z2797,Z7239,Z2797,Z2797⟩⟩,⟨⟨(R Z347 u87 87),Z3883,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R Z1222 u32 32),(R (R (R Z5511 u32 32) u87 87) u96 96),(R Z1222 u32 32),(R Z1222 u32 32)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6630 u104 104),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u124 Z2985 124),Z7488,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z505,(R Z4760 u78 78),Z505,Z505⟩,⟨Z1360,(R (R Z5759 u32 32) u96 96),Z1360,Z1360⟩,⟨(R u109 Z2321 109),Z6834,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3237,Z7642,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3536,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z928,(R Z5098 u78 78),Z928,Z928⟩,⟨Z1742,(R Z6148 u104 104),Z1742,Z1742⟩,⟨(R u113 Z2612 113),(R Z7026 u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3741,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1122,(R (R Z5273 u32 32) u96 96),Z1122,Z1122⟩,⟨Z1976,Z6422,Z1976,Z1976⟩,⟨(R Z2839 u87 87),Z7399,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z363,(R (R (R Z4151 u32 32) u78 78) u96 96),Z363,Z363⟩,⟨Z1275,(R (R Z5561 u87 87) u112 112),Z1275,Z1275⟩,⟨Z2206,Z6713,Z2206,Z2206⟩,⟨(R u107 Z3041 107),Z7517,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4859 u32 32) u96 96),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1412,(R (R Z5778 u32 32) u96 96),Z1412,Z1412⟩,⟨(R u45 Z2338 45),(R Z6871 u104 104),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u124 Z3291 124),(R Z7675 u104 104),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3570,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z985 u84 84) u87 87),(R (R (R (R Z5138 u32 32) u78 78) u93 93) u96 96),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨(R u43 Z1789 43),Z6204,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2660,(R Z7139 u104 104),Z2660,Z2660⟩⟩,⟨⟨Z272,Z3800,Z272,Z272⟩,⟨Z1150,(R (R (R Z5373 u32 32) u84 84) u96 96),Z1150,Z1150⟩,⟨Z2022,Z6486,Z2022,Z2022⟩,⟨Z2865,Z7425,Z2865,Z2865⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R Z4432 u32 32) u96 96),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1314,(R (R Z5613 u32 32) u96 96),Z1314,Z1314⟩,⟨(R u107 Z2235 107),(R Z6758 u104 104),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u124 Z3099 124),(R Z7554 u104 104),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4896 u112 112),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1488,Z5970,Z1488,Z1488⟩,⟨(R u49 Z2492 49),Z6912,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3352,Z7710,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3613,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1056,(R Z5168 u78 78),Z1056,Z1056⟩,⟨Z1861,Z6322,Z1861,Z1861⟩,⟨(R u113 Z2726 113),Z7207,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z303,Z3831,Z303,Z303⟩,⟨Z1166,(R (R Z5433 u32 32) u96 96),Z1166,Z1166⟩,⟨Z2057,Z6582,Z2057,Z2057⟩,⟨Z2942,Z7458,Z2942,Z2942⟩⟩,⟨⟨Z471,(R (R (R Z4572 u32 32) u96 96) u112 112),Z471,Z471⟩,⟨(R u92 Z1337 92),(R (R Z5671 u32 32) u96 96),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u124 (R u107 Z2276 107) 124),Z6803,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨Z3191,Z7600,Z3191,Z3191⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4992 u32 32) u96 96),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1544,Z6022,Z1544,Z1544⟩,⟨(R u113 Z2515 113),Z6956,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3433,Z7790,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3500,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z5076 u78 78) u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R (R Z1619 u87 87) u93 93) u96 96),Z6110,(R (R (R Z1619 u87 87) u93 93) u96 96),(R (R (R Z1619 u87 87) u93 93) u96 96)⟩,⟨(R u113 Z2556 113),Z7004,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z185,Z3690,Z185,Z185⟩,⟨(R u54 Z1104 54),(R Z5229 u87 87),(R u54 Z1104 54),(R u54 Z1104 54)⟩,⟨(R u109 Z1930 109),Z6390,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2815,Z7258,Z2815,Z2815⟩⟩,⟨⟨(R Z351 u87 87),(R (R Z3935 u32 32) u96 96),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1243,(R (R (R (R Z5532 u32 32) u87 87) u93 93) u96 96),Z1243,Z1243⟩,⟨Z2155,Z6650,Z2155,Z2155⟩,⟨Z2989,Z7493,Z2989,Z2989⟩⟩,⟨⟨Z509,(R (R Z4774 u32 32) u96 96),Z509,Z509⟩,⟨(R Z1383 u28 28),(R (R (R Z5763 u32 32) u96 96) u112 112),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2325 109),(R Z6850 u104 104),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3252,Z7655,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3546,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z932 u84 84),(R (R (R Z5110 u78 78) u87 87) u112 112),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1768,Z6162,Z1768,Z1768⟩,⟨(R u113 Z2617 113),Z7035,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3760,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1127,(R (R (R Z5317 u32 32) u84 84) u96 96),Z1127,Z1127⟩,⟨(R (R Z1992 u104 104) u118 118),Z6440,(R (R Z1992 u104 104) u118 118),(R (R Z1992 u104 104) u118 118)⟩,⟨(R u54 Z2843 54),(R Z7405 u104 104),(R u54 Z2843 54),(R u54 Z2843 54)⟩⟩,⟨⟨(R u16 Z367 16),(R (R Z4216 u32 32) u96 96),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1283,(R (R Z5572 u87 87) u112 112),Z1283,Z1283⟩,⟨(R u43 Z2216 43),Z6724,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u124 (R u92 Z3082 92) 124),(R Z7533 u104 104),(R u124 (R u92 Z3082 92) 124),(R u124 (R u92 Z3082 92) 124)⟩⟩,⟨⟨(R Z589 u28 28),(R (R (R Z4863 u32 32) u96 96) u112 112),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u124 (R u92 Z1455 92) 124),(R (R Z5784 u32 32) u96 96),(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,⟨(R u109 Z2363 109),Z6877,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R (R Z3314 u96 96) u112 112),Z7680,(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨Z88,Z3577,Z88,Z88⟩,⟨Z992,(R (R (R Z5148 u32 32) u78 78) u96 96),Z992,Z992⟩,⟨(R u107 Z1827 107),Z6222,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u124 Z2668 124),(R Z7152 u104 104),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z283,Z3814,Z283,Z283⟩,⟨Z1154,(R (R (R (R Z5377 u32 32) u84 84) u96 96) u112 112),Z1154,Z1154⟩,⟨(R Z2043 u104 104),Z6499,(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨Z2884,Z7429,Z2884,Z2884⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),(R (R (R Z4514 u32 32) u93 93) u96 96),(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨Z1324,Z5641,Z1324,Z1324⟩,⟨(R u107 Z2239 107),Z6782,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u45 Z3121 45),Z7560,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u16 Z682 16),(R (R Z4916 u78 78) u112 112),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1524,Z5978,Z1524,Z1524⟩,⟨(R u49 Z2499 49),Z6934,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3372,Z7732,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z158,Z3635,Z158,Z158⟩,⟨Z1065,(R Z5174 u78 78),Z1065,Z1065⟩,⟨Z1873,Z6338,Z1873,Z1873⟩,⟨(R u54 Z2748 54),Z7215,(R u54 Z2748 54),(R u54 Z2748 54)⟩⟩,⟨⟨Z316,Z3848,Z316,Z316⟩,⟨Z1173,(R (R Z5464 u32 32) u96 96),Z1173,Z1173⟩,⟨Z2061,Z6597,Z2061,Z2061⟩,⟨Z2963,Z7463,Z2963,Z2963⟩⟩,⟨⟨Z477,(R (R Z4586 u32 32) u96 96),Z477,Z477⟩,⟨Z1343,(R (R (R Z5711 u32 32) u93 93) u96 96),Z1343,Z1343⟩,⟨(R u45 Z2309 45),Z6810,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3205 u118 118),(R Z7612 u104 104),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨(R u16 Z779 16),(R (R Z5014 u32 32) u96 96),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R (R (R Z1568 u78 78) u93 93) u96 96),Z6044,(R (R (R Z1568 u78 78) u93 93) u96 96),(R (R (R Z1568 u78 78) u93 93) u96 96)⟩,⟨(R u113 Z2519 113),Z6963,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3451,Z7798,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3514,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z898,(R (R (R Z5083 u78 78) u84 84) u112 112),Z898,Z898⟩,⟨(R (R Z1623 u87 87) u96 96),Z6120,(R (R Z1623 u87 87) u96 96),(R (R Z1623 u87 87) u96 96)⟩,⟨Z2575,(R Z7010 u104 104),Z2575,Z2575⟩⟩,⟨⟨(R Z192 u84 84),Z3708,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u54 Z1108 54),(R (R Z5248 u32 32) u96 96),(R u54 Z1108 54),(R u54 Z1108 54)⟩,⟨(R u54 Z1949 54),Z6398,(R u54 Z1949 54),(R u54 Z1949 54)⟩,⟨Z2821,Z7264,Z2821,Z2821⟩⟩,⟨⟨(R u16 Z355 16),(R (R Z4081 u32 32) u96 96),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R (R (R Z1252 u84 84) u87 87) u96 96),(R (R (R Z5544 u32 32) u87 87) u96 96),(R (R (R Z1252 u84 84) u87 87) u96 96),(R (R (R Z1252 u84 84) u87 87) u96 96)⟩,⟨Z2178,(R Z6672 u104 104),Z2178,Z2178⟩,⟨(R u43 Z3016 43),Z7503,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4797 u84 84),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u92 Z1389 92),(R (R Z5768 u32 32) u96 96),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨Z2329,Z6855,Z2329,Z2329⟩,⟨Z3261,(R Z7661 u104 104),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3553,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z953,(R Z5119 u78 78),Z953,Z953⟩,⟨Z1772,Z6174,Z1772,Z1772⟩,⟨Z2638,Z7077,Z2638,Z2638⟩⟩,⟨⟨Z261,Z3764,Z261,Z261⟩,⟨Z1138,(R (R (R Z5335 u84 84) u87 87) u112 112),Z1138,Z1138⟩,⟨Z1996,Z6458,Z1996,Z1996⟩,⟨Z2847,Z7411,Z2847,Z2847⟩⟩,⟨⟨(R u16 Z371 16),(R (R Z4294 u84 84) u112 112),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R Z1301 u93 93),(R (R Z5588 u32 32) u96 96),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨(R u107 Z2226 107),Z6736,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u124 (R u92 Z3091 92) 124),Z7538,(R u124 (R u92 Z3091 92) 124),(R u124 (R u92 Z3091 92) 124)⟩⟩,⟨⟨(R u92 Z605 92),Z4868,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1471,Z5819,Z1471,Z1471⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6889,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3321,(R Z7699 u104 104),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3593,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z999,(R (R (R (R Z5152 u32 32) u78 78) u96 96) u112 112),Z999,Z999⟩,⟨Z1837,Z6298,Z1837,Z1837⟩,⟨(R u54 (R u49 Z2682 49) 54),Z7194,(R u54 (R u49 Z2682 49) 54),(R u54 (R u49 Z2682 49) 54)⟩⟩,⟨⟨Z292,Z3820,Z292,Z292⟩,⟨Z1158,(R Z5382 u84 84),Z1158,Z1158⟩,⟨Z2048,Z6514,Z2048,Z2048⟩,⟨(R (R Z2890 u104 104) u118 118),(R Z7438 u104 104),(R (R Z2890 u104 104) u118 118),(R (R Z2890 u104 104) u118 118)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4558 u32 32) u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1328 u28 28),(R Z5662 u93 93),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u43 Z2244 43),Z6788,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u109 Z3139 109),Z7570,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z696,(R Z4944 u84 84),Z696,Z696⟩,⟨Z1528,Z5996,Z1528,Z1528⟩,⟨(R u113 Z2507 113),Z6941,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3378,Z7777,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z162,Z3652,Z162,Z162⟩,⟨(R Z1091 u87 87),(R (R Z5185 u78 78) u112 112),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R Z1884 u104 104),Z6352,(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨(R u54 Z2756 54),Z7229,(R u54 Z2756 54),(R u54 Z2756 54)⟩⟩,⟨⟨Z323,Z3868,Z323,Z323⟩,⟨Z1205,(R (R (R Z5468 u32 32) u96 96) u112 112),Z1205,Z1205⟩,⟨Z2065,(R Z6605 u104 104),Z2065,Z2065⟩,⟨Z2971,Z7469,Z2971,Z2971⟩⟩,⟨⟨Z484,Z4716,Z484,Z484⟩,⟨(R u92 Z1347 92),(R (R (R Z5716 u32 32) u93 93) u96 96),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u109 Z2313 109),Z6815,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3209 u118 118),(R Z7622 u104 104),(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩,⟨⟨(R u16 Z788 16),(R (R Z5019 u32 32) u96 96),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨Z1572,Z6066,Z1572,Z1572⟩,⟨(R u49 Z2524 49),Z6971,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3458,Z7817,Z3458,Z3458⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35410 ok35410)
