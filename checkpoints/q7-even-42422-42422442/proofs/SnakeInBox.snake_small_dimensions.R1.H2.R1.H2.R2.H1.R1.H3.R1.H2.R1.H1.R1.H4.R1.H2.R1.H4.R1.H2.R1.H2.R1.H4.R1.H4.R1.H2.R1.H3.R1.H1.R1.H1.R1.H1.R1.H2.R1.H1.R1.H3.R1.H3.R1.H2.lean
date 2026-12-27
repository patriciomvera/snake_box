import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s28906 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473751) (lf 57349) (lf 57349)) (node (lf 11342749833) (lf 9372026932528314974224) (lf 11342749833) (lf 11342749833)) (node (lf 1613965) (lf 9298167921729048674362) (lf 1613965) (lf 1613965)) (node (lf 16175177957) (lf 11812470832) (lf 16175177957) (lf 16175177957))) (node (node (lf 1006739467) (lf 1080971122617221136) (lf 1006739467) (lf 1006739467)) (node (lf 11216124835161333661736) (lf 9298086841542593069086) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 729171) (lf 1004410478438940684) (lf 729171) (lf 729171)) (node (lf 7852564565) (lf 8707746001783609655338) (lf 7852564565) (lf 7852564565))) (node (node (lf 97317584773257) (lf 900827140072210486) (lf 97317584773257) (lf 97317584773257)) (node (lf 11585104751532957843482) (lf 7600878308063751618604) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 794717) (lf 127552476479496) (lf 794717) (lf 794717)) (lf 1711436585663037532)) (node (node (lf 8191210140627843104918) (lf 1144052856904466556) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115691421857) (lf 131955623329876) (lf 106115691421857) (lf 106115691421857)) (node (lf 7449927751) (lf 93469226991658) (lf 7449927751) (lf 7449927751)) (lf 3440927))) (node (node (node (lf 1335443) (lf 3342691) (lf 1335443) (lf 1335443)) (node (lf 1053944578863022218) (lf 6715389548831227346974) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 100949364644899552838074382) (lf 9298086860234290741312) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13503521126143666995278) (lf 15839002732) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 1140957195) (lf 1116999920575774750) (lf 1140957195) (lf 1140957195)) (node (lf 1080969475564863656) (lf 100066832859176) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 2023635) (lf 122608298491966) (lf 2023635) (lf 2023635)) (node (lf 8523800691) (lf 1044938479589195826) (lf 8523800691) (lf 8523800691))) (node (node (lf 14228299908) (lf 1008908577555374138) (lf 14228299908) (lf 14228299908)) (node (lf 9224227824150620029082) (lf 8855446056262632734764) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 2089183) (lf 1062937482385784844) (lf 2089183) (lf 2089183)) (lf 14093884494345342271550)) (node (node (lf 417827) (lf 8264898028930557345808) (lf 417827) (lf 417827)) (node (lf 11953940565910645915652) (lf 7600896327959819272246) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 66527500738633) (lf 103365502730282) (lf 66527500738633) (lf 66527500738633)) (lf 3244331))) (node (node (node (lf 11074183301) (lf 3506545) (lf 11074183301) (lf 11074183301)) (node (lf 103915460059301) (lf 138549069316126) (lf 103915460059301) (lf 103915460059301)) (node (lf 15101190289) (lf 9298113886230101524552) (lf 15101190289) (lf 15101190289)) (node (lf 62129722695729) (lf 96768029491236) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 87420906365063) (lf 1135001675037114412) (lf 87420906365063) (lf 87420906365063)) (node (lf 20670480434) (lf 8264979106917989695528) (lf 20670480434) (lf 20670480434)) (node (lf 991321) (lf 1827004) (lf 991321) (lf 991321)) (node (lf 1693419988264583272) (lf 129755526299716) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 153937533648904) (lf 1080971125838446656) (lf 153937533648904) (lf 153937533648904)) (node (lf 35738356211743) (lf 131953610063926) (lf 35738356211743) (lf 35738356211743)) (node (lf 1925351) (lf 96766418878476) (lf 1925351) (lf 1925351)) (lf 3514795)) (node (node (lf 10847144912192706764834) (lf 113259361976336) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 1646665) (lf 9371846809433940754486) (lf 1646665) (lf 1646665)) (node (lf 136905372803241) (lf 13154549828) (lf 136905372803241) (lf 136905372803241)) (lf 3440955))) (node (node (node (lf 13356032135) (lf 3359103) (lf 13356032135) (lf 13356032135)) (node (lf 8707655931444491223180) (lf 8264979101420431556638) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1728707) (lf 9150666047623862812768) (lf 1728707) (lf 1728707)) (node (lf 16846332147) (lf 97867675353126) (lf 16846332147) (lf 16846332147))) (node (node (lf 1225005488064790536) (lf 15033983072) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 16577454263) (lf 9298167911833444024360) (lf 16577454263) (lf 16577454263)) (node (lf 614427) (lf 765699906710355976) (lf 614427) (lf 614427)) (lf 8523833403)) (node (node (lf 156136825372684) (lf 1135023667417153620) (lf 156136825372684) (lf 156136825372684)) (node (lf 140200551866551) (lf 131954281152576) (lf 140200551866551) (lf 140200551866551)) (node (lf 7852564549) (lf 792721504877281294) (lf 7852564549) (lf 7852564549)) (lf 3522833)) (node (node (lf 57727649128485) (lf 9297996761853464100880) (lf 57727649128485) (lf 57727649128485)) (node (lf 14564270217) (lf 9298023806540972556346) (lf 14564270217) (lf 14564270217)) (node (lf 16040943819) (lf 103365234393126) (lf 16040943819) (lf 16040943819)) (lf 3424585)))) (node (node (node (node (lf 1106053) (lf 3318163) (lf 1106053) (lf 1106053)) (node (lf 15637815465) (lf 92369580261406) (lf 15637815465) (lf 15637815465)) (node (lf 14832672909) (lf 9298276008120105762874) (lf 14832672909) (lf 14832672909)) (node (lf 16175177901) (lf 104466222415934) (lf 16175177901) (lf 16175177901))) (node (node (lf 5033517067) (lf 10940039198) (lf 5033517067) (lf 5033517067)) (node (lf 91882494649641645356941328) (lf 9298113863140357341214) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 729111) (lf 14966423564) (lf 729111) (lf 729111)) (node (lf 139104933028069) (lf 97868346441776) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 6493974569610265067656) (lf 1008913531129298998) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 105016045559963) (lf 9371765739143089799212) (lf 105016045559963) (lf 105016045559963)) (node (lf 15101305045) (lf 846754804666581004) (lf 15101305045) (lf 15101305045)) (lf 139104664395965)) (node (node (lf 106113677910161) (lf 6862900443329807499280) (lf 106113677910161) (lf 106113677910161)) (node (lf 12953559201) (lf 131956428636256) (lf 12953559201) (lf 12953559201)) (node (lf 16040927463) (lf 107762878152772) (lf 16040927463) (lf 16040927463)) (lf 3178789))) (node (node (node (lf 2483101701) (lf 3309929) (lf 2483101701) (lf 2483101701)) (node (lf 59926672416811) (lf 8264916051025648255006) (lf 59926672416811) (lf 59926672416811)) (node (lf 131405532717255) (lf 8855446067257749012544) (lf 131405532717255) (lf 131405532717255)) (node (lf 140203773485263) (lf 6494001601647080685604) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 95117487743115) (lf 11275624488) (lf 95117487743115) (lf 95117487743115)) (node (lf 8855301943827363070096) (lf 113260972589096) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 2023575) (lf 14161313828) (lf 2023575) (lf 2023575)) (node (lf 16712130803) (lf 129754318340146) (lf 16712130803) (lf 16712130803))) (node (node (lf 188423) (lf 1080966172667043898) (lf 188423) (lf 188423)) (node (lf 106115557187757) (lf 9150666019036560490540) (lf 106115557187757) (lf 106115557187757)) (node (lf 1585320401457348696) (lf 846766899294666764) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 1148555360443678942)) (node (node (lf 1466531) (lf 94567664025616) (lf 1466531) (lf 1466531)) (node (lf 15369674949) (lf 9297996782744185028662) (lf 15369674949) (lf 15369674949)) (node (lf 66527500509225) (lf 103365905383472) (lf 66527500509225) (lf 66527500509225)) (lf 3244337))) (node (node (node (lf 1006706695) (lf 3424633) (lf 1006706695) (lf 1006706695)) (node (lf 130304812884139) (lf 7379517371482252951582) (lf 130304812884139) (lf 130304812884139)) (node (lf 1646737) (lf 9372026963314640552008) (lf 1646737) (lf 1646737)) (node (lf 132507192107241) (lf 1062952877159186468) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 927820697673220230) (lf 12214362166) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 34638307680279) (lf 9371783751342576058408) (lf 34638307680279) (lf 34638307680279)) (node (lf 15101272265) (lf 16376389748) (lf 15101272265) (lf 15101272265)) (lf 1693419988130267224)) (node (node (lf 253979) (lf 1144021520621748288) (lf 253979) (lf 253979)) (node (lf 69823216705591) (lf 105565599039546) (lf 69823216705591) (lf 69823216705591)) (node (lf 1925315) (lf 882808890453426188) (lf 1925315) (lf 1925315)) (lf 3293449)) (node (node (lf 1035927981128999074) (lf 136349106503696) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 57729259970569) (lf 9150539923744552026166) (lf 57729259970569) (lf 57729259970569)) (node (lf 8855486620552901755048) (lf 16375775348) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3350935))) (node (node (node (lf 4899020807) (lf 3473791) (lf 4899020807) (lf 4899020807)) (node (lf 1450033) (lf 9371783745845017919518) (lf 1450033) (lf 1450033)) (node (lf 12544200349672429731908) (lf 9372063005305799114848) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 9224480056519836713138) (lf 129753513033766) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9731956877) (lf 16643981347) (lf 9731956877) (lf 9731956877)) (node (lf 12953510057) (lf 102266124582956) (lf 12953510057) (lf 12953510057)) (node (lf 1810643) (lf 6125057697579801018376) (lf 1810643) (lf 1810643)) (lf 16980598971)) (node (node (lf 19059671052) (lf 1117015863829921888) (lf 19059671052) (lf 19059671052)) (node (lf 1144019871287689398) (lf 116561655005256) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 15638241477) (lf 10738581518) (lf 15638241477) (lf 15638241477)) (lf 3424537)) (node (node (lf 11342766245) (lf 8265006115321614434320) (lf 11342766245) (lf 11342766245)) (node (lf 7181295691) (lf 9150485882748046737466) (lf 7181295691) (lf 7181295691)) (node (lf 1941613) (lf 855777398426681386) (lf 1941613) (lf 1941613)) (lf 3359055)))) (node (node (node (node (lf 1597573) (lf 3473761) (lf 1597573) (lf 1597573)) (node (lf 10994736873683535806474) (lf 7600815249972386922526) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1695823) (lf 8265042170506912530496) (lf 1695823) (lf 1695823)) (node (lf 16980484269) (lf 134153036365940) (lf 16980484269) (lf 16980484269))) (node (node (lf 13624254603) (lf 837759151492251678) (lf 13624254603) (lf 13624254603)) (node (lf 106114751766673) (lf 9371954882630858309662) (lf 106114751766673) (lf 106114751766673)) (node (lf 581655) (lf 14161510548) (lf 581655) (lf 581655)) (node (lf 1135043461982863588) (lf 8707718983484380266544) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10403094675) (lf 1135014320695902262) (lf 10403094675) (lf 10403094675)) (node (lf 103916399583387) (lf 9297996777246626889772) (lf 103916399583387) (lf 103916399583387)) (node (lf 16980353237) (lf 9933258764) (lf 16980353237) (lf 16980353237)) (lf 1139548161054572732)) (node (node (lf 105563922088080) (lf 8855148803294062952464) (lf 105563922088080) (lf 105563922088080)) (node (lf 1597507) (lf 136355548954736) (lf 1597507) (lf 1597507)) (node (lf 16577847527) (lf 1310868) (lf 16577847527) (lf 16577847527)) (lf 3326245))) (node (node (node (lf 4630814725) (lf 3244397) (lf 4630814725) (lf 4630814725)) (node (lf 26941055082509) (lf 9371720695450234617886) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695945) (lf 9150666030031676768320) (lf 1695945) (lf 1695945)) (node (lf 1080995317913796814) (lf 6567806592340562624548) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 9731940485) (lf 1080956277062393896) (lf 9731940485) (lf 9731940485)) (node (lf 102816619585683) (lf 136350717116456) (lf 102816619585683) (lf 102816619585683)) (node (lf 5973385289) (lf 116011094638640) (lf 5973385289) (lf 5973385289)) (node (lf 17114783987) (lf 1044942878306795588) (lf 17114783987) (lf 17114783987))) (node (node (lf 12282159251) (lf 900827140743299136) (lf 12282159251) (lf 12282159251)) (node (lf 105565801365676) (lf 9372062976718496792620) (lf 105565801365676) (lf 105565801365676)) (node (lf 843877) (lf 6567806579146423091212) (lf 843877) (lf 843877)) (lf 9408965512754617893054)) (node (node (lf 95119098552453) (lf 8855211853688846254096) (lf 95119098552453) (lf 95119098552453)) (node (lf 5302198343) (lf 7822284278442500816950) (lf 5302198343) (lf 5302198343)) (node (lf 132506789404841) (lf 103366039601202) (lf 132506789404841) (lf 132506789404841)) (lf 3424565))) (node (node (node (lf 4765048839) (lf 3539321) (lf 4765048839) (lf 4765048839)) (node (lf 130304007577765) (lf 8855256897381701435422) (lf 130304007577765) (lf 130304007577765)) (node (lf 16175079625) (lf 9298167932724164952142) (lf 16175079625) (lf 16175079625)) (node (lf 132507192074417) (lf 107763145932836) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1187857) (lf 12482797626) (lf 1187857) (lf 1187857)) (node (lf 11437512784544503578646) (lf 9150449844055423057960) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 761931) (lf 720654014831771656) (lf 761931) (lf 761931)) (lf 16712114393)) (node (node (lf 3959676955) (lf 1080973874818842696) (lf 3959676955) (lf 3959676955)) (node (lf 11732696719070832541726) (lf 131953878499386) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 8929278100447367282850) (lf 104463000387596) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3244301)) (node (node (lf 1384489) (lf 7084369458605781860368) (lf 1384489) (lf 1384489)) (node (lf 12101532535098123517960) (lf 9298167919530025418806) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 7315742795) (lf 801730904363253796) (lf 7315742795) (lf 7315742795)) (lf 3506497))) (node (node (node (lf 4899282953) (lf 878288798419763216) (lf 4899282953) (lf 4899282953)) (node (lf 35737416605713) (lf 9150449838557864919070) (lf 35737416605713) (lf 35737416605713)) (node (lf 121510330671253) (lf 9372081032898448162936) (lf 121510330671253) (lf 121510330671253)) (node (lf 8389566579) (lf 7231916403891613597738) (lf 8389566579) (lf 8389566579))) (node (node (lf 10805715087) (lf 16912769148) (lf 10805715087) (lf 10805715087)) (node (lf 12886393000) (lf 116559775957036) (lf 12886393000) (lf 12886393000)) (node (lf 2056403) (lf 8560036922513145774088) (lf 2056403) (lf 2056403)) (lf 16846315707)) (node (node (lf 10551960982613777399822) (lf 1135030264486920288) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1581121) (lf 139651399532616) (lf 1581121) (lf 1581121)) (node (lf 15906676901) (lf 96766553096206) (lf 15906676901) (lf 15906676901)) (lf 3375389)) (node (node (lf 97318121824393) (lf 9371810759746200797200) (lf 97318121824393) (lf 97318121824393)) (node (lf 1663115) (lf 9150512904345811009594) (lf 1663115) (lf 1663115)) (node (lf 13429734148749317144620) (lf 1098971778305130538) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3539279)))) (node (node (node (node (lf 1597575) (lf 3162467) (lf 1597575) (lf 1597575)) (node (lf 837764100167843978) (lf 9150341752166807830558) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 12322920488879339946054) (lf 9371846814931498893376) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 69826572574799) (lf 12751994942) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 11476885643) (lf 954870333990141982) (lf 11476885643) (lf 11476885643)) (node (lf 132504104607913) (lf 9298275992726942973982) (lf 132504104607913) (lf 132504104607913)) (node (lf 1827033) (lf 122606553661476) (lf 1827033) (lf 1827033)) (node (lf 1135043461982748884) (lf 127555160834096) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 116558232961156) (lf 954865386523361338) (lf 116558232961156) (lf 116558232961156)) (node (lf 138001528610987) (lf 9371846803936382615596) (lf 138001528610987) (lf 138001528610987)) (node (lf 1040479) (lf 792721504743063564) (lf 1040479) (lf 1040479)) (lf 2089087)) (node (node (lf 123158188531856) (lf 92368640737296) (lf 123158188531856) (lf 123158188531856)) (node (lf 1630403) (lf 139654620758136) (lf 1630403) (lf 1630403)) (node (lf 15503777959) (lf 1062939681945911332) (lf 15503777959) (lf 15503777959)) (lf 3309863))) (node (node (node (lf 13221568645) (lf 3342703) (lf 13221568645) (lf 13221568645)) (node (lf 97318390292645) (lf 116558836432926) (lf 97318390292645) (lf 97318390292645)) (node (lf 15101190345) (lf 9372062987713613070400) (lf 15101190345) (lf 15101190345)) (node (lf 1974385) (lf 6567833613938326896676) (lf 1974385) (lf 1974385))) (node (node (lf 1171471) (lf 819749693805658147) (lf 1171471) (lf 1171471)) (node (lf 1089971177395601554) (lf 8264961092519480180776) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8120967257) (lf 14966734898) (lf 8120967257) (lf 8120967257)) (node (lf 16577781943) (lf 15973449838) (lf 16577781943) (lf 16577781943))) (node (node (lf 819742003734659206) (lf 1008913531800387648) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1564735) (lf 109963377180726) (lf 1564735) (lf 1564735)) (node (lf 1925349) (lf 93467883945996) (lf 1925349) (lf 1925349)) (lf 3252619)) (node (node (lf 8412490009117514285188) (lf 100065222246416) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13490512007) (lf 9371810780636921724982) (lf 13490512007) (lf 13490512007)) (node (lf 132506789388457) (lf 127555966500968) (lf 132506789388457) (lf 132506789388457)) (lf 3408183))) (node (node (node (lf 13355786375) (lf 3416479) (lf 13355786375) (lf 13355786375)) (node (lf 130304812884133) (lf 7084387480700872769566) (lf 130304812884133) (lf 130304812884133)) (node (lf 1080987069697294480) (lf 9298167936022699835476) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 16175177905) (lf 8560081975002093977638) (lf 16175177905) (lf 16175177905))) (node (node (lf 26939175837705) (lf 13423370312) (lf 26939175837705) (lf 26939175837705)) (node (lf 12282388631) (lf 8855392010868080934952) (lf 12282388631) (lf 12282388631)) (node (lf 680011) (lf 103364026236936) (lf 680011) (lf 680011)) (lf 8523849851)) (node (node (lf 12550627475) (lf 1144024269602144328) (lf 12550627475) (lf 12550627475)) (node (lf 106115691372703) (lf 109964048269376) (lf 106115691372703) (lf 106115691372703)) (node (lf 7047258149) (lf 130851279847436) (lf 7047258149) (lf 7047258149)) (lf 3375377)) (node (node (lf 26940786663433) (lf 9371765723749927010320) (lf 26940786663433) (lf 26940786663433)) (node (lf 128106595147913) (lf 7600923351756606799930) (lf 128106595147913) (lf 128106595147913)) (node (lf 16846266603) (lf 1062939682751217700) (lf 16846266603) (lf 16846266603)) (lf 3227973))) (node (node (node (lf 7379454313395251101828) (lf 878307490117713936) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 62126769446953) (lf 9150485867354883948574) (lf 62126769446953) (lf 62126769446953)) (node (lf 8117540287063797563540) (lf 950350790235832332) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8121131093) (lf 1062952877561839658) (lf 8121131093) (lf 8121131093))) (node (node (lf 9731940489) (lf 837769597188259894) (lf 9731940489) (lf 9731940489)) (node (lf 16644571304) (lf 138550008840236) (lf 16644571304) (lf 16644571304)) (node (lf 9224371956932425629850) (lf 8707655911099364409352) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 68727732084845)) (node (node (lf 88521357582479) (lf 1144046257687216240) (lf 88521357582479) (lf 88521357582479)) (node (lf 175926223028272) (lf 136353267253326) (lf 175926223028272) (lf 175926223028272)) (node (lf 9003074085041038983332) (lf 12617629710) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3490077)) (node (node (lf 128104447402121) (lf 9150593946049359642640) (lf 128104447402121) (lf 128104447402121)) (node (lf 15906463941) (lf 9150539925943575281722) (lf 15906463941) (lf 15906463941)) (node (lf 16980484331) (lf 882802294725836848) (lf 16980484331) (lf 16980484331)) (lf 3490133))))) (node (node (node (node (node (lf 90117) (lf 3490135) (lf 90117) (lf 90117)) (node (lf 15637749925) (lf 9298275985030361579536) (lf 15637749925) (lf 15637749925)) (node (lf 1941725) (lf 9371954898024021098554) (lf 1941725) (lf 1941725)) (node (lf 132507057823917) (lf 103366039699506) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 2885787659) (lf 1135014318145765392) (lf 2885787659) (lf 2885787659)) (node (lf 11216124826914660876304) (lf 9371873817837565493278) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 778329) (lf 1044951121422778380) (lf 778329) (lf 778329)) (node (lf 139104933028083) (lf 129753781469226) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10805715081) (lf 954863187500105782) (lf 10805715081) (lf 10805715081)) (node (lf 11585104749883086422042) (lf 8264961094718503436332) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 8389369941) (lf 129751499767816) (lf 8389369941) (lf 8389369941)) (lf 139105067245757)) (node (node (lf 8191210140627843104910) (lf 6198817656675055681552) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12953575601) (lf 136353669906516) (lf 12953575601) (lf 12953575601)) (node (lf 7449927719) (lf 96767761874992) (lf 7449927719) (lf 7449927719)) (lf 3473695))) (node (node (node (lf 1597587) (lf 3178857) (lf 1597587) (lf 1597587)) (node (lf 1417261) (lf 6862963501421172195358) (lf 1417261) (lf 1417261)) (node (lf 16040714439) (lf 9150539929242110165056) (lf 16040714439) (lf 16040714439)) (node (lf 140203907735787) (lf 15973220462) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1140957189) (lf 1134996726899245086) (lf 1140957189) (lf 1140957189)) (node (lf 1080961228892078224) (lf 102265856147496) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1728663) (lf 129757338665068) (lf 1728663) (lf 1728663)) (node (lf 7986896951) (lf 1098981675117740082) (lf 7986896951) (lf 7986896951))) (node (node (lf 1237015) (lf 1008913531397734458) (lf 1237015) (lf 1237015)) (node (lf 9224227824150619963546) (lf 9150593961442522431532) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1826975) (lf 10738565132) (lf 1826975) (lf 1826975)) (lf 115457101795695841518534718)) (node (node (lf 1351843) (lf 8855193839290336739344) (lf 1351843) (lf 1351843)) (node (lf 14295834821) (lf 7822257256844736544822) (lf 14295834821) (lf 14295834821)) (node (lf 66528037642313) (lf 1062942980480794666) (lf 66528037642313) (lf 66528037642313)) (lf 3326251))) (node (node (node (lf 13221666949) (lf 3252619) (lf 13221666949) (lf 13221666949)) (node (lf 95119232770189) (lf 139648580960286) (lf 95119232770189) (lf 95119232770189)) (node (lf 16174932113) (lf 9371900862525073948744) (lf 16174932113) (lf 16174932113)) (node (lf 1657386792662171752) (lf 846774597486788644) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 113810124972175) (lf 1135014320024813612) (lf 113810124972175) (lf 113810124972175)) (node (lf 20670480420) (lf 8855274917277769089064) (lf 20670480420) (lf 20670480420)) (node (lf 15101272277) (lf 15839518828) (lf 15101272277) (lf 15101272277)) (node (lf 1693419988264583256) (lf 129757942218856) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 153937533648904) (lf 1135012670153392192) (lf 153937533648904) (lf 153937533648904)) (node (lf 69823350956087) (lf 136351656640566) (lf 69823350956087) (lf 69823350956087)) (node (lf 1990887) (lf 846774595876175884) (lf 1990887) (lf 1990887)) (lf 3547567)) (node (node (lf 10847144904496058220550) (lf 116557896908816) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 57729259987013) (lf 8265069186607118663734) (lf 57729259987013) (lf 57729259987013)) (node (lf 136904835670185) (lf 15570468968) (lf 136904835670185) (lf 136904835670185)) (lf 3506491))) (node (node (node (lf 1122313) (lf 3383707) (lf 1122313) (lf 1122313)) (node (lf 8707709976289488486540) (lf 8855274911780210950174) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1990867) (lf 9298240000213807661152) (lf 1990867) (lf 1990867)) (node (lf 16443662515) (lf 855787294433984550) (lf 16443662515) (lf 16443662515))) (node (node (lf 79724190736521) (lf 16107044899) (lf 79724190736521) (lf 79724190736521)) (node (lf 12282290327) (lf 9371954888128416448552) (lf 12282290327) (lf 12282290327)) (node (lf 1007643) (lf 792721504474628104) (lf 1007643) (lf 1007643)) (lf 17114833147)) (node (node (lf 19059671066) (lf 1144030866671910996) (lf 19059671066) (lf 19059671066)) (node (lf 140200551866527) (lf 136352327729216) (lf 140200551866527) (lf 140200551866527)) (node (lf 6778560549) (lf 855771899660582926) (lf 6778560549) (lf 6778560549)) (lf 3358995)) (node (node (lf 57727112224777) (lf 9371783738148436525072) (lf 57727112224777) (lf 57727112224777)) (node (lf 15638012041) (lf 9371810782835944980538) (lf 15638012041) (lf 15638012041)) (node (lf 16040943787) (lf 11141382182) (lf 16040943787) (lf 16040943787)) (lf 3457353)))) (node (node (node (node (lf 1138821) (lf 3375457) (lf 1138821) (lf 1138821)) (node (lf 15637749897) (lf 6715371534432717832222) (lf 15637749897) (lf 15637749897)) (node (lf 15906414733) (lf 9372062984415078187066) (lf 15906414733) (lf 15906414733)) (node (lf 16980484325) (lf 107764757299268) (lf 16980484325) (lf 16980484325))) (node (node (lf 9597722763) (lf 13087522846) (lf 9597722763) (lf 9597722763)) (node (lf 106114751766697) (lf 9371900839435329765406) (lf 106114751766697) (lf 106114751766697)) (node (lf 680007) (lf 116008410005518) (lf 680007) (lf 680007)) (node (lf 139104933028053) (lf 855787295105073200) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1204243) (lf 1080971125167358006) (lf 1204243) (lf 1204243)) (node (lf 103916399648939) (lf 8264979109117012951084) (lf 103916399648939) (lf 103916399648939)) (node (lf 1843421) (lf 78074720927756) (lf 1843421) (lf 1843421)) (lf 139104127525053)) (node (node (lf 123705863954577) (lf 7084261372214724771856) (lf 123705863954577) (lf 123705863954577)) (node (lf 106115557105825) (lf 136354475212896) (lf 106115557105825) (lf 106115557105825)) (node (lf 16577798375) (lf 129753110708332) (lf 16577798375) (lf 16577798375)) (lf 3195173))) (node (node (node (lf 4630585349) (lf 3342697) (lf 4630585349) (lf 4630585349)) (node (lf 24741897609229) (lf 8855211861385427648542) (lf 24741897609229) (lf 24741897609229)) (node (lf 113813078204559) (lf 9150593972437638709312) (lf 113813078204559) (lf 113813078204559)) (node (lf 140203773452495) (lf 846768000416923684) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 9731940491) (lf 13087604776) (lf 9731940491) (lf 9731940491)) (node (lf 1466419) (lf 116559507521576) (lf 1466419) (lf 1466419)) (node (lf 9076798002143725928598) (lf 14966620196) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 17114800375) (lf 1044939579771912254) (lf 17114800375) (lf 17114800375))) (node (node (lf 450583) (lf 1080971125435793466) (lf 450583) (lf 450583)) (node (lf 139101174472891) (lf 9298239971626505338924) (lf 139101174472891) (lf 139101174472891)) (node (lf 1585320401457348696) (lf 7010501415318493364236) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 1148555360443547838)) (node (node (lf 1351717) (lf 6715389541134645952528) (lf 1351717) (lf 1351717)) (node (lf 14295801989) (lf 9371783759039157452854) (lf 14295801989) (lf 14295801989)) (node (lf 108807751488355205487820840) (lf 1062946279015678000) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3309873))) (node (node (node (lf 2617319431) (lf 3449251) (lf 2617319431) (lf 2617319431)) (node (lf 130303739125901) (lf 7600878300367170224158) (lf 130303739125901) (lf 130303739125901)) (node (lf 1974497) (lf 9298276015816687157320) (lf 1974497) (lf 1974497)) (node (lf 16175194349) (lf 12617809956) (lf 16175194349) (lf 16175194349))) (node (node (lf 927828394321764490) (lf 13087719478) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 65425170161715) (lf 7379562412976084877352) (lf 65425170161715) (lf 65425170161715)) (node (lf 16711950553) (lf 720652915320127496) (lf 16711950553) (lf 16711950553)) (lf 16712130805)) (node (node (lf 221203) (lf 954873083104755784) (lf 221203) (lf 221203)) (node (lf 69823216705567) (lf 113262180548666) (lf 69823216705567) (lf 69823216705567)) (node (lf 1925283) (lf 1044938477039058956) (lf 1925283) (lf 1925283)) (lf 3326217)) (node (node (lf 1035920284480454790) (lf 138548129792016) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 12101532535098123534404) (lf 9298113876334496874550) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 9150666052579047833768) (lf 747687708834709540) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3375425))) (node (node (node (lf 1140924421) (lf 3506559) (lf 1140924421) (lf 1140924421)) (node (lf 35737416605737) (lf 7379562407478526738462) (lf 35737416605737) (lf 35737416605737)) (node (lf 12544308438262711230546) (lf 9372081019704308629600) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 2007157) (lf 6567833617236861780010) (lf 2007157) (lf 2007157))) (node (node (lf 88520417992841) (lf 16643981379) (lf 88520417992841) (lf 88520417992841)) (node (lf 16711688375) (lf 105564659515436) (lf 16711688375) (lf 16711688375)) (node (lf 2056413) (lf 6493992579054663139336) (lf 2056413) (lf 2056413)) (lf 17114816755)) (node (node (lf 1302559) (lf 1117015860944044099) (lf 1302559) (lf 1302559)) (node (lf 9371810785588751548574) (lf 123158724870216) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 15638241445) (lf 846767998940528654) (lf 15638241445) (lf 15638241445)) (lf 3473689)) (node (node (lf 92919941079177) (lf 8855301925681393827856) (lf 92919941079177) (lf 92919941079177)) (node (lf 12175328513094792527882) (lf 9298059835337991585850) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 68727060930667) (lf 882798996190953514) (lf 68727060930667) (lf 68727060930667)) (lf 3440975)))) (node (node (node (node (lf 1138823) (lf 3490145) (lf 1138823) (lf 1138823)) (node (lf 90068884532266470469812234) (lf 7822176178857304195102) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 61028197556295) (lf 8855337980866691924032) (lf 61028197556295) (lf 61028197556295)) (node (lf 9298240007368016167084) (lf 1540256) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10403045515) (lf 878304192522305566) (lf 10403045515) (lf 10403045515)) (node (lf 132504104607917) (lf 9150666011339979096094) (lf 132504104607917) (lf 132504104607917)) (node (lf 974871) (lf 1728660) (lf 974871) (lf 974871)) (node (lf 1135043461982863572) (lf 104465416306736) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 12013707411) (lf 1144021519950659638) (lf 12013707411) (lf 12013707411)) (node (lf 138001394393259) (lf 8855337969871575646252) (lf 138001394393259) (lf 138001394393259)) (node (lf 2072797) (lf 738678309214519308) (lf 2072797) (lf 2072797)) (lf 1139548160517701820)) (node (node (lf 123156108132496) (lf 9150296708473952649232) (lf 123156108132496) (lf 123156108132496)) (node (lf 565315) (lf 138554572243056) (lf 565315) (lf 565315)) (node (lf 16040911047) (lf 765702106538917924) (lf 16040911047) (lf 16040911047)) (lf 3162407))) (node (node (node (lf 9463472261) (lf 3309933) (lf 9463472261) (lf 9463472261)) (node (lf 59926672416805) (lf 100066161770526) (lf 59926672416805) (lf 59926672416805)) (node (lf 1843407) (lf 9298239982621621616704) (lf 1843407) (lf 1843407)) (node (lf 1144046262788374734) (lf 846770199440212004) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 11611021453) (lf 1080971124227833896) (lf 11611021453) (lf 11611021453)) (node (lf 133603213631667) (lf 138549740404776) (lf 133603213631667) (lf 133603213631667)) (node (lf 8120901717) (lf 14161412144) (lf 8120901717) (lf 8120901717)) (node (lf 16577880247) (lf 13154877508) (lf 16577880247) (lf 16577880247))) (node (node (lf 10671546503) (lf 927847081589604387) (lf 10671546503) (lf 10671546503)) (node (lf 138551351550138) (lf 9372080991117006307372) (lf 138551351550138) (lf 138551351550138)) (node (lf 876647) (lf 846770197829599244) (lf 876647) (lf 876647)) (lf 3162371)) (node (node (lf 125905692598437) (lf 9150359758868735950864) (lf 125905692598437) (lf 125905692598437)) (node (lf 4899528711) (lf 8265006136212335362102) (lf 4899528711) (lf 4899528711)) (node (lf 136904835915977) (lf 1098976175546335282) (lf 136904835915977) (lf 136904835915977)) (lf 3506485))) (node (node (node (lf 9597689991) (lf 3187075) (lf 9597689991) (lf 9597689991)) (node (lf 103915728511117) (lf 9150404802561591132190) (lf 103915728511117) (lf 103915728511117)) (node (lf 15101141137) (lf 9372026966613175435342) (lf 15101141137) (lf 15101141137)) (node (lf 16175194289) (lf 127554355527716) (lf 16175194289) (lf 16175194289))) (node (node (lf 9346855575561) (lf 13087752250) (lf 9346855575561) (lf 9346855575561)) (node (lf 11437512784544503480342) (lf 7822320299542938452008) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1007709) (lf 846754804398145544) (lf 1007709) (lf 1007709)) (lf 16712016089)) (node (node (lf 10671579283) (lf 1135017070347386952) (lf 10671579283) (lf 10671579283)) (node (lf 106115691405495) (lf 136351925076026) (lf 106115691405495) (lf 106115691405495)) (node (lf 1876069) (lf 107761535320076) (lf 1876069) (lf 1876069)) (lf 3293453)) (node (node (lf 26940786663461) (lf 8264961079325340647440) (lf 26940786663461) (lf 26940786663461)) (node (lf 13490512069) (lf 9371954895824997842998) (lf 13490512069) (lf 13490512069)) (node (lf 7315742763) (lf 103365100175396) (lf 7315742763) (lf 7315742763)) (lf 3522881))) (node (node (node (lf 79791760605864921497911300) (lf 13087408144) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 62126769446957) (lf 9371810767442782191646) (lf 62126769446957) (lf 62126769446957)) (node (lf 134705007206549) (lf 855758701561626632) (lf 134705007206549) (lf 134705007206549)) (node (lf 7852679253) (lf 96768432144426) (lf 7852679253) (lf 7852679253))) (node (node (lf 11879456911) (lf 16913031292) (lf 11879456911) (lf 11879456911)) (node (lf 136352328237224) (lf 123156845821996) (lf 136352328237224) (lf 136352328237224)) (node (lf 2056395) (lf 846770197561163784) (lf 2056395) (lf 2056395)) (lf 16846250171)) (node (node (lf 10551960982613777367054) (lf 1144037463741677664) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 175926223028272) (lf 116562057658446) (lf 175926223028272) (lf 175926223028272)) (node (lf 16443547845) (lf 882808890587643918) (lf 16443547845) (lf 16443547845)) (lf 3391773)) (node (node (lf 128104984289447) (lf 7822320286348798918672) (lf 128104984289447) (lf 128104984289447)) (node (lf 1663173) (lf 9298086856935755857978) (lf 1663173) (lf 1663173)) (node (lf 13429788191944845590572) (lf 11409817642) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3375445)))) (node (node (node (node (lf 1204363) (lf 3195235) (lf 1204363) (lf 1204363)) (node (lf 1053944578930204834) (lf 9297915704756752678942) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 12322848423038629232654) (lf 8265069192104676802624) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 69826438324303) (lf 13154648132) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 13624500363) (lf 1008895937332641822) (lf 13624500363) (lf 13624500363)) (node (lf 132503030800529) (lf 9372062969021915398174) (lf 132503030800529) (lf 132503030800529)) (node (lf 2023641) (lf 122606956314666) (lf 2023641) (lf 2023641)) (node (lf 2023543) (lf 129754184122416) (lf 2023543) (lf 2023543))) (node (node (lf 14228299922) (lf 954870335869190202) (lf 14228299922) (lf 14228299922)) (node (lf 138001260109995) (lf 9150512896649229615148) (lf 138001260109995) (lf 138001260109995)) (node (lf 778271) (lf 103364831576076) (lf 778271) (lf 778271)) (lf 14093884496544902529118)) (node (node (lf 303139) (lf 6862945479326081286160) (lf 303139) (lf 303139)) (node (lf 1663171) (lf 139654889193596) (lf 1663171) (lf 1663171)) (node (lf 9076870068535266164902) (lf 11007066148) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3326247))) (node (node (node (lf 10000375941) (lf 3408241) (lf 10000375941) (lf 10000375941)) (node (lf 103915728511147) (lf 123155906297886) (lf 103915728511147) (lf 103915728511147)) (node (lf 16174932169) (lf 9372081002112122585152) (lf 16174932169) (lf 16174932169)) (node (lf 62129856946281) (lf 846773497975144484) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 43432789811215) (lf 819749701120606252) (lf 43432789811215) (lf 43432789811215)) (node (lf 1089973376418857106) (lf 9371765736944066543656) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 794713) (lf 1540179) (lf 794713) (lf 794713)) (node (lf 9372063017957968363702) (lf 16376103028) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 18790662152) (lf 1080969471201902627) (lf 18790662152) (lf 18790662152)) (node (lf 35738356244535) (lf 113261912113206) (lf 35738356244535) (lf 35738356244535)) (node (lf 1990885) (lf 6567833600744187363340) (lf 1990885) (lf 1990885)) (lf 3293443)) (node (node (lf 1026913085091496068) (lf 102264245534736) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 15503843527) (lf 7822320307239519846454) (lf 15503843527) (lf 15503843527)) (node (lf 136904835899593) (lf 134153036267636) (lf 136904835899593) (lf 136904835899593)) (lf 3424567))) (node (node (node (lf 11208351879) (lf 3441021) (lf 11208351879) (lf 11208351879)) (node (lf 130303739076749) (lf 7379535385880762466334) (lf 130303739076749) (lf 130303739076749)) (node (lf 696403) (lf 9371954912317672259668) (lf 696403) (lf 696403)) (node (lf 16175145137) (lf 8707655927592038826022) (lf 16175145137) (lf 16175145137))) (node (node (lf 1224988445433233416) (lf 13826023502) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 16577388723) (lf 9371900844932887904296) (lf 16577388723) (lf 16577388723)) (node (lf 1007699) (lf 1071938084302340104) (lf 1007699) (lf 1007699)) (lf 8389615723)) (node (node (lf 12550627467) (lf 1008922877850550356) (lf 12550627467) (lf 12550627467)) (node (lf 140200686117047) (lf 113262583201856) (lf 140200686117047) (lf 140200686117047)) (node (lf 7852630117) (lf 134149814779916) (lf 7852630117) (lf 7852630117)) (lf 3408145)) (node (node (lf 57727649128487) (lf 8264979093723850162192) (lf 57727649128487) (lf 57727649128487)) (node (lf 15638012101) (lf 8265006138411358617658) (lf 15638012101) (lf 15638012101)) (node (lf 15906726091) (lf 11007164452) (lf 15906726091) (lf 15906726091)) (lf 3293509))) (node (node (node (lf 900812293645844612) (lf 900827137522073616) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 62125695639569) (lf 9298059819944828796958) (lf 62125695639569) (lf 62125695639569)) (node (lf 9003002018649834406036) (lf 1004393985764278284) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 68727329300565) (lf 12617859114) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 97317584773261) (lf 878304194132918326) (lf 97317584773261) (lf 97317584773261)) (node (lf 1531963) (lf 139649520484396) (lf 1531963) (lf 1531963)) (node (lf 1810525) (lf 96766150443016) (lf 1810525) (lf 1810525)) (lf 14020088513050675347548)) (node (node (lf 105014166282391) (lf 1144046259834699888) (lf 105014166282391) (lf 105014166282391)) (node (lf 175926223028272) (lf 138552290541646) (lf 175926223028272) (lf 175926223028272)) (node (lf 1892455) (lf 127552879132686) (lf 1892455) (lf 1892455)) (lf 3522845)) (node (node (lf 11879653541) (lf 9298167898639304491024) (lf 11879653541) (lf 11879653541)) (node (lf 13624713357) (lf 9371900854828492554298) (lf 13624713357) (lf 13624713357)) (node (lf 139104127639725) (lf 1044931881311469616) (lf 139104127639725) (lf 139104127639725)) (lf 3539285))))) (node (node (node (node (node (lf 90119) (lf 3359067) (lf 90119) (lf 90119)) (node (lf 128104447385737) (lf 9372062961325334003728) (lf 128104447385737) (lf 128104447385737)) (node (lf 1941645) (lf 9298239979323086733370) (lf 1941645) (lf 1941645)) (node (lf 16980517101) (lf 855781796473192498) (lf 16980517101) (lf 16980517101))) (node (node (lf 2885804043) (lf 1144003925214478352) (lf 2885804043) (lf 2885804043)) (node (lf 11216124835161333661712) (lf 8265096195010743402526) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 729159) (lf 1044957718492545036) (lf 729159) (lf 729159)) (node (lf 136905641320661) (lf 130853293113386) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 11879456905) (lf 954870335600754742) (lf 11879456905) (lf 11879456905)) (node (lf 105016045559987) (lf 9150404810258172526636) (lf 105016045559987) (lf 105016045559987)) (node (lf 761941) (lf 130851011411976) (lf 761941) (lf 761941)) (lf 139105067180221)) (node (node (lf 8191210140627843072142) (lf 86871082516496) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12953575585) (lf 138552693194836) (lf 12953575585) (lf 12953575585)) (node (lf 7986798631) (lf 97867273502770) (lf 7986798631) (lf 7986798631)) (lf 3490079))) (node (node (node (lf 7158066364012550996100) (lf 3211625) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055131685) (lf 7379472335485979164702) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893165199) (lf 9298113881832055013440) (lf 13893165199) (lf 13893165199)) (node (lf 140203907735783) (lf 16375873652) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 3020038157) (lf 1135014319085289502) (lf 3020038157) (lf 3020038157)) (node (lf 1080969475564863632) (lf 105564391079976) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1827015) (lf 1826976) (lf 1827015) (lf 1827015)) (node (lf 8523800679) (lf 12617924658) (lf 8523800679) (lf 8523800679))) (node (node (lf 188435) (lf 1080966172666970147) (lf 188435) (lf 188435)) (node (lf 9224218816401005428890) (lf 9298167914032467279916) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1843297) (lf 6125057699778824273932) (lf 1843297) (lf 1843297)) (lf 140204578889967)) (node (node (lf 1368227) (lf 9150341744470226436112) (lf 1368227) (lf 1368227)) (node (lf 125908377215173) (lf 8264979114614571089974) (lf 125908377215173) (lf 125908377215173)) (node (lf 66528037642281) (lf 1098971777499824170) (lf 66528037642281) (lf 66528037642281)) (lf 3178801))) (node (node (node (lf 13221798021) (lf 3375481) (lf 13221798021) (lf 13221798021)) (node (lf 130303739125925) (lf 6863008537417445982238) (lf 130303739125925) (lf 130303739125925)) (node (lf 1843401) (lf 9298167929425630068808) (lf 1843401) (lf 1843401)) (node (lf 1657386792662138928) (lf 97867541135396) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 711647915559436422) (lf 12214255651) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1499191) (lf 9150422822457658785832) (lf 1499191) (lf 1499191)) (node (lf 14564368585) (lf 15972810835) (lf 14564368585) (lf 14564368585)) (node (lf 13872496543863466164312) (lf 130857453863016) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 18791202824) (lf 1135014321366990912) (lf 18791202824) (lf 18791202824)) (node (lf 69823350956063) (lf 138550679928886) (lf 69823350956063) (lf 69823350956063)) (node (lf 1892547) (lf 97865930522636) (lf 1892547) (lf 1892547)) (lf 3178761)) (node (node (lf 88859811120682653817520134) (lf 123154966773776) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729259986953) (lf 9298086854736732602422) (lf 57729259986953) (lf 57729259986953)) (node (lf 9150666052579048063176) (lf 15838904428) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3162431))) (node (node (node (lf 1140924423) (lf 3408255) (lf 1140924423) (lf 1140924423)) (node (lf 8707709974640019669132) (lf 9150422816960100646942) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1728659) (lf 9372026976508780085344) (lf 1728659) (lf 1728659)) (node (lf 16577880243) (lf 882808892198256678) (lf 16577880243) (lf 16577880243))) (node (node (lf 88520417992845) (lf 16107044931) (lf 88520417992845) (lf 88520417992845)) (node (lf 16577388711) (lf 9298239969427482083368) (lf 16577388711) (lf 16577388711)) (node (lf 104576584825608356753915930) (lf 103364831543304) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 16980599027)) (node (node (lf 156136825372684) (lf 1080987068958376032) (lf 156136825372684) (lf 156136825372684)) (node (lf 140200551833759) (lf 138551351017536) (lf 140200551833759) (lf 140200551833759)) (node (lf 15906709733) (lf 1044923084010487822) (lf 15906709733) (lf 15906709733)) (lf 3375385)) (node (node (lf 57727649128457) (lf 7379562399781945344016) (lf 57727649128457) (lf 57727649128457)) (node (lf 8560262138234951729288) (lf 8265042167208377647162) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16846250155) (lf 792727003643379754) (lf 16846250155) (lf 16846250155)) (lf 3539273)))) (node (node (node (node (lf 1204357) (lf 3408225) (lf 1204357) (lf 1204357)) (node (lf 8560081976655523119240) (lf 6862945487022662680606) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 15906611341) (lf 9372080998813587701818) (lf 15906611341) (lf 15906611341)) (node (lf 139104127590573) (lf 127555966599272) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10403029131) (lf 819744752982736926) (lf 10403029131) (lf 10403029131)) (node (lf 97318390276241) (lf 9150593953745941037086) (lf 97318390276241) (lf 97318390276241)) (node (lf 778263) (lf 14966587540) (lf 778263) (lf 778263)) (node (lf 136905641205973) (lf 1062952877964492848) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10109185075051814371347) (lf 1116999922186387510) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 103916399648923) (lf 8855274919476792344620) (lf 103916399648923) (lf 103916399648923)) (node (lf 16980386013) (lf 87970863480844) (lf 16980386013) (lf 16980386013)) (lf 1139548161054703836)) (node (node (lf 123708011454623) (lf 7379409277394614468624) (lf 123708011454623) (lf 123708011454623)) (node (lf 12953460897) (lf 138553498501216) (lf 12953460897) (lf 12953460897)) (node (lf 15638257863) (lf 130852622336110) (lf 15638257863) (lf 15638257863)) (lf 3227941))) (node (node (node (lf 2483134469) (lf 3178861) (lf 2483134469) (lf 2483134469)) (node (lf 59926403964965) (lf 9150359766565317345310) (lf 59926403964965) (lf 59926403964965)) (node (lf 131405532684431) (lf 9298167925027583557696) (lf 131405532684431) (lf 131405532684431)) (node (lf 9372026984762366017742) (lf 8560036937906308562980) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 11610988683) (lf 1008913530189774888) (lf 11610988683) (lf 11610988683)) (node (lf 3959873587) (lf 123156577386536) (lf 3959873587) (lf 3959873587)) (node (lf 1777753) (lf 14161362986) (lf 1777753) (lf 1777753)) (node (lf 16712130791) (lf 1062953978281427006) (lf 16712130791) (lf 16712130791))) (node (node (lf 3691241495) (lf 1135014320964337722) (lf 3691241495) (lf 3691241495)) (node (lf 139100906021037) (lf 9372026947921477763116) (lf 139100906021037) (lf 139100906021037)) (node (lf 15101272225) (lf 90169349013516) (lf 15101272225) (lf 15101272225)) (lf 1148555359906676926)) (node (node (lf 3020234789) (lf 6862963493724590800912) (lf 3020234789) (lf 3020234789)) (node (lf 8412670170696942895236) (lf 7379562420672666271798) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 108807456308923179341512744) (lf 1071953478270435376) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3326257))) (node (node (node (lf 2617368583) (lf 3473785) (lf 2617368583) (lf 2617368583)) (node (lf 103915728511141) (lf 7822239229252087496734) (lf 103915728511141) (lf 103915728511141)) (node (lf 1843345) (lf 9372081006510169096264) (lf 1843345) (lf 1843345)) (node (lf 132507192107185) (lf 8707718976887310499876) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 927828394321764486) (lf 12482723875) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 30239992635415) (lf 8265006128515753967656) (lf 30239992635415) (lf 30239992635415)) (node (lf 16711885001) (lf 846753704886501384) (lf 16711885001) (lf 16711885001)) (lf 16712130793)) (node (node (lf 221195) (lf 954873085252239432) (lf 221195) (lf 221195)) (node (lf 69823216672799) (lf 116560715481146) (lf 69823216672799) (lf 69823216672799)) (node (lf 1990851) (lf 1062952875548573708) (lf 1990851) (lf 1990851)) (lf 3178765)) (node (node (lf 8486322021408760414342) (lf 139647641436176) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12101460469257547055112) (lf 9371900852629469298742) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 9150666052578913616040) (lf 765702107344224292) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3408193))) (node (node (node (lf 2751602697) (lf 3539327) (lf 2751602697) (lf 2751602697)) (node (lf 26941055115281) (lf 7822284265248361283614) (lf 26941055115281) (lf 26941055115281)) (node (lf 134704738771141) (lf 9372063014101892137072) (lf 134704738771141) (lf 134704738771141)) (node (lf 68727597867123) (lf 846773498377797674) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 9731956873) (lf 16644595832) (lf 9731956873) (lf 9731956873)) (node (lf 16711606441) (lf 109962706092076) (lf 16711606441) (lf 16711606441)) (node (lf 1810587) (lf 8560027915313891016712) (lf 1810587) (lf 1810587)) (lf 17114816747)) (node (node (lf 10551960965571011592206) (lf 1117015865977405536) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1144019871287689374) (lf 136352864600136) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 16443613413) (lf 846770197963816974) (lf 16443613413) (lf 16443613413)) (lf 3490073)) (node (node (lf 128104447402149) (lf 9150449830861283524624) (lf 128104447402149) (lf 128104447402149)) (node (lf 1695947) (lf 9371846811632964010042) (lf 1695947) (lf 1695947)) (node (lf 68727060930605) (lf 1044928582776586282) (lf 68727060930605) (lf 68727060930605)) (lf 3457359)))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 1204359) (lf 1204359)) (node (lf 102815948431499) (lf 8264898036627138740254) (lf 102815948431499) (lf 102815948431499)) (node (lf 43435743043599) (lf 9150485886046581620800) (lf 43435743043599) (lf 43435743043599)) (node (lf 1957999) (lf 1062953976402378814) (lf 1957999) (lf 1957999))) (node (node (lf 11476787339) (lf 878307491057238046) (lf 11476787339) (lf 11476787339)) (node (lf 132503030833297) (lf 9298239963929923944478) (lf 132503030833297) (lf 132503030833297)) (node (lf 103367511432038938879508502) (lf 1826964) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1117027414004498644) (lf 8707746005082144538672) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 12013723795) (lf 878307492936286266) (lf 12013723795) (lf 12013723795)) (node (lf 105015911276715) (lf 9150485875051465343020) (lf 105015911276715) (lf 105015911276715)) (node (lf 794719) (lf 747685508469276684) (lf 794719) (lf 794719)) (lf 9335178535360133824700)) (node (node (lf 123158188531870) (lf 9297870661063897497616) (lf 123158188531870) (lf 123158188531870)) (node (lf 614467) (lf 139654083887216) (lf 614467) (lf 614467)) (node (lf 16040911015) (lf 792723704303190052) (lf 16040911015) (lf 16040911015)) (lf 3211559))) (node (node (node (lf 10000343173) (lf 3342701) (lf 10000343173) (lf 10000343173)) (node (lf 59926672416781) (lf 102265185058846) (lf 59926672416781) (lf 59926672416781)) (node (lf 1974479) (lf 9372026958916594040896) (lf 1974479) (lf 1974479)) (node (lf 1144046262788341966) (lf 7010528450110397169700) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 11610988677) (lf 11544059948) (lf 11610988677) (lf 11610988677)) (node (lf 837769598262853778) (lf 139649252048936) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 729173) (lf 14966718512) (lf 729173) (lf 729173)) (node (lf 17114783975) (lf 15570796648) (lf 17114783975) (lf 17114783975))) (node (node (lf 12282224791) (lf 927847081589628992) (lf 12282224791) (lf 12282224791)) (node (lf 138551150198956) (lf 102266795671606) (lf 138551150198956) (lf 138551150198956)) (node (lf 106994141370981130044981282) (lf 7010528436916257636364) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3187075)) (node (node (lf 774711505958748292) (lf 9297933711458680799248) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 13893181639) (lf 9150449851752004452406) (lf 13893181639) (lf 13893181639)) (node (lf 136904835915945) (lf 11946590258) (lf 136904835915945) (lf 136904835915945)) (lf 3522869))) (node (node (node (lf 10134560903) (lf 3219847) (lf 10134560903) (lf 10134560903)) (node (lf 130304812916909) (lf 9297978755151535980574) (lf 130304812916909) (lf 130304812916909)) (node (lf 16174882961) (lf 9298276019115222040654) (lf 16174882961) (lf 16174882961)) (node (lf 16175177961) (lf 129753378816036) (lf 16175177961) (lf 16175177961))) (node (node (lf 26939175854093) (lf 12886237248) (lf 26939175854093) (lf 26939175854093)) (node (lf 12819292339) (lf 9371846801737359360040) (lf 12819292339) (lf 12819292339)) (node (lf 761883) (lf 78074452492296) (lf 761883) (lf 761883)) (lf 1121531563521933528)) (node (node (lf 10671579275) (lf 1144024264971190307) (lf 10671579275) (lf 10671579275)) (node (lf 106115691405471) (lf 138550948364346) (lf 106115691405471) (lf 106115691405471)) (node (lf 7315726437) (lf 127552744914956) (lf 7315726437) (lf 7315726437)) (lf 3162383)) (node (node (lf 22542605918217) (lf 9150404794865009737744) (lf 22542605918217) (lf 22542605918217)) (node (lf 128106595147973) (lf 9298276005921082507318) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449960491) (lf 855774099891798052) (lf 7449960491) (lf 7449960491)) (lf 3547567))) (node (node (node (lf 756683911430455428) (lf 878301992559493136) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 62125695672337) (lf 7600959365160463040542) (lf 62125695672337) (lf 62125695672337)) (node (lf 134704470204565) (lf 116009215295500) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727597867093) (lf 846774597889441834) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 88520417976457) (lf 17047249022) (lf 88520417976457) (lf 88520417976457)) (node (lf 16644571318) (lf 131952938975276) (lf 16644571318) (lf 16644571318)) (node (lf 1663131) (lf 846773496096096264) (lf 1663131) (lf 1663131)) (lf 9372081034555501134010)) (node (node (lf 86441664369572064459407374) (lf 1117024662070427760) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 175926223028272) (lf 123159127523406) (lf 175926223028272) (lf 175926223028272)) (node (lf 16443547813) (lf 1044938477173276686) (lf 16443547813) (lf 16443547813)) (lf 3440925)) (node (node (lf 11342766217) (lf 9371846788543219826704) (lf 11342766217) (lf 11342766217)) (node (lf 1941707) (lf 9371873833230728282170) (lf 1941707) (lf 1941707)) (node (lf 13429788193594314358828) (lf 801737501433020464) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3391829)))) (node (node (node (node (lf 1335435) (lf 3228003) (lf 1335435) (lf 1335435)) (node (lf 1053936882281627786) (lf 9371702681051725103134) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 12322920488879339945998) (lf 8855365002464456196160) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 69826438291535) (lf 1071984265401319528) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 7453250302387237781643) (lf 1008913529518686238) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 132504104607889) (lf 9372080983420424912926) (lf 132504104607889) (lf 132504104607889)) (node (lf 1777815) (lf 122607358967856) (lf 1777815) (lf 1777815)) (node (lf 8523817079) (lf 134152230699056) (lf 8523817079) (lf 8523817079))) (node (node (lf 116558232961156) (lf 1008908577555300387) (lf 116558232961156) (lf 116558232961156)) (node (lf 7010609527555859234970) (lf 9371873825534146887724) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1843423) (lf 882793497290637324) (lf 1843423) (lf 1843423)) (lf 14093884496544902398014)) (node (node (lf 319523) (lf 7084306408210998558736) (lf 319523) (lf 319523)) (node (lf 1613893) (lf 7084387493895012302902) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 103365234294822) (lf 1908841) (lf 1908841)) (lf 3162411))) (node (node (node (lf 11074117765) (lf 3457393) (lf 11074117765) (lf 11074117765)) (node (lf 97318390292621) (lf 131951999451166) (lf 97318390292621) (lf 97318390292621)) (node (lf 13893181585) (lf 8265069196502723313736) (lf 13893181585) (lf 13893181585)) (node (lf 62129856946225) (lf 7010555471708161441828) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 9961593089371192508422) (lf 837764099630121004) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 7852154917) (lf 7379535391378320605224) (lf 7852154917) (lf 7852154917)) (node (lf 8120901705) (lf 1728700) (lf 8120901705) (lf 8120901705)) (node (lf 2039929) (lf 129755123646526) (lf 2039929) (lf 2039929))) (node (node (lf 153937533648904) (lf 1080969474624847936) (lf 153937533648904) (lf 153937533648904)) (node (lf 35738356244511) (lf 116560447045686) (lf 35738356244511) (lf 35738356244511)) (node (lf 1876163) (lf 846773496364531724) (lf 1876163) (lf 1876163)) (lf 3326211)) (node (node (lf 1026915284114751620) (lf 105562780467216) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15503777927) (lf 8265042165009354391606) (lf 15503777927) (lf 15503777927)) (node (lf 136904835899561) (lf 1540244) (lf 136904835899561) (lf 136904835899561)) (lf 3359035))) (node (node (node (lf 13355835527) (lf 3506557) (lf 13355835527) (lf 13355835527)) (node (lf 6936768500368374268044) (lf 7600896314765679738910) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 679955) (lf 9298239993616737894484) (lf 679955) (lf 679955)) (node (lf 1085498367919587504) (lf 9002803832771928522790) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1225005488064806924) (lf 14228676692) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 12819292327) (lf 8855446054063609479208) (lf 12819292327) (lf 12819292327)) (node (lf 679963) (lf 9933225992) (lf 679963) (lf 679963)) (lf 8389615675)) (node (node (lf 837756402512576650) (lf 1080980471888609364) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 140200686117023) (lf 116561118134336) (lf 140200686117023) (lf 140200686117023)) (node (lf 7315693637) (lf 9933275150) (lf 7315693637) (lf 7315693637)) (lf 3440913)) (node (node (lf 57727112241161) (lf 8855274904083629555728) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107668906181) (lf 8855301948771138011194) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906726059) (lf 765703206855852070) (lf 15906726059) (lf 15906726059)) (lf 3342661))) (node (node (node (lf 900812294115631238) (lf 1008913528579162128) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 62126769446929) (lf 9371846796239801221150) (lf 62126769446929) (lf 62126769446929)) (node (lf 9002984002601856041108) (lf 116011094343692) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8389566565) (lf 8707718980185845383210) (lf 8389566565) (lf 8389566565))) (node (node (lf 10805715085) (lf 864791194952532022) (lf 10805715085) (lf 10805715085)) (node (lf 34638576115755) (lf 6863008545114027376684) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510321749) (lf 855787292420718600) (lf 6510321749) (lf 6510321749)) (lf 1711436586065756252)) (node (node (lf 105014166282383) (lf 1135043458626453624) (lf 105014166282383) (lf 105014166282383)) (node (lf 21475369008) (lf 139651802185806) (lf 21475369008) (lf 21475369008)) (node (lf 7449944167) (lf 130851414065166) (lf 7449944167) (lf 7449944167)) (lf 3359007)) (node (node (lf 97318121808009) (lf 9371954874934276915216) (lf 97318121808009) (lf 97318121808009)) (node (lf 15906463885) (lf 8855446063959214129210) (lf 15906463885) (lf 15906463885)) (node (lf 15906726061) (lf 1062946279820984368) (lf 15906726061) (lf 15906726061)) (lf 3359063))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3391835) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879653513) (lf 9372080975723843518480) (lf 11879653513) (lf 11879653513)) (node (lf 15906611397) (lf 9372026955618059157562) (lf 15906611397) (lf 15906611397)) (node (lf 139104396091565) (lf 11946688562) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 2885902347) (lf 1144021517400522768) (lf 2885902347) (lf 2885902347)) (node (lf 11216124835161333628944) (lf 9150539910550412492830) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 974937) (lf 14161117196) (lf 974937) (lf 974937)) (node (lf 139104664576213) (lf 134151828045866) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 11879587985) (lf 1008906383028650038) (lf 11879587985) (lf 11879587985)) (node (lf 105016045559979) (lf 9297978762848117375020) (lf 105016045559979) (lf 105016045559979)) (node (lf 1024093) (lf 720654015100207116) (lf 1024093) (lf 1024093)) (lf 139104664527037)) (node (node (lf 8191210140077751713934) (lf 6715326490739862650896) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953559217) (lf 139652204838996) (lf 12953559217) (lf 12953559217)) (node (lf 6912794663) (lf 12617777300) (lf 6912794663) (lf 6912794663)) (lf 3522847))) (node (node (node (lf 872488965) (lf 3228009) (lf 872488965) (lf 872488965)) (node (lf 26941055131661) (lf 7600833264370896437278) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040714383) (lf 9371900858127027437632) (lf 16040714383) (lf 16040714383)) (node (lf 140203907735759) (lf 6272640672762163413028) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 9887652990688889487364) (lf 1144021518340046878) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1080969475564830864) (lf 109962437656616) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 2023623) (lf 116011094540324) (lf 2023623) (lf 2023623)) (node (lf 8523800631) (lf 127555295051826) (lf 8523800631) (lf 8523800631))) (node (node (lf 253975) (lf 1080966176089964602) (lf 253975) (lf 253975)) (node (lf 9224227823600260169882) (lf 9371954890327439704108) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1585320401457348696) (lf 6567779557548658819084) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 140204578824383)) (node (node (lf 1400995) (lf 9297915697060171284496) (lf 1400995) (lf 1400995)) (node (lf 117111478853765) (lf 9150422830154240180278) (lf 117111478853765) (lf 117111478853765)) (node (lf 62129453998121) (lf 11409719338) (lf 62129453998121) (lf 62129453998121)) (lf 3211569))) (node (node (node (lf 1105927) (lf 3408249) (lf 1105927) (lf 1105927)) (node (lf 103915460059277) (lf 7084369466302363254814) (lf 103915460059277) (lf 103915460059277)) (node (lf 1974473) (lf 9371954905720602493000) (lf 1974473) (lf 1974473)) (node (lf 1657386792527921200) (lf 855787294299766820) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 7600770206283894702214) (lf 12215148598) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 34638307680295) (lf 9297996775047603634216) (lf 34638307680295) (lf 34638307680295)) (node (lf 16711885013) (lf 16376291444) (lf 16711885013) (lf 16711885013)) (lf 1693419988264484952)) (node (node (lf 1269787) (lf 1144019869408149568) (lf 1269787) (lf 1269787)) (node (lf 34638576148511) (lf 139650191573046) (lf 34638576148511) (lf 34638576148511)) (node (lf 1990891) (lf 855787292689154060) (lf 1990891) (lf 1990891)) (lf 3211529)) (node (node (lf 819747502366670982) (lf 131951059927056) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 57730333745221) (lf 8265096208204882935862) (lf 57730333745221) (lf 57730333745221)) (node (lf 9150666052579048063144) (lf 15973122158) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3244351))) (node (node (node (lf 2751537159) (lf 3441023) (lf 2751537159) (lf 2751537159)) (node (lf 8707709976289488437388) (lf 9297996769550045495326) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1744981) (lf 9298276029010826690656) (lf 1744981) (lf 1744981)) (node (lf 16846315699) (lf 12617826342) (lf 16846315699) (lf 16846315699))) (node (node (lf 97316511015053) (lf 16107724912) (lf 97316511015053) (lf 97316511015053)) (node (lf 9076653868811560468630) (lf 100067101294636) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827037) (lf 10738532360) (lf 1827037) (lf 1827037)) (lf 16980599019)) (node (node (lf 156136825372684) (lf 1117015860944044067) (lf 156136825372684) (lf 156136825372684)) (node (lf 864796144299327646) (lf 139650862661696) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 16443580645) (lf 1071944681774759950) (lf 16443580645) (lf 16443580645)) (lf 3408153)) (node (node (lf 97318121824421) (lf 7600923328666862616592) (lf 97318121824421) (lf 97318121824421)) (node (lf 1663051) (lf 8855337977568157040698) (lf 1663051) (lf 1663051)) (node (lf 15772246187) (lf 103365502828586) (lf 15772246187) (lf 15772246187)) (lf 3342667)))) (node (node (node (node (lf 1335429) (lf 3440993) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 7379454321087469649950) (lf 1400875) (lf 1400875)) (node (lf 1062970471896088716) (lf 7600959383852160712768) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 15906676909) (lf 129754989854828) (lf 15906676909) (lf 15906676909))) (node (node (lf 11476770955) (lf 878301993499017246) (lf 11476770955) (lf 11476770955)) (node (lf 132503030833321) (lf 9298167906335885885470) (lf 132503030833321) (lf 132503030833321)) (node (lf 974919) (lf 116010289102896) (lf 974919) (lf 974919)) (node (lf 139104664461525) (lf 12617908272) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10134659219) (lf 1135007172595253302) (lf 10134659219) (lf 10134659219)) (node (lf 138001394393267) (lf 9150422824656682041388) (lf 138001394393267) (lf 138001394393267)) (node (lf 1810645) (lf 103364026269708) (lf 1810645) (lf 1810645)) (lf 1139548161054703804)) (node (node (lf 123708011454609) (lf 7600770206279531741200) (lf 123708011454609) (lf 123708011454609)) (node (lf 869299194305052832) (lf 139653010145376) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 15638257831) (lf 134151157219444) (lf 15638257831) (lf 15638257831)) (lf 3309861))) (node (node (node (lf 4630618117) (lf 3195245) (lf 4630618117) (lf 4630618117)) (node (lf 59926403964941) (lf 9297933719155262193694) (lf 59926403964941) (lf 59926403964941)) (node (lf 8781650092016033906830) (lf 9371954901322555981888) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1144046262788374758) (lf 91270471270436) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 95117487743109) (lf 1080956280485314600) (lf 95117487743109) (lf 95117487743109)) (node (lf 3691405331) (lf 131952670539816) (lf 3691405331) (lf 3691405331)) (node (lf 6510288981) (lf 14966669354) (lf 6510288981) (lf 6510288981)) (node (lf 16712130743) (lf 12752224318) (lf 16712130743) (lf 16712130743))) (node (node (lf 10671546515) (lf 1144021520219095098) (lf 10671546515) (lf 10671546515)) (node (lf 139101174472877) (lf 9298276000423524368428) (lf 139101174472877) (lf 139101174472877)) (node (lf 1013431976714764448) (lf 91268860657676) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 1148553160883421374)) (node (node (lf 88255274378863047984037892) (lf 8264916043329066860560) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630279) (lf 7600923349557583544374) (lf 1630279) (lf 1630279)) (node (lf 136905372803303) (lf 11812372528) (lf 136905372803303) (lf 136905372803303)) (lf 3391797))) (node (node (node (lf 2617434119) (lf 3506553) (lf 2617434119) (lf 2617434119)) (node (lf 97318390243469) (lf 8264961087021922041886) (lf 97318390243469) (lf 97318390243469)) (node (lf 1974417) (lf 9371900865823608832078) (lf 1974417) (lf 1974417)) (node (lf 16175194345) (lf 104464611000356) (lf 16175194345) (lf 16175194345))) (node (node (lf 927828394254614662) (lf 12483584058) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 34638307581975) (lf 8855301938875533361192) (lf 34638307581975) (lf 34638307581975)) (node (lf 761939) (lf 76974940848136) (lf 761939) (lf 761939)) (lf 16712114409)) (node (node (lf 483355) (lf 1008916280780783688) (lf 483355) (lf 483355)) (node (lf 11732417495893935570974) (lf 123157785346106) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 1990819) (lf 12617613324) (lf 1990819) (lf 1990819)) (lf 3195149)) (node (node (lf 1035927981061849222) (lf 6863008529720864587792) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12101532535098123534344) (lf 9150593966940080570422) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 7449976939) (lf 792723705108496420) (lf 7449976939) (lf 7449976939)) (lf 3440961))) (node (node (node (lf 4899086345) (lf 107214597963811) (lf 4899086345) (lf 4899086345)) (node (lf 62125695672361) (lf 8855301933377975222302) (lf 62125695672361) (lf 62125695672361)) (node (lf 134704738771093) (lf 9372081028500401651824) (lf 134704738771093) (lf 134704738771093)) (node (lf 68727329415253) (lf 7010555475006696325162) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 97317584773263) (lf 16912449571) (lf 97317584773263) (lf 97317584773263)) (node (lf 16711688361) (lf 113261241024556) (lf 16711688361) (lf 16711688361)) (node (lf 2056415) (lf 6494001586253917896712) (lf 2056415) (lf 2056415)) (lf 17114816699)) (node (node (lf 10551960982613777399830) (lf 1135030262339436640) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1144019321196298398) (lf 138551887888456) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 15906676933) (lf 846773496498749454) (lf 15906676933) (lf 15906676933)) (lf 3522841)) (node (node (lf 11879653543) (lf 9298023783451228373008) (lf 11879653543) (lf 11879653543)) (node (lf 1925323) (lf 8265069188806141919290) (lf 1925323) (lf 1925323)) (node (lf 13429788193594314408036) (lf 1062942981286101034) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3490127)))) (node (node (node (node (lf 1335431) (lf 3539297) (lf 1335431) (lf 1335431)) (node (lf 129205167038635) (lf 8855193846986918133790) (lf 129205167038635) (lf 129205167038635)) (node (lf 61028197556239) (lf 9298059838636526469184) (lf 61028197556239) (lf 61028197556239)) (node (lf 69826572574827) (lf 1098982773421408318) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 13624270987) (lf 900827138461597726) (lf 13624270987) (lf 13624270987)) (node (lf 106114751733905) (lf 9372026940224896368670) (lf 106114751733905) (lf 106114751733905)) (node (lf 1777875) (lf 116009483894820) (lf 1777875) (lf 1777875)) (node (lf 1135041812513980628) (lf 8707908134668730171440) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10000416900) (lf 900827140340645946) (lf 10000416900) (lf 10000416900)) (node (lf 105015911211163) (lf 9298059827641410191404) (lf 105015911211163) (lf 105015911211163)) (node (lf 778319) (lf 765699906978791436) (lf 778319) (lf 778319)) (lf 1139544861982818492)) (node (node (lf 1008911880453079184) (lf 9371657637358869921808) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1614019) (lf 138555109113976) (lf 1614019) (lf 1614019)) (node (lf 16577781927) (lf 103365100077092) (lf 16577781927) (lf 16577781927)) (lf 3227943))) (node (node (node (lf 11074084997) (lf 3162479) (lf 11074084997) (lf 11074084997)) (node (lf 59926403915789) (lf 105563719991326) (lf 59926403915789) (lf 59926403915789)) (node (lf 1695889) (lf 9298276011418640646208) (lf 1695889) (lf 1695889)) (node (lf 1144045712696983758) (lf 93469494558756) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 774698310208405636) (lf 13087637548) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1089973376620322978) (lf 7822239234749645635624) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 6510288969) (lf 14161428530) (lf 6510288969) (lf 6510288969)) (node (lf 17114783927) (lf 15839232108) (lf 17114783927) (lf 17114783927))) (node (node (lf 12282159239) (lf 954870336271843392) (lf 12282159239) (lf 12282159239)) (node (lf 138551351550124) (lf 105565330604086) (lf 138551351550124) (lf 138551351550124)) (node (lf 1892581) (lf 9002776796880513089548) (lf 1892581) (lf 1892581)) (lf 3227907)) (node (node (lf 1026915284316102818) (lf 9371720687753653223440) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 15503794375) (lf 9298023804341949300790) (lf 15503794375) (lf 15503794375)) (node (lf 136905372803301) (lf 104466222317630) (lf 136905372803301) (lf 136905372803301)) (lf 3359031))) (node (node (node (lf 11208302727) (lf 3391869) (lf 11208302727) (lf 11208302727)) (node (lf 103915460010125) (lf 9371765731446508404766) (lf 103915460010125) (lf 103915460010125)) (node (lf 16175079569) (lf 9150593983432754987092) (lf 16175079569) (lf 16175079569)) (node (lf 132507057856689) (lf 130852890460196) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 26939175854089) (lf 13087801408) (lf 26939175854089) (lf 26939175854089)) (node (lf 12282388647) (lf 8265096200508301541416) (lf 12282388647) (lf 12282388647)) (node (lf 778267) (lf 87970863448072) (lf 778267) (lf 778267)) (lf 2056315)) (node (node (lf 12550660251) (lf 1144024264971190339) (lf 12550660251) (lf 12550660251)) (node (lf 140200686117051) (lf 139650460008506) (lf 140200686117051) (lf 140200686117051)) (node (lf 7047258181) (lf 129751768203276) (lf 7047258181) (lf 7047258181)) (lf 3293455)) (node (node (lf 57727112241189) (lf 9297978747454954586128) (lf 57727112241189) (lf 57727112241189)) (node (lf 13490512009) (lf 7379562422871689527354) (lf 13490512009) (lf 13490512009)) (node (lf 16040960235) (lf 882795697656070180) (lf 16040960235) (lf 16040960235)) (lf 3195205))) (node (node (node (lf 900799099506311300) (lf 878304191582781456) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 35737416572945) (lf 8855337962174994251806) (lf 35737416572945) (lf 35737416572945)) (node (lf 9003002018649834406084) (lf 122606285062156) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8389599349) (lf 97867943788586) (lf 8389599349) (lf 8389599349))) (node (node (lf 97316510998665) (lf 837769590141796387) (lf 97316510998665) (lf 97316510998665)) (node (lf 16644489384) (lf 136350985551916) (lf 16644489384) (lf 16644489384)) (node (lf 2056347) (lf 8560081958509419560968) (lf 2056347) (lf 2056347)) (lf 2072701)) (node (node (lf 105014166282395) (lf 1135039060579942512) (lf 105014166282395) (lf 105014166282395)) (node (lf 21475369022) (lf 131955220676686) (lf 21475369022) (lf 21475369022)) (node (lf 15369543845) (lf 1062952875682791438) (lf 15369543845) (lf 15369543845)) (lf 3473693)) (node (node (lf 15637749927) (lf 8855446040869469945872) (lf 15637749927) (lf 15637749927)) (node (lf 1663117) (lf 8265096210403906191418) (lf 1663117) (lf 1663117)) (node (lf 139104396091627) (lf 103365905481776) (lf 139104396091627) (lf 139104396091627)) (lf 3424597)))) (node (node (node (node (lf 1597579) (lf 3309923) (lf 1597579) (lf 1597579)) (node (lf 8633913990596238000266) (lf 94568603549726) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12322920488879339913230) (lf 9150512907644345892928) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 13503584177088541573222) (lf 15570567272) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 1155085) (lf 1080971123556745246) (lf 1155085) (lf 1155085)) (node (lf 864788446778294416) (lf 94569274638376) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1728711) (lf 104464342736958) (lf 1728711) (lf 1728711)) (node (lf 8121147447) (lf 855787295239290930) (lf 8121147447) (lf 8121147447))) (node (node (lf 116558232961156) (lf 1008908582051905594) (lf 116558232961156) (lf 116558232961156)) (node (lf 9224227824150620029098) (lf 8265096202707324796972) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1827023) (lf 1044923083876270092) (lf 1827023) (lf 1827023)) (lf 14093884496544365527102)) (node (node (lf 352291) (lf 7822176171160722800656) (lf 352291) (lf 352291)) (node (lf 11953940559313576148996) (lf 7379535399074901999670) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 62129454227529) (lf 792727002838073386) (lf 62129454227529) (lf 62129454227529)) (lf 3195179))) (node (node (node (lf 13221601413) (lf 3482023) (lf 13221601413) (lf 13221601413)) (node (lf 130304007577771) (lf 136350046027806) (lf 130304007577771) (lf 130304007577771)) (node (lf 16175079631) (lf 9371873840927309676616) (lf 16175079631) (lf 16175079631)) (node (lf 62129856913457) (lf 8560081973902582349860) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 87420906365067) (lf 1008913530458210348) (lf 87420906365067) (lf 87420906365067)) (node (lf 20669939748) (lf 7600896320263237877800) (lf 20669939748) (lf 20669939748)) (node (lf 729161) (lf 1540191) (lf 729161) (lf 729161)) (node (lf 13872496543863466164312) (lf 130854635290686) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 18791202838) (lf 1080969471201927232) (lf 18791202838) (lf 18791202838)) (node (lf 69823350956091) (lf 123157516910646) (lf 69823350956091) (lf 69823350956091)) (node (lf 1876131) (lf 7010555458514021908492) (lf 1876131) (lf 1876131)) (lf 3350935)) (node (node (lf 10846928731713944436742) (lf 109960827043856) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 8486430125394151096454) (lf 9298059833138968330294) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136905372803273) (lf 1098982772616101950) (lf 136905372803273) (lf 136905372803273)) (lf 3391803))) (node (node (node (lf 11208417415) (lf 3539325) (lf 11208417415) (lf 11208417415)) (node (lf 8707709976289488486564) (lf 7822257243650597011486) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1745107) (lf 9372026969911710318676) (lf 1745107) (lf 1745107)) (node (lf 16577896691) (lf 846774597621006374) (lf 16577896691) (lf 16577896691))) (node (node (lf 1225005488064806920) (lf 15033720928) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 12819292311) (lf 9150593959243499175976) (lf 12819292311) (lf 12819292311)) (node (lf 1007691) (lf 738678308946083848) (lf 1007691) (lf 1007691)) (lf 8523833459)) (node (node (lf 19059130380) (lf 1117009268907638868) (lf 19059130380) (lf 19059130380)) (node (lf 105015911309471) (lf 123158187999296) (lf 105015911309471) (lf 105015911309471)) (node (lf 7315693605) (lf 738678309348737038) (lf 7315693605) (lf 7315693605)) (lf 3457297)) (node (node (lf 26940786647049) (lf 9150422809263519252496) (lf 26940786647049) (lf 26940786647049)) (node (lf 15638143177) (lf 9150449853951027707962) (lf 15638143177) (lf 15638143177)) (node (lf 16846282987) (lf 792724804620124198) (lf 16846282987) (lf 16846282987)) (lf 3375433))) (node (node (node (lf 900812294115631236) (lf 1080953530431176720) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 11215908654132547092496) (lf 9150512888952648220702) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 9003002017000365523092) (lf 950367282910494732) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8389566549) (lf 104465013653546) (lf 8389566549) (lf 8389566549))) (node (node (lf 11879456909) (lf 878307492667850806) (lf 11879456909) (lf 11879456909)) (node (lf 11585104751532957909018) (lf 7379517379178834346028) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 8389402717) (lf 12617580552) (lf 8389402717) (lf 8389402717)) (lf 1711436586065690716)) (node (node (lf 8191075032088930599054) (lf 1144050657881211000) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12953575613) (lf 123159530176596) (lf 12953575613) (lf 12953575613)) (node (lf 7047274535) (lf 90170692108324) (lf 7047274535) (lf 7047274535)) (lf 3408159)) (node (node (lf 128104984289445) (lf 9298239956233342550032) (lf 128104984289445) (lf 128104984289445)) (node (lf 1941701) (lf 9150593969139103825978) (lf 1941701) (lf 1941701)) (node (lf 139104396091621) (lf 1098975076840013872) (lf 139104396091621) (lf 139104396091621)) (lf 3424599))))))
set_option maxRecDepth 524288 in
private def p28906 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x204c7fc816e9ee3117c7b850358a4e049c40b816f0f0f1f543c347bb90961eea819c5010976149c09f9031901e40be4258768a05b19fc7e346a98d5a1aa42a84ee99dd23f727d0cfa102dd40ae42c88570dfd40a636c8fd6a04f1ba43885025892a1d9443187fca0471f2c3e88863102a1df4409816f09aa14aa7ebc3431fae3f7a7cecf9d10c10dd63e58374a0171464280900aa0430af46ed501f8a420d740c084f70e55407625d851502a23ff40b7501b8dda1bac2a8501988c61bac3344feb8a2a14a23c2c7851fd60de280bc5210dde0d8c398501588be11ea1d1c3a308ed404e2b28612a023117c23b500f902a204a806c1130569402e25d90099fda14aa803c14f02c5401609f900382c640067d587669fff05240938f9702dd3ff6776813e80ff049c7e8407d80fa002403f4ffb8a1a1c427dac5b71f693d4e2c485651ea53fe6244852a9fe71aac29086830d121b8c7f94fbb88b63eea7fbc6dd0df93fd61568e9e9fe71ca4311c6230c4a15427e1c5191f853fc629183591fdf04d40c04fc38a56202c431877d10c23f0a7e3c4b508b63f1a7f6c37710263fae40a87d09fd3202c7f3c86310c13f9606981609fc71ba47f0c5130c0a1c4a7efc5190d4e0d0c38e4fdd8a321a9c1a6871c9fb70d7c09a8edc9f9b3f343bc4fd98e3a3f5e43088631fab1f2c1bb4fc98d4e0d0c7e44fbd8a3a3ef27e9c85910ad3f4628d833d02a205ba7e7c85b0fee11aa7e6c81510ba1bf23fbc84b0fed3f2e282845b095e11ac77f8ed29f93146436c8f9b0e3a215c42c88649f8f11ac09f8fc58fea21643b34fc382de124c38e4fc18dde1aac7dfc52106ae1caa7dec4cb1f513eee23587f710961dd40b14fb98b121ca27dbc6fd0a5637e66fc88569f6b1aac29085af0aa21bb431187289f67117c34685df0aa13ec634186890aa13ebe40a87849f5b3bdc0b14fab90b21dca7d4c50d0a5d3e9e3618fa5902620544274fa3868218347d0c3771f3f1df47cec8630f953e6e36c86fc9f3305243068f9782c61df47cac8630ee106be01881ae9f27143c1d184789f2313040a14f8f811e3c623c9c0730f26214c3a245998b32165c2554f8d8bc618ba7c5c6ef1edf1adc3954f519ed2198c01185509e9f06942cc8f5085e7069417982e5095616647b742f3834a072417986ad1e9d3e262a5854100ae072a786c1a7063e3c3410e4f87909e1db640a876c9f0b023c05b4f8381ce02da7c0c5dd011e092c10f4835906a1e2a7bfc09909f13df626684aa9e4f16542f18f27039d3dee2ee821a9e4706a47914f798ae61a427bbc5d51ee53dd62c781f31e493c8e0898f229ee702141084f718a1211ea7b7c06103953db604a821c87430e4c1d04f6b87f613e27b4c1a90cc60ae23edc8090fb53d9e79c87889ecb0ff420684f89ec71c1c19b4f6183de07327afc1131ebb00ec08b4f5b847a023c10c45f38ba617ca7acc383054d3d5e3c5883505013d5626284aa9ea719242e44f5180c207327a7c5990955209e42188269e9b175c3094f4b82b60564012474f90aa1d3a3d0c7a10e723c4a399c733000d3d2606a827e9e8f05641904f458f26214c7a1c7a504fd3b2e2f284f88e873cd4143440783463b2a1fcc40707f213e238bc7430edd1c3e38784eb0e2d3d0603084aa9e7f16242e44f3d906a20ba79dc1a3007a095c0da47358ba6067c39a4f2580b6072a41ac8550f4d1cd604185f1105a1cd4792473f8e7e20d279cc8530f2520860d180450aee06ea3cbc82d0be11ce639c87968bb714d439f8820885b0e6402e842d0b260efa2ecc5d90bb613e279bc2811e6b1e4c42987a4842b006c10a82ba9e671e543cfc8550f3d3ca60f381a31e6606e429b85391e513cce004800b0396150410e4f318bba0872797caeb05322a7a796c79d0e993cae1cb80450aee0eb23cec8530f393ca60e58f27802608723a9c8090ea51f6642187d89e4b1e741084f238cc60aea790c1a3008a15dc0dc4f1f90621e36421878c9e3b179c04d821e9e37044c331830b0575207639c881d0a693c662f1821c9e2f17c478ac79d10a620b2789c19f009a070a788c8630ef903362b7870c8197032c00980cc9e1f012c2bf81c29e1b026c27c4a77812a177411045cd8b9a283c53c85a514ed05061e7849102811f8e41f87e28b9b173450c85a3142d17362d385a91525172e2e685370b953c2e28e845f098612aa676c1db03a633b2784c51d099614ba1eec08f047a02da1eac3dd07aa12aa783c5e30c613c162ef862c9e071bcc37885509e03055401245e1876e0ee40e745df8bc2177c27c4eff901a3bf642c87f4813b055404e4efb82c23be63fb884b0ee93bde3b98df990b220326ebcdd703f637e23f7cd1303f634623a0c7410fdd1236249848d0e393bd6377872c9de71ba438a4ef18dde199c15d46358bc60882319c6350a8218ca777c1431ddb1df443187649dd71c74774c785102a21aa773c4ab0d721542772c14f05fd3b8e2f384f8863f0c4404c821e863b0c7c27b831c9dc304bc0a981869dbf159c2e24ed58bf2182c2a8460d8a36052476a45fb8bf618342a84edd82ae060276dc2ad05a13b6615682c09daf13043614ed586823b3a769c515095e13f42954ed18302054c08b4ecf825a05ba293c4bb0a4d0246046809109f13b362a585391d9701040de4ec982260ae2763c19b035d) (ReplayFast.packedGroup 6 0x20243ab474990121d2229ac8530a691cce42987329007214c41b47c590a61f123aac8530ea914d640c85349003207c29a47ff903614d2272c80509c91f9e40384e4892b200424a47638ffe125239ec80309290fae3f383ea821b1d8c08640078e7a001a39bc737000d449634e90858dc2054484241c58afe06740e245298a2a14a2891c12d02df146c0b7512189763faa16cc663022a0b6415c43a3898a143c1d147218a321c8288fc69f1dad11de28884769f7314847dc500d835240327d4c5211f513dde0cf8f769edb069c7b64f25834a3c927c7c1a71f1d29de0d38a768bc306942f0511d8b2a3c1a77ac5211de93bc60d48ef08c6b069c31a41bd834606f20ddc1a303750eb61cb83ac8cd3118c334431f834e0c7a0dbc1a3036d06e60d181b8836b068c0da41cd834a07320e7c1a5039d08660d382188a5f147429741cb834a072a0e4c1a50391071e0d281c688ff117c23f447988be11e223ec45f08f90efe1cc83be8443069c110421b834e086a10fc1a7043d08760d3821c885f147c21747318a421cc2394c5210e511cb6290872c857706a415d42b983520ae215ac1a905690ade0d482b69d9306a476441858a4606120bfc52302fd3b762918edc8303148c0c041838a46060a395c5210e551cbe290872ea0f70d7c83d511b8dc64242831c35b20c5406635890189f03069c7c04f75834a3dd278ec1a71e393ca611c8f289dc3148c77041878a46061a88cc3b7095540c60b684e10835149e09584bb0a2a050c8188526a03b049c80e5117899a16fc36a5115a0ae1b0a889c03300e9040e081807c89cf0d9427350fb89fe1b6434e90fa88ef117c34784769f731ad47dc51118d1e1a1c311510f8dc63dba2fbc5f720a9204e33f8812a12b145484a510d8a0e401a882c67f2209442e0a48ee89027116c2838812a1d31fe442e4fcf8ad61722409cfcf0df91da628a85271026203c40a884b109e1da48744ff98a2a3fe2884d05d0d89441e05f80c100494186260850720c143a626080710b5243a2882c5071f7543ee25c90faa2071b747db5101a00604ea87fc1431f0e1b1a87ec69d0db2141c33b90fb9fa21bf287cc44d0321433e28d90cea1ef14148035039834640e21ebc3d700f93be637386e50aa11f8642587e088d3116c8038ef908d143d6818813aa1e71da442587cf06ed1dbe3b783cd0faa1f923bdc7d50ef543c603890ef8a0a43b609d9001200d43ae28085150a5620343b9c8590ee6401a874d0c302854026370833f2012121c7ec4f9d8a321b847ce50e78a3a3ea2872c5011fd540262808515067e4022871cfa50d8d43863ba902f0275437e370851906921a9c38e50dd8a021b840a7834b1f873f0c24490db890e3baa86cc6e10692411286bc69f0d8d3dbe29183651edd43560588024a1a7116c23450d1a14a0df2867c12702dd43360938505219719e47e350c98a3a14bc863c457032143162828fc68f0b146c3c250c389261b1a860cfab0f9942fe2eb905488f7131c23d50bd8976140485dc149200b049c80250b98a02052428d83450efa0dda39dc00710121cea81ac5010292146c81a50b7863a056c78cc1a71e3142d6093813ea1671a3c2a850b180da050a767c51b069a3b3a82fc52120bd42be3f1876a8ff320543fc47618faa1d82798c13b205e1d723f4c8630fd105160d38f3082770514244813aa15b1b5480c8fb4a157138c2698162a1530d7c83d8fdb214f03c40cc50a5827e428e81787ce88f7117c23d50a188b612cc33c850508d50e8e22f83a29f27117c7c9509f87620f3a84ec7d306f920f641f883ca137144c84cc6050e1916be35685af0da9425e25586d50b7e0efa84ac12b2065424e289870c88ef0e9423b50918a421aac395508f828e058a23dc68b08f5423625a813ea0d7204c40a87d106f93e8628d8fa09fa31b0c42bd06b10ad3e7e19e812706ee3e7c7e8508b8a0e4012844d001027d421e370908586963bae28c8eeaa10719dc837c4c120dd4206260850708b619d4235907fa0ba1b0a7ecc5191fb141f636c9078a0f7148c09a8157030d41e633b8fb6a0ef168c1e750758cd61c3a839c3ed09f141c634385509f4f12e476986791f4d3fa628a84ff0db23fa235fc5030d7d41be09f8f870d8541b628286791f753e2e1a9851d1f1541ae42c88468d7f1b6434e845b096619d435f50698a0a049c7e350678dba419633b86fc9dd73bac0b750638d6e4136290904ca0c3116c33a846a9fb7148c7ed505f86c23e2a7f7c507098219d47dd4f9d8d3a0cfc7ec47858f0a05ba3fac42701951bee7ce837889cf13b42738fee8d7f11ac3fa87f910b22054423886510ba1afc38d863b0df5417677e88469f6f145425c84ff1f6d416e16887bf85fe1ee63dc88590f7d1ede43187b6a0b3211c36150579fce21123fec8630ffa125282ac6b10d6a1542829c4e31fb91f4e3ea87d2a0a321a43f6c83f0fd9413e33a8fc6a09b1b8c3954ee98a360d34774504b8cee1b0a824c69f1db514ae25c85010a553fa638e8fe90a55411e19d8376a08b0ab477250438a460d8c76e5041897a168c363503f8b1e1722813c32b204d40f6037813ca07717dc373870ca07315ac0db4f9582c621867ca8860a06f148c81b4ee98db23ba47674529896e14a281bc3551db911ee288847a9ff31404293477d8f961f4443188150efa)) (q (ReplayFast.packedGroup 6 0x2c54219806f20b22c6a58ecfc1136e28c458cc445163210cc0378b1d20b30ec48c243eb87d62bc27cbc73b240122e6050839f0fba001a1f5cb1f15d63e5c1f5905920c622e40c491d0a3f700f405b51d185d22a7c8fd8b23164e16948e89109a14219e488451fb9da6214c4078493205e04ec0368fa7136522e6575905907d6418c7cb85158a2a28a45918b270c2f049c8ed45159da6214c40681271dfa428451643eb9f2e416458f91fb15d62bcc0c48ed3101e40bc90d92192426485c282880d1dfa434c1c9846b0cd63eac4058515027e04ec091849302560494094806b11720fac57e86e902ae0d5419181871eda177438743eb9fce141422d814f0dc20584272871b0142186430b83eaa437464c4d552199da614144068efd08d619ac90c5217901e40bc4068fab0a0a0cac90b52198dc60e242898710a3f72bac0c980d123f62c0c59191c722af1a7c8ab51fb81a247ec5755217a00e464c57e5213a3262c2286fc5650e1d3e5e82c8aeb05d614147cb9213160604ac86f92158cd63f1a86fcb0324222c9c282920716163e560a78f9521bd484e84a8ae6a4230d7488d52078a26409a7cbc5050326481c5148b0302923e5c8ce8ecf16163f04593520781a247ea82ccb1f240e416457851fd8bb601940035059a3fa2c9482c8b22a41f1dec8868b0aa3fb3b4c4068efd23fa4284597520d964a44b4591520795e24824903520b8db2204a904c2eb15d5481e58f920315e548160a79104a40747fc84a8b06a403185c40051ff9ff220348fecefd22fd47ee8e38852a3f314140a48fad1ff147de8868ef79dee3fe28fac347109147ce8b5841ea3e31f9c88f51ef811e08728f6d0531015444e02b9112a3d70e6c27c51e98cd6409a8f3c3852235479633f8ff6a3c7467457451e18b12406a86bc06f0b46435a8efc13d00de2c5a8eec5e7013608728edc69d22ad476601e81bca3af1a7436151d58a7208728e9c56d0d29474634e86a716460bac58151cf80da2a7a8e6c6ef0641472e3768630a33702ec8cd841ca39302ec0b6518d82a246328e3c12b024e26ac0c48a20963f12d425d8b1e8c571f743c8452780da13fc29346298c5618a42a851c582923b3a8e1c14902dd47061df84aa8e7b1cf442751bf8ec6219a8cfd19f02d946f62a18690a3770ce476e51b9a01e3faa8dbc08b016d46d63778730a3672034898cfab1fa644c28d8c14902c546be80791208bef17fc2fb51ad807e15cc1d651ab80b6073a3cbc5350f2d17462e884e4a3531b8c8d2c6ab0e51129e29184a7093e46928d3c2b30cd14696398817709f10fae1f58006a34716f42a851a18fda20428cfc491083546761a381512245466e270816ca3330ce43955197873a19ac8085195894e10ba8c9c12b211946461b28180a31f1624318507fa0fe11aa8a4c06f229146361a590cea31719ac23551898a3204ac353873d10d61c6a8c3c41920a21c6a8c2c127017604f48a5d02f2295460e25481809f773eec23551818fc20f328bfc5030cfe11aa8bec4f3081d45ee04f840ea2f31cec3d5517780a601da8bac6d922c31a748b04855824e02ec42a517386c645b28b8c07722df005408b516d8dde1caa8b5c7ed0f0545a677c84f8a2cf1b6438d5165827e458e24986c2a2c3186438d515f8b3a0f928aec03b016d456e8508fc50275456626f871aa0a73c447f390531d9d455e33c906ea1fb130487e51558b9e15542d685f1101220928a9c69d0e35435e8a08f8721ad45460ab8186a29f006c08b514d812a3c628a5c7810fd621528a4c5a30281451e24883cca28b1a7438e51439df21c428a0c12b028544fe1d8841aa27b0fbc27c484190821fca77dc5071df6418289dc127029205b289cc5011fd6052489bc80b10833c440b647418832190c3a08840a0ef0ec483b5135825e0092899c6d90e3944c685586fca25f216c37e46998762107a349c6990a761a4a896c4b520b319d4281846b1f8e3bf42499058906b3b1c41a8288a257138420d51299fd63bfc23551278b2a073a888c5df0c61430e39d8800a0671adc3955031a05e1f9c26090c32119408e2838ff69fff13048308fbb9f8a04f27d9c0451ef715dc0de4f738dc61ca27b0d1110e513d467d588389e4f1fa420c47378e6e029a787c3f509f11cde39b87509da301ec01cc035007211e2676c13700b3016425548638752404242cc6851f65215628b903090a71454819484b8a2a408a424c51b1ffd210e2828fba8efb14543be483f8a463b4241cc50702c520de0d48f508e6b08bc39a41af8ac606ba417c5071f3514ae28a852a9057069c7bd481f833a3dca40dc1a51ec120660d38f26902b07646764215803a08523eac1dd1e1d05c628d8170837f06740df41c3833a070a0e0c19d038108460cf82108427067c109439f87260e7a20dc517083511ae22d846a8e3b146438e41758a3605d20b6c51b02d905ce28d81728e3f146438f471b8a321c6a391c5190e45108628b8420883f145c20f44198a2e106220ec51708391ed63ea87b48e7b205439e4779902a1de239bc8430e6d1ffe42a87fe8faf21543eb478b90aa1e2a404c855105d1d7e41f875e8ec7212c3b147e7909621223d8c84b0f611f2642c87e68f5f21643d744e590c61392086c86302191ef643187bc87d71f241f548078f9220e2402c7c910551f763e487dc8eaf) (ReplayFast.packedGroup 6 0x1bbc7df5219900a1e4288fc18906aa0e3a7d2d11f1f4a3fe290bc2331c693d9e7b381c2a42b151c34a4fe98d4e3fa2909c153025e0602907c67f1f9544a627e9128a41b0ab4532520b8c560e7a902c3550305480e09790368e031b0c42b8700a403144c8ffc6110e2522e605188b8a3eb19e43fc90a0a3e716b403991e38e9220a28efd1cf23b7046c8eac3891b21474e4068ff8a3a31404844d089200d473e08d8dbca38f3eac0b451c5a1423bf442387fb0e2e19e48c6c4c122c92c7e26086790a0a2c7a8c5c66b20dd46163038712a30712cc836515789e61cb28a0c15905712c560958b14a26b413437186b10e22474c3895049826644d23dfc2ad068e1efc82451238d26372288ad1150a5e407e24d849d203d1cf639e86c696132c24160511589da13ac1ae918321eb0d7439550df8236364286cc5a31c3d432e282812b1f8d421e0a490cea0b313040379140a09304b48244175a3e605d2824c3472091415e27f89b6a05b140c7e34ffd825a3ff48914b2f87622cba067c0cf088203127f2c4b524091fe63fc8ed8936f19dc4db4fa78c0e099a776ceed1fca3e9c7364fe5844a08c46994fa7845634f2776ce3b1dda38ca7cac225046639e277fc22d1d193bb61138d289a6f08941188d369d9f043c09c4e118082341e2ba81bc98af002c00d811c9667049c7fe90ce9663415c3634b2f80de46122c6c58d0b1612aa596c4c10976315a595c56721bd067e0cf8225035d2ca675d8ea5057a392a589cb131c212c962b8825b03792c8e095813e96431b6488a871c963f1a7483f4b1d8d3a1a7c5e94b1b89821f9c81786c7092604fa58cc00b04392c5e374871316220c9258ac12714a51dfe281877e9627380c15e8dd29623092c0a24b0f811e4752586c4d509a63baa585c28b04cd2c263da88508ff31fe43d94b07899214ba514c3c91c3526de7e890668f7304ac15683490d4e43643dc82d08f3f1e7c3d349b59a0e334406c8d60936314048d8484b868204b442583768243048457843eb8e7e17c2090caeb02420fac22589b0936740bc84649b1896a06340c789b11456049c4d5866b135e2cac2869027161a26cc8c68781205e04f40378445162526ce0c68a2b135e2cac5969063136526be0a488c3896a4412300c7790f8504863008b1f15d626d44db812111851456036813a824314541758b230242062458389ae824314541758b23219a28a208dc121001a046a28ac51503120ba454f89a900da43d4769451585d61c6428a4b0188d61fec3da82c091872bac4618b03025614141c48fc70cd6181438748c395d6230c429849302563e9c5824affa39e04ea461c50505de2a7c46191c700da2306460813a936f0fac57a49b58c022c7c57589b515fe418c5988b01031226dc583c2e9153e01b48ad4b01964e47e45184aff8a0a2bfc5818b230256432a57fc8c302562b9a461c505118526d6575860115fe0bac4da4affa3ce2c9a4dacaeb163e1804282838522362c2409588c3a11a2306817880f1fd518063008af9163e482a420c73b0f1e3b1a3bfc12b2059180658f850507d62bac3bf82eb108226d459288c111862ccc35b905f06b61cac3978b1109d613cc3758623029e3fac282880d1f563bf40b090d3013e0e74300840e936b47fc5918b2720c2417c90787fa8eff2c7c57589b5241a47fc597877f160d21064208b28936b480c5928b27240a3f0458548018c3a2002420cb2110822caa3bfc12b0efd21067698eff20c11dfe896885316490fae1f58af08c8b21743bc88388c2f002c03b43eb95d60fac32289b5031e06343bf88410c2e287a517c6191ab1210657f84b50a1a049c4d489ab0cd6409c1758b0f088a463458a88410f0126d63bf9063031a063c4db8a3113562c6433c8b308c8b2bac1f5877f031a063c3228519136a28bc35f8aff85d628b24dac12723b6052425a877f05d6441459749ab824e052425a85051f7611ac3f987fb1e221dec7f2816c8c8b12d45758645145e28c47c5920514452106817903c8c8b2bac0938149096a14144d589b510822ccc35b835b0e5e18542228b1700de168c09e87650ece1dac7888fab107a05b40b080d50c8928862728770936b3fbc4da49ab824e12d45758b1b05d62cbc587908922191dfe580818d031e26cc3bf8a210a1a14144d58f95144526ae0959215204d1dfe25a850d0a0a0524093877f1dda2bfa3bfc9ab0d4e3b3c843877f135a3bf48c59026936712d42868505031a26cc5108a3123ce28b434f905920fe053c3359027144526ce0c7812713662c740a484b515fe41662828efba006464a58ed157135526ce09384b50a1a14144d98b19160a111458a806f1f7604f43358765204e3c448ce8b0e963312d48f38b189367063c4d991e7136d2c060c6818f16022c7477d90589ddb464c77691c4a0b344b45174efb95f2210609381491df641847ff80d310812c7689689b4960306340c78b1d096a116c5808a2f14421b642228a250866289c30c83b123112c0625a814923a2049c57f8ee9238a1e04222902f23bd2bfe2228aff086601bc82c8b00a3a326d477489aa963b12d4282818d031e2c6c58e8a2d160a47d45874b1d831a063c58e838d07120bbc54f91d104f63a3a8e8c4b522fe26d258ec7f30ff63c443bd8b1d221a28bc8ce8b06963b288c8f18afc96372c744d98a2d088a))) (q (q (ReplayFast.packedGroup 6 0x43fe09390fea53b18645bd529b8b2a072294cc05b038d4a5e51b8b5b017626f294ac5cf0be14a4e1a2834d166d4a46290852325222d5c1a28a34a5231484291833d067e290a947c05703954a3602b81c6a517015c944c58f03954a1e1a28343067e2912942c5210a462d2451b834b16cd4a0e0259270a50307c493fc0570b2a072a93ec085042149ee2ea8210a4f318fc93bc57d0b5949d60269270a4e701340e152718b06070a937c5fd0aa149b6026857f038549a62f19268a4d7025431a52698b2a18da933c8050f3549960429135a26a09fa931c5951e49497e266807aa49f00a476351c78bba08fc7b651a18abe00b478fcf1f0be145a60419168805b00b476351698baa0a0c89ac79f042142fe026857f1e6b0a0c79a81c2a16f14c429985f0a04301cc7f0c7dd0e953a8604182109ceb131c288868b202138e628991689c6315942b686d49a8712dc8724cef826a0d640c4818490d31864434871b090e123c7f591a1083121a6434886b0fda403c20c84851fd52c0e69e8e3b046e3a32493c21b0442023c13340cd9d5a033245ac22104b920de2198630819b22d46a1904d0dc62c0c38885490a7a1ad48318837019a2c0c75248b5819a2c0c37181a90346069c7188927116a144c2058712924f249c581904d0d6a446c145829324b233ba493c1a71606068c71c48b5924e22d2721c3c10b8938e6308825e9c630084007904d0936477c715c511022e11e2677cb03019a06a40d188a91c8633bc0d281a903ae397a677c1a91d4133ae2b785730e1d33a667581e103b607946744ceb99d6078c0eb8cee9a8f351c7474ceba4be33aa6a3ce4b0462353a6a1d1df0a2242fa305c5130c161c4a69dc03500f5249e7218e750456350a47cc1071c2522f645e88f91a6608b469448f9845e493a45ecd4d1c9208ac73c48bb8ae206e240dc2fd1cf503367568b030dc61cb488d91350e26175c06681a71a764132066cb03209a1b8c39687130bae446c89a8d3b05562c0c18e86e30e260334831861111760ab445e40cd85562c0c82686b50942126c371872d2236148411190b71d5a44d438980cd0bae408471888f91036249c32684370c61249e1c78eed031202440ae8f6490374134371872d1606206c1118ead055642dc71c8d471cf623e6371872d16061c4c2eb81a7043e007c85f481b8556088c85b8ead20c6249c85f88f90dc61cb48268b030e26408471c81a71dda005c35a881b1a9e08ac73d49278556088c85b8ead0dc62c0c396904d0e26446c2eb8fe1124e1c448e386b50c6210c476f89170b463ad240dce4710360b1c7154927924e24ac85f525b8aea06da92ccb2b0b8d3ab628891de9a8f088c17e8d47045e08ac75690211c8d493e11b8e32a38f446c8318b430556088c85b9258a35700f40da50bf9606413424d86e30e5a446c89a8713019a42fa85bcb030dc61cb485b83209c732c0c82684a109361b8c88d85210a2638e489a50218bae15c48d581bc9a77126c3718511019a34ea581c38916050336288868f019a404275ecfab02bd34ee69d801f249d39fe0a788429cd723e447d86229b930af46e44e4f9c8234b411a8e5496070e1c8108b0324b639ac826849b21ce0cac19784a10dc61cb4831852123be144473f91c71d7a2e942608e4ea38f3c742f1831f09f13af66a882fd1ce63a1e71b82bd04663a1c3838e829cff144424d81a3248606f429c853d1a75393e47c88fb1a76364429c8407238d354673f8e93044a08a41138e4f1d7a2c946a852618bc6086a810d0211cd60ab4826849b21ce0cac5a74d3b8a221b8c82a868f1a761c32810d0212236418c17b51c78a0238047f58ddb101a08c48e350218a02496c25c8e6b209a1a6c70c8feb058e203c6f187e703d240843614b0386560cbc5818ae8a4bf07747144b03865e418c826849b21ce39ac156925d1605438e25c85a521c63faa92ec5011def3bdc803525ba0c6446c1958e6b1686496688d82ad16a5495e0fe81b4a41b4834529525597fe0ab45e752538256474625d91d0a49f126c8d58e3120aa00649274e3981223d8405b4d3b8936488c808856f1c61349e71c8d27044a34ea735c32b20c648ac7034e398456089c71c4e318042008c82a4d319a6239ac1188e30a4a315c40db51ab801e004482a41698b2a46aa0afc15f09aa05a2927c117004a0e5c23c45ff8a2217fc347870ca49b1cb439786b52035492e1ae8f00a49306940d1820ca48f010423f524586fe384a921c041008a11e2920c5450a9218c291fc53f001e153c08b8691202948f629c8630a3db073c35a85950e612c3658691ed1fd517de38985f70e2148ee817923289b3136420c523989fe3faa857c7830fda1e0428d923887a313042d1806f028642bc1e8523981760ec43b1923789b2106a91ac4c30a1214ba86bc4c121ad48ce260813ea463137c20c52278986142491286631d92489a917c56d0d21488e8089223202948b61c4852ea4570adc33386650e5548a60ab8192a44f1a442b98478a44b405480881132447010c08b522189d613b4191521f8b32073a639c51702561a7c26083b100de416463990249f2711642628f929ec300ec01f84789d8b168c7624f01a4263c022fbc6e30bee3d8224ac7ed0929441e2b2820c9e03441c9098185030604cc780521da0aa1cba592c03d1649486e04580c89f7f) (ReplayFast.packedGroup 6 0x4cd485e8b5ea5a34b44395539989fa19e48b25391845a379a8dccddb03a6378a867cfd91fbb4e441bb4f91824e3e8276fcfb9268e3b7c3864807846e37f2364c8070f351b1e8dc87d08a3701040da44db824e12f428d869d1fba0d1477588450eca433c26d86c71f221b243c05397835206941735395821202e420d539386ee1a747ec93918f9a3eac855477d8efa0dda9c7c34116694b561a292d4a66b113499a533b9f52126c8265335a66a4e0c260933b271b0524599533ba676417c99f5335a7064cd49c5c127271305247d053878d0e469a9c2c1d925054e0e25c90e50972203c81790b4a70306a40d3831ca6ff1b8c84d537d89d61caa9bdc56f0ada40423f8c7f10f0e05b29bcd00121691cf6260869f0e7916a62d185a9159d4dde2a08612863f177418f53758a96184a777c1271dde05b2881c67522054dce2d18bbca6974d2c4e5537189a205929b7cb7b0176272a9b6cfa3167d4dae13e8378a6d3428c1be536784e60df29b2c2011e753d2e7a584f8a6c70ea47165181a302203a9b0c37126b9427684e8850a2c712248b14f71879609f47b8535f884612aa7bcc4791ef240529aec3331c254d6e7008ce703be376a9acc27d13714d5e0a4812726ab130484543cb8b4612f43f383cb091e41029a9c2690cb909e613c837ca6a31a74871484b8972212a55ecabd0b4a2f9a6b8cd4119f6034c6b851198d7244629a7c27d171146d613b8aac86c31adc1b091b4a69b19ac360519784fa0df27b8c7cf06f91d8e2618f708d930f143b143cb8fce1f84364919707954d2e13e8b9286f71f3c1bd4f878cd638b20a1c4c100de168c0a18f870d814d261128e4aa68f15942e25345868a0d045e947938faa012c3c95343971209cc5795341971209e4556533f868a2e3a99ec6b50e614cee1a08b3ea6731cec3cc51858dc646125edd33917b60d146015339867a0d2c6175337884e042299acb5f26670cf45a742618c0615d413051bd8a6e46f2998c53d0a9a1a42997c59903991aee2a2854d0d76356a37ac54d0a920e6c37a532d8a7a15142e2532b8b1a1712678c545073215241cd8cf0a0ff12cc83f53298116014c06253278c961ca2992c041037516e603685b8a6470f8c2e5532180824bfa98fc1130575071e0e381c900be166258bc6e9162d4c7604d822087730ee47aa531b8bba087a98cc34d167d4c5e5e882e915c14c5698a834b068e2f4a98acc03069a2e92973c35725ce14ba989c57103754c46093906ea61f14e42a38690a61b02ec20d530b824e4c2634e906ea0670d6c8195307824e4722982c6b70e5d126624c84f8a607198c97153018cee459297fc571037904fe1a6813ea5fb06ac12f52fb8aea06ea97ccb8f06962d3a8f8d1f110b54bde1c28e12a5eb1b8c38952f38d3a42121dac51f076a3d52978c3571de94bbe5df806f13ad4bb65cf806f139d37e66fc8ff6a5d706b472552e9844a376a8b2c4b91fd6203c3f3902f22c94b9e24d916ca5c715d434852158a7248524fbc06f13ed215e42b86c0a10b049c84252d586820cf45d55287a50e4b545344ffd84f209cc54f4fd5868a3f547eecf111fce4b8a09fc12b027e3ff43b284e31fce3f723c2c151067a1e12972c6b907763c2a971c345228a138c86751e78df6479a87fc4c10d8d16e626090fe8b6316c42dc901a9d2b19dc33c8c249d03087c29c81bc9ab70e6423084aa815302a405780249a8b356c15e8d449ce339c411a82271d0139c674a822f1ce14b8692881b70aea1c3296fccfd03ca3aaa96ac33d25a94b76029803300f11b0636084870d91223e446888f00494b6e45188a500494b6634e86e10c32461a96bc6b70d620ae296ac33b067e295a8d0c237234142fe0ed90bea05b19fc81647bf82a21efa750c2271d413bfe01a807488bb089477f410d88ba0432969c6d91fbd495e02a8ecea32300dc92b517f812a08627adc135232106be25a917e8337066c0d74f1b834e3d6a333c1a91e35199633285470a8618c433387308d7f146435f52bf89864afa88ac18d222911de2628476a3cf1b8419f9144884b3c2c212842d0b261144318504f8a0e413a7e1d1e71f7920f630c92310e3d204636c83451f85191e2948811107a191a968c6b50d62406c311872c9eab117c7aa52cf87621062214cf0b0b2610a431852cda20a138c40952cb82ae148c374851309f14b2625d84b512b54b1e33c867712c138b62618509202133de265850b0a5d1bd637a84f899e318bc2174ce991ce186447a481599d233dc40a8e2d03be33c238ec34b0e3a05be249816e862f0c5c27c52c58dd21c4a961c2ef0375396637484f89c7f0e5c1cd85130c0a103a67bcce919ee38fc0ea8e58a583131c23c4f998a0a3e6295fc50908f1468e2da91a2908712d442152bd95de02ec4d452bb8c32307a478c8f111e6154295ac2190436002c95a52b98352069c1924b11811e2c4279ac04d1e691f560ce87d4a56f015c03a4b17864a023c58b48bb807a22ea95ac5390371326e64d8c98a567023c10c4c9b993a089464d52b18ad64abe01e81b8994732646518233193932be657822b19114ab62c781c8a55707841188a9ea553163c16e81c8a54f08dc66152a5996a32241138caea53f07e494f52a38e921e3a8b4c22722d14a861f180788e6b157439a529f8b1e015c0e652918ba60842942d2912509)) (q (ReplayFast.packedGroup 6 0x2bb65768dce95df14dc9bb4aed9bca08ac68c4ae79d2a30dc33f8c228ebb12ac2ef93ac8b730d140a486d91fb2124c7d0459f89662bca2c5c5a50b7112ce226858b15ee26a4259812b15ce1114576806f02761dac3f1848908960bb457a85a7153d12ce22589a90b162bdc259844515da01bc25f8aeb09962bd4152827d08662bbc57d875d01c2028c71d859f0fca1c5c81e459f95e20ec484f83cd0b3e169c1ce83a11c5a4afc3ed8e110f1e066c7204e3b8762145c25f845b0a0a3eec09e866b0eca1dac3fe87e30d36427c2ce86d495f712fc817813c89672bec259818d143e05240c78433135201bc25f92bd1ddd162e2c58afb888a2bb22c5c4b30b160dc4090818d143e14240c78e3b15ce449457d8f8b20c61adc9f68ae89c7712cc0c789a900de063450f814909823bbc95e843f21ae2bd242ac12b16461d943b387fd1f56137426781628b17112c5758af50d7a111457685a3089a26a4152806f04fa3a6467d820b0b9512ce222850b15da12fc2258af5089a14bc4d484cb086601bc57b8aef0b460ec484f87df1e221fa442a8a1f09662bac152827d1c010f5682f919b24c21ca21d6c58b0b1a0f541d684c70b9538ce2e485c70d5e3df222ece331f2a11747364e339c7639241148e32a86b030c67750e98cea408c8749060a86707fc81c5431a38e1c3aa17c357019950b6290835b0d6e12ac278872a82eb0ec405d8174a85714140b15429849a4642179c2f3038d509e2af8237005948160c69204a743141c9d05425806a047a772c6dd1dc9508e3638378a8430cfc1bb541fa27a1542a0ec6a70686433aa0dc0610395506627f84bb0d8e411aa0bceb71c9608b473d54158dd20cb43894529896e0ec4294527585021ea439c92748f431e8440f54138d561cbaa08c40b08fd27ce2c78f24933f267c038806d13e549f62e9927c9e9f127417181cc9c13382417e8de685e70b8c17941cd9e9e073402f84aa9b2f365c6d882bd1b75503e31e92949b8300c46e043df8da60f7c2e552a380564a8c03947a38f361e8ca06c1c3000a084281ec4bf2079502e1ae80cca813014c90d540782a605faa02c37f05e9500e11685f2a80333fc1e48eb2a7ff005400d80c8819705a42ca80cb248218cc3188f6f0a72406a9fec11102b94fee30c93f0a26f052489b9120a5474a8c0cd50578d3e28ec5209057146909ae556826b15e54fe61b1815722da3bd4254914d030d4c4e989826303694fde01b93f58ad606ea984c46508be047a838c663056d17fe28885ff20e21c32904c049004e034c03951098aae4f843ea50a1840e01d2694c09504412c1e85087fb0ef6057a581c05300ee002c06446bf960634a2244c48909220f3a259d115031a2bec259844b15e912ce91a8af109661a7435f8af90a1a2c1c57685a3221144969048af715d6049c87e8af92612409c8928ae8a613049c33593089f9b1b642838fcd10714fb657c89a927da20742198aeea7e72bcc85e8a1e8bcb179410f53bd835a374a65bd3bd196d4fc63f48fe708394fbe7d5910ca7db1dc488653eb8d2e4b0434853e9848206d29f3c081014d4f9602b81eb00f52c0e9f28b03046235329f2c237046634f2694ce491a522c0a9e3c59923813fee3718ffa85a71a9c169519b8bca086a82ec7e91e2241728acc5110dc61c323e4c111022d118e22f84630d2d122e1b893348827122c20987c8a0a31adc398441d883e107424791588fe3466c40593c70fe105c60b981710922124c27084e30842414439153e38dde1ca29f0c7950fae0e7a9efc00d00160c2c120821f0a8e0aea9eec3c9073d0c5618a8634a7b7091497f53d9898e0bd29ebc5110d16409a37dc3430df64b4a835c27d20d644829dbc5dd1ed9415e25c90568b6716ec2d9901aa3371fa4788919a8fe3448487284d10fe1207605d8f110fd24edc19c881d0e5d13569db880b09a9218e3468862a7ab0bac4634863898e218a96ad1df05e94a1e96a9286a63b0cac7f151a78d66469a96ec0e325b9179e2f3931ca12f16bc84b4141897e050291fc021247d204627f8810a7a704ac8454fbb896a3eea8cad1950e5d4f461ff865ca79f123c39153cd8d160e8a2e1c0630b860f9238ec1511fce3c44370871ca79719fc5fc53c9868a18640b753c581762de29dcc5951f194c3609693b8a2d70d145c344d581764f1487284d509a212140b8916b26191fc624487f0a78f135489047f181761fc420e481d8c2a20729e2d121276e202a390c4dd0ff905be7888fe70e3e1c84271816ea3ff098c989825c9a5308d46944ad38dd247fa4cfc99f00de2b4a38ace1126421c529e1c56d0d2d4f061cd8397081d4efe36c86fea77b119423182b8907b1c84247883ca7771aac36a85c105e12c3625d8127069a1a9c58653b98d4e3baa9dbc7e91e2202ec0b981712257124489553b584fa2d428f5c46123d51e160938784a7670cf45a653b187763be29d7c78d00594eb62c98630a757103c1f68458a75338dc72a822f1a593e6e27f8f9aa74f118c34a53a58c221c529d1c12724654e3e19e938ea74317b437f50738a3e41ca8cfc7d71049466e05d881da336124420f47c7903a1f1a2edc66d0bb5037e03780dea3031adc1ad872ea0bb02ec8cf46c18cf2428482e86c08a534604294539f877612aa99ac44d26694e7604f815ea737003c0108116a66b) (ReplayFast.packedGroup 6 0x440118117066611e42758e1302f61caaa56c3970022008ca55c117257d52a626094a7a08e428c59154a58d5e5252a51c6e923d5528625a8812a93f131c3578d5aa93b417c8b99390a3d7148c0ab91eaa9370cac374839700221534011853d0e22045c95f8694a93349041b05497a22a1b8c7bd54958a3a132c6ad53f7840a4fda707ce0f1ba542be0c490aea9271abca48c523026a356a69fc4b1220913be27884ef095534d669a8231045639ba69acd3f044a34d29bcd37902bd523e126925aa91b1444808548b84760a82a44c4cb0da9521e28090e30926214a8d9d1b31ff15216120830b1d01520e10092faa903174c7504ccb81aa332aa3fd2fb0da951f6036806f154d49161c29244a8f72cfc3dc8b8ea8f3186471146658cca0ae2857c1570dd240dc1aa832b03060c8419190af223d21ae435900f1ff151863b3813a86eb09f41a1883d06e93b7e3718edea46312449194ced99da00e403a484f876218649189152909b01bc2d19041109a213c3f1876d28c13b6e0958edaa2f717a48bd483d9fce1fa420ec619107905c61a28619083a02ec0b85477868a377aa3ac3652609452e05d83b1024e452c81e53c7a486341a7a0cf41278d3b8e7718326a8e707e4945547185561ebc1605171806a45c2a35c34b1091518e0959433a1ee50c6800908ca723006401181391ab51fe633f87f9035d4786355941323c21caa216c42d030d216642c86d4a67b148494d81c709e24692933c5931f61442616e929aa18f12ec59150af85b250c282dceff006a45ba7fac50710913ebe7d7919c9f0706140c184a909ee43d27bdc01f004605748f54f13870a0332782d25124b61c3a705c06d22010e9e2629011202a0e9c41f4dfb8a0243b26f8d25b248e06d26f6c1891eb5377e28288489baf0cec7fa4d6180de38ea6afc149024e422a68fc78d033534768639234897b12f485745f78a221b8c2fb4d15890e416a671c6850c4533468ef8385246919262b286490c2520a627c86e31e091fbe6688829045e08a49c882230fde374c70594631bed1fbe6ed8ce31a3a1fbc7904ce3a3b23cec2bb8dd699bf15fc2d692671e253346414822f04524e441118e1319a2376c66f8d1928ea37ea66fc1fb28663cec68f4cd19c2620a411782292722088c66883c919be338c79d81b5006e332a671c1fb19c5337e6e78d1319be0e1c07f946a99a3384c414822f04524e446688d151b9e3cec68c4d1599a2384c4148d61045e088c79d81b5285206dc0048ccb0a6e072c6f58d1499a320a49c88cd10056357c6ef820719bd377e0fd8d5f8452373c671c20119c533464148229272233442bf8ddf03f64e44668857f03de372a668c82904524e446af8cd11bbe07ec6b0d3911bb5357e0e88d5f105208a49c88f131ac2377e6e781e91bbd35860fd8dda9abf15749f04cd19bd620a411782292722088c6688d6103fa344c6af803301ee46da6b0c2231b9e34646b0803728e133461118cdf19c6332c668803d1f0537ae1e4802b221137966f588249b9b01141118f7a90534e446e6882903f637926f5c7d71bb937969c88dcd0446146c6c04ce18a1e491a414d3911b9a17a4111905d1e2a00f40da8223272237342f4905d1e2a00f46f28d071be2156ca398ce11b02101c2b585771bda37ac4148ddd80564cf2414c7db10523772a3ac56b23b137760e881e9040637746f6857f079219042d65473a7223734a37c20128dd51c607191b6a8df088ca36c037036951ae103829e80ab015403a5469802602da892c57f009a449281fc1f3207d3e0e0458f82a72308b46f94e0fa722383aa33c57f2249519610382f89bcf379c1158dd29c133824701546383f63c8268bd4631a2e089468954638462089c6e653719a4638041138df288db101c683869727d611b4921505da0ba08d41178de4a0bb37bc1138dfc9e2b346469082291a2d084e109855f1e2a500a3adc0bb0292029413880dd0eb21d6c82e8fab26e15186244903ca8bf1d4c053545d9e4211f2a2dc4c7202951660c58fdaa47704ac91d545786f604ea0b7c34502dd10763c3886d0f061fb405d8619083918ae315819aa8ab016c06451fd80d647f2923c045248d514e282833d1091036e03780daa8a3412425550ad8d5642b2a27c019003e0322590c6750d3a2c829f6c51327d91c36288845f0d1639d41fc870ca89b1aac8b6544b831e3c22a24c12702920d14775544781e2061aa22c5072601468e36a91a305e111ae282846aa25f1fdc271912ea8870df4a20d0a302754656423884f10a23eac3b687d302be4f2c09d50e1a1c2057a8abd157232950fe34386e91d920c820b0c50502c150f61968710a8771f741d05439831a439aa1bc6ab22e5288628c850508b6053c87b86e11441503628884f89023052440853ed8c2250529eec58d0b914f2e06c837ca75b177c8d1437ba05e0dea9bbc4270c654c962ba9324a67b155c9ee52bd82ae1bbc1b18322903f160c2ea940c8a673ce43ce8f130a66207a892c1c324ce16aa86bc1c925364cf27f6c60728293eee1b1911a9f2b3bb412e8aea9efb3c742ee8f7f043d3a567f68ff89c9319dc8c644598746116261bd3cb1811308e0d481a7064d2bee13e89c894a3298c1568a50812f025c0644a8795f62a6433f8a8695f719dc33c8a8895e734640698ce295e34e3c519833b1469)))) (q (q (q (ReplayFast.packedGroup 6 0x356e4b1917510ca142c4b8497fa1d2004423380230232257c20b897f089a236c00f80191106356c88a88a5018e359605d8d5c9ab7236c2a485450c5a2604680c6191b8d25fe0088467004604644af841702ea0bec46d85490a8a25f43168445265a370c6e385a30c3225624bec50d0a3a525a4bac5490a9a151429e88f092e3141c1cb839b1f563f4c0b2917b0dfd257e225925d11c1149e922838e896f18548c0445999d2359a20bc417096e235c22c90eb0a4e1144a5489088a4f43ac293490d8a023eb2293c90d0d6e053c228895f098a256ca298fef0a4e22724afd4911f3e2272486c4511f3a25ca22cc41721d612dc22c845311c1116620b84b711ae0e5c1cc890d08b2257c43e84c921ee43bc3ba8b1b00c6457a4afc97112be25924b8c4c912be25c4a298f9d113e25ec35b949092e3518c5a0495fa1ee43048cb4459921a12dc22c844512b51166486817512be25b44b8894d0cd611624b6c3970a9a14f43488e2c92bf12dc23cc011098a0e5c23c490da1d6105a450c397002211e60118e2a882f12dc0ba841712da11e427e895e882f12dc264817511b6235c23c895f096a11444ba90f728a61dc43ba88a11fce40bc591890d29221adc20b897e88f311e4a56896c929b141c45bd10d0ef6217c7fb44798022008c08b84c5072e11e423e84fb0a2219ac7fc8df912f912de0ba84b7116e49744b648b7896e43ac47046758fce4632304c67511b912de0ba84b7072e004401188b72956340430488ed1ab6168c4a9912d1299356e6ad896121ee40c43ba4d5ba25a2372680c51d05f614343718f7b1ede52b496a473d82561cf2304c951029e52b44ae85050c12113444048b7896e239c0ba88ed11ae22dc7ce8f9f114d22de46b84b70a9215143168175265a236c45b8175265a004400c89590b46387c0c5888700ee01bc68048b78c3222dc0c58e22916f1864762833f10f609f48f348ab9c3a359430c80bb110d107e20f90e6912b39546ab822b1d0521c60a7860980de440225bc44b11b205d4470844f029e140425b90e5101a3eac0b28873013e38fc05288ed116e23cc30491032782143c46e45bf9cf63a3c1148eb68a4f443c4b8441f893649047b942bba57e384471641759ab6235c15d817510e20bbc17588f31156149c4654413899a0e5c00883990b7e0bbc02a83e482eb104c35585210576107c6ad88db223646a419c8615112a24e48319211121222749c8812b02a213340ba894e9a6b0344008802300322444a4984c7099a046403b8cdd00de254a209cd5b083e104c44a89390f720bac4844413a4ba25ca15dc41f082620a415d8ef712e52c060088023022e38d215dc41f1a6a20a417d80110a9a008c15d81171c6a0bac96488951212256c1568b011b620dfc33f80cd12e13fa61568db49c6b1aac2908397098e11e4275872b21ea0d6c9c84895883e225269acd5b083e24e444ac8291ded104e20f8d5b072e104c49c84bb1a6a225496d88ff06923fa44a28e751c694b6e2918939026a527c71ac93709fb13f464fc14f193d34d66ad8413083e437449c441388260bac4654c9f9f5a3b4a209cd3510e221cc20f88db0dc212ec3538349105204ac28b814f1fd24484405880d1fce1c8c20987fd08b64b6c0c49245193d34d620f90dd11c134ae69a8e3d1c6a089c69552db872e0044011801f0032226473a92da90e3107c47048298a02141c28294a68deb063467b441f91b6107c6ad946b295a113400880230232147417d839b08c2007c2a280190a16112c2228f0900ee06340ae88711ef6227c44b86f50dc601bc41488a70c32336aa35c4cb112a524ca5688ff126e51ac09584cb088a35866b089309a7f52b449b441f82d6356c17d88db0022007c00c841f1a7e034405d80c70dea111403b94be8deb112c28584cb0a3a1184011801f02ba1bd435593912482460269fcd3f28d7113443c4d3f8a160544784818f088a52b4441887b1a7e270a20fc16b0a3a0bec1cb8e750a1a107c22689c31ef61b8c282946b110d107e46d8151088a049c8e48781205e107c81e94ba883f143428e841ea97f24c49e7c06f19a9107e0a8812723921e0481780bb02d60bec7bd86d70dc6107c81e8958883f1e1c43687830fda18641a593cf083d3f2633f8fc8882f0cfca5740db882e036aa58c6ab29625252a5dc44b088a25427f2c50d099643226adcd5b1fc952de0368cfe945328a470f54af8dc2186438f4fe59f3e52bc7f294bb297a1b84a5b9009294d52f61cb89631cea2602a53c397294d52ee25a90f70eea3eac817880d16463fe4a1094b992e6244c09a94a4a84343dc7d587cd284152be7f283970022008c00f8019114e4b6c19f8e75113243dc7d594198f9a0dda7f2cfe528324fbc44c880d295a3fe444e54198dba148ca5b9419026a527c46e54198a0e52bc814941912e552de26594ad2926258c7eb8904a96b18646c64d5b86e20bec3558d5b1f3e52d445293ef101a3fe444e9495295a048ca198898a96b14841cb801100461b8c73a8f7b02321434a59c1951b21529e4b88e7512b5356e6ad94b3294e52d487b85051f5652bc40683651da6446c4b854b5a966356c25a90f71f56203491c88e0a9671aaca4a81232866356aa53cd5b096a529aa58d11b02f63ef26adcd5b11b952be77b89089ab71aac26385211ab60e5c73a837105f6) (ReplayFast.packedGroup 6 0x5cc25c9128883b3e944824413911621ac46b841311ea1824350841302e6183426287ed099a10723f6c5250d7a148c0cc8fdb0d761f1e09188528c1b1824350860d11b11a8628894a28c1b236c0b98d4310163f9c3f4884f102e1f4c40787e7101a3f4c34e84130a92151431b897511ce14049df90ff06fa17a42ce93528c13104c0b9839b08c24b2c27d88f30db218247db453d883a13ee4b1912d130110762a4854d0a8a14f447888d72052232a209c41311ba1bbc28791ea88271bbc8f584fb02e612e47f5880f205e203477e841320be464c830891088270e6c23092ca869f1a747e8882e82e70d3c44588ed0f8e132c28e8173083a1834350841312911a8620e88ed1f8218343e3834f11b60044011801f0032142ca2580c7110e52b405d81191ab918363e3850b0f8e113430688db02e621e405d8019069e007c06387c708961c6446d85490a8a250431686191af918363e388ed0c1a512c439460d80221f1c4768023295a046400c834f003e512c0638d6511b510760b988ed0f8e05d446d8915295a246c25a841d289621dc5978445122d1076a56891b096a05242869105125905ce0ba88d302e61f1c306834f11b6007c00c841d0c721a8422680c7110e02ec4438011003211144ac8077279d107682f897b08a225648a58457110d05ce47687c706e20d3c20e8173089625dc3c3c44d0fd905ce20e87c702e6115c47341738db20d143e388ed0c1a529409188db10e602ec0b9878710da1c7c22588968fdb06447de441d91b60d143e388ed0c1a5294091841d068a470a3c1c51d073611842868e58883b1e0c3c387ed10da1072306c60d11951a8647685490a8a1aac31893e28c1b23b4350860d11e920a62818fc88c1b0e5c2a4854d0a8a14f4306878710da4b4c4788e751f322372350c17511a623b43e384cb0a3a104e355949c869f0d3c470841311da05d43508829089624aca1b897a9053132ca49882908962d02414d4ad0256112c495895d211a1d947f392d3105225da350c8ed295a104c350834f02ea236c2a485450c72223c316887d0c320044011811e911f52b43559437292a21dc48d812304fa19ec1be487da95a221ca5c896310df09f425a883da6d22c8a414c50d29450dd61ba891088271a8447684130dea236c265949311fe52b40958937088a21e42658d6088271a841a788ed02ea00440118019124624e443e84130652045c17788ad00ea01b466c4413869e05d449188ed1f8225cc1aa86a110fa236c0088549003e151445f80b7014a20a48a8841312ca18b45174413824612741a7887d11da236c209894f00de38ec70e895a9053513c350c34f0d411f1e1a788e08d431134470467b93661f3a2e1c50b03163c22266cd5b1fb5105e0528d10882b06647ed434f91da10541a7887287230464a5a434f91da0d3c20a801910d6223c00f84171c3a105400880230232006403b8391120201bc66e4391897614944148feb101e40bc863434f91da223c25d8525072e0e642668447292620a47f5880f205e0d3c5a0812b216204f42e188b2869f12ec46d88ed0a4a21ac44784cd29262c344148feb101e40bc4068efd10163f9c20a81991f820dc470e839b08c24b2c0b58175198a20f41a790c71a690d3e30c84bb07221b648b3889f10d21a94350886f120a0d3c1f4846b0cf61f1a662d09512252c36447844710d600440118e1d0232236ca1b924119d2363244bc61911cd223e43584150a4a236c0088023003e006406388291c3a064c08c8897099a111c586888f191a1aaca4c9390961b02ec6b4489789763fac4058f110022008c08c85250326006403b8897024e05248e44897912e229e0378cd6913f1864353871a882b1054435c17511a5105685e8415198a0044011886b1c3a0464227888f914e236c2a485450c5a52d444f45a78b4e427a435c415111e0bac435488f8a4a0652435c86b198a236c2a48545111e38ac227862d161938ae8fc94bc961b2c341cb801100462d0448886191cea047e08f8dc6911f21ac0a48cc511ea3ba4465486b998a105446d80110046007c00c88a7111e1a9c715886b089e227a71ac12b0ff921ae30c886b22cd38ae45388db072e00442a480230a8a229473a844f0c5a227c08f8d009c3b0e5c0088023022e37e628792c0998b1bbc2a48545234a113c3184415882a3f6c84a88ca882b15242a2844f082a1aac3189016882b113c0c4852510520e6c23092cb11b615242a2862d1bf225144a489411ff212ec36c8619101621a466293f1082a03c48c4907b11fd37e61cd8461259637e470e89770c323fe4405844901e21fa47f3895320f64b3c48884df1fbd38766fc86d90a4a20a47fc880b101a3f9c7e992d30dfe17a46fc8e1d013e25fa70ec01100464f04078850f20f604646808b409bf3149441491210976203c8178b231226356e078907a92ff3fe44becebd1019105e064907a82eb05d420b88ec92e3063c91a49618a02058a20bd0eb082d257e3709160913325c4406441791c2257c44c841705f625844bb94ad12fa257458f897a92c30e5c8748d6712b9226646d841712fe257c2a4854512c218b4a5689630d3a18648428e23031a22624b0cd5b082e25fc17d83970022008c4be94ab12c1356e46d841712fe0e5c6ad91151ace4d5c44c4d5b8dba053c1cb8d5b1acf38b44a6c66b1299)) (q (ReplayFast.packedGroup 6 0x147c24f842b09f10c662ea92831e66084218bc319062d220e9a789c490eb345c576425584aa0a92439c2ed056d15260ab91cc8a8b064c1c74119823210d40634119823210cc0634275824e21d208cc119086e031a08cc897110615142a488e711c221cc44388d91a86203c3f3880d1f56222c05c888f0c5e23d408c88ed0d3a410208cc8e110e623646a188170ec2203c81787e10022008c00c80df00ee3874037811919b618fc0a040dd84ea0372447c8e1112e221c46c8d43101a3eac4418899111e23b244cc883112e2384a05944511e5222e316888f111623b2447d40b11e63f0488688d2911740bc3f0888f11cd220e47388e110e6225c44388d91a86203c81787e110163c4400f8019111603143168883111e23b2441c89911e61aac7e088d3233a1b74465888306b64df244cd42f2816418c469888b233a232a44bc8e711c221cc46b850120d5223e26080c70862452446c48878862031a441c0c7086210cc46c88e11a86053c44c4881835a2b7243ec08b01d2109ca2a487b89523d3a43bc189249521d6280913681970694065434180620d02436c241256921ae2608b2290c7141c9df484f86ba3e0a425c4b521a50f5635b83d48fe3040485045638abe500a245c51309150e862b183a08fd708a493e4783a7be52123adc6ab291119262eb86488de3038c994446b896a11aa35dc03727c91ace0fb92a888b31bc422c462d99e2031a2a6c03729050c7e124831e84b7096c45d453d8a1e218a281c443018d13ee79285411ed9136e063909689ab0e4c45c44c989822cca25ec32b162d122e1958ad288f3130482544618a06479222cc6b3270d107e0208116874300c41d04391806646da1bac6f1234d0d86019808f01f202da1a7d25b28b90d062b1920b03350c262af8ec682eb08cc11a8d1282e7144c19a41719b92366a0a8c55f249d04b6156834702a204b4424938d09a63452063c17302ea031c9ab8974823f14048d940c7818e112c08f416f8a1a3fb208fc17302ea4e0c47040c790d6047ca1780c702ea05cc46d933502de24e443c84b90fe202ec89c8615025a0d8447f416f90d6047ca1780c702ea05cc2a4933511b61514439863106c2238426a83411195047e47388db02e6047c06385490a8a18b447a88e10022008c25c90e510161fa47f3884f11b211e41c840c7823e21ac0b985490a8a05bc31680c702e221ac0ba88db0022008ca568119061252d44a44309a95a1434813866b28f241a44b141718a1a1af4a4d8940818f15242a2862d02ea05ac0b988db003e00640b8848b018e220405d845882e305d41b885490a8a18b40b5817311b6007c00c9335018e11141b893350d7a4cb445585a312b205c443d416f883e047e435817502e6236c0b7834f023e417c470830906ea21d43ad93ed09650dd648586bd0022008c229932d120252b408c85a31b850c260ba8fa3069d047e08f886b02de25943c18147069e05cc4bd81750612136c4a84309888a259208fc5490a8a18b41a7816f023e21ac0ba817311b60c2430c8973088a05d40b581730d7a236c00f8019265a25642d1844d018e221c05d8d7a86130c244b9816b08c21af49968ec512b10c261a288e11d7e1e0c1848eb8869f05bc08f886b02ea05cc46d85490a8a250449c834f129218b430c837488c3114c0c8437592821af42228931265a3b121a7c783028e145c82f88ff0d3e04b41a7887908a652b4498893709820ec422d902523250d3e8e48445097a24c20b7c16f023e05d40b9886b11ea417c46b884b119505be08f817502e612e446d816f21ca202c9e488d682df1c644a0852b101633a40b7411f82ea05cc9c1811e81bb029406e411f8a921514435942f0c5a0cac3748175069e047c4b9850d031e1c44a5688870cd626ac4b1434f92ca14340c78711295a220433589ab12b9047e46d80110046186447094ad023d0ae634e944882eb05d41a782b91246112c0b9834f02ea236c44582b912460dd449794ad0022008c08c85490a8a24ac3168d0086eb1af41ba892d225a25b448d43758a460e6c230850d295a1b8c7b7891b09f223ec28281471df50d3e2a6888b003e00641a78fdb0a7a41ea1a7c88b02ae007c00c844d09f60d3c46d8173111613241ba81570f06251447f869f210248d449b44fb819248121a7c8db02e6222c26483750d76055c3c1923509f60d3c47946bb91161324304c4a922e50dd6254812302ae1e0c0c5817b0c1245b41cb8375069e13ec4898e2d0d3e462a1a7c4c1072e40a4896834f1f0e24121bac0110032220c488898106ea0d0c4bb845100ee31cc4a94609831a055c3c18397128a23fc34f904f126e462c71644c99116007c00c84c906c6410c8a8853d83160322264c88b02ae1e0c29181730d7a1aec25684c9098614f430490371dba251449b894906722c82304c18b031a21e44a288ff126e24c4037812b1ffd14f60b986bd1116148c35d84c306e2222c0ab87830a7a05ca2a6c2b911c1104e3f58867109d0ae6445841302ea0ae4469441d8d3e38d215cc173003e00640ab83550a9a062443680c920f60ae443681730c121072436c6a10a9a06241aa81730d7a007c00c80c922a2127423e47eda662183608b847e8a9b3f6c0b986bd25aa40dc24e86a108f90ae62a6802305724b1c374832b064111f61cb80110046045c998847c8c13) (ReplayFast.packedGroup 6 0x23b409983a9110e445430048878dc61bbc28091d31f56401c5f08ff9101e40bc863918117511f0e1a387c320891efe09a82e7030e0ba4931472597e631545e287bf15010ea637186ef07522d52300c6e317190ea61d486e304d62e321d4c7250dd61b8c27585210c02130c4858887121e14dc9bd84330752130c27984f109d611142078f61022e005408791c0922314dc27884eb2446404400a810f074a4702487c4eb0dc648fc23e87250dd61a4480d92230b26043c277490b920244543718a4105d604b45a24905825a275a480c13311db1b8c5b24601889a046c09986e30dde13ac4808f090a5e23b480f860092031bbc371811b029e04cc4808943128a30944f788ed0a0a210c33591010eb601bc2d98c16920314b40a787250dc644543008901151204b41758bca920344543718521096a50ac42187750cd61f8481782eb0eb62c8c9c8890f0b3a16cc5df92ef0281180637189010c0212d44e149018dc62404222814f1882460c6254901829e12fc4808a8920da2a62480c14f024e40f43b38fab28562e12476c69311d923c625a814f20d923b61998ae71b7518060a78a0320da270a135d25d11e107be0ca8e1282671b8c3778371066607bc099826b11da0bc430086ab0dae0ddc3e68fd30a0e1bf433589011b7a131c08d49018daa080c59448fb82f60d9a476c6010dc61bbc1b88333026623b413587bb05be3aba3ddc2ed0d561eec1b289008f7713c429082e710261eea300c6e30dde0dc419981330dd60adc16a8eae884b2ae41568ac084d71bbc0f7813304d60ddc3e68fab221a2d4a19ed10d0c023b92135c1ef02661b5c1bb87cd1fa6141c832413386e204cc37186ef26b904ce099826b05da0cf41b886e30dde0ccc19c8133120a062c09a84f7030e09ac98288fb084a3bc421393fe920b04d427b90a7030d221e2618f78884b4c1435b86ed0dc60b9c0f48425110d23ee982813509ee061c35b86ed084a046a19ec13304d60dc40ca82ed03de1b8c377833311f6130c349833c91f70dc40c8819509d60ce4099930504d60bb435b81ef0dc61bbc19984f10a42432422088fb237a164c255813124460cf247dc33923964c1219ecebb0cee2a1c19e8c3691e7164c1df481389ee04d4409818684d709ac4824873866636f2135c13306720dc427b8135030e09ac0c586b710263bc49ff82f9099613bc211930484d70ce427b8133026a061c0f786e30dde0dc419986eb0dda066469480ef01ca204c778931f001a36846d48d0f23fe089c13591f715d1204e35b88fa8f8319dc33f8bc8826704cc230c37105e904ce37186ef06e20ccc0f786eb056e0ce40998dd70f82141c803877b10be118459e47c18dc61bbc1b8833303de1bac15b83390266375c27584c710260b243e0481383de253409947c1a3ee2cfa165c02300220e5c08b92c085934054808875b072e15a49cd91e0826721cc37783390dc60dc4199890b05920b2c17a84f7030e04cc37786e306e20ccca0991271ccd0b2e37786eb056e0b2a164c8730dde1bac15b86e306e20ccc16482cb858e3a92164c8730f82242c48881790dde1bac15b86e306e20ccc27885210592397c02d921e859321cc19c82cb059207bc37186ef06e20ccc47986ab1025244637786eb056e0ce43718371066613dc0c0818309521cbc0b48e03058e3782485c6ef15e11f0643986ef0dd60adc0f786e306e20ccc9ec87c1058e4b543688ea30cfe2d323e0c49d09ee0ce43e081870dde1b8c1b8849b0666204e39781691ccd1f06377837103de1f049ec84ad0dae204c52f48f3a1062d4a439c6ef16691f06377938e8f0b20842ba93ea83df07bc3718a410f0a1bbc1b881ef0f820d9c17683390dc6052443947c18f0a07bc37786e306e20ccc3758a4116aa052419e87c110e713245cb47c196aa0bb443988f28f0b1bbc3718b5512161f041348784921707bc3718a408f831f040f7890586e2240687c81948f83148427886e30dde0dc419981ef0f8213ac17c8f091bee37844808ac714362b8419e901c920307645c68dfb16a91f061b88e130f771f040ca41ef86e213dc47687bb026a0d940c381ef0a4a429a47dc2e724c64c1247ac25d1dda2be23f8c571220d07be3dd88ed0dde1b8c1b8833303de0d9427b8135030e1bac37686e30dde34a45aa8b8d0316272c40d8ef1263e005400693ff087e4d2c6d487f119b201bc21c8b6e9037206c75247c185e6132c17c41ef8f760d9409a86b711da1bbc371837106661bac2788521171a062c4e58db7263e046c17384c305e607bc0fa8e8b19fa4d2c037845116dd1eee37786e30dae23ec19c88f516aa41143e0902f0f762c8c2438eda91f71bbc37582b70dc60dc419988f10dc623ca47ac6e3168923ce6eb8b4490b3131c35584f709d614842c9885891e31b8c3778b5491db1bbc371936091cf1ef43e547c39f5e1f0a470ce631d16074c0ed81d91c8e3aac9fb8cfc91bb18f44314249849220aa46dcab5069a282246cc0d51e69235e0ed926c917f22fc3c448d385ba4a62465c1eb251d07062c181c0917f1e7494848bb84064fd245cc2eb0d2922b62ac81d70afe16b2455c5650caa172244cc64d0bae18c244bc04901ae01ca447c03b2611119622f84652849126624b849891173a3469e822f1cd9007e29b85390c5d006600c801f0189221e3498d968857))) (q (q (ReplayFast.packedGroup 6 0x22347da8623203642b4a0982ef0706282c1e9933d0b3620541db83bd1da11e1636286ef0dd604cc15b826b0176053c08d8db1055a20e43ba8b3d0fee06ba37ec44b026602ec37e826a8d8b04cc05d826b0d8a112c37ec6fd26ae04b45a146fd8dfa294ca228a4e8dfb1b8c377925320ae2a32008c02300220e5c3f646c58d8a037c09980bb04d613ac35582610596131c37586fd0ec304b47fa833928264f5431146fd8dd613ac1bf922d2826188c44d925311191b1606f813304d602ec27592d50b76053c30092530ff22a1433ac4cb245918064618a4c8b7704b44d78b3c8b6700c441a413381be09ac05d86eb0dc613ac35b835b026606a429f81a327364e5c24e812305d648fc34885799b2e48b430091d1113504de6df8da505fa36ca099c0df0dd604cc24e82eb09d61b8c09b8f7923be037a09bc0df05d2037c8c0865301be4604313813302461bac27980190c461adc24e82eb09d6046c1d48131022e00d429089110ae604dc31281cb04d602ec37192e31ace15e436b8815147e41e450a457984d602ec9ab91d117150ee6004916e8267037c8c086250c4e16cc2bc81330b7612b46af826a8267037c8c0862506b61adc05d814f04d61bac37186ef09d6148422883b926ae04cc5c54601824e357c8168b2c87730ee42628f79263e0b9c17481ca8b770d6c35b84f10a4250b47a083bf05ce005477845b385d6037a2bcc0df04d602ec0a78a3f230218941ad86b70dae41e48c186770a0e130441c910121161dd424987b10fce1b1416182c103c60aac17382e90396285450980611e1512de42b9022885f172c75a413382662e0a1e9d3250f0904ce257910481bf04cc06f8b5f022b09ac8fb80ba81bf04cc06f826b0176053c2758f0910721dd43fb81af1a7e0f4c3d88115099610bc355850709e2148488084b70f7612ac47e901b0b260edca098bad067201bc7fa89d10316291a25bc13301be09ac05d814f09d610bc091908b097e12dc26bc445175912de78481350322114c5ac442382361a5c6dd43d381be13ac26586ab0dc61bbc1998761239d045626586ab09e214840d482ab1de20cf400a8023022a0ce425594130b26108c16082bf20360efc33581ab1c6216ec1e98578885f037c37186ef066609ac05d86eb09d60b1415b84b70593132c156814f107236c419e877502360ce43d8842f059112de05d826b026647dc5af442f8cd63b621d6c00b229d0e662cc82e6853b1dec42f906681bf09ac05d814f02662d8c41c8775205e1f9c72440bb8dde04cc5a480bb01be1bbc5a840bb817613ac14e944b222a1bbc40e8a34853b0e6437e4261898e1d8205dc39904d6141c37780bb09824d5c42c83ad14c2247c054842f27a615a45d240a986ba1bac37686e30dde13dc275818910ee0a746f6901f2426213c1c7800925aa488c694833501520984348442f886a141c05d9357075a1bbc4ed8bef085e111c5f2442f89c2137426b84c100de0ec409d87650fd2107420c84b717490eb626086ef222a115c228843f1312296c52e806f0a2e0ec4880813b09ba13843b2841d0fd2291425b8418873309ac1cc86010dde2d4a1ccc3ad04d61bac37784eb0d56131c3b084bb1602233c311941306ba357c51a40198732031c28180190c4e10ba1d6c26b0dde483c5a640df826619d406f83ad09d616cca25881d85de052413585070dde20e4880877113761aac377806d103a10cc55f45b3875a052413586ef0b66247c409cf5123a516ce2d986fd8dde2d3a1d6c3ad0dde1bf442c8813123e44544484859924644544494813875a1bbc5a786fd04d6037c37784eb222a3c24265944b05d62624522877f14be0e2406f863903061aac37782ef071a0e143678a0d282601b413d885919ea36a492b84ee8ec30ea434686d48dfb04cc33ac6ef16910eb606f86e30dde19d41998e130a4a04cc3778ff9101e40bc8638b9d05da0eb233ac0df04d61bbc275811f0cd619fc2d9939b28b624622d9c26b01be047c33586390306477a06fc26b0a0e04cc37786d701be2f7c33b86fd10ba216c3b687e70dde46345ef40df84d6037c28386d70176122633b86fd10ba216c3b6867481771bbc5ff911514ca052409388390ee21dd4788902f0fee05b40d78bf912e2277c05d903d17e210e45f440df8a0e1b8c37784f70dae18047fc91b3101a203c40b866b186e3eac7e987e1205e1d844d886ff218e29945d3835d026a37b40c383a313be02e45f4903d01be01bc3208488875b1b8c377833302661bb427b819503320d9409a8813030e3bc40728d2901de00349898f9483071aac27884eb0a422c04263901520221b5491182ef008616cc1d4810f075a1722057c6ef0dd615a415b835d2826188c37686e309ee062443b829d0306407c1c78d29215a0cd405782608f7f0e24757472586b61adc3df91808c0319dc36b8fb68ad34604313835b0d6e13dc6f681350f7e061c9ff8ef08acf0d74909901f24450ea62b48567202109ae13586e312022e3444383a90c021c941c294128e4b063c8c086e30dde1b5c47684c112161cbc4518149024e42d43b28f1102da02e48ab8725239224144f048a389821bb437186ef114622945338a5520aa0ab459191f50ece2a243d782c10cd64d8a485c6e306724e3452048ed98122a640968bd4910f0ea48c084eb1e1248d496a46018266) (ReplayFast.packedGroup 6 0x18742e786d69367243c22e460ba4ba182a4d7c293065e0e3a4d5c61d0dad262600891a4930341ac5a0497b845a3a6a3c9c32d0f2525de8148b8492eb2a2c5269029151125ce1a18b3c92db46bc3e84969a0be2e1c4088b8492cb3e8c59e49599a8e2c44488460b969a182c4ac85252152417c25d850112ca42ec545496596ba42e451c460b8c1625641758b850a024c045c14963a0be2e1a305c95912ba182c5a648b98712058c0a38ff08c170d64374832b02ae0c84159832b0dd2144c813860b117125767fc880d1f5614048d88a38815702ac86a45eb8bd647f24adc40104cd1b1e1a184bb06ee1b1c7eb4959a12a2cf24a9c32927f12546052815e8d8f134c363494fa32e25169f787cc8c1318248214943a32e1f3c817806f02751b1636e86c48c570d6478045a7897e01c42d3449fa53a2e6a070c06f1e620382215c50b20e5025e02e849f09f210ac04b43a18c560e824a0c401257d24de01e93f4926314048b241e399fe392c0f18eb4925f12ec460492d9c0e40346c8492b9a4e34c2491d2ff1a0e1c3a48dc74324d92466025857f23e50c963748324922f0f241ad49159d1e23b64768e7a922712cc9f94757817a1d5c3d549119cf64d24747490f811e3e042f2871292171ba48cd421f811e087a482cb1903711b9619592c48d0f144437286870e21240e35f92b308b905860a4812728620582480d2f9147523b61138d4e9117222c47688fd044e353247ece7911db08d41148d32911b22346ca485782364e6c42b48e788be503246fd1b91c01236e73982331d05230e71b88a31c81215e77c85fe8d83168c36047f98ff2215a403c7ef1186201c6fe48c38fde37ba403c2251bb105d640381751bb208c469048079b9e201c68c48bf8a223ecc9e3948c916f144423f48a5a78e4042451c22504523952449c225046234e242dc85b1c81215e42b8e3c911b1eec1148d98910f020c45f942690ef03640af40b78036003405b485b9ce608ac6a048599d3608dc6a048579d2208b4737484f9a5a39041138e36903b1c2c3828f7c903700d408b47f98ff239341128e7c8ff308a490b47ed8aea47623e1c2b7056a151c00d821e8f7f08b46d547bb9b46367c1198d928f3f13049bc407784d2393c11982311aad00e628484c30072111403b47978cd6424a3c9c6e90a264e923c2c85d0ef2057a3b0c01120651cde355872580221caa37ec8db15411bae1c38e128db7143c26390108daf156c3cb46698cd22822362c33b208a239c1bb466995422a8c36e87c2887b10f43184645968a446c5a3460185d62cd22f0c18b1f79174636d85d10dfd019e0af81630276009c0a6814b00da019c39b421b843a477410d815b09f116ee82e8f148b63372c6ea82c71ba1166e28391308af30e24700454986c615221e9c053084e03b41e945698c764a52211c55d005e0e7a1f2c63b22a90f4e04a80c8874b15640f18ec686b7077414e42cb8d0619a214ec0270f2509ae073921a84b3118c36a41af8a1e41ca0b6c4c7095504de2b88259080d045611480d70fd61e7c14140bba6ae25a2008c0df04d602ec37586e309ee13ac00881a903464e6c08a86b706b64e5c392849d02460bac7bc86930af10456008939b034e14fc0d480df04d602ec37586e323ee0454233867f0d2e108c1bf8136822b06a42758fe91206241c261922d1b79004608a801101be02ec135816d0b76141c9ab90070eea1fdc0d782eb170505b606f816d0022046c371829d222a0bac164ca8722450a76008826b0176053c4618b7e82db004413580bb02da1bbc37582b701be09ac05d814f09d6445496a860105960b220b6cb3f0ff22dfa008c0bb04d647dc06f801105d609ac05d814f0a0e05b4322906682db09ac05d80df002205b414e814f0a0e2a344b889931c160ba450c416d829e141c9ab8127200e1dc43ba82eb1e2240bc5c5816d12e2060e4e4903d278a10e45b64011853a02ec13585070022401c0c18677168604b451f41838a0e1dd43bd87b110be3b648338b428023004406f826b0176141c0c1866b116d0b2e2758674853b0e9400880df04d602ec0a785070dd61b8c275835d222a15a48fb829d28260b2c0c184c705de19ac36783d32536166c55c8e0b102a0f944e9459b855a0b043d8885b204515a688a850709ee1c94155900705d61dd43d8856923ee2e2a2b4c67705810a768fb8507200e0a745c543e5807221da1dec7bf1c310e9606f838701be04ce1c68e12815f130c91140a990363aba008c01101be04cc0579115017649745c5401181be04cc2b4911504d602ec0a786d720f2460c26093d3178e02ec13580df02660d7488a85690dae41e433b814f10721dd43d882c30356141c880806309824f4c1de80af0dc613ac00880a90ace0bdc4e9806f053216c45de83a5098a08342f083e48acf1bac376862324390ef637786eb01be04cc2b482b7015e1b8c275853f03464e6c3488d9725aa0e242b340af81be04cc88a80bb0ad202bc1de925d120d0ef692988de815f13ac35580df02660d74a0986eb0c4e031c3118261015e15a488a826b0176053c28382ef10721dd43fb81af1386382c55b925315ad0ede8db8009243504ce27586fd0d56037c3c2826109e6006436286ef0dd604cc15b826b01761d841db82c924a628ea1dbc4c709d61aac13084f300321bbc37582b70dc6)) (q (ReplayFast.packedGroup 6 0x13840918339137221a48a880c316751ede1b88b3f20f63f6c0cc80c301de18cc5ba86191b5a0bb49a042d186e20b445c78b4720f63f6c05c819901863b4c4068fab10161fa45be942b2256214a169c2d316421edc42aced3101a3eac87b8b351da620347d590f7102e1f4c13c8b728f6f50845a742d380d25074168c12b10a62e3a157d46306861a9c28c8925125212d48c9812b10aa1d943b3902f0f6e3eac3e782d105a650ac0af8bbb055e161c028814d014609dc99c81c297770d0c1b94b2da326400459647599a22366c6e288871b4d037606e861927e21d62545c12b151650cc429834318052e0e6c3832d05da3ff25bfc2770d492dce1768aa2965f40a44e7467f89561664a0d437b95da2e4c33f837b15da272c414cb6905da2aca36bc5050dad0dee33f806910520dec6378b410686464c81787cf26960dca1bdc67f105201a45cd8b2f04fa2d141a1837b23252da60369441232d2cbea0e89d6965b2544259482980d220a45a09029172920a6563882890df40a44dc48298cfe01a45a3886f13991b5e421912f08d51a9603694428ba31c5c3bd816302be05340a580a30e7604a4032813c872b0cfc5aa433d867e2d3a180c1991c2506863b88fab0ef60cf41ca87bd1fce1f3442f81a1060244cc1bc88630ba208a435286d68cff11344148b2d0cfe2e3446eced3101a3eac87b8b548cff19fc5c4900916a119fe36c85050cfe2d3c769880d1f5625842708869086e2d2a33fc6d921ee0cfc3b8877b0cfe3f9c42f88dd0e3d13f660684fd18d52cb6034882916432e3c27e8b56962f300c62390f115c520a6226806906e220a4233811b1b22356c0ca4ac78db25282414cb17283a2b1ca0e8bd110522cfa58bcb8f241e2e6a545c4b515152c368fc8a3e95f7144c57bc14106621c42448c32d0549183e307926e90db03f413347b595f62e4206fc9c904e22bda034c7b500d22244436837101be3dba448d05f0f6921b651f945316a51fce09d806d15891ed603484608e9b14148468fc510951cce07784a88d130d8c77a44a9a2e60d8c254915089b70d8c0ab83268737097c49b826280d301a41cd87370672119c08d84cb06e2377c34487330e9a0bb416f82dd05aa4324274850d0666367426d866b0d9e11ac4218db90ff6053c3da8a0d03ae0b0a26dc43f018e132c355852109b6005c85647338d120dc426593bb0cd611ac86587fb0ef61cca344c7370672377c1b880df234a185421f84cb0d5645cc82f93bb0cd611ac86290cb10861fcc2488a4b09c23c9a1cdc39b08ce046c1b8816b29650e6e034873708ce046c1b8839b20be0d940ca84b505da0b546c28d8706e2037c8d28627018e18e419983310c0e362c3448d7f057a363c73f88911fe51a264368f3b1042360468687351b110e6e1cd837101be01a48d28b0d26fe19ac34486831086432c0a78e6a961b0dc42338b01823621ca1cdc46702361aac1b89173296500661cd801886a3150c1a84af1a0364692563d20f1689251680389b114691f669078a408f8b3ee4278858c8ea336bc8068e888cff25141bc406980d20dc4233867f0322437a33fc74d286e19fc5a0812b28662d423a6c3650e6d19fea1b84b50e6e0ce4545867f26d61f347d58733a1ee2cd233fc4b5151626e2322cb232146465a034cac700d250dc2f0818b26c10d462a38630828318448494069958e19fc25a806902823fe4406880f1f5640bc87b82fb96462cd20a0cb3f025650cc5a74069896a19fc38c836315e23fe4407902f16462d043228fcb0a0a3fe44068efd1096158425a880f205e2c8c40b87d30fc23f4c7d582fb02d6034438c90ab12c2057c9d086ff0296053401780a70ea21d343ec87c5073e01a40a0864106a20de2034c39300d223143994af19f762e34576c4b5259919fea1b867f1ff220347d58365026a25840a394471eb519fe1b2911b169e053c33f8842958f11345634ad3a59a2a3a33fc67f17192b1e1b88abf88ce2ade0ca90de951743cc5914a5f86725132296c1490a0a12d480242b98572112c51744ef8a2e130482c83b10eca1fa491b841c8913141c24442b997022e0c29684ef145e0ae452f8a8b156e2e1c1a19392956f055c286851d06c6413477a84a10d6a10cc8884a8b9f4628e252fc52d09de52a45a6452d970613bc15c8a2f0a5a297c59e910f28b2270c13e8a8b0d3a21345b4837d0f961f347f38fab087242ac8b08b72951709f4a21806f151311146214a5f8a5a2cf4277905f170e3f5451c452d89de28bc15c8a890a5a270c54591970f9e11148178bbb109a124c81e452d8a1a114c0c58a8b0a5a297c5dd4a8ba21e2a2c5c34a89a3be2d345448a38908b18cc6e3473d8eca1d9c7f38fab2156458215cc2b925a914b65d18f9d1799136628b869f0b4641041d888450e7a1fa426c42b98c162e0c5c291df0a5a2d745c08a8b0db21a748ef82b914723f6c55b89c3033221342228b68956f51645bf4a8b9f3a2d32509c4130fc2253a4b1c097095514b64b18b4d0a5a2e124a7c4c100de41da296ca8b09de2e044a789c2885b10b450944efa3be2d72216c365026a1adc222852d1ede51d427b842d09dd2a2e2268b7e95133e7c5ae4a8782323c02533c3291c25297e76f90d892bb25745bf4a4589e613d419045678ace4b42517c60b16fd284e7ad84f71edd14a603785289407) (ReplayFast.packedGroup 6 0x3be4354858d0da90fe629181570dd21c321f4d39b00223dbc3559173201a1ca4263845f0a461b54911901905e2054c9d640df889e037a0aac94d0745037e017815501be0dc45178273171e0abe2808ff9101a3eac8038b5684e71a2c28986e315ed037e28985231f76055c37480df08be1a2c73a84c725960fe4779832d244a4774193833906ee1f448078ff9171d0556017827302aa037c1578b8f0a023fe440683e90cd60fc67d590070b3630321f4c4c70d5e148c22f81350956143c1d192230daa00542c68437077d05560aa80111ede0bee7fc880f205e20347d584bb0a020bea0aac3e90022143c26383f102aa054c9118f6f06e20ccc2638dbd09ea0dc4199850f0f9211d459f8f610892490c234840f04d24d0c2fe88b487e300447b783f106e221ca1f8c52307d2143c22f8e1d002213e41f783f10bce0dc4199853d098e1aac9cd8b3f07f61a142a8844908d209a49a09343016609740d890490956164c8d243fb8a1e117c27c85e70db60e8c1fc83fb08d209a4131934285f7401c17d4469907a12fc5f286c518890fa60178a2e855f0abc1bdc50109763fe4406880f1f5640bc8038b2317550abe6018c6b0d8a2f4a139d43704e62e3c7fc88170fa62e5413c880084e72e3c11dcff9101e40bc8638b4682df176430940df8c16316a034c27310a63192017c02f04760fa41bd82af01a201a401788e908d22e440b7845101be2db4235c06f28850dee0178b97158e08ea157c2af005e2722157c02f00d20dc41bd8457055e11aa1bdc23b005e0dec33d446b80d211040178b91047600bc5a98b79067e43dc43094ae88d312d4282827d232e510c86887cd00de01940928fab1dfa057c235884b0d021352157d45905e901a6157802f00d20fa6a108b5280d300bc15780690a0a31a464f8c0a855f00bc1578b0d055e08ec769880d1f56202c7f3802f06e250ac2718fdf21522d0a1bdc345147d0b460a4814f14c90abe0178b8a847700bc0348b98805f08ec01782af06e23f9455f42af805e08ec03482d128ee08ec22584b5005e2b4c157900a85a72a3c8148a4e85a312d428290bb153a112c9078a90855f0d143ec41a1868a28ea06dc343167d02d689f869907d226aa033d41d168900be11d844b047601a401781a10a0a019c7e58ed30cd620347d58efd10960e74289860505a2426a033c2af08ce046c06d850506e20b4c1988223016a19ac23588430ff6053c38b877b123a248403382ed158102d6111837105a6181428981350d5e1bdc31c85052136445c27984f706f61dd43fb846b10960e742b0844f081e066412b8253016a362c0bf8d7f1b0645dc2fa8cd71062077c3c6924e86f71abc88b8371200e2f9422782ed0332276c03e88a685a70dec6c340db896a0dc430282d301b62e9419890751cfd036e30384b50a0a144c1698ba52112401c370833f144211a424987710eee0f9c1ce8fe70ebe10d42078447089e1c8c5e1809f177a036c4e942d38a26432c09591930cd61d343b3909b073a3eac168c4f3273a103a157cc03029e518c4218bd30cd61abc88b82ed162d068611d802f0dd20abc0d08fca855f0dc4854802f04761ba484d866b21962cfa0d0c66b213500be034823b055e0b440d08a8b11ba3f2c2828ed3101a3bf4425856107263eac87b880f205e3f4c4058fe70fd2205c25786d910c625840af814709c2053401782d3026a13f4a11848d0e3e08d409e940f01b2517c41944fd86e20ce40c0837b889e0662169c63911ee113c5978435088e02942e88ba1173e20cc967861b0be10686034823b055e0b440d094211801068636c85190c72141422d86d70cde0cf45a7814f21ee068451042d189fa12d45c79239101a3eac87b8b56855f01a415782d106f614141b88b8d1da63f2c405880d1fce3eac77e884b072615845a2907b1fb6066406188530ce650ac855815f092604a4092814d005e23bc5bd82d30e350dee56382d195da2e6a157c069283a1dfc84a8c6a84770abc11d852d14790abe11d837b05a201a42f08b950e7614144e38b51055e053c5a08e0b05da2aba39dc23b06f60b44233811b0bc21434265851d0dd209545a0873b138d09560ab86af026a41ec04b8c93095508ee1bd82d104763ef41b890f884770dec168806908ce046c2f083710f6e507442a8dbd0662088c448827d1b5e0a9c12a8253049a08ec0e88758912350844dd485588ce046c64985e10a1a132c28e86e902ae2154357813510d3258c83d485588ce046c1b893591b5e22446de47b788ce046c2f08505139a1edc5ab814f28c6382c5a3880185da2ad23dbc5e1139a09f428684cb0a3a0dc437481570e762d1c357813520f6025c2558c8f27da0a9239dc6e90a1a432c596866b287919ee8678377092619ea168c2d100d214145ca8b89095e3b4c405880d0fd23eac77e941d1f96434c80391f902c6057c5a086810ce62d4451e84e1029a052c0178fdb20f602e45c488e311ca0dc40cc80c310a62ddc248812908420b4e39d861b10010b461b882d1032a0dec03482d3283a1edc76988170fa647e4233811b10aa28cc5c1837c8f6f14b451d42d3971e47e452142d180d20b4c03482d108ce046ca0e87b706e2249483d8fdb0332030c76988170fa620347d585052156258413c84e110d20bb455449259da620347d58505285642ac429900b20d6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3f4c7d5880b1fce1fa425d850110a620e446090ab02be0df4248849309c2018c37f809f04d218f408493951c46459c2138a82863728ec187c127061e31ac1a29388861f4cfc7fa425580ba037c12a830f02a6297c81a430f84aa290418780110a42140422f8ff9101a3eac847850f0db60fcc27c430f8cd6047a12acb8d147611245b584bf1abd05f67d18bd081bf017401780df02a70dc40a940df81be05f44b48a3882fb05f412a8fa31795095640882551f462f3212ac1490a0208ee39b83390ef905f628089750e6e0ce427940df98b22a141b880df0b72316c82f8153832a4d8206fca8500cf3e8c5e3405d805e037c0a9805d02fa019a085c3f9021505f61fc8371021752b4286852301c31a2c29e83fa80cf270c033910f01c2112c08584fd0a59042e176810a81c31ba4033811b0a1a132c291825480cf112c03389c31f7a148c07086ab2962446c8d486e3067205ec0bb817d023608ec28684cb06e20dcc3e687cf1f5640bc0af813b01a601bc645844515f612ac2ef894b24cd08ee13e8b8080cf50dc03389730a59019e9f680668217317c56d806d02761dac3f18433088a313c2d38c4281c3270c070941d09ea2e8a070cc5f179a2fec13e833b02560dcc3e7902f207a2a22033c9c30966029413880e11511017601780df02a60174033810b04760e54296423b861e2e6a0bfc45f19d9042e0a98067005e037c225830f00ba0c6c085817f0ac20c6c9da86a516e505fe187817f27de1f348cb8b9482ff0c3c5ab410b821608ec9da86fb1669042e0bf810a861f112c187431b88960c3c4e6856113750c3e284845f0a461aac78480110e6e1ca40bb817b0bbe10a427c423b867e4fbc3e6886506f24b4c13e8b4082ff4fbc3e69047232e2d02085c507180e042c13e866b06fa0fc43e6410b980e250c1d18bec80cf00bc06f815300ba0dc4580405d82fe042c11d844b295a142422f84cb0a460dc403386af026a0d7c83d9397082a3c2c257831b061e0174912868d1e064b94064921b00160bb40dd82a711e908ee225823a86f70ce42964369a7fe3b8211dc10b02fe08eca56850908be132c291837106d21abc09a835f20f64e5c20a84af061e48943468f0322324b9458182ed28fa33fa1b4c10b205205fc11d8b41088a250c59c423b90de41ec35781351e1601741af9397295a142422f84cb0a460dc420a84af061e48943468f03077603241d68dbc82ff042c0bf8b8504760bb408d845100fa267c66e423ba0522cf20bfc9c3021605fc62e882912ee2f2a0bfc9c3021605fc13e86fb167a0bb45b48aaa82ff40a45a082ed16fe2b62085c5c30ce6112ca1b810b18de09f4a21806f088a3132085c523286e055c0858509295a132c222845f0a7a141c0ab852302fe2d044bc8c49026a41ec03785d1017204ec8808c530eca13843f4913e82ff09f45b4944300de2f041768ad482171114095810b0cd6166c3e68767232e40f4624410b8a7a04ac28494ad08be132c3b18e2d015e4e6c1ce80150216043c33784ab0ba20ebc1df857b02fe312403784bf0ede40f20bfc50704fa0df432287cd0f9e12fc7d58fd30b3640bc4aa8957107242ac37f867d0ce204ec0a685ea82a7037c017823b06f612340a9852306e206641b4845f098e1444345847b1cea22840219223075a4e6c3e48015021e05fc34085f486d3182c0a9d41d138a1bdca5387190a460dc40cc861d08be131c288868b08f6488c1d6939b002a054c087921302fe0da4340c0c90d5e12ac1dd809704c23be230ecbf7167a0cfc1768ad7236a01b4a2b448d86f618721f4c7b918010dee11d80df005e0fa41bd441582ae148c20a43e987f250741b881991fb62cf21bdc0df06e206647ed83e9168a037c1b8819904760dec36c8ff910163f9c4298123237612321f4c0df04761b1c1bdc37b06e206647ed8b3e86f740a45c6423b81be00bc11d8681145e1b141b8819908f639d402183970d161444263845f0a460dec35781350956488c9cd87c902fe025c9ff853d27610dee1b883e906f51b161b883e9171d0fee1fd8afa8d3312ec7fc881712fe23043e993ca8d0308ec30ec0df06e206649b044158d5e21a211dc0df0c3a10541b881991fb608ea20ad43706e210545e9467b88be14f42878f03283d19cea1b89cc8c3b1874162823ba86e08ea337c6ad0d523c0c89e461da86e2e3a30dc4e11ea1174683986f31e061aa49cf45c3a86e2e1a06fc5c301bd158619f93ef2831037e01780df0ac21742257c6af098e117c25745d18ba228bc263845f0a4617d4357813505da19fc8058ff9102e1f4c40687af0976140419c833f05ce2a8c155837d057e077c46045f58d8e176692e8b348ba30cf429644f58dc20cfc27a4561805e037c2e88157145e148c2ec85610672402a2ecc4cd0d8e2d143638ff9101e40bc4068fd31f56202c7f386d910c63e6c2ad8853107219c4091849302520494246815f0276053438d8339004e173c8a888c9118a430c061861d1675174606f84cd01b51586263845f0dd2144434584f9244a29141938ee3065a3c3206dc0db0a5b3f7427a44fd867e2d3227acfd906ee124c24390a489e725b41bb44d5868640a48058c58895f0b9c17682f287d31444345847b1cea0e5c1f444699ff2203c81790c71681037e2e180de87f71b9c23d868b098e117c911939b021e) (ReplayFast.packedGroup 6 0x3e7c2648fa32746168c4f1833913b21c5c0578851269909564c883ef140101a61ba801706e201a488782f480d3037c22689bf00fe037c22682550b462c6c219806908262702034c07f0b462c6c3e7806906f9095603f84c1089a037c2258375295a130c284845f0a3a280443f84f50a5a50744ee83391682055c22c80af026a19ac34791d7073251c442340df888a130c1b880d101be0644873837481bf130c2848433072a037c09a8375221e112ca56845f08ce14741b882710cd640549b18afb244a4e6c77c86b90b3212ac17383af067214b41bb87cb0f9a1f3c3f48fab205e057c09d80d300de0952138d19500fe13048c68ed722c61d9c3b5848f21a23eac3d787e304fa09dc138815f0586135406c83a1079909565f68c3f04aa401a0a9c3ed02a638e226acc4909ea2f9a06fc13501a20dd4a5684c30a12117c28e81570dd241ec1af84592596308c06f80ae895f15542b444a3870e15e2246c22d110d0d3e28d834e8913128c43d446d8dde136a1d2c02907490e46071839088d714ac03f40178d7a005a215c0f30fe910a601393e0883b130420e433d867a2e3a20dc57508d90f962be83e4882b26d457980d719950dd61ba923487571c843b2439580fe1af4230437588960eaa098c395173502be28484c30a3a117c91280af06ea4d8c0ac8131073300bc35c839887e7035466a43ef868a14b21d5c3ef07e60eac03f8b511f3a2e521fdc3a926550fce1d583ef077e01fc28484c3089a111421983f31f3a31347b88a0687e727845f98c0d14262faa1d5c3ab077e2e4a1d5c37107e603440c883bf00fe465c3e78b1b0b4648ec3f3827d01a20044284845f07f619ac7168763074602bc1d587c9177e10ac1b2836887f701fc260916321a10fce1fd818b07e50fee1f783bf16aa3e7c52043ef87f60fbc1df841517250f2e1e58412882b01fc1df8445082a1a744268b6e882b09f42358c4c87f711341f9c3bf13950fc63208eb485773ecc15d43ef86e2113403f86bd03220d8c37781570a3a142422f84f920e60fbc1b480af237a18c434443bf80fe0e5e33b848909c6166c9aa884722c50dee0c8923486f30ea42e24373a1f23ea203fc01700fe112c22689c90f6a510c037844516d909ce3dc8bce84ab134420d41538a3e1ae49cf40df812e0fbc3478ee680ff054c00b807f01be42e451f407f80fe09520a9c01702a601fc06f825520122d4a0a9c15306e242a203fc27301be01fc82f815286d7138441c430f98d22f3c546910b18cd0b4e0088f6e80ff005c7fc880b1e220b4c03f8b5285a7005c51f42cb8d1e3bca13ccfdb05e909ce0088f6f02a7037c84a815284ab005c5cc4153802e2d0a06fc017171501a613e89cc80bb0b7c9ee402f9e063b8c2a84017805e005c02e837100cf43e491a402f805e019c02e8a3900d245ac9c540699472052482f93b31f21019e017896500ba00bc51c401780ba005c0338069098e1444345847b1cea40ec2d7839702a61abc06f860510ad054e73a8397098e1a2c2d78511207611ec1b8819502fa4e6c91286050bfe215c374857706d64a1c70b8dd5057a3812034c05d04a9019e00b805d005e019c4ae806906e2065485e8a3d08f639d402187c90d161444263922506e209cc165815320123fe440b87d304f20bb450642cb88f639d4021868b0dd20b2c1bd832706420bb49f4832d16260dc419382ed29163ff46fa8dff057a373a165c6e905963a545188339065a0c82034c95d06e228ec0a4827300d20b4c5ed8f9085a71a2c3c94069829201a41a28f9080d32c9c093806921a212fc9e68c4684e7417c139425586e22ada033c05d002e00bc0338255217a0b4ca0e8a3285a705f452142cba6ce1f448078d43279a29f212ac17d26da293ca0e8a9082fb39d41cb847b0d16144426386ab223646a4371915904c21b5438885d71f7205f4165939b0aa105f6182900c82a7140477b8a68802f017400b817d04aa054c280869884ab054c85e898482a728ec0a9830e847707441d0417d805e017400b825526da14040a4823b02f90956033837906e20b4c2808373077e295452b91b30cd609521b9c371077e1b1c1b943bf898e1484355898927764e4406f86851112188a169c4c706e20b4c44d889d0d5626249dd80df19c5019e0338a4d212a2a121bcc379077e14047d18b4120d605244eb81270976422a1dfd36d06f328ec2808379212a26021bcd095130d095612a871905a61404814898707461b6c21a8a49073a14a4525425589aa2932033c60b00cd037e263868d0b6e1b5200bc05d01be005c12a433fa48606ea00bc017067e42f41bc83450b724e3425f844718890de699f8378867f0dc40ca833f077e29047fc88170fa60df41348ff9101a14047d5880b0fd212ec42988391182057c24884e100c6027c9ca844308aa29d40388a10877f005c1dd433f802e0bb419f43bb95220684296433f867e05f685e817c86f33fd4635417da68a3fd40be433f85a60dcc19f902914650dce84a8a56867f1b1c52a42d385a62a4200bc01702a7417c0a9401786e2262431286270a061aac29084c708be4eec342868d0c46005c0108139095611541df433b863a4504191431b8c861d0441d84df2055095602e8371032a095418d90bd06762a5454e8ff90d8e205c52a87d305da09e450d433b947a3fe440b87d3101a)) (q (ReplayFast.packedGroup 6 0x12fc0378187065229a40a793d305d6295a0c0c181148206040d0811b059106860c08397153611144b8899314f2112c5498155086629fa0c0d1df031a48d2098c181018204c4012414d821e488a098c131029a01a408d84330896005c6198c210c3221120a6c14d00d105561d88154829b1b64a50801716b904c6098814b802e2d92098c0690262052c00b844d1379052e225814b088a005c5ac81350d5e3c2c1d78507002e01bc0a68155086643b45ec41558c320554249903d0eca1d9c3f48fab06d610620aac6d9230e1c6c2708f5110c905363578135295a0d7c9cb81a0829704d4a56845f0996147400b893d0296055488c83a317ba1a140ab867a8297005c49e8507295a304c03781a121da2f72098c0690262052c00b844d13a227ac22289e5097e1b6400b8b230eca3f9c44f843313cd052e28c801708ae11444e8843f13ca04ac35389e7097e0ec459183ab27a504c6034844b0262111421986d9002e052c5d68c0f0d4e227c30c886510ce186c8179187090a2c8a0a5c6d90a32005c25f81b1175e24cc49a812b0d4e2c8c9e987650ece13740a5814d1fce1ff42cd8ebd0e3616041d986710cfa028c7cb41b180de03440d5c6190c66371c8b88d048263112c36c8017127e24ec5a0812b0d4e1114609903d026210cc60e41a186be02bc335859b28c1061e6de917119fd0606091801718760e5c61c41318a0e1d943b38fe71fa6166c38d86ff0ce2280a091c01716c643f45b240eb98d209cc5ff40e588be14741e085a307f63ad206fc01716c1036e0c6838e8187025c19183211e16085c91286b9216502fe00b80be8183005c5af40bf948e29643dc8a7280ff4fdc67f4069802e2d9a012ca37002f005c85e8069091e1b8c01286b7002e049c0a491991f4101a60348371002e049c0a480eb00fe4cd47d08345164e27f4052879e804b01a49b68017804a02fc060801100d2005c1b888531d2a0dcc0918339028e06040cc846120be414430a80c2817f009405f80c106e203ac198846b102e1f4c4068fab10163f9c407807f0a02214c74a925d06e60df40918493067224bc58d90ab02be051c13481e5055e061c06c871b013e45fc31f916915d23bb46d0932111f902fe01280bf018311ac40b87d3101a3eac28080eb06fa24bc0af80d9143e4d9c51e844f130902fe0ab852308d6205c3e9880d0f5e3eac407807f0a0203ac00b93991d2a0efc1be82b9067224bc58d815f04d2018c2ce839502621ba447391dd064e0aac15f81ab25560b5c106402580d200941ca83ef221e28ea012c069077601fc00b827701b6085483d8fdb00d20dc40cc80ef0182039405f837707de1ba41af81571846148c075807f0982144447391dd064e0ac401280df268606c4138866b0b3e491c42d40df81b6085403483ef0dd20d7c0ab80eb0a46239c8ee83270556144403f84c1171e037c335909881d70a0c23588170fa620347d5880b0fd214041ca81a10d6e123c371806906e203ac0ca807f10a642f474a925d06e645941be8491067224bc0af84e10cd609a4398806301b2027c4c29395266e1e4c52e4283834203ac1ca807f098201a41f6938d20be4cca0d0c06906e203ac0ca848f03421404235880d1f56384c1968944834301a407581a100fe13049c6852d1521068699f81a1152106c603f84c109264342075c395091e06c409a801706e20a0c19e947506ca185416180eb018711ac40587e910a649741b98491028e13840c380b9018610845a54373921a11aa19ec28308d6205c3e9880f0fce20347d5880b1fce01fc0d8833d055e1a7427a90ff16a20df4855863f22a50cf69f6848e85870a0c1ca813509910a0e1ca828305861c6426682148587123c1b9839484ef0ae433c827681d704d41b286b7272e1b8c196815720f63f6c19092bd018602fc07580c101de0be41588217018e0b0c318428383620e54034801706e206644418fdb042a0df47ad87cd028e3eac141942b05710a0e1ca806906e206647ed821506ca06c44418f5b028e139ca3a8395026a01a41b88199030a02e403f837d0f9e40bc3f387cd1f561f2c3f48615036213048689443231a058c58d84910cd613441d384210506168c4fb4283884e30f20d8c48f072a443c31c8135044601a400b837103620cf415784c901a201fc235880f0fce1a7487f84f5102e1f4c4068fab0a020df446688d110a60494094892f02be058c0f28027029a0a0a264c06906e20664235880d1f56140474a8339211e060219ec371002e01a41ca848f0362443c10ac069067a14b45c741b1a21e0cb4374835f02ae41ec7ed938106420c8c0cc82b30562085414a837701ca03047d3802503620be2247c48f072a1adc1f78e9506721c92247c39507de123c098d0bd148201a41b88e95215204c2247c3ef288a01fa06dc06901b62e3a1f7c069077e2e32141d17905050fb60348a3a87d30fa45e84377818e030c281862c86eb160c0e186c90c3d0dce034910f171d0b9e3998608858700940d8911d0b12083213bc50504ee01fa13ec32d282a4e042fd42779f8e124c83f4271a13a1b0a034c07f00d2005c8e282b884ab172c2e68eb481bf2c248eb4069888a11341b884c306ea01a41b980df0896142403f843304aa09c47ea898d0796263a138c44b01be01a41b884c306ea0dcc12a94ad00fe22144cb89f50292) (ReplayFast.packedGroup 6 0x305421c8451183e0374618413182ae1ba41af8c23026a14348f5851d0446005c22f84c308b2239c098866b0d1e0e6415582c10f661ebc3bc876d108e057c8c6813d814a27b2098c4c302ae0d7c91291dd064d048e11183370662005c61c8123089a27c2091c0171292251c286851d014a1e7c0af8b0714e61dd4613835f02ae04d43f3902f08be130c22c918d027619ac0379225183211dc1cc40e1804a03042268223066e143428e83310dd2005c17a8fbd0322055c1fc811b192613e41fb8d11014a27444e183f50f2e432a067c1891fb502be53087b9149d01a67088e4a804b167c067802500d2048c057813101c22e32098c0cf004a01a409180af026205ac480814282632e345c5930b0cd61e4a067c02500d2048c0578ff526ae2e2c1759318815f04c48ef80af01c204f46de83b9075a25c40b580cf1af210cc9b7413d8a1202bc78480e112e20ca41c583811396049c5aa908506961c742438e930eca1dc443b813c815f02bc0b1897102d636f41d683b9019e35e40c189c908664f120c1c79f25e604cc74780d5137502be9f684c30a1248fc23e8b97017e4c2c0a1866b067202bc5a24163865e0ca45cb92f316a904c60a4883926ae477c3b887750ef614242618f11205e217c89d882f0cd638b4912922d02622ca41778820826325c40938182824700940348b8f0262048c17591df026225c40b1832f1b7a0ee46de82e9156a06ac4e6416392e2130c284922d18e2281c0b1818b82663a3a070c32f01c104c6091813082c70524260879f01aa0364777413182622d1c0968b5682634fb45cd4123829220e48ef87710eea25c4788902f024e273481e91c916e210e45be4069804a01a409880c10246058c08d825502d6005c0a58fbd1fca0644220818a84ab005c5768b5c82c705ac0334143824e0524424938d09a6436a091c01702460ae48668b628247049c00b812302860ce45b1869d20de19ac0b1834b1691058ea56832d270202ba0a1c1270292005c42484d31dd61a745b14131804a005c0348131017e2eca098c2f5026205ac00b80bf0f0e2eda098d2931fe9039697b8eae817f052405f90530ee242aa070d1df05d60392021c04308f502fe1a6930c804b04c401280bf147604c401280bf0b3e477c070832f05d6050c1748dbd07720cbc12a80d1089e058a12acdbd155a27140d5c06d1dfe33fa0b1c9c5286a2e3c5a78b8b17122ab45ba84c10d3a1694598895e8287144422f8359026a0cbc29186e902ae3f6c83d83210312025c16d84ab1b7a11bc81340e1865e03848ef80e59b7a4f5c02140e1a5aa09cc288832f06aa055c6de943f204d02fe259832f23be36f405f93d705d6010e73a868b201a010c67592c3165102fe259832f23be130ca1c8dbd07721a1c4b8850d017e03842619439065e0ba4225844504a9038619791df246a130ca1c8dbd07721a1c7648ecf1d4a4fb4906869d070a0bdc75780e1241a130c286844b088a29440728a4881c33a9409582c720de399c33581e9165102fe6de8a9b132e02fc1748eff296e287205fcdbd1d92295c752812b0d3e0ab483791e914d1009609880c1017e0092061c017131606447de8a71163e1a745368d1d14de21342228a6a817f005c57580bf0286473c226801715d602fc0858143018603820a1c1350a3a005c575832d0286046c649816309961abc2f082ed09560f5c66e84450356267403889e4835701bc0368aca82c7005c15c81630882115c22981ab031718cc13b8dc682c7141400b818b02c62c7c2288bdf13da21c460a41ab802e30e461a86c11831058e282801703162c7c5ef89ed1862053c370816322021dc43ba806f1fce40bc60a908d09261c6c21c92ba8317005c5f188f11871050e00b8aeb065a042c91a818b01c3050c61c89ed0896005c6188bdf029e11142198c1501c2307c09d91010c320ec43b284d11e4d050e91a818b0a1a005c0a1844b050606ac4f542838d3a042c00b84450866038409d87650ece3f9c7d590ab04ee1c6a0a1c01713e2112c61a8283073a38b433582c3109a124c0a14283802e0a0c161c44518310a0e426849307a109de5b0861916b506ae2618445086606aa061d4ad098604d4286851d0dd2055c22c945906be41ec95c80c284e3053c4218b5c835727941e589e681c3005c0378c1517ae304c607895f01c22194268877281c31cf491892d8817f143407080bf0dd20cb417a87111b7a0556345811a81c30bd4070832d07f2473a070c2f50bc2005c0aa81ab173a27440a780e117621414880806f09ad038600b88ff01c20bd20d5c0170f722d220aac01717722f8c095814f02aa309ca18942a82ab005c4a480e18a1a14740704131835604c40aa8a3b0b3e09c413b82eb04e509de1aa832904ee0e3c14889c484ef06244e2427185d609c4139d47b169d09c6177832901a236f41dc8eff19fe01b45564215a28e40f20d5c13102aa06020d0ca8f152243f45464187963a26dc6014181971a0e5c5c5415583021bd40aa8187089a26520c3c44508962a540688a9d14f601bc21981ab150105560c086f5034205548ef8971130905562258187145611142198a2502aa289a0c3c44523be25c410a8329030e01bc03682ef141d085621982150f720bac5a08a4902aa292a10aca5d14b6055453141b18a1219d20d0ca3123be25c44cb844514fa))) (q (q (ReplayFast.packedGroup 6 0x88c7c785be83831554747864104aa399c0ed857f00a239ec07cc2431f1d013e7598eb71d6a3a3c65d8cbf1d7203e4733821503b606742be85cf0726155432083e5095e0f1c1e1882d10621cfc79c88030a6a209c3d681c10386187c35186df0b560a041a1804f237e451207cc0f9006e015c0f58074842b088c1b085be80f3014c03c41bf87c60852028c5d307d61e8a018ce4b00623adc74782330abe16741418e6703a60c241a083a10f121e442588f390e7e503c75c805104be082c54f405180c632ec65f808f07a635e4026927300a206fc2c283cf0fbe1ff416782cd1d5e0c54752428380ae07e41414365882218c21afc4310c610cf62ca85e3084e49ac0b4905f0c6d0c6ea079385095e15742ad8e671d6a3acc75d81ed008a4bea187d4011bba467c13942db87fe3aca164d3b711d903be0778e128587104431042158c9e0852155c0f11c2500062ac857f115a208c4128f390f16070c0008ec6800749ec0018ec6854b33fc75994010056155c44b91e324f10a0e01980f9254109ce31d927683ab07542f840ed895e3ae203cc0ed00f109560f5927e842b16241028fce83ab174c73d4153810602040a98e7a839b040470941b181ea384a0d5c25103c5061e67f8e4b03c607542b2903f1ccd060e36681cc82cf2c4412d891082c73ecc75940518b0e01440e1416181ea351a0a9d1c71af1050e2138f06827f500475a4071937e01c44cc407f83b6074c0ec8eb500fe392a09ec19b1c9503961a380e4826308ac6a74123a5ee033207ec5e71d9503ae320855528cd038629d85470c2502be44687bb044a1efa034c06f097e1f848178214804b008c0338025044636f408d83ad0a2202bc07080690076045c49187c9022612f4487891101f6384a070c02500ce36f408d8023015e1134288939b07720eb465e8cc10446005c6178939028601a401d80ab0892248c3e4810f022630447258ea5165212fc15e846f0d161a3c61582f523ae054c3f38c1b082630a414d86051fc626ca034c2231a9e01a499085f91c9608ac10e8e7a80d3088c75b870f046e01a2057cdbd023614441d6822322ba353c05280eb015e03849908e4b0456058a070c2230dca1c3c38980e113b63c8c2f28383015103ae6a78cbd044648d415d8e4b1a8e08dc1158eb71cf64c6c1fa92cb071a0642070c22311161afc38a86e90bc902fe11182a48047019c65e8cc1004a088c6de811b027a058407e8187004602fc74781831c96351c119803b1d6e143c29e87c902dd02fe1d6811b197a3304111829702ce045c3e481b50226392c59481ad11021a342398ae10bda05bc75b4023830e03f40b0802500ce36f409e80231d1e048c07080eb18c62a3c13780bf262d03ae6de8223072e1b64630813f0bda392c9908eb681c3447c0c480eb071e43f41ac83e8804703f40b0802500ce36f409e83ad04460a5c0b38117036a044c0118e4b01c23a92011c117273606241bb80230c56480c0984167844600ec02081671a9d061e22780fc83070eb411193211d9a08742df40eba23e06240758359071d048e07e8161004a019c6de813d044631a463581230cee062475d80231c2200ec6a340fd804a019c6de813d075a046c111915d1a9e02944fe80fd0a7a101c0b3ce4b046e08ac75b8163828a39ea0b0c02500ce36f409e811b197a33041118017185a30bc28390fd0db230ac0b08c290bda4e8475b885d26421de4725850f0a7a184c0b785dd028e39ec115816682c3005c6de8143015e0eb4111829b0b823a3c75a81611c96244411981451d6d05867d9820108aa5004608414384462b340d6851b1c9504f61d6811b044648d415d844d22ba04f41c68d46827b088c08d82bb1c960eb400b915d1a9e029411b89f113de111422584331d6e141c8b889e513d6279c1ff94010c320ec418d413187d231aa011d39b022e008c283862b240603ac26090fd030d02be111801713d206640528d870216346a033c0670712437c0338389004a02bc91a82eb05d20dfc11184a302623644909851b1bb606b41188a150f3e2b7a070c2bd035a2b8450a8ae302923f3206ed37b02dd02be057811b23aa019a057c02500ce0374111845f01c2144405784c708f61a2c45f922305de043c0a140af865603ac2609405027a02bc98a938c815f02bc548413d8712484c09840e1827a038426380250446117c03380dd07120bbc1a78d9107723b3c0a1c3b906fe0e241de8131194a376c089932f035a381c6f182c7157104fe283823304621e1437f413d804a088c19a80670712480c09840e180ce03740708123061e0e5c2608bd1027e2a3a091cc6915224d5c63540e180ce03740708123171643f45c641319b22128c20f81171bb600ec1188d22824700945e98c6918d6113c632869f0982141c33b85ed0e0103860128223066a019c07080fd014a0e249018d911eba348a085c3ad22b903f64fd90fd13f10386634839718d503768ed81b125aa030e28484c32459019e01280e10182088c198833701860bb47de850d0dd2088c97080dd0322019c07e8107023634446d782311b350376111850d0dd24b8428e801702ae5164085811b1926366c27c81ad07ee105c4ce40c38246113406e8223066e005c061837b05722c7c09e816081bb088c19b833120f602e400b813105722c7c4f680a502be1dd4817813b00de) (ReplayFast.packedGroup 6 0x190400b8e67005a07447258233073235e4071830083ab0f1475a8eb701da3a3c3208555002e399c01681d119fe0834025803d01ee090c1e9892301a2246c6bc914d0cba3ae449f83f91866173c1ba834321f6519a07bceb71d1e190400b85bf03a903b60168207005a33fc0fd80f71a9e0f1475a80171d6e00b40e88e4b046e509c575879104ca1cfc1c98d7900a603b207bc3c51d6a005c75b802d062a03dc0fe803307ba392c73d822d15d60a3c0238eb90c76037a18aceb50aaa074402383151d710fee74780171d6e39ec2df85d307f50f1600b841d1d1e3adc1e28d4f046a00b4575820304cd0f1620e802d040610047598e8f002e3adc01681d11c9608cc0cd878b0f4e09fc70980d103310a4e149820b19fd0a4e1198017078a3ae43278292822b005c0e8841f1c96081467f811501ae39ec14387a90e724e1407c8eb8883f005c11982810f521e9c39c8809216e49ca20ec20900590e4ea13878f0ea608dc0148392882f35dc1148d6c87cb14cc7a143d3811e090c8fd43b789f20c5c04c863480a7014c93543938102034c05341c58dc648020e0c0a5138d06e62998788833b005c4de407f81fe109c1db4079802e27aa016c02d1d6e399c74781c500fe3ad432081db033a0e4c01b81b9153e105c6a78263038235e41e980791d720f041f244179d6a07140ce804f072506e60168e67038a01fc75a819d1d1e3adc1c98037044616fc11a81b9161e353a1c9ce8f03b63adc32080171c9608cc54f826700020a041e087a925ba1ce446b8d78833b3a3c0ed8eb70c8222cc00b8acf115e15542bf8cff0726105c54f83c51d7206746a7826301b2009c2f190bf123235e4a00926b0aee4ddc82a8fbe833b076c54f804b1d6e190445885550afe067401e824325f639ec3878ebb0ba61e8c57285db28cd105e7478eb7044616fc11a83ef9a9e2c3c95743939d6e3a3c320839280ff00b473381c51d1e3adc03f83ef19fe105c557863d037e3ae220bc3ef19fe3adc74782cf00fe2a7c133840100623aca1f7c1c51d1e01fc75b82cf002e0fbc1e28eb907d20f041ed8eb3126e353c06c80731fc2108a1fdc0d724c90fbe75b8e8f059e01fc54f80171c96097c0a887890f163ce43d393851d7216240a18d7901ae09fa1f6ceb9078b18f41d342938b12050a0e2ce8f1d6e18e40e286bd05263ad432e857f0aaa076c89285ab1af2208c79c879d07da0f141e9804f1cf652046a743ed8faa33fa0e2c6391d1e3adc1498eb50cba15fc0ed81c5078a013c6a78235153e098c1e988d91af10f1674781db1d6e005c7258233153e097c1e98d7907333cdc46b41c5889e18e41498eb51d1e076c67f804b1d6e155465d8cbf002e0e646a780d9004e08d44d289a112320a2428084b9078a1ea47f58739101610740e2439987323ad21c9ccff1d6e15547478e4b04660e9454f879104ce20142d6838188025002149ce8f1d6e005c149838119fe193c75b8e8f059e2a7c31c80171d720f8c93a8d7900f24b7401b826687030b3c31c83a70c9e3ae2167c223046a08cc6a792b11c950a4e03f8e8e847300dc97d41d59e6e1f52016c8f90726113c31c82390d7a0fbc00b83fb1a9e399c75b802d1c960a4c32d8eb50afe15542d588251012075420f899c83ab155405282cf03a900b631c86bd046e00b41f6423987de0fec6a78e671d6e0e0421583930266105c068801715a210bc03987450e8e1f5c2118eb31e42088c11c8e7b0a6603cc6bc442b87020fbc00b83fb1a9e399c75b8e4b046e509c54f878f0e9210ac068829115a210bc20b8073809601ca217c017078216a4217442b87260e062278380852718e46a78e671d6e33fc013865b1d6a15542098293153e3c8405294011231104e00b8aa487df0fbc20944218226206a209ce13020e104a20cc38d054d0fbe733841919fe07341f78301083f0a4ca36441983ba0fb220bc1cd19fd104e09982a687df399c1f78e4a836f06dc0da85391631101e275917c87f703fc1c043f9802e30a21c0c38106010fbe0eb83ed8cb63ad202fc05f1c650fae2ca929b0396004c82f863487d315ac79f43d786fa4bc478d4071a8fa01c2016c57f0ab216ac90c802c82db117c0b643d5a5ba10eca0443a98a1e0ea21e5d05f24d50f1e1a4834d14c50f0e2919450877f0f5440c43bd806e4ada022c03d008a103a1ddc1a31dea1cb492681b30bc90ece25084f10e5101ce0138072875f0ebc66680d519a50ebe06b80d91a110eae3ce881e874f3cdc9c241838b1e1b4c0c143418abe3c7c0a8418781ae20d2031c5d70c9a018c0f181870b120d7a135c7390fa9014e329842b02864ddc2c89172808f014c725803d049e0d040298e4b049e011c67f80f703fa09aa023c0531c96093c0238e67073310046f58eb2808f018c2ca81e703963c840238eb32802377401587dd0e9601cc068826b8ca60a8a029c37d1cf608b41ca8cff2502399c0eb92811cce15fc1be8e7b045a174c3d08d7900a6109c1354395874a1e3c3ed8ddd08023aca1c9c2a707030e34375437d8bc60b321bdce6706ef37ac16d437387fe50021b5c4051a9d0d0e0ce863b0afa173c93894670f2a20243ff866d0bdd0d060e881b4862b1004187ccff061e3aca167c1fd0472146c6de42cd847a47ba12ac3911af108564108eb28383035485f404f9d6e3ad4200804f0382)) (q (ReplayFast.packedGroup 6 0x78467f8eb50d660e3c1f18102807f392c75b855f1d1e08cc041801715d600fc1334083802e165493180311af24a3c31c8cff03be01fe0148186807f3adc74782330abe005c75c863d007e2b3c027c65d13e610041418d791d6633fc06b85b2807f3a3c0ef81e10105007e72580030002007c01f8595009e0a2c14c83bf1f19013e75b8003007e0df46a780010b2a07c467f81f31d6a07440278f8d009a0e4c6bc403f800207cc75a8eb71d7218ec2e781d1000600fc8d08d4e807f08f407f803e809f074400b829b051e00fc0238aea803f0004001801f0ca600c200fc133003d011e11b8d4e803f005c5528eb900023adc6608cbd003e18e431d8eb50b1e4ab41ef8489009d007e0008e4b0006005c75b8cc1197a007c0f1928f251a3e242cb82e3059a19fc6a7823715d6011c0e682a6808f0a541f0807c803f196c06f40039d6e330465e8001000618e400f80471d1e190475a81ed01ed011e00f80030c72000409981e711f20a9a00fc0030c7239ec75b80011c9608b400f8e8f04be190475a81f7002e2bac54f81df19fe4a7c1759322803f392c00186391d6e000400f81d103e607c475a8cff0c763ae403f8297008e353c1c98d79084e032a03fce4b0002007c0f88cff1cf63adc11681f31d6a005c575839504c9013e172867e803f04cc73d8eb71c9608b40018639002e2bac13280ff054d000e000804f03d2013c0e8801f1d6e39ec2e980170002392c116855f00fe3a3c00180871d71000e14087a90f4a1e343ce8002810f07d40e88cff07f60ba40b48d7880ff07440f8834119fd013e73d80171d6e0004043807f1d1e16fc0768263022a498c6bc87eb009e1e7475a87a505020a140f280d1222633fa08ac07f1d6e39ec0438e8f0b7e03b413180171d72013c75a8555022a04f614087a71012503a08ace8f03ca33fc00081b10779013e0008087009e330465e80f681db3c8475991ab0229013e03f85bf1d1e021c73d80171d6e000409e826301da498c6bc87eb0f3a1e9414280d719fe193c027413d9d1e3adc2e98f211d66157409e92631af23c5c3f5413d9e423acc75b865d2562045639a8d4e81ef15ac019c0332559021e75b8e7b0002392c116807f1d1e097c54f81df03c233fca398eb480ff04cc00fc0170002007c0e8807f03ce07b40f585bf19fe2bac1fd82631af221f432e80de80ff007c75b8e7b002e0004725822d15d6099412f81f303e23ad41ca8cfe803f39ec00b8eb70002007c03f8e8f0b7e2bac131808724c635e43f5879d0f4a0a1406b8cff037e013a043c01f00fe005c2df8aeb04c600f47478e7b1d6e32ec65f8eb925f61c3c75d80ed185230cc28086f90602034414287a50f3a49ec044808709ca202c7fc40ed87361972041ceb5251633fa03fc01f1cf6037c00b8eb700fe353c1178aeb052a0c0203fc24f01fe0a7a00fceb71cf6174c00b80011c9608b4575825f00fe1654940801f039233fc82f834103c6442416b865101522f7203fc0171cf63adc725822d15d6097c132855f0ba6000403f85f0803f392c6608cbd0b2a4a040e48cff0682078c328801f006501fe75c8eb7045a20b4418879d0f1a3ddc6bc80e71eea0a9c75a83d5074a33fa030c58f24b1017e1f5844324d1014621a9268809b0f2c0b440338b1e4a24030805e806316541f58f8c805b497ca3f4005801251a2000c02d03a23adc7338017009a3a3c00280011a9e08d40188eb50c820e646bc826b006500c675b8e8f1a9e07440188d79040600ce75b8e8f1a9e08d400b8e4b04ce509c8a6878b1d721e9c31e8280806308d400b81d11e921ea43c694270406392a000ce8f002e399c75b81d100623ad432080511af201fc00083d30486038c8a683ed19fd000675a8e6703a2392c10680e3006600041e0917680ff07447338e8f1d6a19040288d79044608cc1c88e4b19fe37ac0b14051802e246c1cc80d704460d8467f4031811e3a3c75b81d100a218e431e8eb90b12178c0a18d7900a603e474784011d66005c725819b0f161e9c13f80d7006233fa029c2230439014674781d1022a35e410182931c9500160268e8f002e3adc01681d11cf616fc2e980051a9e020c750848d226a1e7472580d90f4a33fc140820507e1001602685bf1cf63a3c7338eb7005a07440028eb50afe15543208050800b0134002825f040600b2002c04d0b7e3a3c00b8e671d6e00b40e880051d6a190407b839904aa33fa002c04d0b7e39ec74780ed1cce3adc01680050c7218f475c84011d66014c6bc808b01d2109c8ae8f9323bd014e2df8e7b03a20fec2998cff0f12081409e40058ba6005c0e882810f521e943d387390f3a20241088005216e070a026c0ed1cce3adc01681d105160a5c20e8eb500fe39ec01f8d4f038218ec75c805324c235e40268e4b03fa33fc06989a91d6e17b44e585130dc90136026857f03a23d9ca1341c183a20a2c14b803f1a9e0a640e08af4807f15547c783dd1d7200fc019830e80ff399c2bf828b03a2075431d8eb900fe07ec725407f8ba608b43d0807f1af107562aa829705160a640e88af5045a08bc7258d4f03fa00f41c091b719be35e203fc07f091a353a076c0171cce3adc01681d1078a3ad40768e8f0c8207546a7823515d6099c135c201002e33fc06c828904d61ea20eac3c501da075402781d5078a3ad475b80ed1d1e) (ReplayFast.packedGroup 6 0x33fc1bd8000800735e40e88cff000600ac0f68001080a392c0148e8f01ae005c6a78d4701023d243d3874f014d00ae7478d791d72000467f80d70092005c6608cbd1cce160c0b1822301161774041901280073a3c67f8d7901ae01240e8804d0006399c0f680011d1e005c015911d162210446a78d4702a100ae7258e8f002e3e54488840104fe3acc68f87a8800735e474785890002175c2b28cff01ae01240e8804d002e00ac2e280cb034e035432485130006031c21b887881ab005c0008223049609140b1827f1a9e392c29893af0f51032e74781d10117000420280ec809b04cc02640838a2600c202dc0d306d5014667f8d79009200041ff8eb32802020a026ccff00023a3c026805103ca195475a405180a23a3c07c8cff0002016c6bc816701aa03c44cc405b809a3a3c09e8eb902063ad49e882a480a33a3c67f800102ce05a475c80f90196016c0e8804d0c723a3c67f80170002045475a857d00a2005c2ea9169050e353c3d2808b01d2200c16180c882d3032c0b480f8819707440268e8f01f200046bc81f71d6a04f40c3404d9d1e03e467f8001009a3ad40f280cb030602e493180d51d7218fc56e819b02ce268a0cdc18904ea285a0c3ceb907fe0a92065c00101f2060c7478cff009a3ad40b38e8f02d23ae431f818680a339ec9db80cb0446014472541878556271a0b4c2e902d1060e7478cff009a3ad40f28d7903063ae415283ff0001060e67f8d79009a03e42ca80010bae3a3c06b80491d6a079400b86310c5e104405e8b11077e054e6a7822302a302043ab8f48817b3a3c00b80011cf6021405e87550f4a054413f404d81f2330465e80010b1e159402681d10b8e0bac0c1404d81f2013467f411583ee03e2026c58f009a35e40fb8f24809b00042b2858f1d1e005c06b81f70b9204543a487ab009a09fa07cc00101f2196407c86391cce33fc00b80011d1e07640a98eb9270a3ce43d28167050d054e07c813d8c960002081c655000103de00084051a9e33fc06981dd01ed03e609980f91cce33fc00b80011d1e07640818eb90b064e143cd880502a63ad431f83a7027a154c2b7940124f1054e74781d90096005c0008565030e04f6000804d880a013400041039cce03e409e8cff1d1e00040818eb50afe054c0ec804b002e00040c3c16302cf03641b541639e8a070a0a9c223229a05464888b2511d9040e0818000827b33fc74781d9002e00046bc80d702a23ad42b2813d1d724e1479c87a504fe1014026c915009a351a0a8ce8f19fe035c0ec80170002235c3cc8f390e921e9413f8167044633fc6a78d4724123c84a00413d800235e47478cff1ea600ae1e081d907b6045475987450e8e00ac79c87d724e614c41cf40f99cce33fc00081d101f204f48e38e7b04123ad40a88eb9030e353c0a98319014a058a0c3c4050001058e67f80f781ee00020a8c0f9027a0004145829726ee1fd4213940b15de226209ec0010fe23a3c07c81d11cce33fc00b813d1d6a08349248b251a9e03640a88eb9270a18fc3a141518002175c21380c726ee415400892f70e5504f674781d1002e00040818eb9270a3ce43d284051a9e036413f82230591040e2eb8427231d03e667f8e6701f2082475a8377000103e66bc8e671d1e33fc06b80010fe2074400b8cc1197a03e417781031d724e143cc8f390e921e9413f8223022a4d1c5778513080a00c4076411587820f6c44b802b1d65040e2eb858906be171207cce671d1e33fc06b81d100023ad41068b251a9e03de1b9829c81db005c73d88ed07c90356469838e819709149db40878bae162421e8f52810740846ee407f81c6502202fc0b702b9015e2908727076d01462ac80291069013e097940680631774018882a8027004c30b404d848a1774482403f994e32c41188c7c80631ba410d402d806e00b200fcde71a35000e7d891428003000400f81e90002000c00f8f29009a00fc2ca926300624a6c0e5805f002618d41a9907b0a8900fe000801f00063ca47478eb71d7218f401f8aaf0002000c00f8f291d1e013c6bc89f31e4a3ad429b81e519fe00dc0dd404f9d6e0004001801f1e523a3c75c801700a2090c6a7804f042901467948e8f002e13ec7908d791d660fbc027c55d0c7a08d406a940f1e7a0a1201fceb71e523a3c75c863d002e19744f982cf007e35e467f80d7050a1ea43d3873910120c6a026cf291d1e005c026859524c600c446580f9075e017c4de404d9e523a3c00b8eb71d7218f45b08eb71e523a3c75c863d002e19744f982cf1af22bac1218d4f01aa0a143d487a70e72202401f831b19fd00fe1f186ba803f000c000801f007e013402785950bc6249c0288f8d06ae1bbc82f91ed077236f2028ce4b00a2099c1748818809f00fc0e88e4b1d6e007c7478eb90c7a08cc2af80170279013601f8e4b1d6e007c74782330006005c0008aeb04ce023c02785950c6a01447c6804d095207ba028c1d11d6e3a3c119855f002e18e419e8d7900fe023c31a859500ae073c82f8050809f007c00b8eb71d1e3ae431e8b611d6e007c7478eb90c7a00fc0e88e4b0466005c000865d03f233fc7ab8150807f392c75b801f1d1e08cc0018001007e2a7c133804f1d1e08cc2af80831d7218f4557404f9d6e3a3c2af823301063ae431e8017009d01fe03f8cfe807f00fc7258e8f03be)))) (q (q (q (ReplayFast.packedGroup 6 0x10c25d80e88087149406a803303323f6c07340338066502c25d8ff9101e40bc5918043168a3fe44068fab01aa00cca05835d0e6e12ec407902f1646010c05c89510022025405a8157023e51143e08b05065203bc04b40b993ae51144ea40b586ba43d4396862706d24b5c078409781da152204ac03306ba1cdca05801120660372038c49b0d623de2021c76100673fe4407902f09762c8c3f38043006601c404a91df0a222d0c8f4918c812b4f5c8ef404380e200cc25d80d50a023fe4406880f1f561f9c817925d1646273c4a88afd065e010c5d3918d23be24bc33583a325d9010e02191de80e300cc038809506b202e204ac03300e203542808ff905d64974406880f1f5640bc45c82e9012a181c387866b22ca1fcc4ef40959e0a02544a88afe812b266c97589ac80e30ba408a835902ae00cc19586e906460bac04a821706420acc83d9381026a0354291850123be144405e80970d723d54038892e812b0d6419581570dd20c8c83d80950169045606a82eb0a02497408a82e91ff2203c81785150fce49745648ac3158a1a748c68b1b109a477c33583a3157904564ef89e313ba1a7487182e9133502e60ab832b0dd241ec191809501723ab47f641039222243c6a340bd8d4214442fd82cb0aa102e617580b58a4647740a2821d11ce48543874033816a00cc7fc880f205e14547fc880f205e12ec5918b4505d22aca05ac03301aa272a019c0f901aa00cca22811f0cd6477c5cc8355017900ce08180f91ff2203c817880d1fa63eac40587e90976035428081151646511408f8951277e057c33891df013e00cc31c866b11d623a45a183a3086a41ec5b68b79017202d2019c5e90cd6149428783a316da00cc9d5411586aa035408f866b017a477a081c0d5288a27247fc880f205e12ec59180d505d626e207cd25d16aa03de92e944516a63fe4407902f09762c8c92e860081e311b44a9854881df117c0d740ed86d2199205ec4c70a1e02f40109222817b131c22f81570a1e14f470e9223025e02f41b440d581de03b417a80ed01de035400b84bb1ff24974407902f164650dc5ce40ef81aa0d7439b80ed2816062406e87c7208503b616980d481d3203c81780ec81ab113c0748ff9101e40bc25d80d5002e03b65918b3681d3133406a80e7802e49745a440d581aa039c85782fa81cf06247ed8cef286a02e4073925d16a1039e1578ff910164fec92e8b4a81ab062406a87c7206d035606a82fa81bb3fe4407902f09762c8c92e8ba7288a2ea206ac189286a3fc431981471ff2388c4068fab01aa3fe44068fab24ba20e460240d59072127a046c35d0e6d016e283805a804f18e4013405f811a017a065c0071d69031e2aa82728187001c7fd40bd8a3e1742053c6f31dc5025e2528096814710247b540a180ee2164727408b90b6224c42740879a7208dc71b4083898e1b52040d00310d5018e031910c80f347c4811406f8fde3882034c2271d05018e800886a80b71b740a784e480a30fcc66740498e0e3a6a019c39d00d1001e226850b000e132c916850b000e132c29781910066005c216943700921b8c0be8331028219ac1388b48809350dc1994007800e030c0038033002240cc96a40338a4a019a003c433002e001c2228049002e001c0c89235057200cc225850b088a01440158edf26760ce46ef90d914d5014600b807900a2304a003c19d002e2d8c00b844b006600ac887805b000e2d6c00b894f0fca1c5c82c8b36800f005c60e8b410a2e0ec4028869f000d016e00b844516b1001e00b893f127601bc260805b17ba053c870813b2202028405187650ed6133c3fe87e3024a04a41e783cd000e1684a1d405b802e4fb457580a521c10146037915a806710cc019404993da305460f914b14e100ce19980170056142c222905f0092064491a852f0572126c8b692970672377c0198a70809300ac377905f0896005c28584450a3a45cc0ab84a90d12128434d86b509f202e40a183e708da489c15c845b096a00cc60a8c1f176a145c1d8913f02561252019d12d13de308460b84ef176d00ae2928024804f09dc5b3400388be0372000c003000200a402680ef054d000667f80031af200cc014804d002e00040138049055206ac4ce402799fe000c00084051a9e009c6bc8033005201340158eb900920aa4111823f1cf63ddc79693e6809323e4001402b8052000c0268cff002e000404382a9133a0944031402980563ad4001800119fe00a40268017080a353c0528aeb04a2392c1d2878f0fb6377416d403380b60002014c003009a000401491c71cf600cc0f38e4b00920672019c0331ccd012600b828d01ce04c4575403399fe012c00180010052471c73d804d002e10140798d4f13d600cc75a837306b500ce00b804d13d2140400084051a9e07441348cff0bd216740ff86471c96279411583db25463aca014c0030066399c0f98eb503ce392c67f802903a20142019c02b1d6a03dc6bc402b8412000e0018e8f009a33fc00b802b1d6a0794552402b800600042b2802b197a3304019402b99fe3a3c73381d9009a005c55280039d1e33fc000816700060134155819c8007000c75a8e8f1af20744000818700563a3c67f8d7901ae01240e88017000202049dc911d16220efc20881528103165400085d71d1e035c02481d106ca02f2015c0031d6a) (ReplayFast.packedGroup 6 0x1ac0318bd1188a318c26c8c5080d7318492a8ea70ea21904754406581f20372030c0f900c22f440968a8e80c30184031c67700f212dc9b98b4080b700e402d818f000e0a44293405b80b6018c012405b80b6477c0358065011101ae19780b480cb00cc00c806524ba42f453240658072018c2278033003249740364063a3be016c831817d01cd016e00c805b01f2009202dc01901f2016c5708063011a039a031c66905d60e5c56f406197fe2f3c0728a8c80b71d8401c829105ee004439b91a506fe4a6c747804d1cce074c0ed8e4b27ee3ad201cc05b0a4a334401c80cd004900e602d803900b600ac03080630ec22a82031c05b000e0064162806505de477c1458cd10986018c06694390d0e0adc035814f055a3a7c1a48347153604ac91980810eca1d9c26987bd0f5e0c0c15f820f0c224bf2035c12b00d601c4532834d271a12fc2228be880e31a9c095918b000e01d2035c9e3181629a491981490eca3c44983843317e9018e02d80650073477c66882ef0032018c01c406580b600ac02d80ed058a0bda031c4c30a1248fc23e845f000e147488a80110e561cb403883ad27fa13e42ef83f520aa0fdc0d98b0a80b7018402d806300d602e48ef82e9120e24240328bd1065e17dc012406585d20bbc03240b981722ae2035c05b003203e4019832f03264bdc4d7406380b6018400c806b00c60cbc8ef8511230a0092031caad05de03745c68063171501ae00c80f9065e016c162801923be00cc288918503260dbc4d7405b8032016c19780e905d203bc2ec806a81df016c197909500d503a602d8061011300640449063004a00cc06dd25d012f42f45064089865e036c17b406b8246009202dc0610032088c07c809705de477c174805b17a201961cb8bce80b704ac074896712d627e45ff8c6724aa053c28386dd221a4f4c88087710eea120c240806b00ca1ef408687b100b60c0c76c82bf011219f442040e98256119c260869f01d248cc3b387af01ba0ab403182c1057e318c33583a107460f4462240dd81ba3002074c9fb13b6141c4db409781f22b04570814f0a0e20e436e87710ef61ef442f906715be0bac2128ab905fe1ee419c873715c5018604b832f00c2036e8ef80b58d1601d6308870e80c301841348097065e062a036c0f101dd018605a8097065e074400c80e900ea0bdc06d82d1023e112c03680611d1e09ec5c8406183a20bdc06d850d0a3a264c1a58b3323be12b491a838500c101b60e88c6d140a01b413d8da920b633d208fc2d113be299428a87651e224c1c2198bf080eb03a405a8019023e277c5ff806d00e903a607480b5005501860e882f71d162384172806102fe4b7a074c0b501d20456019802481d3074417b80b5012e0cbc00c8193022a181c4d7870f05ba03a208ac115023f4974012411581de1a740788a6117fa162c4ed40f18d3a140487190bd14c503be6039487180503a60e88e011bc6237c0ec823919cd02d604b9063016a05f48ef4097812e00ac04b80e901db1cdc1c28cf681b7001c06d40e9816a00e404b40b58ec202d2073c76105ed036e1ac80da81bb0e5c5ff40978032025c07c80b98ec2009204bc0190172025c1bf80dd0e6e019a06ec37f03a2128c01280112456435c5c68b4f167e2e2c33b82ad096e076c7304097817202d497b80968173006407c40b583a20bda04bc737004901d6280892e80b3378c05a81d71bb500662458019012e063419483550dd60e3a00cc097003225c48ef40198032025c7c5802a807314940114019812e006401c80591f821bf403a84451412049c8438781205e40f45534075934e3fd44c140598032025c28e8a670072132c03a838d06521114285807d23be14f419f881500b21b3c808407583924ab40e385370d5a096202cc3ff12b5015602a805900e9025e05c8097004902e60198097004602e417590bd01cd02e600c80b90a02025c06e80e901da42f454c93510ed22a5422a8a7a81db42f454e40e9a17a511451f40e79ff2203c81790c7146502e655880b926ae2aca06ec0dd0046140485e899300da24ba06ec0230a56203c81790bd072e14544ca40bd95be42f450c40b99436511450a4097a0be025a05ace1f071a3a6204bcfc100730bdc00cd3ed007202d4177801906aa0d5c66881a080330ca405a82e923be0bbc05c9227063a085c01184c30a120ca488a86ef0032025c39691bd106d02e605a82ef030100e605a82e923be0bbc05c8511285e00e466880bd204d00e605c86e923be14440b5845f05160ba419480dd0a3a130ca568971012e1a1ca0a827d0676091401c83211b7a05641dc881b1d9e487c2c6820c8073130c28e845f1ed20b6400a85990b1a00e410640dd817250bc05a82e905de481c05ec66b17162c7498840b9816a02e41ab8024817305ac05c8019016a008a00cc3292702112c00c40b9816a008c05a91df05de02e42848b8b26ae2e3205cc6ef016a0ba41778329017219ac98791bd017a20dc39640bd9716049c9ab906f0d3e2f4205cc6ef23be025c24d8fbe816b02d417482ef217a02e200cc0190516159c1c78603036621b40c940b9897600cc2808feb101e1f9c429909509262c5423c8a54816b0ba417790bd240e19ac7fc80330a02203c81784bb164645945294097a44a3d1c91140958292204a021c4a3031500ce00b80331ff2)) (q (ReplayFast.packedGroup 6 0xa8207bc223054503b6111821881cb0a5404640cd84ce023205dc25d011902ce1118612815f088c19a409784460cda033c22306610196308808c80bf02cc04640398402477c11182bb009900161958389070e00e4003832b00ce017c2278005070e01941c4837f019a025c0578ab91416437455d4097812e2b02057c2ad125901961c4832b003202340d68dcf04de2d041bf80cd1baa0f1c54b8347180d017e0338387000a0e241958019011a02bc0328c99192e017c0ba881d10e9017e1c4805f1afd02be00c808d0f860ad405b887480cb0e1c1c480af1bea0af46ff8d830e0e0192057c019011a0e1c0028389046236441c4832b0032023403287050e16017c43a8c7718ea3df202fc38900ca1c141958019011a017c4478f8119363d92032c01900ca0232055cf2124a246ac07b40678ec2000c03340398032023492891ab256a16ea002c387065600640728173071202ec8d5940b001e023400380af000a491490980ab021600e438380ec807300e43fc4005801e0e2400c8009000a491454340af800602ba072c38700320394790851b24b622dc8ef40e586560e240728019011a09240ba40e58712039201cc03300722d3a094cf39075504661dc8d3a81030464040412782320eea092c1192499048e08c8af0805f046401741218232183a055c1190155047e08c86a8822f0464314410d82323b52043c895275208b4043410386fe0c9a07ec53f26e903e607f840e81ef101c97040e580320392078c0191206023204ec11909560f0c0bc809c81df32ac6448231196903b6a0891de81d332b46598227190d039e1c5801900920232072c8750119037608c8aef0c26152c2eb8af081b7333c11a8cfa8177006495940afa8160092054c119001e468a024cdf31bb608ac69140219bb6381c15e8e24801f005c00788d4803b097c22e808c801f02a41bf8387001e0cac00c808d034e068c0458d510a2602bc00e8e411ce60af411680491d3900760d381a31d0e001c0d18021003a228c11282fd0e0a0ff46548cab123e13e4019815c815f069c0d181a91c8a39dc1128e88801f0064046854f034e068c0d2853f0352036c05780dd0176003c695892b01ca0b1c15e82ef0d2234dc72e400f81ba036c2a7853f05de477c348800f081a4e6ca0840e5834e068c0d281a91a5624ac1638e291c4e089c69240dd815e02a400c808d034606940d480bb115206b41c485b081770dfc05440af918e02a41758389000e006419a80031fb625bc05d889a801f006404681a7034600840078117015d036e1c380a98152006404681a703460e0c48840a98152069c0d4831d119d02a60d381a90151033e29b923c817b49440da803d0173222c131808c816b099445e808c812b28d45ab83451691023648980330b3d022612391ee80e300cc060406d995e32aa02cccab254e3222001c00301f2000c00c8059006642f492e8a2280b3000c17491df0a2200646f880590066376c0d680da80b300641c4838d0205000e174805906a6000c195801924b6494477981b72441016600c805905d6000c374832b06e2384c090851100da1c4202cc2eb00b2000c19580cf00e20e346a3891123be144458886e480e314949de80431ba602f4118897d0a5501b6335893100e1000e02c8003019e3fe44068fab1362290202cc353000600641b8852523be00cc22f806d0326022457c832b0dd21444389838f194a0ba432b9251006209a4797831d05ae0162044c06d263a00cc29281931c260ba401980030946022413690bd1329022601990bd143501c601990bd145901b6036835300320ba415180330a4a1512036c00300320cac57c82e9094601b44d380a512fd01b6136826f13fd000e8ef8033000501ae287847e8007006417580031ff220347d58070800703dc00182eb0dee01b404482e900323ecc83d8fdb06a6494481c8389071a19748a6806a81130224036907b1fb60064292838d1a8e0e44026408980da0e247ed406d85d201b2035c31d24420ac4035408188be143c0588f4a80cb05d4032880680db0d4c00c8525008609a40408193071201b4026408188be006404081b524b63382040c04304d20e3c6528ddb044a08cc1188df31c42348c18883131ec901e61178e7280eb1afc7c2845c800700cc001406ba60601aa038c9b1215641e4516400385d2000a035d2470c19018e7d988a480070bac001876100d5000e03180190a4a000c1c4838d000201b6a36816080070bac02186f701f213fc00c8e13000612b426292390b96203470f8fab0b9a05240b28235255601b47104003994a00641a78ddb046208cc1128d231c4237cc2068311000501b69288dda80c71d84175806300d7006404a8a2d20fa28c2031c2eb00c6131417486f70a4a064c00c834f1bb6010c1198231044a38846918df301c248bc206941100cb023c8ae40638a4a064c17485cb1c3e02542e640479d6e011c7254061965640fa014c029139901466b8805101ae0364685405b81fa0882014c029130900e65c78349167d00a61a689b8803300e4227805b23be00e4059897100320cbc3088b0b040200a200cc01900b600e48ef897105d20bbc22480f900ca018ca02802506ba0182031c0190072016c17782e923be25c4224806501f20a442878023002248ac395872d09361ad4358861508fa48fc1bc860f086e) (ReplayFast.packedGroup 6 0x3b4066407d889615b402b805da46a477a02bc0191e260e1405e80fd0249014605980fd0dda1ca2004c44b089a0024028801905de03da028c0510022469402b805d001e1aac28482610d0a045a02bc44d00a2132c00891a502361aac0038c91037601f46c34051801211342258007017e069c225844d001200448d28351019e424402e8057011a027402885090d2d027615382ed06cd0236225805d089a00448d280cf06a2015ca1b819080af48d434b40518996017422586ab0a4242448d2817b02ee033c231875c8013142c004800700a2015c0468121003a01a42908103289a0fdc18b408d8012001c02b801d00d2023c35593e3234a1bb411040579312132c35580511e1203c4226805700fa06ea02bc05d0aea01447848009002603c4226800f0896001c29080570172178c1a886310d2e164c08f807d8e6e05ec0c840579e12113429083f70e6e004427c817703210146004805d000e03ac078844d09e242441d98009000e00740908069011e08841b181911e11004e00380a8801310cc20284cb00ba02340038009013a02ec22286cf01e21134290801300fa0bcc178881520be29dc02889988027142c02e808d000e002404e80bb07ea1114367844d0896015ca09944d223a18d4009820c80af015c4c4409d8a160024098808d099603c42268f0901ba490c22283ff07ea37e40c88f09001e1aac2658521013a00441dc88f3094d0376265805d00121aac718800f0896001c0d393c30292150c3188122811b132c02e86ab1c62002403284628013132c3558e3100ba003c22580070a420374371850d1f7a446c8d48683021a10142c980090062051401f4009811a0334176819b001200340d981b5095605dc09c40f188961aac26580191f8603c471880dc81e33f04003815701e102a628692f480bb11343ad800f000e075402e82030b6a16f409180a90243178c2eb801c8153003c3ad805d0b6a16f4091844b106d01760ea84450eb6112c35584cb00ba46940ed8f3f1f82417c29c853b015101760ea84450eb6112c00386ef0dda075c26584eb1e121bb437784f709e20754222875b0186003c22580070a421c9c1c2812103b20172090c3850a4215940b788ab024223ec2c641db8896001c8d28f3f1ea60fa429c810280bb040c1b3856b00b90766290817b020616342b5812283af504c7a983e9020507563ad844b0412075427584191e1107567ac909083a707fc08540eb89e213a42ba81d28097012c07541d38e26118a0d9ccad18fa089c65841a181b2245a0c2c30b004106060a0801881db05cc18b80ec82f3068400c4157803206848ef40ed82e605e47bf80ec81b7177406d415382a624420a2c14500164f6a046c08d0199054e2df8b25122903ae0ed80ea8207249c00e40e182e6006206dc0530031033648a80ba80d31afc06640298206025c070818f02d6002c01b8181005207a410187030e12054c0348e9b031e03840b5800b006e060401481e904061c0c384815300d235041178e73031e05ac0058037030200a407081e904061c0c384815300d232d4659817309f101a6034878302ae036c68141579b9a01a418381571aae03647348ec3122e3b020abc157030a029a0c3cdeb1a5d061611a8c8318fe37ac63c4157846a31ec6408deb1909054e0b5800b01da03840c780691a8201e40708dcd031e35047388181040607a40b5803719f2396c74b83c90aae10a43ea406982a608d403441539a7208a46ab41038712063c0708d231c4208d470040e183020384383850f0d260bbc04b40e18e0e00a40a9809702d6061c05786610aea37340d9800b028a040a014c16b006e002c004818f030213b427b81570e0e0c7c0c3865f01c24c9c227843503a6025c1bf82e923be018c064849d082a06140148d5083a7001c91480ae82af055c0b5800b03a6063c1c485ba82af063c0ab800700ce065418885ba82af055c03341d3862203b20e7c311014d073614b800482ff0c4c0bf41cb83a20a9a0e4d2851941071e0038198838b006419941c38e0e05c20e0c007003252ca038c0190382001c00c80708383001c0dfc0c1002e42f451b41bd996e32a415e8cc68243148416a82df20321f1409041bb8a3e4d7a0dbccb919560af466441b588063c3a0d9c66327d506c6003819482e305c46da416d993232741188c76814f029c0c640d58aba17ca012c0d5004900e601c8018823f047c0b6400381be00940018468835f088c10f40ab844602aa0d5c223121503f61118f4c81bb088c06e40bd844603f2046c2230179018e111806280eb088c03a4019803202320d4c223036d00c61118030834f071404640e1844603820d2c2232355068e111915c8343088c15d4121824202320b7c22302dd051611181448337088c49141938446243a0c7c2230fd90636111821a816f088c05b418b84464aca0c4c2230a35061e111841a8307088c7b141818446496a0bfc2230bc905e6111919a82e7088c8ee416b8446341a0b4c22325fd059e111932082cb088c7404163844649820b0c2231e31057e11191b682b3088c8c84153844638420a8c2231e41053e1118f1c829317f4046414784463b320a1c2510119050611181bc827b0934046413b84ae023209ac32d011904ce129808c82630914046412f84820232056c0ad011904b611181b48257088c14f410b8446))) (q (q (ReplayFast.packedGroup 6 0x4dc2010c00500320e1c9b84007800e00841c4800680430064002806f164a0e1c01b4007800e06640108d90806b2c940374021800e066400d83ad02363d7c0d18467026604ec9ad8ddb00420e8423a8e1a803700d49b2801b00320e1c020c389006d00be00288c3005e236a01bc0051be6376c1128e00803700dc0e3801b1b2100de01a801b01ea364201ac03700363442016c00500b1006e002801b005a012c17c8019070e51bc045402d80363d7c01682f905ea080402180350082037201acf5d021e046c01a804f107e038c03f82e1076a45c2021c0f5038d0106028801b005a0be40fa820103a2519400286f1036237cc7008ddb1bc635a470d82250372067a016c00500320e24a378df325d2010a00dc01b005a0bbc067402d8036119401a8057005a3d741dc811b0082043c26386ab0daa12ac1ec807a805b00dc00d804b05e21abc2108d451a5a4fdc01680150105012e00282070402016200dc54d00a60bbc08d8041003603ac1b1804a80a71534002805300320e1c0458f5d0232112405b40538da21b2c2a68465006a001402b805300aa040407a8059811601c2029c4650da200dc365803500a6348c0718f5d0236013c07040578a420102029cca500a9014623a811a806f01c401b809f000a022c073809f006e001404580b3006e027c0028071011604040244037806e027ca148071008b05a4008402f800a230c451897a8023001403b8e9b00f23502007cda71a22089c6d74005800a00bc00c800f008a1b8c1698011234a0bd2008c005005e04d42f3800f008a0b4c00886e30a4604bc31a8099075a239c649817100fa4b52022c115001f001401781350032001c0ca8045075a046c9fe845f0a22003c1b681c900b5003e0178511000a04d40074011800a00bc09a812f003241c400882f4808b00140e0402f800a0064003802f296601440028019060e006c17a8007215100be002801900a202a4183801b0d26001c23a802f008a06646ad82f4808b001400c805101520c1c00d869308ea09e4017c00500320144054830700361a4c233812f000e06546ed8e1b04760be2007c52100b618d41d94005800a01140338183015100160028057001e0e1c054400f808a015c1898311060e00140b9800f291e05ac2ba800b02c2014c093854700821a4434a87090932018a007c173008a015c1898311060e0c2c002800f00ba1c2400d849900b20b3429c85410a8e4854057802f1ec20f7407c80fb08ea323202cc057060e011402e801b0e1205cc189831100b2239c90a805318ae3254649809080bb011404b405780ce01161c3800580ae00140c18057005201140504057800a015a022c005008a015e0548066808b01140028067060e006c90a8088808b011402b80751b21015e22f80290e0e1c2402e8056808b117c014808f02fe001404b866708e61c1c0338307062201740534005800a2c448ea811b000a47540b3838902da0014287845f008a17740c6404586261c140284005810201ac02280a3000902060228005014600a40228005011e05fc00783891b22068c08d83b902e6328c040400585de0012035c389005205d2022c06b23be0e240c580510a2205d40a78dcd008a103c047816480d701ac01480a100d60cac987808880f7082c03d406b8712061404680a90032373403591de811b02a40468018814702a4051801905de06a2051c0a906160bac00c831306220e1c0b881b7037a028408d80a30db502a6183801b020604bc054808d828e0232054c103025e051405e80a901ee36ba05ec103062602f48498b251a2102f605e81038616001c17a90a901bb001c0ca802080371cdc02040118032010439b8011060e469402885e302fa088408d801b056a05c2020c115000e065402090de8097001c0ca8d91000e06546ed81d1098e119c0254041898e119c0038195020603840e880411bb6012e06e8e1b1cea025c1d04041800e065409b86bd03f601040f4820100950386003819501c2131c34585111cea489441080208207001ca594041808222ea07ec1d3028503de0fd81a881e307ec095401f803e00aa013c017004d03b603b8e8e81d7055402840e1812e01c206ec47508e2489401040cf82360e8c08c40c3806e05a205ec097025d02ee18680668167081c0954005800a014204dc0fb00dd02460ad809109f2026c04340af88be4e9a04ec113060a4b5c395408d875a014a041c0411176020c08e407780ee02a46e6808d013a354c0a0856b1aaa51bc0f48187199d02a611a80a900823712054c2351b9a3b040a0812d0ad63b0ca3781e91a060684734409d80823442046c1891a2101f6384911b0e0604d42f383b680eb0e2404b4069992613e202eccc3196a08cc655404b9c02388470f8de30096339a02bc18b03560c1c18581ce80a302bc0e2403b9cae3a141158d58803f015c00f803b00d1007e02b805100ba007c00c8007071a0f5c7074069889a015c028805d003e00640038074807700ec4a091de80bb00f40c04057888a142c00f800700ae01a405c81791e560384207405180a2015e1c6805c80a3007c0288019089a001c1e985be80a314e400f8019000e00740d7808f02c24bc200fc009089601f400f80570ec24d8c96a401f8896006403e80c30a16001c29792e7092e126c20280510ae202343978163003d023600c85210706) (ReplayFast.packedGroup 5 0x1c40d6805680f7005c0058b6280f3002c0ce4077802e002c5ac4075801602fa038c00b0825010601b80d9009100be005802e807f002c0df40398016042a016c0fb001d007e00580c08033037c005c00f071a002c00c802d001e0e340058019080a007601b801d00ad002e01c8019003e069400c800b02b20102001c003007d00e6001803880df000c0c9406d800604fa035c003034d01a600180b880cf000c06640658006352a031c0031a9101860018d7280bf000c759405d80063ac202dc0031cc90166001871280af000c725405580063332029c0031ad501460018de0809f000c67a404d800635d2025c00319e501260018d4e808f000c75a40458006399a00ac0031d75002e0018019002a05a400580db02a500761198034802b000c07680188027000c0098605282d004e0018065034e005422580b50e1e10cc2228013128246b400c80df00be000c00e863300321bdc022803b008e370401a856310621e340e58308808f000c00c86f71ca2395406a863b105a394c0308e2f039604a2022c0031cf500560018065016a017c00c83008027000c03280b51eba005403280130055005600181a7000604440898325002a019405a80ad00be006437b8045008e03240cc804e808f000c00c8065016a017c00e8435054e081c000c003000101160018019032e03141b68e09012a37a46ea8e151ac6174c04282128087000c4ac40418006013201dc0031d7100de0018e8e806b000c75b402f8332003a016c0031a8d00a60018910804f000c20b8d6e804b000c706402180063392008c0030b7d003e0018e12801b000c67f40078006011a002c0ed000701c4006809700ce1ba42898003000a2c941fe8007038602ec64a8068800f000c002800d012e1c1c59280070162019c374888f1ebe1f240db8f64800b001c001800d012e019c37480052126063c04d802e8007001c0068097002210dc002800f010e18140068097000a021c383802d00ce1ba4003800305ce027406e4003801a00140018633004e00ea008c00f001a025c002808700da144c03386e903860c341fa8068801f0044007401b820e01ba008c00d012e144c0fd80aa801f00440b38005001d0036003801b000a00841c481cd065600a400880e9254a04240458705036a05a4049800d02ba502c01240298042001c28981cd016200a401783fd0e0e102c38291df291a11fc3e4849880530e240028034804300840148387164a0102014c00500ea01ba010c005070e022c02280290041001e0038389038e001a010cce123bd001e0038005004201240384021800e348c00d8ce70042067406c8e01027a001c010800501e2)) (q (ReplayFast.packedGroup 4 0x14000802f000e03fc0338074800f001400382090085001e000802d0009000600580070001002e013800780160074003400b800a00c432c8049000a003400d80310042002c017800500ea03440798061009a245c0294021801a006c00280d300f200d4083802100a2034c1ad80248043001403c802f004100d6018800b000900c6006801b005e00f40028035006200e40108074807300e4031805b00ba01d4068835a807301d406880f30076108c3ee874b0072013402981dd00e500e621187dd0e9648240e880388077061c0324021820e0082018c02f007a0014329803500360034022803100be011c01d8de5018d00f6002865b007a001200dc00503ce3ca4021801b000a079c32c8038807b07fc01c402f807a00140178074807b00bc00040378b46032a013c0750009007632c8005803a1014002401d800a007401e804107a6057c01a804b008201e401380d7006d012e0278229009501062278000800b0014036804100031134000404180f20104052805480db0ffc32a8067888e01b403b402194520082022c047001a07740224031805e01b2001c06701de000c01840158d260052005c00b01f901c6005814a80af002c5734043801604aa017c07100ae112c6e68043053600ba038c057080201c40fd800480e31004003405782a2) (q (ReplayFast.packedGroup 3 0xc0088763257e46f42b98e4300250046003844b0032000c2d184c300220ea406540118022004e003844b003200dc00140118006117c003850b0a3a1af400784c30896390c2c691bd0299000e0018006801f0004006c02b000d001600480048017015c00a4007803e00cc01f40058dee008a000c00100d5000e222807680030014000851300b21ba4001806f0021000e00580018002030c00280031622001c000400b800a144c00780688007144c0014007800e00a4002c00d000a010c005800d0a26004c0d5865900b100360068000801f06ac02c400d820a01d2005c1fd0001001e100825a800b039400781010003) (ReplayFast.packedGroup 1 0x340018007002e0024000800a8007001c292800f00e2000c002807a8007003c003844b0d7a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28906 : (runProg 6 (evenMask 217) (s28906,get4 s28906 0) p28906).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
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
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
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
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5997 := (m.poolC false [3, 30] [40] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6705 := (m.poolC false [54, 63] [40] 0 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h12 h14 h16 h23 h26 h30 h64 h76 h78 h87 h90 h92 h102 h104 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u26 (R u14 (R u12 Z471 12) 14) 26)
  have u28 := (R u92 Z1413 92)
  have u38 := (R u102 Z1943 102)
  have u40 := (R u104 Z2049 104)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s28906 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3721,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u92 Z1029 92),Z4900,(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨(R u104 (R u102 Z1982 102) 104),Z5745,(R u104 (R u102 Z1982 102) 104),(R u104 (R u102 Z1982 102) 104)⟩,⟨(R u102 Z2772 102),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨(R u1 Z195 1),Z4036,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1223 u23 23),Z5296,(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨(R u43 Z2210 43),Z6076,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u26 Z2966 26),Z7614,(R u26 Z2966 26),(R u26 Z2966 26)⟩⟩,⟨⟨Z396,Z4480,Z396,Z396⟩,⟨(R Z1490 u30 30),Z5447,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z6877 u64 64) u128 128),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨Z773,Z4732,Z773,Z773⟩,⟨Z1654,(R (R Z5573 u23 23) u87 87),Z1654,Z1654⟩,⟨(R u49 Z2587 49),(R (R Z7175 u10 10) u16 16),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3774,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1094 u87 87),Z5210,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2022,Z5772,Z2022,Z2022⟩,⟨(R Z2810 u23 23),(R (R (R Z7394 u16 16) u64 64) u128 128),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u14 Z249 14),Z4244,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R Z1249 u87 87),(R (R Z5328 u23 23) u87 87),(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨(R u107 Z2233 107),(R Z6264 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u43 Z3011 43),(R Z7700 u30 30),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),Z4535,(R (R (R Z511 u76 76) u78 78) u90 90),(R (R (R Z511 u76 76) u78 78) u90 90)⟩,⟨Z1515,Z5499,Z1515,Z1515⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6928 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4794,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1756 u38 38),Z5656,(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨Z2642,(R (R Z7218 u10 10) u30 30),Z2642,Z2642⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3831,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1126,(R (R Z5233 u23 23) u87 87),Z1126,Z1126⟩,⟨(R u104 Z2084 104),Z5805,(R u104 Z2084 104),(R u104 Z2084 104)⟩,⟨Z2853,(R (R Z7433 u64 64) u128 128),Z2853,Z2853⟩⟩,⟨⟨Z331,Z4362,Z331,Z331⟩,⟨(R (R (R u26 (R Z1330 u10 10) 26) u28 28) u30 30),Z5368,(R (R (R u26 (R Z1330 u10 10) 26) u28 28) u30 30),(R (R (R u26 (R Z1330 u10 10) 26) u28 28) u30 30)⟩,⟨(R u43 (R u12 Z2252 12) 43),(R (R (R Z6600 u30 30) u64 64) u128 128),(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,⟨(R (R Z3074 u28 28) u64 64),(R (R Z7829 u64 64) u128 128),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R (R u12 (R Z589 u10 10) 12) u28 28),Z4576,(R (R u12 (R Z589 u10 10) 12) u28 28),(R (R u12 (R Z589 u10 10) 12) u28 28)⟩,⟨Z1578,(R (R Z5528 u23 23) u87 87),Z1578,Z1578⟩,⟨(R u113 Z2511 113),(R (R Z6981 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3337⟩,⟨⟨(R Z958 u23 23),(R (R Z4819 u23 23) u87 87),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1837,Z5679,Z1837,Z1837⟩,⟨Z2672,(R (R (R Z7277 u10 10) u64 64) u128 128),Z2672,Z2672⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3880,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1144,Z5263,Z1144,Z1144⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5863,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u113 Z2924 113),(R (R Z7521 u64 64) u128 128),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),(R (R Z4404 u23 23) u87 87),(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨(R u92 Z1393 92),Z5410,(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u45 Z2310 45),(R Z6766 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u45 Z3121 45)⟩,⟨⟨(R (R u14 (R Z693 u10 10) 14) u16 16),Z4688,(R (R u14 (R Z693 u10 10) 14) u16 16),(R (R u14 (R Z693 u10 10) 14) u16 16)⟩,⟨Z1611,(R (R Z5547 u23 23) u87 87),Z1611,Z1611⟩,⟨(R u49 Z2530 49),(R Z7056 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3399⟩,⟨⟨Z1002,Z4857,Z1002,Z1002⟩,⟨(R u104 Z1881 104),Z5715,(R u104 Z1881 104),(R u104 Z1881 104)⟩,⟨(R u113 Z2719 113),(R (R Z7311 u16 16) u30 30),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3756,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u92 Z1033 92),(R (R Z5194 u23 23) u87 87),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨(R u102 Z1987 102),Z5750,(R u102 Z1987 102),(R u102 Z1987 102)⟩,⟨(R u102 Z2776 102),(R (R Z7362 u16 16) u30 30),(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4198 u23 23) u87 87),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1227,Z5301,Z1227,Z1227⟩,⟨(R u43 Z2214 43),(R (R Z6100 u64 64) u128 128),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2983,(R (R Z7642 u64 64) u128 128),Z2983,Z2983⟩⟩,⟨⟨Z400,Z4496,Z400,Z400⟩,⟨Z1495,Z5453,Z1495,Z1495⟩,⟨(R u109 Z2356 109),(R Z6892 u30 30),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3203⟩,⟨⟨Z811,Z4773,Z811,Z811⟩,⟨(R u92 Z1663 92),(R (R Z5577 u23 23) u87 87),(R u92 Z1663 92),(R u92 Z1663 92)⟩,⟨(R u113 Z2602 113),(R (R Z7181 u10 10) u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3799,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1099,Z5217,Z1099,Z1099⟩,⟨Z2034,Z5779,Z2034,Z2034⟩,⟨Z2827,Z7399,Z2827,Z2827⟩⟩,⟨⟨Z276,(R (R Z4258 u23 23) u87 87),Z276,Z276⟩,⟨Z1253,(R (R Z5333 u23 23) u87 87),Z1253,Z1253⟩,⟨(R u107 Z2240 107),(R (R Z6346 u64 64) u128 128),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u107 Z3028 107),(R (R Z7729 u64 64) u128 128),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u43 (R u12 Z521 12) 43),Z4539,(R u43 (R u12 Z521 12) 43),(R u43 (R u12 Z521 12) 43)⟩,⟨Z1547,Z5503,Z1547,Z1547⟩,⟨(R (R Z2457 u16 16) u40 40),(R Z6937 u30 30),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4799 u23 23) u87 87),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u102 Z1774 102),Z5661,(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨Z2648,(R (R Z7229 u10 10) u30 30),Z2648,Z2648⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3860,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1130,Z5249,Z1130,Z1130⟩,⟨(R u104 (R u102 Z2088 102) 104),Z5813,(R u104 (R u102 Z2088 102) 104),(R u104 (R u102 Z2088 102) 104)⟩,⟨Z2867,(R Z7457 u30 30),Z2867,Z2867⟩⟩,⟨⟨(R Z349 u87 87),(R (R Z4375 u23 23) u87 87),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1372,Z5372,Z1372,Z1372⟩,⟨(R u107 Z2273 107),(R (R Z6712 u64 64) u128 128),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R (R Z3078 u28 28) u64 64)⟩,⟨⟨(R u45 (R u14 Z622 14) 45),Z4588,(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨Z1585,(R (R Z5532 u23 23) u87 87),Z1585,Z1585⟩,⟨(R u113 Z2516 113),(R Z7002 u30 30),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3357⟩,⟨⟨(R Z984 u87 87),(R (R Z4823 u23 23) u87 87),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1853,Z5695,Z1853,Z1853⟩,⟨Z2677,(R (R (R Z7292 u10 10) u64 64) u128 128),Z2677,Z2677⟩,Z3613⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3884,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨Z1201,Z5267,Z1201,Z1201⟩,⟨(R Z2177 u10 10),Z5867,(R Z2177 u10 10),(R Z2177 u10 10)⟩,⟨Z2942,(R (R Z7563 u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨(R u104 Z383 104),(R (R Z4409 u23 23) u87 87),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u92 Z1444 92),(R (R Z5420 u23 23) u87 87),(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨(R u109 Z2314 109),Z6779,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u109 Z3141 109)⟩,⟨⟨(R (R (R u14 (R Z697 u10 10) 14) u16 16) u30 30),Z4698,(R (R (R u14 (R Z697 u10 10) 14) u16 16) u30 30),(R (R (R u14 (R Z697 u10 10) 14) u16 16) u30 30)⟩,⟨(R Z1620 u87 87),(R (R Z5553 u23 23) u87 87),(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u113 Z2551 113),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3434⟩,⟨⟨(R u92 Z1017 92),Z4863,(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨(R u45 Z1904 45),Z5722,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2734,(R Z7324 u16 16),Z2734,Z2734⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3761,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1065 u23 23),Z5201,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1996,Z5756,Z1996,Z1996⟩,⟨(R u102 Z2780 102),(R (R Z7368 u16 16) u30 30),(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨(R u65 Z227 65),Z4210,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1241,Z5306,Z1241,Z1241⟩,⟨(R u43 Z2223 43),(R (R Z6198 u10 10) u30 30),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z2994 u90 90),Z7663,(R Z2994 u90 90),(R Z2994 u90 90)⟩⟩,⟨⟨(R u65 Z437 65),Z4508,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1500,Z5462,Z1500,Z1500⟩,⟨(R u109 Z2361 109),(R (R (R Z6916 u10 10) u64 64) u128 128),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R Z3207 u128 128)⟩,⟨⟨(R (R Z824 u76 76) u78 78),Z4780,(R (R Z824 u76 76) u78 78),(R (R Z824 u76 76) u78 78)⟩,⟨Z1678,(R (R Z5581 u23 23) u87 87),Z1678,Z1678⟩,⟨(R u113 Z2612 113),(R (R (R (R Z7187 u10 10) u16 16) u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3813,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1107,Z5221,Z1107,Z1107⟩,⟨(R u104 (R u102 Z2076 102) 104),Z5783,(R u104 (R u102 Z2076 102) 104),(R u104 (R u102 Z2076 102) 104)⟩,⟨(R Z2836 u87 87),Z7412,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u102 Z286 102),Z4299,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1292,(R (R Z5337 u23 23) u87 87),Z1292,Z1292⟩,⟨(R u43 Z2244 43),(R Z6458 u30 30),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u107 Z3037 107),(R Z7777 u30 30),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u107 Z554 107),Z4556,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R Z1566 u78 78) u90 90),Z5507,(R (R Z1566 u78 78) u90 90),(R (R Z1566 u78 78) u90 90)⟩,⟨(R u49 Z2490 49),Z6960,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3263⟩,⟨⟨Z921,Z4809,Z921,Z921⟩,⟨(R u43 Z1789 43),Z5666,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2661,(R (R Z7239 u10 10) u30 30),Z2661,Z2661⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3864,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1134,Z5254,Z1134,Z1134⟩,⟨(R u104 Z2092 104),Z5845,(R u104 Z2092 104),(R u104 Z2092 104)⟩,⟨Z2873,(R (R Z7473 u64 64) u128 128),Z2873,Z2873⟩⟩,⟨⟨Z353,(R (R Z4379 u23 23) u87 87),Z353,Z353⟩,⟨(R Z1383 u28 28),Z5379,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 Z2299 45),(R Z6732 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u92 Z3094 92)⟩,⟨⟨(R u45 Z634 45),Z4608,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1598 u23 23),(R (R Z5538 u23 23) u87 87),(R Z1598 u23 23),(R Z1598 u23 23)⟩,⟨(R u113 Z2521 113),(R (R Z7015 u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3375⟩,⟨⟨Z989,Z4839,Z989,Z989⟩,⟨(R Z1863 u40 40),Z5700,(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨(R u49 Z2687 49),(R Z7296 u16 16),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3618⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3984,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1215,Z5274,Z1215,Z1215⟩,⟨Z2199,Z5872,Z2199,Z2199⟩,⟨(R u26 Z2953 26),Z7571,(R u26 Z2953 26),(R u26 Z2953 26)⟩⟩,⟨⟨(R u104 Z388 104),(R (R Z4414 u23 23) u87 87),(R u104 Z388 104),(R u104 Z388 104)⟩,⟨(R u92 (R (R Z1460 u76 76) u90 90) 92),(R (R Z5425 u23 23) u87 87),(R u92 (R (R Z1460 u76 76) u90 90) 92),(R u92 (R (R Z1460 u76 76) u90 90) 92)⟩,⟨(R u109 Z2323 109),Z6801,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u109 Z3150 109)⟩,⟨⟨(R Z748 u16 16),Z4704,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1625,(R (R Z5558 u23 23) u87 87),Z1625,Z1625⟩,⟨(R u113 Z2555 113),(R (R Z7117 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3451⟩,⟨⟨Z1021,Z4867,Z1021,Z1021⟩,⟨(R u109 (R u102 Z1925 102) 109),Z5735,(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨(R Z2757 u38 38),(R Z7330 u16 16),(R Z2757 u38 38),(R Z2757 u38 38)⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3765,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1089 u87 87),Z5205,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R Z2017 u40 40),Z5760,(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨Z2795,(R (R (R Z7376 u16 16) u64 64) u128 128),Z2795,Z2795⟩⟩,⟨⟨(R u65 Z237 65),Z4232,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1245,Z5310,Z1245,Z1245⟩,⟨(R u107 Z2227 107),(R Z6236 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z2998 u90 90),(R (R Z7681 u64 64) u128 128),(R Z2998 u90 90),(R Z2998 u90 90)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4530,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1507,Z5480,Z1507,Z1507⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6920 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3211⟩,⟨⟨(R (R Z829 u76 76) u78 78),(R (R Z4785 u23 23) u87 87),(R (R Z829 u76 76) u78 78),(R (R Z829 u76 76) u78 78)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5585 u23 23) u87 87),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2617 113),(R Z7198 u10 10),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3825,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1122,(R (R Z5229 u23 23) u87 87),Z1122,Z1122⟩,⟨(R u104 Z2080 104),Z5787,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨Z2840,Z7423,Z2840,Z2840⟩⟩,⟨⟨Z300,Z4321,Z300,Z300⟩,⟨(R Z1304 u90 90),Z5358,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u43 Z2248 43),(R (R Z6532 u64 64) u128 128),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u107 Z3045 107),(R (R (R Z7795 u30 30) u64 64) u128 128),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z559 u76 76),Z4572,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1572,(R (R Z5523 u23 23) u87 87),Z1572,Z1572⟩,⟨(R u113 Z2507 113),(R (R Z6970 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3322⟩,⟨⟨Z932,(R (R Z4814 u23 23) u87 87),Z932,Z932⟩,⟨(R u107 Z1819 107),Z5671,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2667,(R (R Z7260 u10 10) u30 30),Z2667,Z2667⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3875,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1139,Z5258,Z1139,Z1139⟩,⟨(R u104 Z2100 104),Z5855,(R u104 Z2100 104),(R u104 Z2100 104)⟩,⟨(R u104 Z2882 104),Z7507,(R u104 Z2882 104),(R u104 Z2882 104)⟩⟩,⟨⟨Z365,(R (R Z4388 u23 23) u87 87),Z365,Z365⟩,⟨(R u92 Z1389 92),Z5404,(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u45 Z2306 45),(R (R Z6755 u10 10) u30 30),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u45 Z3108 45)⟩,⟨⟨(R u109 Z663 109),Z4620,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1604,(R (R Z5542 u23 23) u87 87),Z1604,Z1604⟩,⟨(R u49 Z2526 49),(R (R Z7035 u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3392⟩,⟨⟨Z995,Z4848,Z995,Z995⟩,⟨Z1873,Z5710,Z1873,Z1873⟩,⟨(R u113 Z2712 113),(R Z7303 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3635⟩⟩,⟨⟨⟨Z190,Z4012,Z190,Z190⟩,⟨Z1219,Z5282,Z1219,Z1219⟩,⟨Z2203,Z6046,Z2203,Z2203⟩,⟨(R u26 Z2962 26),(R Z7601 u30 30),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R u104 Z392 104),Z4470,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u92 (R (R Z1465 u76 76) u90 90) 92),(R (R Z5429 u23 23) u87 87),(R u92 (R (R Z1465 u76 76) u90 90) 92),(R u92 (R (R Z1465 u76 76) u90 90) 92)⟩,⟨(R u109 Z2328 109),Z6825,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3163⟩,⟨⟨Z755,Z4718,Z755,Z755⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z5569 u23 23) u87 87),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨Z2574,(R (R (R Z7144 u30 30) u64 64) u128 128),Z2574,Z2574⟩,Z3456⟩,⟨⟨Z1025,Z4895,Z1025,Z1025⟩,⟨(R u102 Z1975 102),Z5740,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u102 Z2768 102),(R Z7336 u16 16),(R u102 Z2768 102),(R u102 Z2768 102)⟩,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3722,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u92 Z1030 92),Z4901,(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨(R u104 (R u102 Z1983 102) 104),Z5746,(R u104 (R u102 Z1983 102) 104),(R u104 (R u102 Z1983 102) 104)⟩,⟨Z2773,(R (R Z7344 u16 16) u30 30),Z2773,Z2773⟩⟩,⟨⟨(R u1 Z200 1),Z4044,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1224 u23 23),Z5297,(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨(R u43 Z2211 43),Z6082,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨Z2973,(R (R Z7629 u64 64) u128 128),Z2973,Z2973⟩⟩,⟨⟨(R u104 Z397 104),Z4490,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R Z1491 u30 30),Z5449,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u45 Z2335 45),(R (R Z6880 u64 64) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3191⟩,⟨⟨Z774,Z4768,Z774,Z774⟩,⟨(R u92 Z1656 92),(R (R Z5574 u23 23) u87 87),(R u92 Z1656 92),(R u92 Z1656 92)⟩,⟨(R u49 Z2588 49),(R (R Z7176 u10 10) u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3793,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1095,Z5211,Z1095,Z1095⟩,⟨(R u104 Z2028 104),Z5776,(R u104 Z2028 104),(R u104 Z2028 104)⟩,⟨Z2815,(R (R (R Z7396 u16 16) u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨(R u14 Z258 14),Z4246,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R Z1250 u87 87),(R (R Z5329 u23 23) u87 87),(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨(R u107 Z2234 107),(R Z6280 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u43 Z3015 43),(R Z7703 u30 30),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨Z512,Z4536,Z512,Z512⟩,⟨Z1516,Z5500,Z1516,Z1516⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3237⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4795,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u102 Z1768 102),Z5657,(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨Z2645,(R Z7223 u10 10),Z2645,Z2645⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3854,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1127,(R (R Z5234 u23 23) u87 87),Z1127,Z1127⟩,⟨(R u104 Z2085 104),Z5806,(R u104 Z2085 104),(R u104 Z2085 104)⟩,⟨(R (R Z2861 u40 40) u64 64),(R Z7435 u30 30),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨Z335,Z4364,Z335,Z335⟩,⟨(R (R (R u26 (R Z1333 u10 10) 26) u28 28) u30 30),Z5369,(R (R (R u26 (R Z1333 u10 10) 26) u28 28) u30 30),(R (R (R u26 (R Z1333 u10 10) 26) u28 28) u30 30)⟩,⟨(R u107 Z2269 107),(R (R Z6700 u64 64) u128 128),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R (R Z3075 u28 28) u64 64),(R (R Z7845 u64 64) u128 128),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z4582,(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨Z1579,(R (R Z5529 u23 23) u87 87),Z1579,Z1579⟩,⟨(R u113 Z2512 113),(R Z6983 u30 30),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3339⟩,⟨⟨(R Z959 u23 23),(R (R Z4820 u23 23) u87 87),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1840,Z5688,Z1840,Z1840⟩,⟨Z2674,(R (R (R Z7286 u10 10) u64 64) u128 128),Z2674,Z2674⟩,Z3595⟩⟩,⟨⟨⟨Z141,Z3881,Z141,Z141⟩,⟨Z1145,Z5264,Z1145,Z1145⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5864,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u113 Z2928 113),(R Z7531 u30 30),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z380,(R (R Z4405 u23 23) u87 87),Z380,Z380⟩,⟨(R u92 Z1394 92),Z5411,(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u45 Z2311 45),(R Z6767 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u109 Z3134 109)⟩,⟨⟨(R (R (R u14 (R Z694 u10 10) 14) u16 16) u30 30),Z4692,(R (R (R u14 (R Z694 u10 10) 14) u16 16) u30 30),(R (R (R u14 (R Z694 u10 10) 14) u16 16) u30 30)⟩,⟨Z1614,(R (R Z5548 u23 23) u87 87),Z1614,Z1614⟩,⟨(R u49 Z2532 49),(R Z7060 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3401⟩,⟨⟨Z1005,Z4858,Z1005,Z1005⟩,⟨(R u104 Z1882 104),Z5716,(R u104 Z1882 104),(R u104 Z1882 104)⟩,⟨(R u113 Z2720 113),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3758,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u92 Z1035 92),Z5196,(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨(R u102 Z1988 102),Z5751,(R u102 Z1988 102),(R u102 Z1988 102)⟩,⟨(R u102 Z2777 102),(R (R Z7363 u16 16) u30 30),(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4200 u23 23) u87 87),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1238,Z5302,Z1238,Z1238⟩,⟨(R u43 Z2216 43),(R Z6102 u10 10),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2984,(R Z7652 u30 30),Z2984,Z2984⟩⟩,⟨⟨Z406,Z4500,Z406,Z406⟩,⟨Z1497,Z5459,Z1497,Z1497⟩,⟨(R u109 (R u102 Z2357 102) 109),(R (R Z6900 u64 64) u128 128),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,Z3204⟩,⟨⟨Z812,Z4774,Z812,Z812⟩,⟨Z1665,(R (R Z5578 u23 23) u87 87),Z1665,Z1665⟩,⟨(R u113 Z2603 113),(R (R Z7184 u10 10) u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3800,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1101,Z5218,Z1101,Z1101⟩,⟨Z2035,Z5780,Z2035,Z2035⟩,⟨Z2830,(R Z7402 u30 30),Z2830,Z2830⟩⟩,⟨⟨(R u102 Z277 102),(R (R Z4260 u23 23) u87 87),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1254,(R (R Z5334 u23 23) u87 87),Z1254,Z1254⟩,⟨(R u107 Z2241 107),(R (R Z6348 u64 64) u128 128),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u107 Z3031 107),(R Z7771 u30 30),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u43 (R u12 Z522 12) 43),Z4540,(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,⟨Z1549,Z5504,Z1549,Z1549⟩,⟨(R (R Z2458 u16 16) u64 64),Z6938,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R Z3260 u128 128)⟩,⟨⟨Z883,Z4801,Z883,Z883⟩,⟨(R u102 Z1775 102),Z5662,(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨Z2650,(R Z7234 u10 10),Z2650,Z2650⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3861,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1131,Z5251,Z1131,Z1131⟩,⟨(R u104 (R u102 Z2089 102) 104),Z5814,(R u104 (R u102 Z2089 102) 104),(R u104 (R u102 Z2089 102) 104)⟩,⟨(R u104 Z2869 104),(R (R (R Z7460 u30 30) u64 64) u128 128),(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨(R Z350 u87 87),(R (R Z4376 u23 23) u87 87),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1373,Z5373,Z1373,Z1373⟩,⟨(R u107 Z2274 107),(R Z6715 u16 16),(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R u92 Z3082 92)⟩,⟨⟨(R u45 (R u14 Z625 14) 45),Z4598,(R u45 (R u14 Z625 14) 45),(R u45 (R u14 Z625 14) 45)⟩,⟨Z1588,(R (R Z5535 u23 23) u87 87),Z1588,Z1588⟩,⟨(R u113 Z2517 113),(R Z7004 u30 30),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3359⟩,⟨⟨(R Z985 u87 87),(R (R Z4824 u23 23) u87 87),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R Z1858 u40 40),Z5696,(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨Z2679,(R Z7293 u16 16),Z2679,Z2679⟩,Z3614⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3885,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨Z1212,Z5268,Z1212,Z1212⟩,⟨(R Z2178 u10 10),Z5868,(R Z2178 u10 10),(R Z2178 u10 10)⟩,⟨Z2946,Z7567,Z2946,Z2946⟩⟩,⟨⟨Z384,(R (R Z4411 u23 23) u87 87),Z384,Z384⟩,⟨(R u92 Z1446 92),(R (R Z5421 u23 23) u87 87),(R u92 Z1446 92),(R u92 Z1446 92)⟩,⟨(R u109 Z2316 109),Z6781,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u109 Z3143 109)⟩,⟨⟨Z724,Z4699,Z724,Z724⟩,⟨Z1621,(R (R Z5554 u23 23) u87 87),Z1621,Z1621⟩,⟨(R u113 Z2552 113),(R Z7086 u30 30),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3436⟩,⟨⟨Z1018,Z4864,Z1018,Z1018⟩,⟨(R Z1913 u38 38),Z5723,(R Z1913 u38 38),(R Z1913 u38 38)⟩,⟨Z2736,(R Z7325 u16 16),Z2736,Z2736⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3762,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1067,Z5202,Z1067,Z1067⟩,⟨Z2008,Z5757,Z2008,Z2008⟩,⟨Z2782,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),Z2782,Z2782⟩⟩,⟨⟨(R u65 Z231 65),Z4212,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1242,Z5307,Z1242,Z1242⟩,⟨(R u43 Z2224 43),(R (R (R Z6230 u10 10) u64 64) u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z2995 u90 90),(R (R Z7666 u64 64) u128 128),(R Z2995 u90 90),(R Z2995 u90 90)⟩⟩,⟨⟨(R u65 Z440 65),Z4512,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1501,Z5477,Z1501,Z1501⟩,⟨(R u109 (R u102 Z2363 102) 109),(R Z6917 u16 16),(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,(R Z3208 u128 128)⟩,⟨⟨(R (R Z825 u76 76) u78 78),Z4781,(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5582 u23 23) u87 87),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2613 113),(R Z7189 u10 10),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3816,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1108,(R (R Z5223 u23 23) u87 87),Z1108,Z1108⟩,⟨(R u104 (R u102 Z2077 102) 104),Z5784,(R u104 (R u102 Z2077 102) 104),(R u104 (R u102 Z2077 102) 104)⟩,⟨(R Z2837 u87 87),(R Z7414 u30 30),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u102 Z289 102),Z4300,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1293,(R (R Z5338 u23 23) u87 87),Z1293,Z1293⟩,⟨(R u43 Z2245 43),(R (R Z6490 u64 64) u128 128),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u107 Z3041 107),(R (R (R Z7781 u30 30) u64 64) u128 128),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u107 Z556 107),Z4561,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R Z1568 u78 78) u90 90),Z5508,(R (R Z1568 u78 78) u90 90),(R (R Z1568 u78 78) u90 90)⟩,⟨(R u49 Z2495 49),(R Z6962 u30 30),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3317⟩,⟨⟨Z922,Z4810,Z922,Z922⟩,⟨(R u43 Z1793 43),Z5667,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨Z2662,(R Z7246 u10 10),Z2662,Z2662⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3866,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1135,Z5255,Z1135,Z1135⟩,⟨(R u104 Z2093 104),Z5849,(R u104 Z2093 104),(R u104 Z2093 104)⟩,⟨(R u104 Z2876 104),(R (R Z7482 u64 64) u128 128),(R u104 Z2876 104),(R u104 Z2876 104)⟩⟩,⟨⟨Z354,(R (R Z4380 u23 23) u87 87),Z354,Z354⟩,⟨(R Z1385 u28 28),Z5384,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u45 Z2300 45),(R Z6739 u30 30),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u92 Z3098 92)⟩,⟨⟨(R u109 Z657 109),Z4616,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1599,(R (R Z5539 u23 23) u87 87),Z1599,Z1599⟩,⟨Z2522,(R (R Z7021 u64 64) u128 128),Z2522,Z2522⟩,Z3378⟩,⟨⟨Z990,Z4844,Z990,Z990⟩,⟨(R u104 Z1864 104),Z5701,(R u104 Z1864 104),(R u104 Z1864 104)⟩,⟨(R u49 Z2688 49),(R (R Z7298 u16 16) u30 30),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3619⟩⟩,⟨⟨⟨Z164,(R (R Z3996 u23 23) u87 87),Z164,Z164⟩,⟨Z1216,Z5276,Z1216,Z1216⟩,⟨Z2200,Z5997,Z2200,Z2200⟩,⟨(R u26 Z2956 26),(R (R Z7577 u64 64) u128 128),(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩,⟨⟨(R u104 Z389 104),(R (R Z4416 u23 23) u87 87),(R u104 Z389 104),(R u104 Z389 104)⟩,⟨(R u92 (R Z1461 u90 90) 92),(R (R Z5426 u23 23) u87 87),(R u92 (R Z1461 u90 90) 92),(R u92 (R Z1461 u90 90) 92)⟩,⟨(R u109 Z2325 109),(R Z6809 u30 30),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u109 Z3151 109)⟩,⟨⟨(R Z749 u16 16),Z4708,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R Z5566 u23 23) u87 87),(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R Z1646 u16 16) u28 28) u30 30)⟩,⟨(R u113 Z2556 113),(R Z7138 u30 30),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3452⟩,⟨⟨Z1022,Z4870,Z1022,Z1022⟩,⟨(R u104 (R u102 Z1970 102) 104),Z5736,(R u104 (R u102 Z1970 102) 104),(R u104 (R u102 Z1970 102) 104)⟩,⟨(R Z2759 u38 38),(R (R (R Z7331 u16 16) u64 64) u128 128),(R Z2759 u38 38),(R Z2759 u38 38)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3767,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1090 u87 87),Z5206,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R Z2018 u40 40),Z5769,(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨Z2801,(R (R (R Z7382 u16 16) u64 64) u128 128),Z2801,Z2801⟩⟩,⟨⟨(R u65 Z239 65),Z4234,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1246,Z5311,Z1246,Z1246⟩,⟨(R u107 Z2229 107),(R Z6244 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2999,(R (R Z7684 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),Z4532,(R (R (R Z508 u76 76) u78 78) u90 90),(R (R (R Z508 u76 76) u78 78) u90 90)⟩,⟨Z1510,Z5491,Z1510,Z1510⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z6923 u16 16) u30 30),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4788,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5586 u23 23) u87 87),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2626,(R (R (R Z7201 u10 10) u64 64) u128 128),Z2626,Z2626⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3827,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1123,(R (R Z5230 u23 23) u87 87),Z1123,Z1123⟩,⟨(R u104 Z2081 104),Z5788,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨Z2841,(R Z7425 u30 30),Z2841,Z2841⟩⟩,⟨⟨Z309,Z4322,Z309,Z309⟩,⟨(R Z1305 u90 90),Z5362,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u43 (R u12 Z2249 12) 43),(R (R (R Z6597 u30 30) u64 64) u128 128),(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨Z3047,(R (R (R Z7796 u30 30) u64 64) u128 128),Z3047,Z3047⟩⟩,⟨⟨(R (R (R u12 (R Z586 u10 10) 12) u16 16) u28 28),Z4573,(R (R (R u12 (R Z586 u10 10) 12) u16 16) u28 28),(R (R (R u12 (R Z586 u10 10) 12) u16 16) u28 28)⟩,⟨Z1573,(R (R Z5525 u23 23) u87 87),Z1573,Z1573⟩,⟨(R u113 Z2508 113),Z6971,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3325⟩,⟨⟨(R Z933 u90 90),(R (R Z4815 u23 23) u87 87),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u107 Z1827 107),Z5674,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2668,(R (R Z7263 u10 10) u30 30),Z2668,Z2668⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3876,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1140,Z5259,Z1140,Z1140⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5856,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u104 Z2885 104),Z7508,(R u104 Z2885 104),(R u104 Z2885 104)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R (R Z4396 u23 23) u87 87),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R u92 Z1390 92),Z5407,(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u45 Z2307 45),(R Z6761 u10 10),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u45 Z3113 45)⟩,⟨⟨(R u109 Z664 109),Z4676,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1605,(R (R Z5544 u23 23) u87 87),Z1605,Z1605⟩,⟨(R u49 Z2527 49),(R (R Z7036 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3393⟩,⟨⟨Z996,Z4854,Z996,Z996⟩,⟨(R u104 Z1875 104),Z5712,(R u104 Z1875 104),(R u104 Z1875 104)⟩,⟨(R u113 Z2713 113),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3639⟩⟩,⟨⟨⟨(R Z191 u76 76),Z4016,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1220,Z5283,Z1220,Z1220⟩,⟨Z2204,Z6048,Z2204,Z2204⟩,⟨Z2963,(R (R (R Z7604 u30 30) u64 64) u128 128),Z2963,Z2963⟩⟩,⟨⟨Z393,Z4472,Z393,Z393⟩,⟨Z1466,(R (R Z5430 u23 23) u87 87),Z1466,Z1466⟩,⟨Z2329,(R (R Z6828 u64 64) u128 128),Z2329,Z2329⟩,(R Z3179 u64 64)⟩,⟨⟨Z756,Z4720,Z756,Z756⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R Z5570 u23 23) u87 87),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨Z2575,(R (R Z7166 u64 64) u128 128),Z2575,Z2575⟩,Z3458⟩,⟨⟨(R u92 Z1026 92),Z4896,(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨(R u102 Z1976 102),Z5742,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨Z2769,(R Z7338 u16 16),Z2769,Z2769⟩,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3733,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1031,Z4902,Z1031,Z1031⟩,⟨(R u104 (R u102 Z1985 102) 104),Z5748,(R u104 (R u102 Z1985 102) 104),(R u104 (R u102 Z1985 102) 104)⟩,⟨(R u102 Z2774 102),(R Z7345 u16 16),(R u102 Z2774 102),(R u102 Z2774 102)⟩⟩,⟨⟨(R u1 Z206 1),Z4046,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1225 u23 23),Z5298,(R Z1225 u23 23),(R Z1225 u23 23)⟩,⟨(R u43 Z2212 43),Z6084,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2975,(R (R Z7631 u64 64) u128 128),Z2975,Z2975⟩⟩,⟨⟨(R u104 Z398 104),Z4492,(R u104 Z398 104),(R u104 Z398 104)⟩,⟨Z1493,Z5451,Z1493,Z1493⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R Z6882 u64 64) u128 128),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3193⟩,⟨⟨Z775,(R (R Z4770 u23 23) u87 87),Z775,Z775⟩,⟨(R u92 Z1657 92),(R (R Z5575 u23 23) u87 87),(R u92 Z1657 92),(R u92 Z1657 92)⟩,⟨(R u49 Z2590 49),(R (R Z7177 u10 10) u16 16),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3794,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1096,Z5213,Z1096,Z1096⟩,⟨(R u104 Z2029 104),Z5777,(R u104 Z2029 104),(R u104 Z2029 104)⟩,⟨Z2818,(R (R (R Z7397 u16 16) u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨(R u14 Z261 14),Z4248,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R Z1251 u87 87),(R (R Z5330 u23 23) u87 87),(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨(R u107 Z2235 107),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u43 Z3016 43),(R (R (R Z7704 u30 30) u64 64) u128 128),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u43 (R u12 Z516 12) 43),Z4537,(R u43 (R u12 Z516 12) 43),(R u43 (R u12 Z516 12) 43)⟩,⟨Z1517,Z5501,Z1517,Z1517⟩,⟨Z2435,Z6932,Z2435,Z2435⟩,Z3248⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4796,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1771,Z5658,Z1771,Z1771⟩,⟨Z2646,(R Z7225 u10 10),Z2646,Z2646⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3858,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1128,Z5247,Z1128,Z1128⟩,⟨(R u104 (R u102 Z2086 102) 104),Z5809,(R u104 (R u102 Z2086 102) 104),(R u104 (R u102 Z2086 102) 104)⟩,⟨(R (R Z2865 u40 40) u64 64),(R (R Z7443 u64 64) u128 128),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨(R Z347 u87 87),(R (R Z4373 u23 23) u87 87),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1360,Z5370,Z1360,Z1360⟩,⟨(R u107 Z2270 107),(R (R Z6705 u64 64) u128 128),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z3076 u28 28),(R (R Z7847 u64 64) u128 128),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨(R (R (R u12 (R Z591 u10 10) 12) u16 16) u28 28),Z4584,(R (R (R u12 (R Z591 u10 10) 12) u16 16) u28 28),(R (R (R u12 (R Z591 u10 10) 12) u16 16) u28 28)⟩,⟨Z1582,(R (R Z5530 u23 23) u87 87),Z1582,Z1582⟩,⟨(R u113 Z2513 113),(R (R Z6991 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3351⟩,⟨⟨Z960,(R (R Z4821 u23 23) u87 87),Z960,Z960⟩,⟨Z1847,Z5691,Z1847,Z1847⟩,⟨Z2675,(R (R (R Z7289 u10 10) u64 64) u128 128),Z2675,Z2675⟩,Z3606⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3882,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨Z1146,Z5265,Z1146,Z1146⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5865,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u113 Z2934 113),(R Z7532 u30 30),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z381,(R (R Z4407 u23 23) u87 87),Z381,Z381⟩,⟨(R u92 Z1395 92),Z5413,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u45 Z2312 45),(R (R Z6770 u16 16) u30 30),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u109 Z3137 109)⟩,⟨⟨(R (R (R u14 Z695 14) u16 16) u30 30),Z4696,(R (R (R u14 Z695 14) u16 16) u30 30),(R (R (R u14 Z695 14) u16 16) u30 30)⟩,⟨Z1617,(R (R Z5549 u23 23) u87 87),Z1617,Z1617⟩,⟨(R u113 Z2549 113),(R Z7063 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3432⟩,⟨⟨Z1008,Z4859,Z1008,Z1008⟩,⟨Z1887,Z5720,Z1887,Z1887⟩,⟨(R u113 Z2725 113),(R Z7320 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3660⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3759,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1038,Z5197,Z1038,Z1038⟩,⟨(R u102 Z1989 102),Z5752,(R u102 Z1989 102),(R u102 Z1989 102)⟩,⟨Z2778,(R (R Z7365 u16 16) u30 30),Z2778,Z2778⟩⟩,⟨⟨(R u65 Z225 65),Z4206,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1239,Z5304,Z1239,Z1239⟩,⟨(R u43 Z2221 43),(R (R Z6172 u10 10) u16 16),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2986,(R Z7656 u30 30),Z2986,Z2986⟩⟩,⟨⟨(R Z429 u10 10),Z4504,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨Z1498,Z5460,Z1498,Z1498⟩,⟨(R u109 Z2358 109),(R (R Z6901 u10 10) u16 16),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R Z3205 u128 128)⟩,⟨⟨Z813,Z4775,Z813,Z813⟩,⟨(R u92 Z1668 92),(R (R Z5579 u23 23) u87 87),(R u92 Z1668 92),(R u92 Z1668 92)⟩,⟨(R u113 Z2604 113),(R (R Z7185 u10 10) u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3810,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1102,Z5219,Z1102,Z1102⟩,⟨Z2041,Z5781,Z2041,Z2041⟩,⟨Z2834,Z7406,Z2834,Z2834⟩⟩,⟨⟨(R u102 Z283 102),Z4296,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u26 Z1255 26),(R (R Z5335 u23 23) u87 87),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2242,(R (R Z6446 u64 64) u128 128),Z2242,Z2242⟩,⟨(R u107 Z3033 107),(R Z7772 u30 30),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u43 Z531 43),Z4548,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1554,Z5505,Z1554,Z1554⟩,⟨(R u104 Z2479 104),(R (R Z6945 u64 64) u128 128),(R u104 Z2479 104),(R u104 Z2479 104)⟩,(R Z3261 u128 128)⟩,⟨⟨(R u26 Z894 26),Z4802,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1781,Z5663,Z1781,Z1781⟩,⟨Z2651,(R Z7235 u10 10),Z2651,Z2651⟩,Z3551⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3862,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1132,Z5252,Z1132,Z1132⟩,⟨(R u104 (R u102 Z2090 102) 104),Z5816,(R u104 (R u102 Z2090 102) 104),(R u104 (R u102 Z2090 102) 104)⟩,⟨Z2870,Z7464,Z2870,Z2870⟩⟩,⟨⟨(R Z351 u87 87),(R (R Z4377 u23 23) u87 87),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1374,Z5377,Z1374,Z1374⟩,⟨(R u107 Z2276 107),(R Z6722 u30 30),(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R u92 Z3087 92)⟩,⟨⟨(R u45 (R u14 Z627 14) 45),Z4600,(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,⟨Z1591,(R (R Z5536 u23 23) u87 87),Z1591,Z1591⟩,⟨(R u113 Z2518 113),(R Z7005 u30 30),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3372⟩,⟨⟨Z986,(R (R Z4825 u23 23) u87 87),Z986,Z986⟩,⟨(R Z1859 u40 40),Z5697,(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨Z2680,(R Z7294 u16 16),Z2680,Z2680⟩,Z3615⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3886,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1213,Z5271,Z1213,Z1213⟩,⟨Z2195,Z5870,Z2195,Z2195⟩,⟨Z2947,(R Z7569 u30 30),Z2947,Z2947⟩⟩,⟨⟨(R u104 Z386 104),(R (R Z4412 u23 23) u87 87),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u92 Z1448 92),(R (R Z5422 u23 23) u87 87),(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨(R u109 Z2317 109),Z6788,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u109 Z3145 109)⟩,⟨⟨(R Z746 u16 16),Z4700,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1622 u87 87),(R (R Z5556 u23 23) u87 87),(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u113 Z2553 113),(R Z7098 u30 30),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3437⟩,⟨⟨Z1019,Z4865,Z1019,Z1019⟩,⟨(R u109 (R u102 Z1918 102) 109),Z5724,(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨Z2749,(R Z7327 u16 16),Z2749,Z2749⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3763,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1076,Z5203,Z1076,Z1076⟩,⟨Z2009,Z5758,Z2009,Z2009⟩,⟨Z2787,(R Z7373 u16 16),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z232 65),Z4216,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1243,Z5308,Z1243,Z1243⟩,⟨(R u43 Z2225 43),(R (R (R Z6232 u10 10) u64 64) u128 128),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z2996 u90 90),Z7669,(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R u65 Z446 65),Z4516,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1503,Z5478,Z1503,Z1503⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6918 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3209⟩,⟨⟨(R (R Z826 u76 76) u78 78),Z4782,(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z5583 u23 23) u87 87),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2614 113),(R Z7190 u10 10),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3817,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1111,(R (R Z5224 u23 23) u87 87),Z1111,Z1111⟩,⟨(R u104 (R u102 Z2078 102) 104),Z5785,(R u104 (R u102 Z2078 102) 104),(R u104 (R u102 Z2078 102) 104)⟩,⟨(R Z2838 u87 87),Z7415,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u102 Z292 102),(R (R Z4314 u23 23) u87 87),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R Z1301 u90 90),(R (R Z5339 u23 23) u87 87),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u43 (R u12 Z2246 12) 43),(R (R Z6492 u64 64) u128 128),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨(R u107 Z3042 107),(R (R (R Z7790 u30 30) u64 64) u128 128),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u107 Z557 107),Z4563,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R (R Z1570 u78 78) u90 90),(R (R Z5521 u23 23) u87 87),(R (R Z1570 u78 78) u90 90),(R (R Z1570 u78 78) u90 90)⟩,⟨(R u49 Z2505 49),Z6963,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3318⟩,⟨⟨(R Z930 u90 90),Z4811,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u107 Z1815 107),Z5669,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2663,(R (R (R Z7247 u10 10) u64 64) u128 128),Z2663,Z2663⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3868,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1136,Z5256,Z1136,Z1136⟩,⟨(R u104 Z2094 104),Z5850,(R u104 Z2094 104),(R u104 Z2094 104)⟩,⟨(R u104 Z2878 104),(R (R Z7485 u64 64) u128 128),(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨Z356,(R (R Z4382 u23 23) u87 87),Z356,Z356⟩,⟨(R u92 Z1387 92),Z5389,(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u45 Z2301 45),(R (R Z6747 u64 64) u128 128),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R Z3099 u128 128)⟩,⟨⟨(R u109 Z659 109),Z4617,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1601,(R (R Z5540 u23 23) u87 87),Z1601,Z1601⟩,⟨(R u49 Z2523 49),(R (R Z7030 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3382⟩,⟨⟨Z992,Z4846,Z992,Z992⟩,⟨Z1866,Z5705,Z1866,Z1866⟩,⟨(R u49 Z2694 49),(R Z7299 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3620⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4004,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1217,Z5278,Z1217,Z1217⟩,⟨Z2201,(R Z6038 u16 16),Z2201,Z2201⟩,⟨Z2958,(R Z7579 u30 30),Z2958,Z2958⟩⟩,⟨⟨Z390,(R (R Z4420 u23 23) u87 87),Z390,Z390⟩,⟨(R u92 (R (R Z1462 u76 76) u90 90) 92),(R (R Z5427 u23 23) u87 87),(R u92 (R (R Z1462 u76 76) u90 90) 92),(R u92 (R (R Z1462 u76 76) u90 90) 92)⟩,⟨(R u109 Z2326 109),(R Z6820 u30 30),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3153⟩,⟨⟨Z750,Z4712,Z750,Z750⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R Z5567 u23 23) u87 87),(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2557 113),(R Z7140 u30 30),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3454⟩,⟨⟨(R u92 Z1023 92),Z4875,(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨(R u104 (R u102 Z1972 102) 104),Z5737,(R u104 (R u102 Z1972 102) 104),(R u104 (R u102 Z1972 102) 104)⟩,⟨(R Z2760 u38 38),(R Z7332 u16 16),(R Z2760 u38 38),(R Z2760 u38 38)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3769,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1091 u87 87),Z5207,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R Z2020 u40 40),Z5770,(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨Z2804,(R Z7389 u16 16),Z2804,Z2804⟩⟩,⟨⟨Z244,Z4236,Z244,Z244⟩,⟨Z1247,Z5312,Z1247,Z1247⟩,⟨(R u107 Z2230 107),(R Z6248 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u43 Z3005 43),(R (R Z7687 u64 64) u128 128),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4533,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1513,Z5493,Z1513,Z1513⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6925 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4789,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1731,Z5653,Z1731,Z1731⟩,⟨Z2628,(R (R Z7206 u10 10) u30 30),Z2628,Z2628⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3829,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1124,(R (R Z5231 u23 23) u87 87),Z1124,Z1124⟩,⟨(R u104 Z2082 104),Z5797,(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨Z2844,Z7426,Z2844,Z2844⟩⟩,⟨⟨(R Z323 u23 23),Z4326,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u26 Z1316 26),Z5364,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u43 Z2250 43),(R (R (R Z6598 u30 30) u64 64) u128 128),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3052,(R (R Z7814 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R (R u12 (R Z587 u10 10) 12) u16 16),Z4574,(R (R u12 (R Z587 u10 10) 12) u16 16),(R (R u12 (R Z587 u10 10) 12) u16 16)⟩,⟨Z1575,(R (R Z5526 u23 23) u87 87),Z1575,Z1575⟩,⟨(R u113 Z2509 113),(R Z6973 u30 30),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3327⟩,⟨⟨(R Z934 u90 90),(R (R Z4816 u23 23) u87 87),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u107 Z1830 107),Z5675,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2669,(R (R (R (R Z7264 u10 10) u30 30) u64 64) u128 128),Z2669,Z2669⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3878,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1142,Z5261,Z1142,Z1142⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5858,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R Z2888 u128 128),Z7510,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),(R (R Z4400 u23 23) u87 87),(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨(R u92 Z1391 92),Z5408,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u45 Z2308 45),(R (R (R Z6763 u10 10) u64 64) u128 128),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u45 Z3115 45)⟩,⟨⟨(R Z665 u78 78),Z4680,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1608,(R (R Z5545 u23 23) u87 87),Z1608,Z1608⟩,⟨(R u49 Z2528 49),(R (R (R Z7052 u10 10) u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3394⟩,⟨⟨Z999,Z4855,Z999,Z999⟩,⟨Z1877,Z5713,Z1877,Z1877⟩,⟨(R u113 Z2714 113),(R Z7307 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3641⟩⟩,⟨⟨⟨(R Z192 u76 76),Z4032,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1221,Z5284,Z1221,Z1221⟩,⟨Z2205,(R Z6066 u30 30),Z2205,Z2205⟩,⟨(R u26 Z2964 26),Z7608,(R u26 Z2964 26),(R u26 Z2964 26)⟩⟩,⟨⟨(R u104 Z394 104),Z4474,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1477,Z5443,Z1477,Z1477⟩,⟨(R u45 Z2330 45),(R Z6848 u30 30),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨Z758,Z4724,Z758,Z758⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R Z5571 u23 23) u87 87),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u49 Z2576 49),(R (R Z7171 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3460⟩,⟨⟨Z1027,Z4897,Z1027,Z1027⟩,⟨(R u102 Z1979 102),Z5743,(R u102 Z1979 102),(R u102 Z1979 102)⟩,⟨(R u102 Z2770 102),(R Z7339 u16 16),(R u102 Z2770 102),(R u102 Z2770 102)⟩,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3735,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u92 Z1032 92),Z4903,(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨(R u102 Z1986 102),Z5749,(R u102 Z1986 102),(R u102 Z1986 102)⟩,⟨Z2775,(R (R (R Z7352 u16 16) u64 64) u128 128),Z2775,Z2775⟩⟩,⟨⟨(R u1 Z211 1),Z4048,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z1226 u23 23),Z5300,(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨(R u43 Z2213 43),(R (R Z6098 u64 64) u128 128),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2978,(R (R Z7632 u64 64) u128 128),Z2978,Z2978⟩⟩,⟨⟨(R u104 Z399 104),Z4494,(R u104 Z399 104),(R u104 Z399 104)⟩,⟨Z1494,Z5452,Z1494,Z1494⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z6885 u16 16),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,Z3202⟩,⟨⟨Z776,Z4772,Z776,Z776⟩,⟨(R u92 Z1662 92),(R (R Z5576 u23 23) u87 87),(R u92 Z1662 92),(R u92 Z1662 92)⟩,⟨(R u49 Z2591 49),(R (R (R Z7179 u10 10) u16 16) u30 30),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3795,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1098,Z5215,Z1098,Z1098⟩,⟨(R u104 Z2032 104),Z5778,(R u104 Z2032 104),(R u104 Z2032 104)⟩,⟨Z2821,Z7398,Z2821,Z2821⟩⟩,⟨⟨(R Z270 u38 38),Z4252,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1252 u87 87),(R (R Z5331 u23 23) u87 87),(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨(R u107 Z2238 107),(R Z6314 u30 30),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u43 Z3018 43),(R (R Z7726 u64 64) u128 128),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u43 (R u12 Z519 12) 43),Z4538,(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨Z1518,Z5502,Z1518,Z1518⟩,⟨(R (R Z2456 u40 40) u64 64),Z6935,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,Z3252⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4797,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1772,Z5660,Z1772,Z1772⟩,⟨Z2647,(R (R (R Z7226 u10 10) u64 64) u128 128),Z2647,Z2647⟩,Z3546⟩⟩,⟨⟨⟨Z88,Z3859,Z88,Z88⟩,⟨Z1129,Z5248,Z1129,Z1129⟩,⟨(R u104 (R u102 Z2087 102) 104),Z5810,(R u104 (R u102 Z2087 102) 104),(R u104 (R u102 Z2087 102) 104)⟩,⟨(R (R Z2866 u40 40) u64 64),(R Z7453 u30 30),(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨Z348,(R (R Z4374 u23 23) u87 87),Z348,Z348⟩,⟨Z1371,Z5371,Z1371,Z1371⟩,⟨(R u107 Z2271 107),(R (R Z6710 u64 64) u128 128),(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R (R Z3077 u28 28) u64 64)⟩,⟨⟨Z618,Z4586,Z618,Z618⟩,⟨Z1584,(R (R Z5531 u23 23) u87 87),Z1584,Z1584⟩,⟨(R u113 Z2515 113),(R Z7001 u30 30),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3352⟩,⟨⟨(R Z983 u87 87),(R (R Z4822 u23 23) u87 87),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1851,Z5693,Z1851,Z1851⟩,⟨Z2676,(R (R (R Z7291 u10 10) u64 64) u128 128),Z2676,Z2676⟩,Z3609⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3883,(R u12 Z149 12),(R u12 Z149 12)⟩,⟨Z1147,Z5266,Z1147,Z1147⟩,⟨Z2155,Z5866,Z2155,Z2155⟩,⟨(R u113 Z2937 113),(R (R (R Z7538 u30 30) u64 64) u128 128),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z382,(R (R Z4408 u23 23) u87 87),Z382,Z382⟩,⟨Z1412,(R (R Z5419 u23 23) u87 87),Z1412,Z1412⟩,⟨(R u109 Z2313 109),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u109 Z3139 109)⟩,⟨⟨(R (R u14 (R Z696 u10 10) 14) u30 30),Z4697,(R (R u14 (R Z696 u10 10) 14) u30 30),(R (R u14 (R Z696 u10 10) 14) u30 30)⟩,⟨(R Z1619 u87 87),(R (R Z5550 u23 23) u87 87),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u113 Z2550 113),(R Z7065 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3433⟩,⟨⟨Z1016,Z4861,Z1016,Z1016⟩,⟨Z1890,Z5721,Z1890,Z1890⟩,⟨(R u113 Z2726 113),(R (R Z7323 u16 16) u30 30),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3760,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1042,Z5199,Z1042,Z1042⟩,⟨(R u102 Z1994 102),Z5754,(R u102 Z1994 102),(R u102 Z1994 102)⟩,⟨(R u102 Z2779 102),(R (R Z7366 u16 16) u30 30),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R u65 Z226 65),Z4208,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1240,Z5305,Z1240,Z1240⟩,⟨(R u43 Z2222 43),(R Z6186 u10 10),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2989,(R (R (R Z7659 u30 30) u64 64) u128 128),Z2989,Z2989⟩⟩,⟨⟨(R u65 Z434 65),Z4506,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1499,Z5461,Z1499,Z1499⟩,⟨(R u109 (R u102 Z2360 102) 109),(R (R Z6908 u10 10) u30 30),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,(R Z3206 u128 128)⟩,⟨⟨Z823,Z4777,Z823,Z823⟩,⟨(R Z1675 u128 128),(R (R Z5580 u23 23) u87 87),(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u113 Z2605 113),(R (R Z7186 u10 10) u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3811,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1105,Z5220,Z1105,Z1105⟩,⟨Z2048,Z5782,Z2048,Z2048⟩,⟨(R Z2835 u87 87),(R (R Z7410 u64 64) u128 128),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z285,Z4298,Z285,Z285⟩,⟨(R u26 Z1257 26),(R (R Z5336 u23 23) u87 87),(R u26 Z1257 26),(R u26 Z1257 26)⟩,⟨(R u43 Z2243 43),(R (R Z6448 u64 64) u128 128),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u107 Z3035 107),(R (R (R Z7775 u30 30) u64 64) u128 128),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u107 Z551 107),Z4552,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1560,Z5506,Z1560,Z1560⟩,⟨(R Z2484 u128 128),(R (R Z6958 u64 64) u128 128),(R Z2484 u128 128),(R Z2484 u128 128)⟩,(R Z3262 u128 128)⟩,⟨⟨Z906,Z4808,Z906,Z906⟩,⟨Z1784,Z5665,Z1784,Z1784⟩,⟨Z2659,(R (R (R Z7237 u10 10) u64 64) u128 128),Z2659,Z2659⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3863,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1133,Z5253,Z1133,Z1133⟩,⟨(R u104 (R u102 Z2091 102) 104),Z5842,(R u104 (R u102 Z2091 102) 104),(R u104 (R u102 Z2091 102) 104)⟩,⟨(R u104 Z2872 104),(R (R Z7467 u64 64) u128 128),(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨(R Z352 u87 87),(R (R Z4378 u23 23) u87 87),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1377,Z5378,Z1377,Z1377⟩,⟨(R u45 Z2298 45),(R (R Z6730 u64 64) u128 128),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u92 Z3093 92)⟩,⟨⟨(R u45 (R u14 Z628 14) 45),Z4604,(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨(R Z1593 u23 23),(R (R Z5537 u23 23) u87 87),(R Z1593 u23 23),(R Z1593 u23 23)⟩,⟨(R u113 Z2519 113),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3373⟩,⟨⟨(R Z988 u87 87),Z4838,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R Z1862 u40 40),Z5699,(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨(R u49 Z2682 49),(R Z7295 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3616⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3926,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1214,Z5273,Z1214,Z1214⟩,⟨Z2197,Z5871,Z2197,Z2197⟩,⟨Z2952,Z7570,Z2952,Z2952⟩⟩,⟨⟨Z387,(R (R Z4413 u23 23) u87 87),Z387,Z387⟩,⟨(R u92 Z1457 92),(R (R Z5424 u23 23) u87 87),(R u92 Z1457 92),(R u92 Z1457 92)⟩,⟨(R u109 Z2320 109),Z6794,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u109 Z3147 109)⟩,⟨⟨(R Z747 u16 16),Z4702,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1624 u87 87),(R (R Z5557 u23 23) u87 87),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u113 Z2554 113),(R Z7109 u30 30),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3439⟩,⟨⟨(R u92 Z1020 92),Z4866,(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨(R u109 (R u102 Z1924 102) 109),Z5733,(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨(R Z2755 u38 38),(R Z7328 u16 16),(R Z2755 u38 38),(R Z2755 u38 38)⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3764,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1077,Z5204,Z1077,Z1077⟩,⟨Z2012,Z5759,Z2012,Z2012⟩,⟨Z2789,(R Z7375 u16 16),Z2789,Z2789⟩⟩,⟨⟨(R u65 Z233 65),Z4220,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1244,Z5309,Z1244,Z1244⟩,⟨(R u107 Z2226 107),(R Z6234 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z2997 u90 90),Z7678,(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),Z4520,(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨Z1506,Z5479,Z1506,Z1506⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6919 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R Z3210 u128 128)⟩,⟨⟨(R Z827 u78 78),Z4783,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5584 u23 23) u87 87),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2616 113),(R (R Z7193 u10 10) u30 30),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3818,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1114,(R (R Z5225 u23 23) u87 87),Z1114,Z1114⟩,⟨(R u104 (R u102 Z2079 102) 104),Z5786,(R u104 (R u102 Z2079 102) 104),(R u104 (R u102 Z2079 102) 104)⟩,⟨(R Z2839 u87 87),(R (R Z7422 u64 64) u128 128),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4316 u23 23) u87 87),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1302 u90 90),Z5357,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u43 Z2247 43),(R (R Z6530 u64 64) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u107 Z3044 107),(R (R (R Z7793 u30 30) u64 64) u128 128),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u107 Z558 107),Z4568,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R (R Z1571 u78 78) u90 90),(R (R Z5522 u23 23) u87 87),(R (R Z1571 u78 78) u90 90),(R (R Z1571 u78 78) u90 90)⟩,⟨(R u113 Z2506 113),Z6969,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3321⟩,⟨⟨(R Z931 u90 90),Z4812,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u107 Z1818 107),Z5670,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2665,(R (R Z7257 u10 10) u30 30),Z2665,Z2665⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3874,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1138,Z5257,Z1138,Z1138⟩,⟨(R u104 Z2095 104),Z5854,(R u104 Z2095 104),(R u104 Z2095 104)⟩,⟨Z2879,(R (R Z7487 u64 64) u128 128),Z2879,Z2879⟩⟩,⟨⟨Z359,(R (R Z4384 u23 23) u87 87),Z359,Z359⟩,⟨(R u92 Z1388 92),Z5403,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u45 Z2305 45),(R (R Z6748 u10 10) u16 16),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3105⟩,⟨⟨(R u109 Z660 109),Z4619,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1602,(R (R Z5541 u23 23) u87 87),Z1602,Z1602⟩,⟨(R u49 Z2525 49),(R (R Z7033 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3388⟩,⟨⟨Z993,Z4847,Z993,Z993⟩,⟨(R u104 Z1870 104),Z5708,(R u104 Z1870 104),(R u104 Z1870 104)⟩,⟨(R u113 Z2708 113),(R Z7300 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3633⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4008,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1218,Z5281,Z1218,Z1218⟩,⟨Z2202,(R Z6040 u16 16),Z2202,Z2202⟩,⟨(R u26 Z2959 26),(R (R Z7587 u64 64) u128 128),(R u26 Z2959 26),(R u26 Z2959 26)⟩⟩,⟨⟨Z391,Z4469,Z391,Z391⟩,⟨(R u92 (R (R Z1463 u76 76) u90 90) 92),(R (R Z5428 u23 23) u87 87),(R u92 (R (R Z1463 u76 76) u90 90) 92),(R u92 (R (R Z1463 u76 76) u90 90) 92)⟩,⟨(R u109 Z2327 109),Z6824,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3158⟩,⟨⟨Z753,Z4716,Z753,Z753⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R Z5568 u23 23) u87 87),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2558 113),(R Z7141 u30 30),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3455⟩,⟨⟨(R u92 Z1024 92),Z4894,(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨(R u104 (R u102 Z1973 102) 104),Z5738,(R u104 (R u102 Z1973 102) 104),(R u104 (R u102 Z1973 102) 104)⟩,⟨Z2762,(R (R Z7334 u16 16) u30 30),Z2762,Z2762⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3773,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1093,(R (R Z5208 u23 23) u87 87),Z1093,Z1093⟩,⟨(R Z2021 u40 40),Z5771,(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨(R Z2809 u23 23),(R (R (R Z7391 u16 16) u64 64) u128 128),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨Z247,Z4240,Z247,Z247⟩,⟨(R Z1248 u87 87),(R (R Z5313 u23 23) u87 87),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨(R u107 Z2232 107),(R Z6261 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u43 Z3009 43),(R Z7697 u30 30),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z4534,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1514,Z5494,Z1514,Z1514⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6927 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4793,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1754 u38 38),Z5654,(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨Z2640,(R Z7215 u10 10),Z2640,Z2640⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3830,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1125,(R (R Z5232 u23 23) u87 87),Z1125,Z1125⟩,⟨(R u104 Z2083 104),Z5801,(R u104 Z2083 104),(R u104 Z2083 104)⟩,⟨Z2847,Z7429,Z2847,Z2847⟩⟩,⟨⟨Z328,Z4352,Z328,Z328⟩,⟨(R (R (R u26 (R Z1328 u10 10) 26) u28 28) u30 30),Z5366,(R (R (R u26 (R Z1328 u10 10) 26) u28 28) u30 30),(R (R (R u26 (R Z1328 u10 10) 26) u28 28) u30 30)⟩,⟨(R u43 (R u12 Z2251 12) 43),(R (R (R Z6599 u30 30) u64 64) u128 128),(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨(R Z3073 u64 64),(R (R Z7816 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R (R u12 (R Z588 u10 10) 12) u16 16) u28 28),Z4575,(R (R (R u12 (R Z588 u10 10) 12) u16 16) u28 28),(R (R (R u12 (R Z588 u10 10) 12) u16 16) u28 28)⟩,⟨Z1576,(R (R Z5527 u23 23) u87 87),Z1576,Z1576⟩,⟨(R u113 Z2510 113),Z6974,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3328⟩,⟨⟨(R Z957 u23 23),(R (R Z4817 u23 23) u87 87),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1833,Z5678,Z1833,Z1833⟩,⟨Z2671,(R Z7270 u10 10),Z2671,Z2671⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3879,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1143,Z5262,Z1143,Z1143⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5859,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u113 Z2921 113),(R Z7513 u30 30),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),(R (R Z4402 u23 23) u87 87),(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨(R u92 Z1392 92),Z5409,(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u45 Z2309 45),(R Z6764 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u45 Z3117 45)⟩,⟨⟨(R (R (R u14 (R Z692 u10 10) 14) u16 16) u30 30),Z4684,(R (R (R u14 (R Z692 u10 10) 14) u16 16) u30 30),(R (R (R u14 (R Z692 u10 10) 14) u16 16) u30 30)⟩,⟨Z1610,(R (R Z5546 u23 23) u87 87),Z1610,Z1610⟩,⟨(R u49 Z2529 49),(R Z7053 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3395⟩,⟨⟨Z1001,Z4856,Z1001,Z1001⟩,⟨(R u104 Z1880 104),Z5714,(R u104 Z1880 104),(R u104 Z1880 104)⟩,⟨(R u113 Z2718 113),(R Z7308 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3652⟩⟩,⟨⟨⟨(R Z193 u76 76),Z4034,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R Z1222 u23 23),Z5295,(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2206,Z6074,Z2206,Z2206⟩,⟨(R u26 Z2965 26),(R (R Z7611 u64 64) u128 128),(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨(R u104 Z395 104),Z4476,(R u104 Z395 104),(R u104 Z395 104)⟩,⟨(R Z1489 u30 30),Z5445,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 Z2332 45),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z772,Z4728,Z772,Z772⟩,⟨(R u92 Z1652 92),(R (R Z5572 u23 23) u87 87),(R u92 Z1652 92),(R u92 Z1652 92)⟩,⟨(R u49 Z2579 49),(R (R Z7173 u10 10) u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3462⟩,⟨⟨Z1028,Z4899,Z1028,Z1028⟩,⟨(R u104 (R u102 Z1981 102) 104),Z5744,(R u104 (R u102 Z1981 102) 104),(R u104 (R u102 Z1981 102) 104)⟩,⟨Z2771,(R Z7341 u16 16),Z2771,Z2771⟩,Z3719⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28906 ok28906)
