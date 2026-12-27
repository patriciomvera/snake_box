import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s35599 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359007) (lf 57349) (lf 57349)) (node (lf 1008911880453030032) (lf 8855337954478412857360) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 8412670172895966150788) (lf 138551351017536) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449927719) (lf 1153022671085568042) (lf 7449927719) (lf 7449927719))) (node (node (lf 79791760605864921497911300) (lf 3211601) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1044936279962468516) (lf 1008898681950502940) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1062970472097415308) (lf 12751364158) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 130307497500845) (lf 17181802604) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 5301723143) (lf 1597475) (lf 5301723143) (lf 5301723143)) (node (lf 31339638579237) (lf 1144037459110920220) (lf 31339638579237) (lf 31339638579237)) (node (lf 974931) (lf 9395634188) (lf 974931) (lf 974931)) (lf 13724936101522781798452)) (node (node (lf 117110136283269) (lf 14228414548) (lf 117110136283269) (lf 117110136283269)) (node (lf 102816351084699) (lf 109963242962996) (lf 102816351084699) (lf 102816351084699)) (node (lf 16980386013) (lf 127554087092272) (lf 16980386013) (lf 16980386013)) (lf 141304358985919))) (node (node (node (lf 1597587) (lf 3195179) (lf 1597587) (lf 1597587)) (node (lf 125905692598437) (lf 864774695634042904) (lf 125905692598437) (lf 125905692598437)) (node (lf 57729796874249) (lf 138551887888456) (lf 57729796874249) (lf 57729796874249)) (node (lf 13282160193960349040680) (lf 104458973855792) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 110512261177481) (lf 3318163) (lf 110512261177481) (lf 110512261177481)) (node (lf 8633913990596238000266) (lf 864790088797028380) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8781650092016033906830) (lf 1152998479547695112) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16175194347)) (node (node (lf 44533509398543) (lf 286748) (lf 44533509398543) (lf 44533509398543)) (node (lf 99517816152213) (lf 9371783751342576058408) (lf 99517816152213) (lf 99517816152213)) (node (lf 5973385289) (lf 9529851918) (lf 5973385289) (lf 5973385289)) (lf 8523800679)) (node (node (lf 1261056277933662216) (lf 6641512492847125954576) (lf 1261056277933662216) (lf 1261056277933662216)) (node (lf 8523341883) (lf 105565599039546) (lf 8523341883) (lf 8523341883)) (node (lf 141302345441441) (lf 1044939577892864062) (lf 141302345441441) (lf 141302345441441)) (lf 141304224686273))) (node (node (node (lf 10000375941) (lf 3506487) (lf 10000375941) (lf 10000375941)) (node (lf 1384489) (lf 98966247473176) (lf 1384489) (lf 1384489)) (node (lf 1044953874296242312) (lf 131955220676686) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 7315742795) (lf 104465953177656) (lf 7315742795) (lf 7315742795))) (node (node (lf 9597722763) (lf 3178861) (lf 9597722763) (lf 9597722763)) (node (lf 16040419471) (lf 918839882200645660) (lf 16040419471) (lf 16040419471)) (node (lf 62127843418129) (lf 747672308155727880) (lf 62127843418129) (lf 62127843418129)) (lf 62129856946225)) (node (node (lf 87970662154376) (lf 1597612) (lf 87970662154376) (lf 87970662154376)) (node (lf 4228276263) (lf 8855446054063609479208) (lf 4228276263) (lf 4228276263)) (node (lf 1007691) (lf 81369229557780) (lf 1007691) (lf 1007691)) (lf 16980599019)) (node (node (lf 7969822186296669536392) (lf 1134986279256293392) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 141300197744801) (lf 123157785346106) (lf 141300197744801) (lf 141300197744801)) (node (lf 1925351) (lf 828752495148138532) (lf 1925351) (lf 1925351)) (lf 3547567))) (node (node (node (lf 10134610055) (lf 3293509) (lf 10134610055) (lf 10134610055)) (node (lf 57727112224777) (lf 113259898847256) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928820162629) (lf 139653010145376) (lf 59928820162629) (lf 59928820162629)) (node (lf 68727060930637) (lf 130854635290686) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9887797112474236461060) (lf 3187075) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 1369155862660448272) (lf 1008918473160097820) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 102762974726248130400632900) (lf 17180983304) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 140753663541484)) (node (node (lf 46731190542357) (lf 12886237248) (lf 46731190542357) (lf 46731190542357)) (node (lf 106115288703145) (lf 13423181896) (lf 106115288703145) (lf 106115288703145)) (node (lf 1663131) (lf 90170691289124) (lf 1663131) (lf 1663131)) (lf 139105067245805)) (node (node (lf 10478164980977407000588) (lf 9371756716550672252944) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 46734412161093) (lf 8265060184905422045248) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564549) (lf 93469628776486) (lf 7852564549) (lf 7852564549)) (lf 3358995)))) (node (node (node (node (lf 1106053) (lf 3490079) (lf 1106053) (lf 1106053)) (node (lf 417827) (lf 112159850332176) (lf 417827) (lf 417827)) (node (lf 6912794631) (lf 8855355999663247949896) (lf 6912794631) (lf 6912794631)) (node (lf 16577798375) (lf 17181261866) (lf 16577798375) (lf 16577798375))) (node (node (lf 110510650499207) (lf 3473749) (lf 110510650499207) (lf 110510650499207)) (node (lf 1400875) (lf 1144006672784883740) (lf 1400875) (lf 1400875)) (node (lf 61028197556239) (lf 2097235) (lf 61028197556239) (lf 61028197556239)) (node (lf 8855504637150434525356) (lf 1044939574134571070) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 9731956871) (lf 107213927677976) (lf 9731956871) (lf 9731956871)) (node (lf 64324987412517) (lf 16912449564) (lf 64324987412517) (lf 64324987412517)) (node (lf 1827033) (lf 1098955282677366796) (lf 1827033) (lf 1827033)) (lf 139104664461525)) (node (node (lf 954862087049461892) (lf 15033720928) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1126004372998078618) (lf 9298113875234985246772) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1135030266232471756) (lf 855781796473192498) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 9445881521099734106334))) (node (node (node (lf 2483101701) (lf 3178801) (lf 2483101701) (lf 2483101701)) (node (lf 125906229502117) (lf 1134990677302804504) (lf 125906229502117) (lf 125906229502117)) (node (lf 99135754527527676485861384) (lf 116561923440716) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 128108608430249) (lf 1044942872669356080) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 7379454313395251101828) (lf 3473761) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 130303739076749) (lf 12080021532) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535523155985) (lf 1153002877594271752) (lf 44535523155985) (lf 44535523155985)) (lf 140203907735759)) (node (node (lf 44533509398537) (lf 138546787147804) (lf 44533509398537) (lf 44533509398537)) (node (lf 134702591025317) (lf 8855301938875533361192) (lf 134702591025317) (lf 134702591025317)) (node (lf 5973286937) (lf 9530114062) (lf 5973286937) (lf 5973286937)) (lf 17114783975)) (node (node (lf 101715631349911) (lf 9297843639466133225488) (lf 101715631349911) (lf 101715631349911)) (node (lf 17114341567) (lf 9298059835337991585850) (lf 17114341567) (lf 17114341567)) (node (lf 1153045214564941984) (lf 127554087092304) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 1157564759124345024))) (node (node (node (lf 13221666949) (lf 3440955) (lf 13221666949) (lf 13221666949)) (node (lf 57727112241189) (lf 8264979098121896673304) (lf 57727112241189) (lf 57727112241189)) (node (lf 7181295691) (lf 123159530176596) (lf 7181295691) (lf 7181295691)) (node (lf 16846266603) (lf 17181376568) (lf 16846266603) (lf 16846266603))) (node (node (lf 10403045515) (lf 3342701) (lf 10403045515) (lf 10403045515)) (node (lf 16040583311) (lf 1080969471201902620) (lf 16040583311) (lf 16040583311)) (node (lf 62128917192721) (lf 1153012773199069192) (lf 62128917192721) (lf 62128917192721)) (lf 62129722695761)) (node (node (lf 10403094675) (lf 13087703092) (lf 10403094675) (lf 10403094675)) (node (lf 1396180759832100902) (lf 131952670539816) (lf 1396180759832100902) (lf 1396180759832100902)) (node (lf 1827037) (lf 101165002326036) (lf 1827037) (lf 1827037)) (lf 17114816699)) (node (node (lf 237595) (lf 7084306408210998558736) (lf 237595) (lf 237595)) (node (lf 1153027620231119008) (lf 9298239979323086733370) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1990891) (lf 97867541135396) (lf 1990891) (lf 1990891)) (lf 3293449))) (node (node (node (lf 13356032135) (lf 3424585) (lf 13356032135) (lf 13356032135)) (node (lf 57728185999369) (lf 9371900836136794882072) (lf 57728185999369) (lf 57728185999369)) (node (lf 100344827939109294114947140) (lf 139654889193596) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507057873069) (lf 127556503011396) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 95117487743109) (lf 3416479) (lf 95117487743109) (lf 95117487743109)) (node (lf 1466419) (lf 1144026463994478620) (lf 1466419) (lf 1466419)) (node (lf 134704738771093) (lf 720654015100207116) (lf 134704738771093) (lf 134704738771093)) (lf 7852679219)) (node (node (lf 46731190509573) (lf 954873085252239432) (lf 46731190509573) (lf 46731190509573)) (node (lf 105565532881064) (lf 13825835086) (lf 105565532881064) (lf 105565532881064)) (node (lf 6510321749) (lf 90170691551268) (lf 6510321749) (lf 6510321749)) (lf 1153060609606975724)) (node (node (lf 157234323734542) (lf 9371783738148436525072) (lf 157234323734542) (lf 157234323734542)) (node (lf 97926681115941660810297348) (lf 8265069192104676802624) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443580645) (lf 101166210285606) (lf 16443580645) (lf 16443580645)) (lf 3277077)))) (node (node (node (node (lf 1597573) (lf 3227941) (lf 1597573) (lf 1597573)) (node (lf 1466531) (lf 123154966773776) (lf 1466531) (lf 1466531)) (node (lf 15503843527) (lf 113263120072776) (lf 15503843527) (lf 15503843527)) (node (lf 16040911047) (lf 855785088431358000) (lf 16040911047) (lf 16040911047))) (node (node (lf 84122371432581) (lf 3408215) (lf 84122371432581) (lf 84122371432581)) (node (lf 10994736881380117200906) (lf 112161729380380) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 12322920481182758518798) (lf 140753327874156) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 1957999) (lf 9003083069142965534782) (lf 1957999) (lf 1957999))) (node (node (lf 13892706439) (lf 10201096216) (lf 13892706439) (lf 13892706439)) (node (lf 64325255864341) (lf 8264952085320225423400) (lf 64325255864341) (lf 64325255864341)) (node (lf 1728711) (lf 9395896332) (lf 1728711) (lf 1728711)) (lf 1135041812513980628)) (node (node (lf 83573018345606) (lf 16107462768) (lf 83573018345606) (lf 83573018345606)) (node (lf 4362592315) (lf 131953475846196) (lf 4362592315) (lf 4362592315)) (node (lf 1843297) (lf 1310800) (lf 1843297) (lf 1843297)) (lf 9408965512754617893054))) (node (node (node (lf 4630618117) (lf 3326257) (lf 4630618117) (lf 4630618117)) (node (lf 8412526037914533249156) (lf 8264898033328603856920) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 128107668906181) (lf 138552156323916) (lf 128107668906181) (lf 128107668906181)) (node (lf 132506789159081) (lf 101167015591986) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1138699) (lf 3162467) (lf 1138699) (lf 1138699)) (node (lf 129753983303820) (lf 918836583665713180) (lf 129753983303820) (lf 129753983303820)) (node (lf 62128917192783) (lf 1044923083607834632) (lf 62128917192783) (lf 62128917192783)) (lf 140203773452495)) (node (node (lf 79724190736521) (lf 11275624488) (lf 79724190736521) (lf 79724190736521)) (node (lf 1098979476296319140) (lf 7822320299542938452008) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 15101272265) (lf 738678309751390228) (lf 15101272265) (lf 15101272265)) (lf 8389615731)) (node (node (lf 119307817394325) (lf 837748699420655632) (lf 119307817394325) (lf 119307817394325)) (node (lf 35738356228145) (lf 113262180548666) (lf 35738356228145) (lf 35738356228145)) (node (lf 876647) (lf 140753058922600) (lf 876647) (lf 876647)) (lf 3162371))) (node (node (node (lf 1006706695) (lf 3375425) (lf 1006706695) (lf 1006706695)) (node (lf 31338833174537) (lf 7822284261949826400280) (lf 31338833174537) (lf 31338833174537)) (node (lf 13758980235) (lf 9298239993616737894484) (lf 13758980235) (lf 13758980235)) (node (lf 16040943819) (lf 8707718987882426777656) (lf 16040943819) (lf 16040943819))) (node (node (lf 1155085) (lf 3342703) (lf 1155085) (lf 1155085)) (node (lf 130854635782286) (lf 918844280247222300) (lf 130854635782286) (lf 130854635782286)) (node (lf 942163) (lf 140746615554056) (lf 942163) (lf 942163)) (lf 13577312605488510992464)) (node (node (lf 7748434236364146507923) (lf 12483584058) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3825639465) (lf 927840490828185652) (lf 3825639465) (lf 3825639465)) (node (lf 1810587) (lf 130851816718356) (lf 1810587) (lf 1810587)) (lf 2072701)) (node (node (lf 483355) (lf 92368640737296) (lf 483355) (lf 483355)) (node (lf 1597507) (lf 7527172407557188288576) (lf 1597507) (lf 1597507)) (node (lf 1597603) (lf 8560118002699601379364) (lf 1597603) (lf 1597603)) (lf 3244301))) (node (node (node (lf 40133315338247) (lf 3391821) (lf 40133315338247) (lf 40133315338247)) (node (lf 101716168335497) (lf 138548666662936) (lf 101716168335497) (lf 101716168335497)) (node (lf 130305886871693) (lf 10738098256) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104396091621) (lf 15972810832) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 774698310208405636) (lf 3539325) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 133603213615283) (lf 1135020364117164060) (lf 133603213615283) (lf 133603213615283)) (node (lf 8117540287063797563540) (lf 1152999579327774732) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16577880243)) (node (node (lf 83418980840614172431630340) (lf 13422362691) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1531963) (lf 16107536496) (lf 1531963) (lf 1531963)) (node (lf 6241820749) (lf 11141382182) (lf 6241820749) (lf 6241820749)) (lf 1153060609204256988)) (node (node (lf 123705863905425) (lf 8265006115321614434320) (lf 123705863905425) (lf 123705863905425)) (node (lf 125908377215173) (lf 116561118134336) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906676933) (lf 104464745218086) (lf 15906676933) (lf 15906676933)) (lf 3424537)))) (node (node (node (node (lf 1204363) (lf 3227943) (lf 1204363) (lf 1204363)) (node (lf 88255274414891845003001860) (lf 139647641436176) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 40136939708425) (lf 9371900862525073948744) (lf 40136939708425) (lf 40136939708425)) (node (lf 9076870068535266164902) (lf 655408) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 110511187370117) (lf 3391835) (lf 110511187370117) (lf 110511187370117)) (node (lf 102815948431499) (lf 1409052) (lf 102815948431499) (lf 102815948431499)) (node (lf 1071978770998051014) (lf 630578717843881992) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 13503521126143666995278) (lf 140753058463824) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 26939175854093) (lf 116553869975580) (lf 26939175854093) (lf 26939175854093)) (node (lf 11363716797751741530132) (lf 8264979106917989695528) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 2023575) (lf 1153025967607234572) (lf 2023575) (lf 2023575)) (lf 1135041811574325428)) (node (node (lf 1261038683667202056) (lf 17046986878) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 8523358271) (lf 7527136375461634375738) (lf 8523358271) (lf 8523358271)) (node (lf 193520556802136) (lf 16375873652) (lf 193520556802136) (lf 193520556802136)) (lf 141304358904033))) (node (node (node (lf 9463472261) (lf 3506485) (lf 9463472261) (lf 9463472261)) (node (lf 11342766215) (lf 837764098891923480) (lf 11342766215) (lf 11342766215)) (node (lf 972888033719779464) (lf 116562057658446) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1049465172316979368) (lf 17181327410) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 2885804043) (lf 3211625) (lf 2885804043) (lf 2885804043)) (node (lf 11476983951) (lf 12482723868) (lf 11476983951) (lf 11476983951)) (node (lf 62127843418185) (lf 738665108900970504) (lf 62127843418185) (lf 62127843418185)) (lf 9372026984762366017742)) (node (node (lf 720655664502898824) (lf 112163273670732) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1098979476296204436) (lf 112161460944936) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1007709) (lf 1098966279941685268) (lf 1007709) (lf 1007709)) (lf 8523833451)) (node (node (lf 119309428007049) (lf 927820693310242832) (lf 119309428007049) (lf 119309428007049)) (node (lf 1441187619047669808) (lf 116560715481146) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1925349) (lf 6789149506826970382372) (lf 1925349) (lf 1925349)) (lf 3260675))) (node (node (node (lf 9597689991) (lf 3547567) (lf 9597689991) (lf 9597689991)) (node (lf 26940786647049) (lf 7822320290746845429784) (lf 26940786647049) (lf 26940786647049)) (node (lf 1679437) (lf 9372081013107238862932) (lf 1679437) (lf 1679437)) (node (lf 9224444023324234301610) (lf 1153049060304551992) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9887580933094851559428) (lf 3506545) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 62125695639569) (lf 13422362652) (lf 62125695639569) (lf 62125695639569)) (node (lf 1990867) (lf 1153022668803866632) (lf 1990867) (lf 1990867)) (lf 141303419363565)) (node (node (lf 29139004465171) (lf 1080969471201902627) (lf 29139004465171) (lf 29139004465171)) (node (lf 3825541145) (lf 918836590108311610) (lf 3825541145) (lf 3825541145)) (node (lf 1728715) (lf 882786896194338836) (lf 1728715) (lf 1728715)) (lf 1711436586065756252)) (node (node (lf 1279038238836817932) (lf 11543904272) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1614019) (lf 109964048269376) (lf 1614019) (lf 1614019)) (node (lf 7047258149) (lf 17181212708) (lf 7047258149) (lf 7047258149)) (lf 3293455))) (node (node (node (lf 40134926016521) (lf 3408207) (lf 40134926016521) (lf 40134926016521)) (node (lf 128105521160357) (lf 864783491727163420) (lf 128105521160357) (lf 128105521160357)) (node (lf 990904631520952460) (lf 122606686961702) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 139104396091565) (lf 134155988795496) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 918828891648401540) (lf 3441023) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1089970077883973778) (lf 1135023662652096540) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 729171) (lf 855771899526365196) (lf 729171) (lf 729171)) (lf 68727329415253)) (node (node (lf 117110136283283) (lf 13691543628) (lf 117110136283283) (lf 117110136283283)) (node (lf 11585104749883086422042) (lf 102266661453876) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6241755165) (lf 101165807632432) (lf 6241755165) (lf 6241755165)) (lf 1720444884832075838)) (node (node (lf 123156108083344) (lf 9371810759746200797200) (lf 123156108083344) (lf 123156108083344)) (node (lf 8412670172896167502018) (lf 9371954901322555981888) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15369543845) (lf 1044926379995037734) (lf 15369543845) (lf 15369543845)) (lf 3440925))))) (node (node (node (node (node (lf 90117) (lf 3408159) (lf 90117) (lf 90117)) (node (lf 303139) (lf 109960827043856) (lf 303139) (lf 303139)) (node (lf 1630279) (lf 139650862661696) (lf 1630279) (lf 1630279)) (node (lf 7986798631) (lf 11409162282) (lf 7986798631) (lf 7986798631))) (node (node (lf 79791760605869319544422404) (lf 3375445) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1044928033423917192) (lf 1080956277062172700) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1695823) (lf 13154017348) (lf 1695823) (lf 1695823)) (node (lf 139104127393965) (lf 17181818990) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 9961593089371192508422) (lf 10939924496) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 31339638579221) (lf 16107044892) (lf 31339638579221) (lf 31339638579221)) (node (lf 974919) (lf 882782497342357516) (lf 974919) (lf 974919)) (lf 139104664576213)) (node (node (lf 810731505810817156) (lf 14228676692) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 138001260109995) (lf 112162266251316) (lf 138001260109995) (lf 138001260109995)) (node (lf 14832804045) (lf 129753110380592) (lf 14832804045) (lf 14832804045)) (lf 141304358953199))) (node (node (node (lf 7158066364012550996100) (lf 3244331) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 99517145063557) (lf 918817891967795224) (lf 99517145063557) (lf 99517145063557)) (node (lf 99135754527527676485877828) (lf 139651399532616) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 108807456308923179341512744) (lf 1062953972912341040) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 110512261243017) (lf 3375457) (lf 110512261243017) (lf 110512261243017)) (node (lf 95119232770189) (lf 927840484519739420) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535523156041) (lf 720654014831771656) (lf 44535523156041) (lf 44535523156041)) (lf 140203907735783)) (node (node (lf 26939175837705) (lf 1335324) (lf 26939175837705) (lf 26939175837705)) (node (lf 134702322573477) (lf 7527136365566029725736) (lf 134702322573477) (lf 134702322573477)) (node (lf 5973385241) (lf 78070694674446) (lf 5973385241) (lf 5973385241)) (lf 1040503)) (node (node (lf 88520954929301) (lf 7084234350616960499728) (lf 88520954929301) (lf 88520954929301)) (node (lf 1040447) (lf 9371810782835944980538) (lf 1040447) (lf 1040447)) (node (lf 1153045214564942040) (lf 140750240350270) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 141304224555201))) (node (node (node (lf 11074117765) (lf 3522871) (lf 11074117765) (lf 11074117765)) (node (lf 26940786663461) (lf 9297969744653746339864) (lf 26940786663461) (lf 26940786663461)) (node (lf 1663051) (lf 138552290541646) (lf 1663051) (lf 1663051)) (node (lf 7315742763) (lf 12348686392) (lf 7315742763) (lf 7315742763))) (node (node (lf 10403029131) (lf 3195245) (lf 10403029131) (lf 10403029131)) (node (lf 12819161231) (lf 927847081589604380) (lf 12819161231) (lf 12819161231)) (node (lf 62128917192777) (lf 6789149491433807593480) (lf 62128917192777) (lf 62128917192777)) (lf 62129856913489)) (node (node (lf 3422724115) (lf 12080021539) (lf 3422724115) (lf 3422724115)) (node (lf 1396149973103820838) (lf 123156577386536) (lf 1396149973103820838) (lf 1396149973103820838)) (node (lf 614427) (lf 1098959680723877908) (lf 614427) (lf 614427)) (lf 16980598971)) (node (node (lf 7969822190145161576584) (lf 1143993478645252112) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 141300197695649) (lf 9298167921729048674362) (lf 141300197695649) (lf 141300197695649)) (node (lf 1990887) (lf 11006246948) (lf 1990887) (lf 1990887)) (lf 3178761))) (node (node (node (lf 11208351879) (lf 3342661) (lf 11208351879) (lf 11208351879)) (node (lf 31339370061833) (lf 8265096191712208519192) (lf 31339370061833) (lf 31339370061833)) (node (lf 44535388872717) (lf 9372081019704308629600) (lf 44535388872717) (lf 44535388872717)) (node (lf 13429788193594314408036) (lf 134153170223166) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 95117487743115) (lf 3219847) (lf 95117487743115) (lf 95117487743115)) (node (lf 1369155863667154960) (lf 1080976068271767580) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 102762089264516544363790356) (lf 9002866866674037407752) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 140753663541480)) (node (node (lf 46730922074117) (lf 13087801408) (lf 46730922074117) (lf 46730922074117)) (node (lf 106115288703129) (lf 1080976072298594380) (lf 106115288703129) (lf 106115288703129)) (node (lf 2056347) (lf 11007164452) (lf 2056347) (lf 2056347)) (lf 141304224719085)) (node (node (lf 1279072873654419468) (lf 7084387473004291375120) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 55530505183301) (lf 8855355995265201438784) (lf 55530505183301) (lf 55530505183301)) (node (lf 7852564517) (lf 828753594659766310) (lf 7852564517) (lf 7852564517)) (lf 3391763)))) (node (node (node (node (lf 1138821) (lf 3522847) (lf 1138821) (lf 1138821)) (node (lf 1351843) (lf 8855364976076177129488) (lf 1351843) (lf 1351843)) (node (lf 13893181639) (lf 112163608428616) (lf 13893181639) (lf 13893181639)) (node (lf 15638257863) (lf 140748897517610) (lf 15638257863) (lf 15638257863))) (node (node (lf 92919001325703) (lf 3490133) (lf 92919001325703) (lf 92919001325703)) (node (lf 1342104577679573002) (lf 98967589650460) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 12322920481182758551622) (lf 2097363) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 9298240007368015970476) (lf 1062953972912488510) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 113809185431687) (lf 1008913529116033048) (lf 113809185431687) (lf 113809185431687)) (node (lf 64324987412501) (lf 17046683676) (lf 64324987412501) (lf 64324987412501)) (node (lf 1777863) (lf 140746883989516) (lf 1777863) (lf 1777863)) (lf 139104664461493)) (node (node (lf 954862087250813060) (lf 15033172035) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1126004372998013082) (lf 8855446060660679245876) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1843423) (lf 12349341752) (lf 1843423) (lf 1843423)) (lf 9445881521099733975230))) (node (node (node (lf 4630585349) (lf 3211569) (lf 4630585349) (lf 4630585349)) (node (lf 6641602578041397330052) (lf 1143997876691763224) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 128106595147973) (lf 8855446073854818779212) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789388489) (lf 127550328799280) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 7379454317793297612932) (lf 3490145) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 95119165653132) (lf 1135006070465789980) (lf 95119165653132) (lf 95119165653132)) (node (lf 53331750412361) (lf 87970057420808) (lf 53331750412361) (lf 53331750412361)) (lf 17114734831)) (node (node (lf 10035389090457605750796) (lf 954870334661230632) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 134702591025301) (lf 105564391079976) (lf 134702591025301) (lf 134702591025301)) (node (lf 15101272277) (lf 17181032462) (lf 15101272277) (lf 15101272277)) (lf 139654554599654)) (node (node (lf 101715094462601) (lf 9371630615761105649680) (lf 101715094462601) (lf 101715094462601)) (node (lf 17114325179) (lf 8265060181606887161914) (lf 17114325179) (lf 17114325179)) (node (lf 1153045214564909216) (lf 129753110380624) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 1157564759124213952))) (node (node (node (lf 13221798021) (lf 3506491) (lf 13221798021) (lf 13221798021)) (node (lf 31339370061863) (lf 102264782405656) (lf 31339370061863) (lf 31339370061863)) (node (lf 99740291179273090748661770) (lf 9298167936022699835476) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906726091) (lf 7231979461982978293816) (lf 15906726091) (lf 15906726091))) (node (node (lf 11476787339) (lf 3162479) (lf 11476787339) (lf 11476787339)) (node (lf 104465014505614) (lf 12885426204) (lf 104465014505614) (lf 104465014505614)) (node (lf 101553901350691461164236816) (lf 828737101985349640) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 62129722695729)) (node (node (lf 12013707411) (lf 900827140340645946) (lf 12013707411) (lf 12013707411)) (node (lf 1396180759832051750) (lf 138549740404776) (lf 1396180759832051750) (lf 1396180759832051750)) (node (lf 1810643) (lf 9002839851673342902292) (lf 1810643) (lf 1810643)) (lf 16846315707)) (node (node (lf 3959660571) (lf 7822176171160722800656) (lf 3959660571) (lf 3959660571)) (node (lf 140750441922720) (lf 138550948364346) (lf 140750441922720) (lf 140750441922720)) (node (lf 1925315) (lf 801730898994544676) (lf 1925315) (lf 1925315)) (lf 3326217))) (node (node (node (lf 7305658333200028598407) (lf 3539273) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 101716168335525) (lf 123155503644696) (lf 101716168335525) (lf 101716168335525)) (node (lf 100344237589254090412032012) (lf 1004392885984198664) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104127639757) (lf 17181474884) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 112709673787525) (lf 3441021) (lf 112709673787525) (lf 112709673787525)) (node (lf 3959857203) (lf 1008919572671741980) (lf 3959857203) (lf 3959857203)) (node (lf 134705007206597) (lf 639588116121894924) (lf 134705007206597) (lf 134705007206597)) (lf 16577896691)) (node (node (lf 46732801187861) (lf 1008916280780783688) (lf 46732801187861) (lf 46732801187861)) (node (lf 105565532881048) (lf 1080980470345105492) (lf 105565532881048) (lf 105565532881048)) (node (lf 6510321741) (lf 1098968479770247204) (lf 6510321741) (lf 6510321741)) (lf 1153060609606975708)) (node (node (lf 19193643022) (lf 7379562399781945344016) (lf 19193643022) (lf 19193643022)) (node (lf 97926681115943859833552900) (lf 8855365002464456196160) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638241477) (lf 7010591501604692099110) (lf 15638241477) (lf 15638241477)) (lf 3326229)))) (node (node (node (node (lf 1138823) (lf 3309861) (lf 1138823) (lf 1138823)) (node (lf 10773132748219717271556) (lf 9371954874934276915216) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 13893165191) (lf 8855392028460266979400) (lf 13893165191) (lf 13893165191)) (node (lf 16040911015) (lf 1044936275599491120) (lf 16040911015) (lf 16040911015))) (node (node (lf 92918464454789) (lf 3424599) (lf 92918464454789) (lf 92918464454789)) (node (lf 12550774955) (lf 113261241024540) (lf 12550774955) (lf 12550774955)) (node (lf 113813078204559) (lf 140753462091886) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129856929871) (lf 1044942872669454404) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 927820697673220230) (lf 13087473688) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 64324987297813) (lf 98967321215016) (lf 64324987297813) (lf 64324987297813)) (node (lf 2023635) (lf 129751768203276) (lf 2023635) (lf 2023635)) (lf 1135041812513980596)) (node (node (lf 1253401) (lf 16107724912) (lf 1253401) (lf 1253401)) (node (lf 4362592315) (lf 138550545711156) (lf 4362592315) (lf 4362592315)) (node (lf 53332555800657) (lf 15570567272) (lf 53332555800657) (lf 53332555800657)) (lf 141304359002353))) (node (node (node (lf 2483200005) (lf 3227955) (lf 2483200005) (lf 2483200005)) (node (lf 8412526040113556504708) (lf 92369177608216) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 128106595131529) (lf 139651667968076) (lf 128106595131529) (lf 128106595131529)) (node (lf 1080992019110461640) (lf 104465550524466) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1006739467) (lf 3228003) (lf 1006739467) (lf 1006739467)) (node (lf 1062944631225090188) (lf 927843783054671900) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53331750412305) (lf 1071944681372106760) (lf 53331750412305) (lf 53331750412305)) (lf 17114718439)) (node (node (lf 88520417992845) (lf 13087604776) (lf 88520417992845) (lf 88520417992845)) (node (lf 1098979476296319124) (lf 8855337967672552390696) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 15101272217) (lf 10738630676) (lf 15101272217) (lf 15101272217)) (lf 8389615723)) (node (node (lf 101715094446217) (lf 864770297587531792) (lf 101715094446217) (lf 101715094446217)) (node (lf 1441187619047669808) (lf 9298086856935755857978) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 843843) (lf 1071986464424575084) (lf 843843) (lf 843843)) (lf 3187075))) (node (node (node (lf 2617319431) (lf 3408193) (lf 2617319431) (lf 2617319431)) (node (lf 57728185999399) (lf 105563317338136) (lf 57728185999399) (lf 57728185999399)) (node (lf 13893197963) (lf 9372026969911710318676) (lf 13893197963) (lf 13893197963)) (node (lf 16040943787) (lf 8560172056890246201400) (lf 16040943787) (lf 16040943787))) (node (node (lf 15944059559947) (lf 3375473) (lf 15944059559947) (lf 15944059559947)) (node (lf 130854635749518) (lf 927851479636181020) (lf 130854635749518) (lf 130854635749518)) (node (lf 679955) (lf 101164197019656) (lf 679955) (lf 679955)) (lf 13577312605488510795824)) (node (node (lf 1220629) (lf 12482797626) (lf 1220629) (lf 1220629)) (node (lf 3825639449) (lf 1008905284121002036) (lf 3825639449) (lf 3825639449)) (node (lf 1827019) (lf 134150351650836) (lf 1827019) (lf 1827019)) (lf 68727732084845)) (node (node (lf 12550627475) (lf 837764098355052560) (lf 12550627475) (lf 12550627475)) (node (lf 565315) (lf 7600959383852160712768) (lf 565315) (lf 565315)) (node (lf 8929278100447367282850) (lf 1153022670682914852) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3293453))) (node (node (node (lf 13745036271621) (lf 3457357) (lf 13745036271621) (lf 13745036271621)) (node (lf 128105521160359) (lf 139648178307096) (lf 128105521160359) (lf 128105521160359)) (node (lf 130305886822541) (lf 17181179987) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057823949) (lf 2097232) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 918813498284261508) (lf 3359103) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 133603213598867) (lf 1144027563506122780) (lf 133603213598867) (lf 133603213598867)) (node (lf 9003002018649834406036) (lf 666609713886167052) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16846315699)) (node (node (lf 83418980840616371454885892) (lf 13423370312) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 34638576115755) (lf 16912842876) (lf 34638576115755) (lf 34638576115755)) (node (lf 8389369941) (lf 855775199403425830) (lf 8389369941) (lf 8389369941)) (lf 2089087)) (node (node (lf 123708011454617) (lf 8855301925681393827856) (lf 123708011454617) (lf 123708011454617)) (node (lf 117111478853765) (lf 9298113881832055013440) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906676901) (lf 134151559610406) (lf 15906676901) (lf 15906676901)) (lf 3522841)))) (node (node (node (node (lf 1335435) (lf 3309863) (lf 1335435) (lf 1335435)) (node (lf 10773348927598900822020) (lf 756688302966538264) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 57729796874309) (lf 8855446071655795523656) (lf 57729796874309) (lf 57729796874309)) (node (lf 1908841) (lf 15570108464) (lf 1908841) (lf 1908841))) (node (node (lf 110512261111941) (lf 3440987) (lf 110512261111941) (lf 110512261111941)) (node (lf 129205167038635) (lf 138550008840220) (lf 129205167038635) (lf 129205167038635)) (node (lf 999912930287337614) (lf 76974940848136) (lf 999912930287337614) (lf 999912930287337614)) (lf 13503584177088541573198)) (node (node (lf 44531361898509) (lf 116553870237724) (lf 44531361898509) (lf 44531361898509)) (node (lf 101716973740197) (lf 8855274917277769089064) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076798002143725928598) (lf 140746884251660) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 2023543)) (node (node (lf 1261056275853246472) (lf 17047249022) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 8523358271) (lf 7822284280641524072506) (lf 8523358271) (lf 8523358271)) (node (lf 193520556802128) (lf 2097312) (lf 193520556802128) (lf 193520556802128)) (lf 141304358904001))) (node (node (node (lf 10000343173) (lf 3359031) (lf 10000343173) (lf 10000343173)) (node (lf 15503532199) (lf 11543969816) (lf 15503532199) (lf 15503532199)) (node (lf 1044945627757707400) (lf 9298113889528636407886) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1080992019110232232) (lf 1044932977064804402) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 5033287691) (lf 3228009) (lf 5033287691) (lf 5033287691)) (node (lf 16040419495) (lf 1135009369000722460) (lf 16040419495) (lf 16040419495)) (node (lf 44535388905489) (lf 90169080578056) (lf 44535388905489) (lf 44535388905489)) (lf 1974385)) (node (node (lf 79724123619464) (lf 123158389948512) (lf 79724123619464) (lf 79724123619464)) (node (lf 3825623079) (lf 8855364989270316662824) (lf 3825623079) (lf 3825623079)) (node (lf 761883) (lf 140748226986004) (lf 761883) (lf 761883)) (lf 8523833403)) (node (node (lf 6789122479188201341064) (lf 1008885487810871312) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 175926222979120) (lf 9298113878533520130106) (lf 175926222979120) (lf 175926222979120)) (node (lf 1990885) (lf 91270471270436) (lf 1990885) (lf 1990885)) (lf 3293443))) (node (node (node (lf 10134560903) (lf 3195205) (lf 10134560903) (lf 10134560903)) (node (lf 57727649128485) (lf 8265042148516679974936) (lf 57727649128485) (lf 57727649128485)) (node (lf 59928820162635) (lf 131956428636256) (lf 59928820162635) (lf 59928820162635)) (node (lf 1941613) (lf 107764890763326) (lf 1941613) (lf 1941613))) (node (node (lf 81000833945388945089052676) (lf 3178869) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 62126769446929) (lf 1135017065582231580) (lf 62126769446929) (lf 62126769446929)) (node (lf 1728659) (lf 104462731952136) (lf 1728659) (lf 1728659)) (lf 141303419347177)) (node (node (lf 46731190509587) (lf 1080969474624847936) (lf 46731190509587) (lf 46731190509587)) (node (lf 35737953542169) (lf 954865387127341114) (lf 35737953542169) (lf 35737953542169)) (node (lf 2056403) (lf 9002893894868871446548) (lf 2056403) (lf 2056403)) (lf 1711436586065690716)) (node (node (lf 10478164980977407000588) (lf 6862999522521609830416) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1630403) (lf 9298059838636526469184) (lf 1630403) (lf 1630403)) (node (lf 7852630117) (lf 9002866882067200196644) (lf 7852630117) (lf 7852630117)) (lf 3375377))) (node (node (node (lf 40134926082057) (lf 3457359) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104447385737) (lf 900812289282998300) (lf 128104447385737) (lf 128104447385737)) (node (lf 1062962225558880396) (lf 679984) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132507057627309) (lf 17181769832) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1171471) (lf 3473791) (lf 1171471) (lf 1171471)) (node (lf 8929061900174174208146) (lf 1080987063388209180) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 729159) (lf 1062937482385784844) (lf 729159) (lf 729159)) (lf 68727329300565)) (node (node (lf 99516071190661) (lf 13691805772) (lf 99516071190661) (lf 99516071190661)) (node (lf 105015911276699) (lf 9297996781644673400884) (lf 105015911276699) (lf 105015911276699)) (node (lf 8389369885) (lf 1310768) (lf 8389369885) (lf 8389369885)) (lf 1720444884563640382)) (node (node (lf 123158188531864) (lf 7527172381168909221904) (lf 123158188531864) (lf 123158188531864)) (node (lf 7822338331541218279556) (lf 131954281152576) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9003074085041038983332) (lf 1153049059096592422) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3473693))))) (node (node (node (node (node (lf 90119) (lf 3440927) (lf 90119) (lf 90119)) (node (lf 319523) (lf 7600977371862391160848) (lf 319523) (lf 319523)) (node (lf 5302198343) (lf 7600977402648716738632) (lf 5302198343) (lf 5302198343)) (node (lf 6912794663) (lf 127554758180906) (lf 6912794663) (lf 6912794663))) (node (node (lf 84122371432583) (lf 3391829) (lf 84122371432583) (lf 84122371432583)) (node (lf 1044936279962468488) (lf 11274616860) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 44535523139599) (lf 680016) (lf 44535523139599) (lf 44535523139599)) (node (lf 9298240007368016167116) (lf 17181868148) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 9731956875) (lf 13087408144) (lf 9731956875) (lf 9731956875)) (node (lf 64325255864371) (lf 1135039055815114780) (lf 64325255864371) (lf 64325255864371)) (node (lf 1540295949653000262) (lf 76971183046668) (lf 1540295949653000262) (lf 1540295949653000262)) (lf 139104664576181)) (node (node (lf 954846693886673028) (lf 1080987068958376032) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 855786745484361882) (lf 113261777895476) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16980353237) (lf 130852622024752) (lf 16980353237) (lf 16980353237)) (lf 140204578824383))) (node (node (node (lf 872488965) (lf 3309867) (lf 872488965) (lf 872488965)) (node (lf 125906229469349) (lf 1080947480969052184) (lf 125906229469349) (lf 125906229469349)) (node (lf 99135164195684672269221896) (lf 8265069198701746569292) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 132506789404873) (lf 1098982770468175920) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 6198790635083801870468) (lf 3408225) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 130303739125925) (lf 954862082686615580) (lf 130303739125925) (lf 130303739125925)) (node (lf 53331750412365) (lf 78074452492296) (lf 53331750412365) (lf 53331750412365)) (lf 132507192058063)) (node (node (lf 44531361882121) (lf 548892) (lf 44531361882121) (lf 44531361882121)) (node (lf 134702322573461) (lf 7600923341861002149928) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510288969) (lf 1153022669206519822) (lf 6510288969) (lf 6510288969)) (lf 974951)) (node (node (lf 101715094462613) (lf 7822104113566684741648) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953575611) (lf 7822320309438543102010) (lf 12953575611) (lf 12953575611)) (node (lf 1013431976714764448) (lf 1062957274937262148) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 141303419248833))) (node (node (node (lf 13221601413) (lf 3359035) (lf 13221601413) (lf 13221601413)) (node (lf 31338833174565) (lf 9371756720948718764056) (lf 31338833174565) (lf 31338833174565)) (node (lf 5302231115) (lf 139651802185806) (lf 5302231115) (lf 5302231115)) (node (lf 7449960491) (lf 129754720993336) (lf 7449960491) (lf 7449960491))) (node (node (lf 11476770955) (lf 3244397) (lf 11476770955) (lf 11476770955)) (node (lf 16040583335) (lf 954868679756480540) (lf 16040583335) (lf 16040583335)) (node (lf 53331750363153) (lf 91268592222216) (lf 53331750363153) (lf 53331750363153)) (lf 62129856913457)) (node (node (lf 10109185075051814354963) (lf 12080930868) (lf 10109185075051814354963) (lf 10109185075051814354963)) (node (lf 1396180759832100914) (lf 9298167911833444024360) (lf 1396180759832100914) (lf 1396180759832100914)) (node (lf 1007643) (lf 140747420860436) (lf 1007643) (lf 1007643)) (lf 17114816755)) (node (node (lf 7969822190145161560200) (lf 6641584550441164013584) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 106115624272032) (lf 9371954898024021098554) (lf 106115624272032) (lf 106115624272032)) (node (lf 1892547) (lf 1044925280483147812) (lf 1892547) (lf 1892547)) (lf 3211529))) (node (node (node (lf 13355835527) (lf 3375433) (lf 13355835527) (lf 13355835527)) (node (lf 57728186064937) (lf 8855392002071987912728) (lf 57728186064937) (lf 57728186064937)) (node (lf 59928820162573) (lf 138554572243056) (lf 59928820162573) (lf 59928820162573)) (node (lf 13429734148749317144652) (lf 17181425726) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 112709673787531) (lf 3375485) (lf 112709673787531) (lf 112709673787531)) (node (lf 11216124835161333628944) (lf 13690830876) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 102762974726248130400632852) (lf 1153025967338799112) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 140753663525096)) (node (node (lf 46732801155093) (lf 918844288233209928) (lf 46732801155093) (lf 46732801155093)) (node (lf 101716973658265) (lf 13691617356) (lf 101716973658265) (lf 101716973658265)) (node (lf 9224371956932425629850) (lf 855774099891798052) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 139104664527069)) (node (node (lf 19193348110) (lf 102264245534736) (lf 19193348110) (lf 19193348110)) (node (lf 42336097181701) (lf 112163071557696) (lf 42336097181701) (lf 42336097181701)) (node (lf 6778560549) (lf 1044926379994775590) (lf 6778560549) (lf 6778560549)) (lf 3178773)))) (node (node (node (node (lf 1204357) (lf 3178789) (lf 1204357) (lf 1204357)) (node (lf 1368227) (lf 113259361976336) (lf 1368227) (lf 1368227)) (node (lf 15503794375) (lf 8265069196502723313736) (lf 15503794375) (lf 15503794375)) (node (lf 15638257831) (lf 11945787440) (lf 15638257831) (lf 15638257831))) (node (node (lf 110511187370119) (lf 3539285) (lf 110511187370119) (lf 110511187370119)) (node (lf 1342130966965346338) (lf 102266124582940) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 12322785372643846045710) (lf 2097375) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 9298226494919463764140) (lf 1098982770468323390) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 13892722831) (lf 10200834072) (lf 13892722831) (lf 13892722831)) (node (lf 31339638464533) (lf 1144052852273938460) (lf 31339638464533) (lf 31339638464533)) (node (lf 2023641) (lf 7010591487311040937996) (lf 2023641) (lf 2023641)) (lf 139104664330421)) (node (node (lf 10268893331) (lf 15033983072) (lf 10268893331) (lf 10268893331)) (node (lf 1126002723126591642) (lf 123157382692916) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1827023) (lf 12751994942) (lf 1827023) (lf 1827023)) (lf 9445881521099197104318))) (node (node (node (lf 1409392645) (lf 3244337) (lf 1409392645) (lf 1409392645)) (node (lf 8412526040113757855906) (lf 6641584554839210524696) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 110514274869385) (lf 123158993305676) (lf 110514274869385) (lf 110514274869385)) (node (lf 132506789388457) (lf 17180524592) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 7379454317793767399558) (lf 3514795) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 129753983303844) (lf 1144013269854748700) (lf 129753983303844) (lf 129753983303844)) (node (lf 62127843434569) (lf 10738532360) (lf 62127843434569) (lf 62127843434569)) (lf 16175194319)) (node (node (lf 10035389090457605750792) (lf 1008913530189774888) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 134702322458773) (lf 9298023796645367906344) (lf 134702322458773) (lf 134702322458773)) (node (lf 14564368585) (lf 1071934784022380558) (lf 14564368585) (lf 14564368585)) (lf 2056315)) (node (node (lf 88520954912905) (lf 756683904920027152) (lf 88520954912905) (lf 88520954912905)) (node (lf 139650863194298) (lf 112162668904506) (lf 139650863194298) (lf 139650863194298)) (node (lf 843877) (lf 1062977066146562152) (lf 843877) (lf 843877)) (lf 1157564758318907584))) (node (node (node (lf 7231862348606289805445) (lf 3522875) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 26940786663433) (lf 9371783742546483036184) (lf 26940786663433) (lf 26940786663433)) (node (lf 13893214411) (lf 9371954912317672259668) (lf 13893214411) (lf 13893214411)) (node (lf 15906726059) (lf 855785089639366712) (lf 15906726059) (lf 15906726059))) (node (node (lf 13624270987) (lf 3211631) (lf 13624270987) (lf 13624270987)) (node (lf 130854635782310) (lf 1135012667535654940) (lf 130854635782310) (lf 130854635782310)) (node (lf 696403) (lf 9127198728) (lf 696403) (lf 696403)) (lf 62129722499121)) (node (node (lf 12013723795) (lf 954870335869190202) (lf 12013723795) (lf 12013723795)) (node (lf 1515577) (lf 139649252048936) (lf 1515577) (lf 1515577)) (node (lf 1810635) (lf 1153022669609173012) (lf 1810635) (lf 1810635)) (lf 16846250171)) (node (node (lf 221203) (lf 8264898028930557345808) (lf 221203) (lf 221203)) (node (lf 1153027620231119008) (lf 139650460008506) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1990851) (lf 101166076067876) (lf 1990851) (lf 1990851)) (lf 3178765))) (node (node (node (lf 1122313) (lf 3293515) (lf 1122313) (lf 1122313)) (node (lf 92919941079177) (lf 131951596797976) (lf 92919941079177) (lf 92919941079177)) (node (lf 100344827939109294114947084) (lf 1004393985495842824) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127639725) (lf 15570108496) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 112711552868493) (lf 3473789) (lf 112711552868493) (lf 112711552868493)) (node (lf 92487031319405306755432466) (lf 1080977167783411740) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 134704470204565) (lf 78074720927756) (lf 134704470204565) (lf 134704470204565)) (lf 16846332147)) (node (node (lf 46732801122309) (lf 1080973874818842696) (lf 46732801122309) (lf 46732801122309)) (node (lf 101716906541208) (lf 14228488276) (lf 101716906541208) (lf 101716906541208)) (node (lf 8389402717) (lf 140748495519780) (lf 8389402717) (lf 8389402717)) (lf 1153060609606910172)) (node (node (lf 157234323734542) (lf 7527136352371890192400) (lf 157234323734542) (lf 157234323734542)) (node (lf 117111747322053) (lf 113262583201856) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638241445) (lf 8560118003799113007142) (lf 15638241445) (lf 15638241445)) (lf 3375385)))) (node (node (node (node (lf 1204359) (lf 3326245) (lf 1204359) (lf 1204359)) (node (lf 10773348927599102173218) (lf 131951059927056) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 8486430125394151096454) (lf 116561655005256) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577781927) (lf 140749836845104) (lf 16577781927) (lf 16577781927))) (node (node (lf 110510650499205) (lf 3490135) (lf 110510650499205) (lf 110510650499205)) (node (lf 11611234443) (lf 123156845821980) (lf 11611234443) (lf 11611234443)) (node (lf 131405532717199) (lf 720652915320127496) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129856897103) (lf 140750642348100) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1187857) (lf 107213658325020) (lf 1187857) (lf 1187857)) (node (lf 11363446580124630417428) (lf 7084387486198430908456) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 2023623) (lf 17181016076) (lf 2023623) (lf 2023623)) (lf 1135041812513849524)) (node (node (lf 31337759285257) (lf 16912769148) (lf 31337759285257) (lf 31337759285257)) (node (lf 69823350956091) (lf 139650057355316) (lf 69823350956091) (lf 69823350956091)) (node (lf 1585320401323098192) (lf 15839002732) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 141304359002337))) (node (node (node (lf 4630683653) (lf 3375413) (lf 4630683653) (lf 4630683653)) (node (lf 1368103) (lf 9297915701458217795608) (lf 1368103) (lf 1368103)) (node (lf 128107668906121) (lf 8265096221399022469198) (lf 128107668906121) (lf 128107668906121)) (node (lf 1080992019110461608) (lf 129754318340146) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 2885787659) (lf 3309923) (lf 2885787659) (lf 2885787659)) (node (lf 129753983254668) (lf 1008908577555300380) (lf 129753983254668) (lf 129753983254668)) (node (lf 62127843434513) (lf 140748226887688) (lf 62127843434513) (lf 62127843434513)) (lf 16040911055)) (node (node (lf 88520417992841) (lf 98967590559796) (lf 88520417992841) (lf 88520417992841)) (node (lf 9002839869819446395028) (lf 109962437656616) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14564270233) (lf 87970862989332) (lf 14564270233) (lf 14564270233)) (lf 8389615675)) (node (node (lf 101715631349897) (lf 900799095143366672) (lf 101715631349897) (lf 101715631349897)) (node (lf 175926223028280) (lf 8265096210403906191418) (lf 175926223028280) (lf 175926223028280)) (node (lf 106994141370981130044981282) (lf 140753864228980) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3227907))) (node (node (node (lf 2617368583) (lf 3506497) (lf 2617368583) (lf 2617368583)) (node (lf 57727112241161) (lf 9298023787849274884120) (lf 57727112241161) (lf 57727112241161)) (node (lf 15772246155) (lf 138552693194836) (lf 15772246155) (lf 15772246155)) (node (lf 16846250155) (lf 1044936275599687736) (lf 16846250155) (lf 16846250155))) (node (node (lf 15944059559941) (lf 3408241) (lf 15944059559941) (lf 15944059559941)) (node (lf 35737416572945) (lf 1008916274136809500) (lf 35737416572945) (lf 35737416572945)) (node (lf 1745107) (lf 7010591485112017682440) (lf 1745107) (lf 1745107)) (lf 13577312604388730732592)) (node (node (lf 15944596496403) (lf 13087752250) (lf 15944596496403) (lf 15944596496403)) (node (lf 4362543145) (lf 12081004596) (lf 4362543145) (lf 4362543145)) (node (lf 2056415) (lf 17181081620) (lf 2056415) (lf 2056415)) (lf 14020088513050675347548)) (node (node (lf 12550627467) (lf 927836090902626320) (lf 12550627467) (lf 12550627467)) (node (lf 581699) (lf 8265042170506912530496) (lf 581699) (lf 581699)) (node (lf 7315726437) (lf 104464611000356) (lf 7315726437) (lf 7315726437)) (lf 3326221))) (node (node (node (lf 22541666230281) (lf 3490125) (lf 22541666230281) (lf 22541666230281)) (node (lf 128104447402121) (lf 810740295393411100) (lf 128104447402121) (lf 128104447402121)) (node (lf 130306960629901) (lf 1004393987374891044) (lf 130306960629901) (lf 130306960629901)) (node (lf 132507057823917) (lf 129757942218856) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 918828891648401546) (lf 3383707) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 837768498751226002) (lf 1008922871206674460) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 9002984002601856041108) (lf 87970325856268) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 9224480056519836713138)) (node (node (lf 99516071190675) (lf 927853686511222860) (lf 99516071190675) (lf 99516071190675)) (node (lf 11585104751532957909018) (lf 17047060606) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6241820701) (lf 91270203179046) (lf 6241820701) (lf 6241820701)) (lf 1720444884832141422)) (node (node (lf 123708011454609) (lf 105562780467216) (lf 123708011454609) (lf 123708011454609)) (node (lf 125908377247941) (lf 8855446067257749012544) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443547845) (lf 17181229094) (lf 16443547845) (lf 16443547845)) (lf 3375389)))) (node (node (node (node (lf 1597579) (lf 3326247) (lf 1597579) (lf 1597579)) (node (lf 99517413531813) (lf 810731499300290584) (lf 99517413531813) (lf 99517413531813)) (node (lf 44535120437257) (lf 123158724870216) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129454243913) (lf 16375513136) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 92919001391241) (lf 3490139) (lf 92919001391241) (lf 92919001391241)) (node (lf 12550758539) (lf 139649520484380) (lf 12550758539) (lf 12550758539)) (node (lf 1071978770998050958) (lf 630578719991365640) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 13503584177088541540430)) (node (node (lf 26939175854089) (lf 123156241842204) (lf 26939175854089) (lf 26939175854089)) (node (lf 101716973740181) (lf 102265856147496) (lf 101716973740181) (lf 101716973740181)) (node (lf 1777753) (lf 1153051256375050252) (lf 1777753) (lf 1777753)) (lf 8523800691)) (node (node (lf 1261056277933662228) (lf 1144052856904466556) (lf 1261056277933662228) (lf 1261056277933662228)) (node (lf 516155) (lf 8265006138411358617658) (lf 516155) (lf 516155)) (node (lf 193520556769360) (lf 882809991307231294) (lf 193520556769360) (lf 193520556769360)) (lf 141304358772929))) (node (node (node (lf 11074084997) (lf 3408183) (lf 11074084997) (lf 11074084997)) (node (lf 15503515783) (lf 7084360455804573614104) (lf 15503515783) (lf 15503515783)) (node (lf 8560262138234951729288) (lf 8855446074954330406990) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1080992018976014504) (lf 1062947375842721842) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 2885902347) (lf 3309929) (lf 2885902347) (lf 2885902347)) (node (lf 12819193999) (lf 1144016568389681180) (lf 12819193999) (lf 12819193999)) (node (lf 62128917192781) (lf 8560027915313891016712) (lf 62128917192781) (lf 62128917192781)) (lf 62129856946281)) (node (node (lf 87970662170764) (lf 1409059) (lf 87970662170764) (lf 87970662170764)) (node (lf 4228325415) (lf 113260972589096) (lf 4228325415) (lf 4228325415)) (node (lf 680011) (lf 90169885884436) (lf 680011) (lf 680011)) (lf 17114833147)) (node (node (lf 7969714099905612644488) (lf 1080943082922541072) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 106115691389089) (lf 9371900854828492554298) (lf 106115691389089) (lf 106115691389089)) (node (lf 1876163) (lf 8560036937906308562980) (lf 1876163) (lf 1876163)) (lf 3350935))) (node (node (node (lf 11208302727) (lf 3227973) (lf 11208302727) (lf 11208302727)) (node (lf 31338833158153) (lf 109961363914776) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535388921869) (lf 9372026976508780085344) (lf 44535388921869) (lf 44535388921869)) (node (lf 68727060930667) (lf 12751339582) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 9887797105876965343236) (lf 3252619) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1369129474381381648) (lf 927853678659469340) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 1744981) (lf 9127460872) (lf 1744981) (lf 1744981)) (lf 1153054011731837160)) (node (node (lf 46732801122323) (lf 1080969471201927232) (lf 46732801122323) (lf 46732801122323)) (node (lf 31339638497305) (lf 12483657786) (lf 31339638497305) (lf 31339638497305)) (node (lf 1728667) (lf 1098959680724140052) (lf 1728667) (lf 1728667)) (lf 14020088513050675347548)) (node (node (lf 1279072873654468628) (lf 7084360451406527102992) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 1663171) (lf 9371846814931498893376) (lf 1663171) (lf 1663171)) (node (lf 7315693637) (lf 1044925280483409956) (lf 7315693637) (lf 7315693637)) (lf 3457297))) (node (node (node (lf 79790579942186610048679940) (lf 3490127) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128105521160329) (lf 918826688060915740) (lf 128105521160329) (lf 128105521160329)) (node (lf 1062970472097464460) (lf 116011227922480) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 139104127590605) (lf 130857722298476) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 5301739535) (lf 3506559) (lf 5301739535) (lf 5301739535)) (node (lf 1089973376418857106) (lf 15033171996) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 974937) (lf 747674507178983436) (lf 974937) (lf 974937)) (lf 68727329300533)) (node (node (lf 117108257235077) (lf 1008919579315667022) (lf 117108257235077) (lf 117108257235077)) (node (lf 105015911211163) (lf 7822284277342989189172) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101305045) (lf 104464342564912) (lf 15101305045) (lf 15101305045)) (lf 14093884496544902529086)) (node (node (lf 123158188531856) (lf 7600959357463881646096) (lf 123158188531856) (lf 123158188531856)) (node (lf 8412634141899923931268) (lf 9298239982621621616704) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449944167) (lf 1153051258119880742) (lf 7449944167) (lf 7449944167)) (lf 3490077))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3473695) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 352291) (lf 8855355968876922372112) (lf 352291) (lf 352291)) (node (lf 6912811079) (lf 8265060189303468556360) (lf 6912811079) (lf 6912811079)) (node (lf 16040927463) (lf 134151828045866) (lf 16040927463) (lf 16040927463))) (node (node (lf 92918464454791) (lf 3424597) (lf 92918464454791) (lf 92918464454791)) (node (lf 1044936279962452104) (lf 1134999473395925020) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 61028331806735) (lf 16376291444) (lf 61028331806735) (lf 61028331806735)) (node (lf 9298240007368016167084) (lf 9002893917958615629886) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 113809185431691) (lf 1144021517400522768) (lf 113809185431691) (lf 113809185431691)) (node (lf 29140480991253) (lf 1144046255204073500) (lf 29140480991253) (lf 29140480991253)) (node (lf 1777875) (lf 1044912086343614476) (lf 1777875) (lf 1777875)) (lf 134706483601589)) (node (node (lf 954862087250813074) (lf 15033172003) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1126004372998078634) (lf 116560312827956) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16980353229) (lf 17181179952) (lf 16980353229) (lf 16980353229)) (lf 140204310388927))) (node (node (node (lf 1409359877) (lf 3326251) (lf 1409359877) (lf 1409359877)) (node (lf 99517413499013) (lf 10200776728) (lf 99517413499013) (lf 99517413499013)) (node (lf 99135754527527676485877768) (lf 8855365009061525962828) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 132506789404841) (lf 140750239547440) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 7379382255801213173892) (lf 3440993) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 130303739125901) (lf 1080962874132037660) (lf 130303739125901) (lf 130303739125901)) (node (lf 62127843434573) (lf 7010402333927667777544) (lf 62127843434573) (lf 62127843434573)) (lf 16175194343)) (node (node (lf 44533509398541) (lf 1597468) (lf 44533509398541) (lf 44533509398541)) (node (lf 101716973625493) (lf 8265006128515753967656) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510288921) (lf 104463134605326) (lf 6510288921) (lf 6510288921)) (lf 17114783987)) (node (node (lf 88520954929289) (lf 83572547584016) (lf 88520954929289) (lf 88520954929289)) (node (lf 140200686117051) (lf 109963645616186) (lf 140200686117051) (lf 140200686117051)) (node (lf 9445746397716005191840) (lf 1071964474192019524) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 1157564759124345056))) (node (node (node (lf 11074183301) (lf 3391803) (lf 11074183301) (lf 11074183301)) (node (lf 22542605918217) (lf 7822257240352062128152) (lf 22542605918217) (lf 22542605918217)) (node (lf 5167996939) (lf 8855446078252865290324) (lf 5167996939) (lf 5167996939)) (node (lf 16040960235) (lf 134152767569976) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624254603) (lf 3309933) (lf 13624254603) (lf 13624254603)) (node (lf 16040386703) (lf 1008911876090232860) (lf 16040386703) (lf 16040386703)) (node (lf 62127843385361) (lf 8560036922513145774088) (lf 62127843385361) (lf 62127843385361)) (lf 62129856716849)) (node (node (lf 10134659219) (lf 12080144436) (lf 10134659219) (lf 10134659219)) (node (lf 1396180759429398566) (lf 9371954888128416448552) (lf 1396180759429398566) (lf 1396180759429398566)) (node (lf 12765696388744587329562) (lf 97866467393556) (lf 12765696388744587329562) (lf 12765696388744587329562)) (lf 17114816747)) (node (node (lf 1269787) (lf 6862945479326081286160) (lf 1269787) (lf 1269787)) (node (lf 140750441922744) (lf 131953878499386) (lf 140750441922744) (lf 140750441922744)) (node (lf 1892515) (lf 140748494602276) (lf 1892515) (lf 1892515)) (lf 3227913))) (node (node (node (lf 11208417415) (lf 3408201) (lf 11208417415) (lf 11208417415)) (node (lf 57727649128457) (lf 116558433779736) (lf 57727649128457) (lf 57727649128457)) (node (lf 59928551661581) (lf 139654083887216) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104396091627) (lf 13153992772) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 112711552835723) (lf 3391869) (lf 112711552835723) (lf 112711552835723)) (node (lf 11216124835161333628944) (lf 1135019264605519900) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 119311307415701) (lf 1153049057083326472) (lf 119311307415701) (lf 119311307415701)) (lf 1990771)) (node (node (lf 29139004465157) (lf 927851487487967304) (lf 29139004465157) (lf 29139004465157)) (node (lf 106115288604825) (lf 1080977171810222158) (lf 106115288604825) (lf 106115288604825)) (node (lf 1810525) (lf 882795697656070180) (lf 1810525) (lf 1810525)) (lf 9445872513900345131228)) (node (node (lf 19193643034) (lf 9297996761853464100880) (lf 19193643034) (lf 19193643034)) (node (lf 97926681079912863791333380) (lf 9298077853035035983936) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906709733) (lf 140748628820006) (lf 15906709733) (lf 15906709733)) (lf 3227925)))) (node (node (node (node (lf 1335429) (lf 3195173) (lf 1335429) (lf 1335429)) (node (lf 1400995) (lf 116557896908816) (lf 1400995) (lf 1400995)) (node (lf 13490512007) (lf 8855365006862502707272) (lf 13490512007) (lf 13490512007)) (node (lf 16577847527) (lf 12348489776) (lf 16577847527) (lf 16577847527))) (node (node (lf 110512261111943) (lf 3359063) (lf 110512261111943) (lf 110512261111943)) (node (lf 1342130965958639626) (lf 109962706092060) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 12322920481182758551566) (lf 107757710213188) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 9298240007367613317292) (lf 140750239694910) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 13892706443) (lf 10939990040) (lf 13892706443) (lf 13892706443)) (node (lf 64325255864357) (lf 11544100904) (lf 64325255864357) (lf 64325255864357)) (node (lf 1777815) (lf 104463000387596) (lf 1777815) (lf 1777815)) (lf 134705544077493)) (node (node (lf 10268893319) (lf 1135030264486920288) (lf 10268893319) (lf 10268893319)) (node (lf 1564735) (lf 9371954894725486215220) (lf 1564735) (lf 1564735)) (node (lf 2089183) (lf 13154648132) (lf 2089183) (lf 2089183)) (lf 9445881518900173848766))) (node (node (node (lf 2483134469) (lf 3309873) (lf 2483134469) (lf 2483134469)) (node (lf 8412490009117514285188) (lf 7822176175558769311768) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 128106595147913) (lf 131955086458956) (lf 128106595147913) (lf 128106595147913)) (node (lf 128108474212521) (lf 140753058463792) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 7379454317793767399556) (lf 3539297) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1062944631225090188) (lf 864793387331960860) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 44535523123217) (lf 855771899257929736) (lf 44535523123217) (lf 44535523123217)) (lf 17114718443)) (node (node (lf 10035389090457605734408) (lf 1080956277062393896) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 828761849185206420) (lf 9371810772940340330536) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14564368537) (lf 140747018469390) (lf 14564368537) (lf 14564368537)) (lf 8523849851)) (node (node (lf 101715631349909) (lf 94567663894544) (lf 101715631349909) (lf 101715631349909)) (node (lf 1581121) (lf 7822347331036307374138) (lf 1581121) (lf 1581121)) (node (lf 876645) (lf 1071984265401319528) (lf 876645) (lf 876645)) (lf 1157563658807279808))) (node (node (node (lf 1105927) (lf 3350935) (lf 1105927) (lf 1105927)) (node (lf 57727649128487) (lf 7600923333064909127704) (lf 57727649128487) (lf 57727649128487)) (node (lf 15772262603) (lf 131955623329876) (lf 15772262603) (lf 15772262603)) (node (lf 16846282987) (lf 8560145035292481929272) (lf 16846282987) (lf 16846282987))) (node (node (lf 13624500363) (lf 3285391) (lf 13624500363) (lf 13624500363)) (node (lf 130853293572238) (lf 1144019866924613660) (lf 130853293572238) (lf 130853293572238)) (node (lf 680003) (lf 1044909887320358920) (lf 680003) (lf 680003)) (lf 62129454063665)) (node (node (lf 12013756563) (lf 12482723875) (lf 12013756563) (lf 12013756563)) (node (lf 4362543157) (lf 837768498280611892) (lf 4362543157) (lf 4362543157)) (node (lf 2056413) (lf 104463537258516) (lf 2056413) (lf 2056413)) (lf 9372081034555501134010)) (node (node (lf 221195) (lf 8855193839290336739344) (lf 221195) (lf 221195)) (node (lf 140750441873568) (lf 9372080998813587701818) (lf 140750441873568) (lf 140750441873568)) (node (lf 1990819) (lf 7010591500505180471332) (lf 1990819) (lf 1990819)) (lf 3195149))) (node (node (node (lf 13745036271623) (lf 3375437) (lf 13745036271623) (lf 13745036271623)) (node (lf 128104447402149) (lf 9372026936926361485336) (lf 128104447402149) (lf 128104447402149)) (node (lf 100344827939109294114897932) (lf 122604673695752) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 130307900154029) (lf 15838576720) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 112711552835717) (lf 3506557) (lf 112711552835717) (lf 112711552835717)) (node (lf 102816485367955) (lf 13825064988) (lf 102816485367955) (lf 102816485367955)) (node (lf 9003002018649834406084) (lf 639588118269378572) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16443662515)) (node (node (lf 83417800140907063963435012) (lf 13422362659) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 105565532782744) (lf 15033794656) (lf 105565532782744) (lf 105565532782744)) (node (lf 6510321693) (lf 91270202916902) (lf 6510321693) (lf 6510321693)) (lf 1139548161054703836)) (node (node (lf 106113677861009) (lf 7600923328666862616592) (lf 106113677861009) (lf 106113677861009)) (node (lf 112713432342661) (lf 8855392024062220468288) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443613413) (lf 1153022670817132582) (lf 16443613413) (lf 16443613413)) (lf 3408153)))) (node (node (node (node (lf 1597575) (lf 3162407) (lf 1597575) (lf 1597575)) (node (lf 10773348921001831055364) (lf 138548129792016) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1646665) (lf 9298113886230101524552) (lf 1646665) (lf 1646665)) (node (lf 15503777959) (lf 12751192112) (lf 15503777959) (lf 15503777959))) (node (node (lf 92919001325701) (lf 3359067) (lf 92919001325701) (lf 92919001325701)) (node (lf 15772000427) (lf 131952938975260) (lf 15772000427) (lf 15772000427)) (node (lf 131405532684431) (lf 6124949611188743929864) (lf 131405532684431) (lf 131405532684431)) (node (lf 69826572574799) (lf 1153049061109858372) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 9346855575561) (lf 13087637532) (lf 9346855575561) (lf 9346855575561)) (node (lf 11363716797751741530148) (lf 7379535391378320605224) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1630359) (lf 9002866868873060663308) (lf 1630359) (lf 1630359)) (lf 1103514964915290292)) (node (node (lf 48932092846089) (lf 16913031292) (lf 48932092846089) (lf 48932092846089)) (node (lf 532543) (lf 7379562422871689527354) (lf 532543) (lf 532543)) (node (lf 1585320401323098192) (lf 15973220462) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 141304359002305))) (node (node (node (lf 4630814725) (lf 3424565) (lf 4630814725) (lf 4630814725)) (node (lf 10847144904496058220550) (lf 9371702677753190219800) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1044953874296258756) (lf 8855392031758801862734) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 8855486620552901755048) (lf 134152364916786) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 5033271307) (lf 3178857) (lf 5033271307) (lf 5033271307)) (node (lf 12819194023) (lf 1080966172666970140) (lf 12819194023) (lf 12819194023)) (node (lf 53331750395977) (lf 6125057697579801018376) (lf 53331750395977) (lf 53331750395977)) (lf 17114718415)) (node (node (lf 88520417976457) (lf 102266125443130) (lf 88520417976457) (lf 88520417976457)) (node (lf 1098977826827436180) (lf 8855355982071061905448) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 761931) (lf 1071944682177413140) (lf 761931) (lf 761931)) (lf 8523833459)) (node (node (lf 119309428072601) (lf 918813493921284112) (lf 119309428072601) (lf 119309428072601)) (node (lf 175926223028272) (lf 8855392020763685584954) (lf 175926223028272) (lf 175926223028272)) (node (lf 1892581) (lf 747687701318516772) (lf 1892581) (lf 1892581)) (lf 3252619))) (node (node (node (lf 4765048839) (lf 3522881) (lf 4765048839) (lf 4765048839)) (node (lf 31339370061861) (lf 9371810764144247308312) (lf 31339370061861) (lf 31339370061861)) (node (lf 8634004080183119200394) (lf 139652204838996) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15772246187) (lf 1062950674377605176) (lf 15772246187) (lf 15772246187))) (node (node (lf 42333143965709) (lf 3482023) (lf 42333143965709) (lf 42333143965709)) (node (lf 62126769446953) (lf 1080973869248479260) (lf 62126769446953) (lf 62126769446953)) (node (lf 1728707) (lf 8560117987306438590472) (lf 1728707) (lf 1728707)) (lf 132507192107241)) (node (node (lf 46730922074131) (lf 900825489529700416) (lf 46730922074131) (lf 46730922074131)) (node (lf 4362543129) (lf 1144013272942362676) (lf 4362543129) (lf 4362543129)) (node (lf 1826971) (lf 1153025968144105492) (lf 1826971) (lf 1826971)) (lf 1711436586065756268)) (node (node (lf 102264984453258) (lf 1008900884195442704) (lf 102264984453258) (lf 102264984453258)) (node (lf 614467) (lf 8855337980866691924032) (lf 614467) (lf 614467)) (node (lf 7047258181) (lf 134151425392676) (lf 7047258181) (lf 7047258181)) (lf 3162383))) (node (node (node (lf 40133852274697) (lf 3359055) (lf 40133852274697) (lf 40133852274697)) (node (lf 101716168319113) (lf 837761893560287260) (lf 101716168319113) (lf 101716168319113)) (node (lf 1062970472097464516) (lf 122606552743972) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 139104396091597) (lf 130857453863016) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 918828891447050372) (lf 3408255) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1089973376486105250) (lf 14227767324) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 9003002017000365523092) (lf 10738565132) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2007157)) (node (node (lf 117108257235091) (lf 1080976073842098252) (lf 117108257235091) (lf 117108257235091)) (node (lf 11585104751532957843482) (lf 8264979113515059462196) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 8389369933) (lf 140748629737510) (lf 8389369933) (lf 8389369933)) (lf 1720444884832141374)) (node (node (lf 105563922038928) (lf 9298023783451228373008) (lf 105563922038928) (lf 105563922038928)) (node (lf 117111747289221) (lf 123158187999296) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443547813) (lf 9002866883166711824422) (lf 16443547813) (lf 16443547813)) (lf 3391773)))) (node (node (node (node (lf 1335443) (lf 3162411) (lf 1335443) (lf 1335443)) (node (lf 95119098552453) (lf 837753097467166744) (lf 95119098552453) (lf 95119098552453)) (node (lf 57729259970569) (lf 131954818023496) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129453998121) (lf 2097200) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 110511187435657) (lf 3539291) (lf 110511187435657) (lf 110511187435657)) (node (lf 15772115115) (lf 837768490630152220) (lf 15772115115) (lf 15772115115)) (node (lf 1071978770998018190) (lf 8559919828922833928200) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 140203907735787)) (node (node (lf 44531361898505) (lf 123158389325852) (lf 44531361898505) (lf 44531361898505)) (node (lf 134702591025331) (lf 9297996775047603634216) (lf 134702591025331) (lf 134702591025331)) (node (lf 6510288981) (lf 87970460073998) (lf 6510288981) (lf 6510288981)) (lf 974963)) (node (node (lf 10330573028832560971784) (lf 684626310076760080) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 8523341883) (lf 8855301948771138011194) (lf 8523341883) (lf 8523341883)) (node (lf 141302345474209) (lf 104464342712382) (lf 141302345474209) (lf 141302345474209)) (lf 141304224686305))) (node (node (node (lf 13221568645) (lf 3424567) (lf 13221568645) (lf 13221568645)) (node (lf 1035920284480454790) (lf 7527082313574408159256) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1044953874296258696) (lf 123159127523406) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 7449976939) (lf 140749434388530) (lf 7449976939) (lf 7449976939))) (node (node (lf 5033517067) (lf 3342697) (lf 5033517067) (lf 5033517067)) (node (lf 16040583339) (lf 900825483422728220) (lf 16040583339) (lf 16040583339)) (node (lf 53331750395921) (lf 1153011673687425032) (lf 53331750395921) (lf 53331750395921)) (lf 62129856946257)) (node (node (lf 87970662170760) (lf 1409187) (lf 87970662170760) (lf 87970662170760)) (node (lf 7986470969) (lf 116559507521576) (lf 7986470969) (lf 7986470969)) (node (lf 679963) (lf 9932505108) (lf 679963) (lf 679963)) (lf 16980599027)) (node (node (lf 7969822190145161576596) (lf 9663905808) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 141300197744825) (lf 8855446063959214129210) (lf 141300197744825) (lf 141300197744825)) (node (lf 1876131) (lf 1153012775078117412) (lf 1876131) (lf 1876131)) (lf 3514795))) (node (node (node (lf 13355786375) (lf 3260741) (lf 13355786375) (lf 13355786375)) (node (lf 57728185999397) (lf 112160387203096) (lf 57728185999397) (lf 57728185999397)) (node (lf 59928551710733) (lf 138553498501216) (lf 59928551710733) (lf 59928551710733)) (node (lf 62129722662989) (lf 127556100358206) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 9887797112474236461066) (lf 3449251) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 1369155863667154984) (lf 954875276826345500) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 64327135043605) (lf 134149546344456) (lf 64327135043605) (lf 64327135043605)) (lf 132507124990184)) (node (node (lf 29139004497941) (lf 1080971125838446656) (lf 29139004497941) (lf 29139004497941)) (node (lf 35737953443865) (lf 12886310976) (lf 35737953443865) (lf 35737953443865)) (node (lf 2056395) (lf 9003056024455457079316) (lf 2056395) (lf 2056395)) (lf 1711436585663037532)) (node (node (lf 1279072873654468620) (lf 98965710602256) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1613893) (lf 7600977398250670227520) (lf 1613893) (lf 1613893)) (node (lf 7315693605) (lf 1153049058962374692) (lf 7315693605) (lf 7315693605)) (lf 3522833))) (node (node (node (lf 79791760533807327459983364) (lf 3539279) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 828755251310133384) (lf 927833887449874460) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 8707854107422429315212) (lf 17181696048) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127590573) (lf 134156257230956) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5301723147) (lf 3539327) (lf 5301723147) (lf 5301723147)) (node (lf 1482805) (lf 1135030259721961500) (lf 1482805) (lf 1482805)) (node (lf 680007) (lf 8560036924712169029644) (lf 680007) (lf 680007)) (lf 68727329169461)) (node (node (lf 117110136316053) (lf 13826023502) (lf 117110136316053) (lf 117110136316053)) (node (lf 138001528610987) (lf 105565196386356) (lf 138001528610987) (lf 138001528610987)) (node (lf 15101305037) (lf 10738073648) (lf 15101305037) (lf 15101305037)) (lf 141304358985967)) (node (node (lf 1008911880453030032) (lf 7822320286348798918672) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 8412670170696942895236) (lf 9372026958916594040896) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047274535) (lf 1153052357631524902) (lf 7047274535) (lf 7047274535)) (lf 3522845))))))
set_option maxRecDepth 524288 in
private def p35599 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23a4473875aa0571604814c7430ed522ae428885511ea22b440088ab03ce14ec2cc4f8b9f16079a813c34d1f770e647dd8fc49f0f3e1c479502590a20eca811c39d20453f867f08800a047149c0e880af815e079a810c7470e8a174a80fc0410306407600c80f6a03713643a286f4a03323d44008eb8a02f13542c184f2a02b1354279501387da13ba808c56d10a2228c47283b70b361b343ad500f81a2077a806c0fb2017077c804c0d10271401e26a84eea00b22b44554f758c8e1b5c7ba500382960bd2800c1cb03b93ffe0ce8ffd83ba3fee7c787ee9ff307247fbcf8103cd02be761819c815b02b400480ae9feb16043b54ff3900223d47f8c851076d3d5e30385e71ead3fbe1758e389fdb1abc35985d29fd71aac3c44f99899a3e627f3c39d1fcd20261758809038a22b44254fe98e6a1d627f3c2ff05ee0bac71946a38d3e1a8c2e94fe59fba3aaa7f1c35306893f8647a88a29fbf16647eec8a31fb723d47ecc80103cd3e7e2bd8f9e9faf0bac0e24fa38a4613347d1484390b2210a7eac3b5115622b442a4fd391463f4647a88f29f9f1cbc75588a31f9b23d44798fc29f97045c0ed4fc98b0e19dc3b64fc78e5e3f1639183990eed3f0e39183a30eed3f0614f85d29f3f0e6c7cf4fbf8a4e16627dec7771f7723cc47a885107693ee60e8873505d60e747cec3751f3a211a7dbc40b087d3ed647488e69f670e4c7d8c1d103cd3ebe475888709c93eb64528eaa9f57222c45688ef0eb122162148867910a23a4433488791be221a7d4c4cd0a3e13947778eaa9f4f1cbc7c287771f4b239c47488f69f4713940ce8fa1910a23a43f74f9f9f0a239c7cec8e91006079a7cdc3ab0f153e662728f97910e237c3fc81dc9f2b1d642cc8ee19dc2239a7c9c8ad10113e4677181dc9f1f23a43fb4f8d872e3ae47c5c3b51f1320047c3c8f510a13e1639787589f07072475c8f8183ba3dfe4008f7d91ea1fd222ac4550ac91a3e2c5868e842f00dc10b48178b060fb427846178102205c47087c28c2b185c30a851a80d3083430b80689ef7010407b4f798c1a3d627bbc5e90c693dd62f386889ee7193406282a70541207e16e80f9903e203a07ac0f5001603e217dc21105f53dc62fa87129edf19147b64efd8a16143477e42fb82960c9417d4f6d81720a3a7b5c57d09e53da6240880c9ecf084418f86ef05f1218645088609ecb103c0114f6387a6137c1f44f61901e207c16f4e9f84223a7a7afc14b03113d76059811901b13d6e296851a9eb3179c31a4f578dae18da034c069047d3bde0248ef69177237445d4f5583aa074c0114f53874a0e123e7c8e30f9d3d462c3876a8f631ec40034f4f82320b727a6c1d307113d2e40b88e11e9320a416e4f478be61a1a7a2cf2b05c910061ec847308013d0e1e985e109be0faa7a0c7e711ba1f423f9c52d09e51f060d087718f821fca3b4c7690a9e1dc279fc0650a353cf61ec84009e7701a428d46638cc60b7c79cc81f11851ece32182070f6523263e7881f91c620aa3d9c0b508ce199446087b3103e0a3a3dec7bd11913cde47088169e6b082c02585f904613cce30386349033230433247b78f6e206224bc3db00ca125c30884149e631a14797c6490c961592796c2df1e57205c47088289e53082c37785f70466003417c482191c62082793c4810f993c961ec804b0bf20ff2791c3d9009617e41ff448191c2207a027c04f047d11ee240854d08f53c8646387d391421f4a78fc7d110bb237442e42fb8dde0bea78ec20b009617e4117481191ba204210dc5df0066086a78dc657019e0a82459c7b7116616d278cc6651e2f207c47088c08d1f15f429585a48d171a2c2dc868e9e2b081c02a82369e271f6c788c8f510013c362f58632941717c43b34a058dde0c8c38b49fd93fa3c3450284b90946282a4fecf11140a280425389fc9e233c4460484a9181d3c4626084b518093c3e4ef8a0f0dfe285a786c4c7097612bc6134f0b93be290403b8b80940b281450384ad13f53c2602985ff046d3c1e587861f16c13c16142827f0bda18ca781c0cf0ac93c0637785e90e213bfe2e986a50d113bf62c585a10f12157c24c463d8b1614c42d2463b8c7a16dc31d4efb8b161354295851a997b093c1218cbc9db7162c76d4ed38b1a3b4a77ccef50d711d361c684418e9a1d2c2e9443b8882142c21d4ef787b213b42fa84009deb194432785649de714d40e04ef18a6a070a777c8a51ddb23a44424eeb8aea138c0ed8ee9910e237c3fc4ee78ade076c772c5971dc71fdc770c8e9114911ae222846a90fb114c25047bf8f7e21f276fc36502fe070276ec58d08163b6e226849a9db30a4c1684ed78e863b56149838a9da7102c24f4ed18816162c24d4ecf8e921e32766c58b0afe168a765c7430edd3b2622684769d8f33046658253199d3b160d08ec3900223d43f64ec18eee0e1e40488ad11f907160e583748377071428781ba870b0e1c2b183849d7f17f432286989d7b17a43194ebb8cd619f42e94eb983923aba75bc66d0cfe174a75ac34f07220bac1a2419f82ca067a759c2eb06313ac64a489450ba53abe1cb81e69d5b1b0c35f8e749d57147c2b485989d533aa41ab835316fd3aa6529834f14813a9e2b584bf08d53a9626485270b393a8e29385949d43030c06385649d3f052c17c4e9d8406085a74dc04101e5) (ReplayFast.packedGroup 6 0xfa61e983e887d70f4c1f5421584060852272c4cd09c9138626684e08433080c10c42138406084a426c8591099224e45688928fc722b43f147fd915a1ff23dac8dd0f691f9e46e87e68f8f23743e3485b91c6216a407c8e3101d227647188c290e7235c43947dd91ae1f72282c8df0a0920de46f883690db23a443647b991d21ee2438c8e910e1224647a8890828b23d40a2484591ea2112427c84f11a1226e42788be90c7213c431444b9142112a3ecc8a10fb11f2645087c88fd3233c3f445b591c216d23d8c8e10f61226647088ca8faf23843eb45b5916216d244bc8b50b69151e44f8546912b226c2a34893913a151a448c8970a8d21b644c85468a0b224c28247e3912a14123f0c8910a09112e436844a828b1f840a247b98fc60512003c7b9000d1ed63da8006a14f1cec0e890a6a28b0c7c377814d05f1404e2968583202513be2c284eea16b1cf485a508583ea4212801c211200541462c79050a0a7162c8294f43806a3d0a7b7c2071edd28162fb8a049e530c8c7944ecf8b1e3b3a43ec58d10f908ce10582328463082c11843f987b20fe21ffc3d907fd1bd626c86f482a3136c0a8422d841608b2117c20b045d08ae105822a847f083411f45a98b1616a22d3c58b0b4d16962c585a489ef135427b44f189aa13c227ac4d509e9115e1ee845687f70f641fd43fd87b20ff224dc58d093516ae2c585aa882b0f6c20a42a1841e0a8224ec58d093912662c68498893f163424f44a18b1a12823c8c58f0f211e262c787888f1b163c3c642fd84220bf217cc21105f10bd610882f485ef084417b478b8b1e1e2a3c7c58f0f1d450e2989038a0371c9c80d4f73841e3dca78dc20f1e3545062988ecca27f06340de513d821a3b6a89dc1e50a86123289cc527034240bc7515137889a11f289ac7c1115d44ce01c80a4a2631d8c23d512f8b8618d2277c4d50e1213ba896c7090e061a8a895c66720ed44a63048638a24f0c441898dcca12f211c4014f9b8dfe3e6a400c80111ea425a81cc58b207144961ac9032a24715ec80051198dfe4462890c1c920bd21d645688749f3713342bd8f9aa23f222c477511d839207727d7c5ed0c6d3e6e3ac816b1f5d219e2c787491f35108e4338422a23710ec21c85e90c1618d288cc57b1f31445e7fe8198a22b1134889c57f08ed44462ba816120013f661058fd8a21f054c0cc4f8782a640521d9cf87076544363a0873f0ba5442e2a885630edd21a646f886889c713340b090011dd2138a883c671220d442645790010fff21643ff50bf8b0242fa883c6670ba544160e490caa2071e4c39e8feaa203162c2c0879f0b4d23ce47a88f30eed413e2c5904e9fd7163c7f5483391ba20ca87fc8a321fb23d447990f38e760e7c87950fb8ade1cec87cc1cb07423f7e7ef90f789fa3b0287ac595114623d447990f38e461dda878c73b073e3f5a763c52f1d8d43be068846ca1db133427145a38b16168a875c39720324092874cf8f10a5439e3239076a1cb15d48584427880a109a871c1f10c7943861cb90d6a1bf0d5416b83b8a1bb082c19850db82d607727ccc16b1f311eee00388a10f7543661aa83b8a19b1d0c86650d78ade072481d4ec78e1a3b1a279c4d50b0a13ca86ac39b0769434e04f813ea1a3406445150cf81a204ea866c3ab2169432e1d181e6a19313340a984e48fef229447487f703bd431e0a980d103b5431629a809f028204fc06080f7008a010421c90c38a2e06f2860c10d1da1222e456888a8fbf21643ef487791ea21da85fc79f20dd42d62c790b4a17b151429c81dca1770d1485cc30b03b9404e26a9012a16f035c254812a902f135440b50b58f261aac3c650b38b0e19dc3b344ef87e213ba3f9c4d50b0a1c343f9506186aa0ed2826c52320c13b1e26a8585209909a66f282691d8d42c60b081dca15f13548264f8987260ed47c48fb2a15b3ed442950ab8af6057c82290a99ff60672853c3a11d814296383870f0ba5428e0c08179004542860e59044a13f16143b7509d889a159284dc6ab0f5d426638487030ba5415e2b6872f20ad425e3fa81dea12b1ff445688eea12715d40b08fa29d833b040f350918c76364a847c52f037d419e2c7879720cd42362a785510711422e7c383b6a113035c0ef500981f64022843c09f1de142162c587a50b51420e0488085004542063d083cea0ff1cd47d5507d868a0dd441ec83d108f23a4423507b899a0f84270483b91ea20ea83cc6af20ed223e47a888f0a0941de39387290ba541d63b5876d0c8e17bc344507385d20d12838c5451f8513ce29784f2a0df162c29885a290af216442b506d91f621ee46b887aa0d719dc23e50698cc2035c2364ea79d4e150c0ef50678e7a1e2a832c0770341418e38685850ed541860b0819ca0bf0e8c8204cfb81ae33ea82ec3630375416e1b183cea0b30e9c1e550578eee3f4e7e98598a0ab0e441da50538f46413a828c795209f16042d3504d82fe13ca2cac52509861652825c4d90ac9412639f876aa08f1cbc7e1504582be0772821c07703353f662f6822c9efb3df47ec50418e5e40b681681e6a07f14942628596a07b15bc7df4fdb9fb621427b5c4d51ed540ee7ee8fbe9017216440550398afe169281bc5630ed540d61a2883f91be20fa819c56f0a4e40c67df819d205f229c3f8c8df0fe140b61c38fc291cf)) (q (ReplayFast.packedGroup 6 0x212a956cfe124a93eb67c78fac8317161c33b8476830f062c0068186a55712fc06b8ee6a553058481952a79e224412952c075222d4a8e8eb8490a5431eec4098e9ca4f31bfc93c5283869a40ca940ca3b25062a6291ec57525023aaa68ecd1d16d941d639e83a7247a40a2335c73d077a41d4833876b0eda19ac2f79076a53f455494ecfb510054a2600580a69a3b2d7c9448d1d15313f2e0e4852302c215d48a984e51106223478887ff1f9607928acc6f722b14a6e29088889a3b347451d852302c21e8c2c08575253641bc5b0807722a6066c37b87ed20523c448e98b5ca53707d44ec4d1d9476347494cd12116e534760b0857503ea347494bd28516b9347635d8b7313b22dd43ce8749074e1e2c2868ecd0d1603d468e8b64a49b49343fa5295808603c2949c0cb00454a461d383c6a51f179c3b4528d871e3f72945c72f1f354a2654c8b6d14764a0e9418b6e9e8f19347a34f9182c215d47c852879dc640f2942c39d1ff14a0e0b08575207a4a064528f8f22393e467c8903ca4ff1ab4371527da342124293dc6ab0f1949e61a98fa2a4ef15342d1527585e2174a939c7f1033549c61a9819ca4df3aac936d191114544ce02e9132a4d700fc79e526987ba1592933c5f70e2149961b08284a4c71aac3c75261871e0f1a92fc79b24bb0e9c92dc6ab1d9d04b603c812ca4b31c8c1d19056a4af0e941e352558ad2165a929c6a9093149461c3877aa0eb1cf41de90750f19493e37f8fe89ccf0f84733524d9e22474a925ceab24930e740e88fdc9083210441f8f93248f23e4838524583a20e8439d8fdea487010c11952418c5218bc2e9523f847209fa91ec76d0bde419c873878ca47717bc38b52399e3e0f4a91bc6530ba5474607e91d1091d48d607e81e4a38307448e052338cc22a42918c2591c2948be03a88e0a45b218c40a522b8be20ff2910d221092148a60e481e6882b105428d522782d63552912c0fd22f9488e39a8890a44321fc40581e8a43f1c5490ec6ff02d6354a90dd04724331c8c8d152178826044476d50b7a16e1b0423652158bd23af4909c5c30e25484605186310a66483c21d8ef723bd483e318843e909b0dd442688f0a41b3b8c2cc520ba00a1662904c6ed0e25481e33b867107f9481606080f0a4071d243c85201881612628b1cf8f1f6a458a8ffc54108d947f647791fba00a166a895c671225547e62228890a3ef19dc37251f5808a0fea8f9c7b1118147c628c81bea3df10148a35167a2ce13928f6c3ff0be211f28f5c44d22d946a620291a8903316d440c51e98c8222428f3c6ad093d479611c806aa3c73f842cb51e1813a06ea8efc50b0a2e07028eec72322c9476e318843b050e01248ecc5f91e793c061978f010671475e43d88a8a3ab0aec14e827f0446008a8e9c39d1f6147462a181e4a39f191c34451cd80ba0a028e5cf8f03b547268178fa8a38f145425051c59f52228c78885270392079408b8ee691d30fb447451c390f623ec3bd488587c215c444290eca3830e840f351bf808a0ff28dec6f31d3d447e88f87548fc71c8c3f188fd0ee946ee22691b98d5a12628dbc48b20da1dd28a9d15309c946d64348424a367190444b51b18ae6059437f84e4a35f034423f51ad88da21cc3fd51ab80b2029a8d4c0fd227534763308d1ca34f00540c151a58e921e2a8d1c50511f1347606b8d1ca34321ec40350c98dee43228cfc03f007211ea8cec55f08fa466e23b804507fd3e867d081989d773aec2278476a33315043ba51978a8a1dda8cac29d0715464e04d83f3087146467888fd120e341c486548d78a56235a8c7c63f0baa188c332889d117146361c18564a31700ec05351898032060a8c3c77111fd46162f48ebd22eb170c38847bf8f7e23ba7c3c3a322ea3f0a77ac6f71f0d125677a849508ad460e205849aa3030d4c0d0517f88a211e28bec405091945ee01f83faa2f302843188141027e10ec0229177818203da8bac8fd1f2607aa8b9c10d093944c680983ed226145c6086813ea2df07240f2516d8d5a12728b5c56f0b3207248b4c8a31e2207927bfcf7f03c9459e77688a50b3122261f090ed08d221cc44444238ae20f8421190ec8da3122c36887bf11b14026246900908d945963978776a2c742f43ac4da587c236928b0c50511f21df28afc70d09ed45762fa83fc9ab30f846ac4719889a126238ac7190b761c5207cce9d01f20b9a777c5971dde13928adc4f71e4a0ce28acc65b0ed1225e3dd8896a2af1af424551558af63fa28a9cfa10335454641782dc8fcb1ec43f2514f8ca60a828a6c04b0bf208ca8a5c73d0f15452639e8788a25b44b43c45147888a122a822cf8f11613f9e30d82869f5315bc7514f9988d23db62a0875a9e1301241fe4cbd997a037277fc69709153bae2f583f89dbf08941118f3c997b1ed43e848f590261f4c07048cb91961b8a474c40b086d238e0a9901691c30d6489c48df807600fc27848dd82a613d246bc57d0b45234602384f4919f0dc47f348cb8c8e3bfa461c5751f31013e106804e917f133477548b58ad23ea2458c57b208922b61a78eb2833f148c0cf48a18f2e416210bc5e5042d227e1028f6c90b3093465e43e784aa3c2210dc20304350bb62978ede841308241764237840a08da147c207051d0a2e103828a851b081c1464291840e0a421e9c3d307cd) (q (ReplayFast.packedGroup 6 0x4c3e8869208a61b1aac3c7878d0a1a1ca42a784f1202a17d4810530b801203ca984c45300454c1e3958609087d4c162968816a60714b421f53018082011427852f7a21a1db2896c73d225644b28dec38b237a0e12978c5e705054b8e11c82caa5c341dc3c74105820a042401152d38126021c01152cf80864b4a8e4d1c920994b2e81092c18f164ade83c878ca54f131497147718c46226c40a40bb8ee20d9c1b080bb14814a0e0e483a31fc949e631886e2a4771cec47940bb81761dc41b08b8d0ee20d8491d50b388ee157c859523b970e0d349548aa88217104c085849aa45b003417c51b381424bc27ffc3bd259d20d63d08fc88ee320d457b8fff106a0d9c3b88367144e15a428f834d2061459e37f88b4a2b315a48b350bb8e460d127ffc83501762bf27fed22d07a5228614982b0906b3ff41b3877125ee0d841a688a1206620d2450c3671ffa1dc49418fff06ce3ff42b7877103920d34533851f217629cc7c0836723a622845254fff86ce3ff42b7877103920d841a683bd07863ffc533851f217629cc18c85510b0e297c8ac91d314963b5c51d51598a3e15bc4018f111f1e3bb445181db21da118c2cb50bb83921c8c1d19105100620147c78eed107e42ec2724fff86ce3ff42b7877103920d342938ffe9ffb0d9c3b881c9017629ac62485750a463ff48ce51578b0e1a0c3b65075873e29ca773c51f0aea12fc06b85971dce22942a188711dda11b48ac84e4906b299c3b88834917b1f2445e502b82be15bc85490a09f4700e40794d5f888a123a0cfc2bb055902ee97b836706c20d3405d83bd0786067a6adc6790ed9355e06b8d0e9a870a4c1c24d418d2e1dea69dc3851117074c17c419f83ea067c5208b8715524adc4ef857502c21fb43f781c91e223e3c0f281db023604646a0419f83ea1dc40cf85810632222c69d8b0a9117350c6ab87431ab615d482687ef1f1e42844458bcc9ab7315c95d8bb89aaf1dac37b8d571a76315a6abc5751f45350e5398d3b8746353a18cd0670e7a1c9c3b5923b0ed9067e3b88715033e34ec6a1831914cd350e6a18c55141e15ec0e48d3f222e048c6af4d43a09a49e43f68a171e2207248e981e5179603f476786b7188534ee3b88af7144e49e458447718ee22bdc0b28a268ee3057c0b58a66833f4b2c6ab40bba5ee0d9c1b080bb033e1e743d187a50ee234ec5c3815f1a6534ee0b08d329a731bcc17c47718e2a2bdc5548b0b16122c0c29181650e461bfc8d8872f0ae6350c44188871fa223ac3ba86c10ea9067e1b0836725ee02ec1a68d3915ee2aa40cf86ff161216042d4419f95ee2aa40b2852325f21c945728ad925c222343b8819f0b5234ec2c087151ab53bfe07e848c9ab70f842108d5a9abb12e422284051dfd222625c844522ae222269dcd5d0b5134e61b0836725ee02ec69c8d3b170d357e0e481db0fea1fe478887f103ca04740cc4d3986c20d9c97b91b30175222e1d1883d82c2148c41cc1c9015d02ee5338a41144e02ec41c883d0dee1bfc8158a70907b289c41c8a4114ce05ac2ba890f122620f42c0905320ea147453992a709c920f65138a4114ce05ac69c48399482299c0b587a3106b1c5418cca710dfe354a05dca4102d60d3452580bb0f3a1e8c9608a730dfe20d205dca4b05d60d3405d86f70dfe29c42c08d5f107a29ca05dca4b05d605ac2ba83191072222c272851d20a602ea97fd0f1108e23dc87952fd874a0f2a6aec5810e2a35726afc73d0ed5356e6ad8eeb1abd34ee0af8d3a9a731c5469c52fb8d561b7297cc57f0b5146ce0b08d3a922320040f248498cc22122486c0d70af2077a424c7350eb51c9629885aa8e3f059493c43438b921a2218bc4570ac905b6175839d1c6505765208f0b1d8a474a05dc4cd122224345258a7105d607441ce85730dfe1cd41ba88491096211441b883f1f26224c4728eb3062e0d0c1a281ed0eba05b40ae871f0e4a02ec02a85df23654bde1b38361030d4bd644988eea5e70ea41e54fab9f56139283fc5230ae61bfc83f91b09c7f27f471f52f18c6210ea977c67905694bb60a38190a5d7170c38b52e98bee08ca973c67905594b960248f3ca5c701dc89c5161880a458281ac73b20694b862b884e4a5bf182c304851aa5b74b6c24d48858972221252dd2dd0a3e148c2908a5aa5bb299c2938c48a5b70b2424c52d990e211b2947c5e9251d4b5e1038216a5ab3a1471c83091bb123ce4798596a5a717cc1548232a5974b4c1d192caa5a70e8c63452d1a05e1662967c3bf1b354b361f090eca5972e5462b8a7324f315cc93c52c981720a2a963c3a51da94b1614982aaa06b40d43bb52c38536174a421c84311fd4b069608b92906b3acc8798fd110694b066348bcb257f43cc1cf82eb257b1c8c81ad03511f14aee175883d873e1c8c878883d06894ae6410882aa56f413452052b5839615ec0ef4d1f99d2328c0918d1ea56713242cd511d8ade4472958c39711560ed268ecd1d16d949ae9358436a5330d4c855529782be40ca940c70b0ed149c63de86649e2f190c2ed86651e2e0a3a92ec1cb03bd46760af92709a3b347451d4fcba17e160433b919d1f9134765af9281153234745b8925d0b021e940fa81610aea27647e586f720524a5a92ecb5f25324972953d2a7110549763d281610aea2dd492e929691e723cc45152af8ffa) (ReplayFast.packedGroup 6 0x25b61d783cb078e0d8c68e496b93a62a3406b8b58929b06b4052494b8be64cac11743738be608ba1a0d0670e4e1ca43cb873d06e61db428984e1125637d41a08e649257083411f80171d6d13861b083c686e7144c17490670f2e1cf43c6933509c208a483c851309c21e5c1b98329078d0dce28984e1043a419c3948017047e08a42c38585044e3cf4174908d0f2e1da415286791eb20f1c19389551c0a252c49583731bc124ae6f88e171a9e396c12784df1255252e73183731c0d13862c2851305d21e5c39e878d20ce138432387650cfe4cac99992ac89c3144c83387970e7a1e343b4870b09c21abc99544e18a261e5c3b4870b0dee0ba499a908d0b0e16042c2856720ce1c6c286873d0f1a3cf41e583c7055a0ad405d83630ca61aac062907701e61adc09b911b09c2252c4a6896d097a25924a6c4c3096e25da4a5c98512d612b44be44e194b63374270892d121601ec4b544e18b2e228c4528f111dda253426684e123a6223c20c894a929b474c4a64eef8a3e3bba99ac5850416083c99a876505594cd6105801f001e4ab6198833706c6061272fc0bb078d381672f83731c091f7e3ef88ae8a270ba4289908d0b0e16042c287970e7a1e349a686ab255a4cf499f82eb175a27947738bb8a55b2de45c889df17064cf45c384c123a624de28f92ac8a27419c28687970e7a1e3418c876d0c8e144c10790e707b21d9e27890670f2e0f2c1e381af0ecd144e174838520ce1e5c39e878d0eda191c286831914164ccc289858f126e439c00e83dd03ae159249bd33520ce1e5c39e878d0eda191c286831914164cac00d820b126e24d49abc68326ad24de17483850f2e1cf43b689370d061e5c18c90670a1a1cf43c6876d0c8e282c99582e9070a24dc105801b266a4d5e07982aa926f0bac49b533585d20e1483387970e7a1e343b686470a1a0c6450593330a26163c9ab8683079607bc3b3820d0036075c99a82caa6af1e5c39e878d0eda191c18c9067079607bc49f8766a6ab07cc82953538d561a229a8c5f704593b9e0b58ee6a69f4a3c31a4de1868237829a6c3cb078e07bc9a5c0bb06d9439e833850d0f2e1cf43c683190eda282c8735349800e0db28a7c0c5229d4d1e1ce8b78a68b0bac1a98a4aa6730e7471347678a1a1cf42c28767141716143848a0b200d1d9e3b3801d2671230e0e588c2a6871e5c39e927aa66f022c01147678b0a1cf483b8709266e1d9a9a0c2551b6d4cfe55482eb15714a162b79284a67b2e341758bc0a057149c815533b84862c3a99cc50d26564ccc83b801726214cde2869319200e17c49995335892a1592999c01f004241da998c5f304594cbe0208188a657003c008907683c715f429585a683b3076429d81e2a647182439553118306008c1ec84f0a61b161433887090ecd1e3e3c6878f0e52408296cc6311f6d49662b58596a38b15ac25e8596a2730114896c0c101e53a9e45288711f1e15bc7535099818a03ca844c04709ed41c6023804b09e12a9e2df800f0b9e060c389901495472a8c2588aa6a01b49b42cc4f0b8eda44b43b54817a01e04ea0aed2d91149001e994932306ce0d845208527000e05745c887a10f362e4c92c8b9482bb001c994932306c20d9c520852701760d340ae89df1d4a228c45288a71e223f447c787f120e206740d08b9502a63c2c3cb852d102e2e4c5548b830ada0724844415d800e0f0c994932306c20d9c520852701760d340ae859d114622944538f111fa23e3c3f8907103422e540368797172615b455481c9201a07920aec4b1098612f45c28b811706102c29680a107da10e2003d099077a001c994932306c20d9c5208527069a05741c781e7100a1fc40d0806d028203444018f8f155215bc0ef509986c2057484c81e71e22228c554836106ce2904994903d264542661a6836101764ca499183671482057484c8153000e045429389451292250c4a3824107460e745ca8b790e923b3c988930d0f161a4435b8b9317221c6c5c2856d0962166489c88a3114e009c788887703ca03fc0808aa902aa1ec43e18081080a141429e848aa133149c4a28949204606740578b790fe20e3c1d188a7172a3b3c35786ab0d661adc5c89099170a12c45c988e98ada165a0aec36103922aa2003d32926460d841b38a410a4e250c4a380bb09ba0d344ef88e9238a0574997932b0a76073c0e685972272229c039806f0fe2001c0ce87e902e54cbe2968527100a3c443f888a3033a3a8c0a9856b102e2e0a995d1d32196079c0f28b79172a0e3c07e932a82bb29042938f0b2272068429d87ed02ba3c441c781e691d312fc26484c509662e0c5c88b81170a18c429688e8a38b4ca41b381c9264615bc1b089df1482149c05d834d0b2e44e445291c51e163e3c0a9852d102e42245c1532981764ca4996c3c311ad05764ef8a4117023c2c29481a102ba1fb45bc8f1110ee432c8d48b9526572e1435b8ecea397200c06b857923954ca634780baa63b14ac2be931b0dde3a7c98e53278bde1c4a992c52b0afa4c66803931920294c8e1b08b8c8cd70f0c85a90670e7a19ac393872926433adc3b6531f9ff6448a98ec7130bea13c298dd015200e052c98cc04903054c5e2a7855107154c561ce8d8ca6270a4c15653118b0a419c39e850d0f1a4054357870920ed49461d19251220942662c290992051)))) (q (q (ReplayFast.packedGroup 6 0x16f429884370872028431a43cd87520f32715c697074648826fcce551c56092c6fc53bb87b217342de852f09e2401c0bf8712a75f14844c145638ac61db265bc7630559216665b93af10b236f412c8cc6a7730f641ed8535087925d6008801d276e03da1bec37d0ac9259e3a1876c92cb259425284b712cd25964ba84ab12c94ede1ec83dd031522a643988a8a76b0f641ed809f0a6a10e29d9c3d907ba161c33b847e9ccf128c733525387ba0f6c92953b18cf21da29d7ccb7199e37141238de48fef15a43fb9254a1433ea477190a0926f24dc0f353ad843a0a1a9d5c16b0aea3e0a083c10708a6126a444c4050af214a41f0816121da108c44188771111186e348861b0db94ea614982ad06460e129d3c57d09e11d7e14982290555193e303864f0ba51d5e3ab85390ebd4e962999050a7470e7486b53a185d224ea9cfc59b1fc207a2936d26d0b354e7629c854520754e6e40588ff0ef14e6619c85ef272f0cbc3778710a72b0e947b94401808a17c42005393810e48fa9c8c6a70d42174a4f4c39d13d14e3e1628284a56f0844107838c92771c8c95b4909922e242486b893a9dcf015477343e7840a0f9a9c6c05d01494e2e00780f6a71304cc167437380860dca9c3c5ed0dd3010c11742098dd208229c2c25b161d4e0e3e38822a70317b413d937f807a08ba63ac27518e93b563e488128aaf155c2aa8ed4a6fb18349bc537b8c2608fa9bcc6db1eb131e61ac883c847b171411e802298ef183411f4ba387462e8a3d9c5dd0f6531d63068c6f80ba08fa636c643051d31ae6358c7918de091c63b4c6b98da090c1268c6a98db31b412c8c74a6ef18fc3325375a5720b8a9b9c11700a201f29b8c723214d296e108823914b61734011536f8ada49129b6c56f0a4a40329b5c7d301b14da62b49244a1f315ec39a90f8a6cf014c9ab4ba3873a2e8a9b2c80f26c720ac170536181720a3a0ffc1b503fd4d7e322828ea6bb1b142fe8622a6b704a4170535980aa08da9abc601046d4d4e322932aa69f19bc2e9534d80aa17fc11b5343839215bc0ed52558a3e49529a0c08126771f1c416533591362072999c05902254cae05c9067a0ce0b72988c02f04253da67b4828e8b4f14cc2d352b7874621041a552ad861a375a06dc03107a63c7c06d51c980523a72896c5f3054a24fc3d0868c8ee317f42ec8771223700bc74e50e79e4a0ff401f8286a0f319141709067a5720a3a783c0551e0d3cae17088c901b93c1e2ff8ee785c23cac11b48638b5a16c433247cb8102218c3e54e3f816a0a3a71dc3532575381e29981f12071381620284ab091937c60f783c49bc3149460f4ddd8dde0be26e5c5c31d79309e01c81312259303e6078c090956309a602c4bd1809301e25384ad180d301625884c31809303e25284b7181d36ce323868499831a94208849887ff10cc2f5803f07fd282e29284ab0b2d03260a480c9004523a629288e893fb14942ce48fb91f623f443d9005091613ec2cb49d38d2e357439191c292db15bc7ea859891e7149426188f2929700fc2f5843307f924fe32685f3054a1a223b3cdb31b0a1b2c6d7466b8546010c07b4341854a4cc218cc31906a20d4c519431994820d64589419f8f2e1cf43c686ab20ce1c9c3cb83190ed219ac0cf85bd0e7a1db42c287170b0e16041e3834d06c61d9a18cc7970632161472f83190b0e19ac0cf85bd0b964d0c34490670aa224fc1ec802106821ca439387970e7a1e344be86b71dae0f2c17e81ef198238fa49fc3190b0e19ac0cf85cb0b7a1e5c39e878d26a60c642c2866b033e161c2c087970cf20f1c1a687679226260c4bd8993124e274c4c6467d85fa0cda18cc66b033e419c1ec85cb0a1a1e5c33e8767063119f633e879706c60f1a33ec66b033e0044010801d002e419c286873d0f2e19f483193108cfb1e5c18c866b033e1cf43b586f709c2244c4c1892712660d64849466b927e083c105800f003619ac107820b041a1e5c1e582ab02660b2a335d3570559067e83387290e4e1e5c39e878d078e372c05d8de1141619f435586b7197219ac660819f0e164d344fe8e6c833f1e5c39e8a0b0cfa1e3435583c70d6e419c39387291b9602ec6f08cb9198219ac4a5819f0ed23adc4b689fd1c5637e499d8ddc92db25b49a64cc18a2a143421b4cb98be217d43b4466b8f2e0f1c39e878d20ce1c9c3948dcb0176378428a850d086e1e5c1e383cb0cd6160439e8a0b0cfa419c3c68dcb0176252c0cf8cb9269a0db40da8cb7162627445428b3916863b9c59f4cb98f2e1cf4505878d0d560f1c8338dcb01761ca4393870b0ed23adc5ac4cb79972096c1278267196d32e665c82610492330265cd3411971378694786a3269d252e39487271bc21da43238eb7129537862fb83290e2d372e39e87970b0a418c873467d8b0e19f43b64b599e0e2dc2546c33914b7052c17e4a0ba0ce1e5c39e92b6833f1e5c39e878d0d5e419c39487270f2e1cf43c6907714163adc3b485f7033d282e3cb873d20ce1434505928f06821ca439385150f1a0f2c1e380bb057608fc004801500ba1aac35b866b0b0e4c5c17e8a5b04560ca42f9876894b70f1c05d896d161e4d3421f89fd1b9633741308e3a93a712f48e44985801600640c24513801200540c243418f2e1cf42899063068225b24bec6d71eb125de00e801101ed) (ReplayFast.packedGroup 6 0x215c1db54eb8756350a29fc53f1d5d4fce16d80fd27e553a60508140a9cf4c040794ff387e6237c980907100993bf67f981e68d533bf4354854d0a9e126428a8788a7ef19842bd80d70982077c3fdc7fb0ffe21cc47893f6a3df128c8f754e587da14b47b280890871538e0768140a7af15fc9eb8718a9c30b6c07e93c8a9bf14cc2d24aa7803e2a9aa6ec3f5278146d68da88a6a9b715b42cc54d98f324be2a6bc45f0eb53dc62788f7120293e662bb8f98a9ab42540ef4cb59b0e32d412c8d6ca9a703f448854d18f3216aa8d6c0d7235a2432a67c293262d53361b29484a3ab1d241d5920323aa0e2aa3cc18f28f14b6605192d8891b03f4222848ca99717c41fc50c3a1861262a64c40b27d1531e38587050ba543be15682ab0cb643ba246c1eb23421232a62c65708ad530e254846aa98315dc0e8873527f952fe94e91d2891b12a424652258976111491254bd8f32496e1d5925a9ed714ac7b554bb8a62102c21c54b984520ab2a5bc11305953d961ed8f64a96b1e7c6ad526b82a64e9a7dbc40b0a6249ac7db54b38be2179c21b54b18f9e1f12a57c79924c552b635686de9e2703ec0f28f1302553bf63cc86a90b523bf42d153fd888a03f425493fd03ca13fca55c86d100552a63cc906ea94f18c436f54a582ca3eaaa51c6f7069a0ccaa50c5e70c65527e222865ea82f1cf43c994172205527638587051fd9206e38490148f771eec40d4bf98e7a1e4c6ad4bc585120aaa5cecbf9173a0e6c5e24bf987260e845fc47138b7e173c389549b808650da909c5b7242521364268fe8a933185411f54978b7a171431a45c18b6e1702a4ac5bd0b8a18caa49d2df0c653a4e25c83e11d2552462df85c7041a082c3198280a91f0adc1404a2f813e05024d2ca2f00f226928ecc04b23b122562828894997332e41fc548d864e522e0238230a91321041d18344a90f011ca205485843a0ce2546ca8d0661520e2dc85bb0e9d52068e6808f050d51fe96f8f58a8fb1bac38985b70e5551ee2958f6b22ba4e9aa3cc40f1eb50d0e2dd8342a8ef193415054758416083c1555473850e4904a345471873a0e8c5e2546f843a0aaaa36c797285d51ae386915aa8d30a1c13f860d1d79519e1748378a8cb0f3c1e283a70f4d518e10e82b4a8c3052c18e82f8a8bf052c1c4545d8be608c2a2dc64d0d0951662f386330b83170434254578f4a0f3a993c5b90b921c4a904d44b264d1bb6376874f0b7248224f4c3a313d1515602c80a4a8a70aa434554518b7217243885435a89650d2284c5090ac9513e3779408a89b17bc2f884f6a89716ec2e48684a89313046d548fb91f61deaa23c40f087d0f363cd83cca88b01b409f5443894a49628edc0a123b551062f982329f9b0e8c7e6445b88b62242a1fc10d1da550f6086813ca8770a641c554398cb60ac2a1bc5f7046150d62f78710a48f201492354338dee0ba4199543187523992a17c73d0ed950b63569172a85716342058f5aa8530a4c166542781960b4aa12c1110045508e1d38ecea39b473414354219dc23fa26a5c7151a95507e35192628cd319a42e9541da75a08748e6d1cd014d0f263cd83a70791506e1b083c4a8330e9c8d25417a2561db2a0ac79b28270ea41e354118f364a42a07c4a517d5041e2058106a81b0f8474a540b92fa2162a04c5f70e253c0e2c787491e060e2a8add0150a5a456aa03c20b065d501625b8a00a807026c111827ea803089419c523b874248ea9ffc8df037942b685683b69f6f14c47db53fd888a03f40f291a109194fee16b8b0ea7f30e6c7c585451f793f360ce80af0fda15147e653f78eb647fe29c91fea7eb19843ab53f387264f228a5c79522954fc6313862d20414fbe1ed84d70a352b4e57584a515a54e1607180e9004544fe2978177227d3b7e76f828695d7128c25b8aea9cb3374c70a93851cb1342617793ee99e7342426f8cf2a7df06340a851f18a1a47c29f6c18f00d5479620791e4a7d71b6c9678286a78b353c72d84df1cc5430e28590c2a773027c9e293b8a7d310fc21c85eb1e794f9e02c80390151426e1d588672136480a9f2c535037a06fc0518368a7c723dc42383748cbf13342b8886c87c712e432f83e308d141b635692009abf1a5c3bd906d1abd488e0e89222a7c30d948f053df86720cbc37782fca7bb063c04681bca30704348c153db8d5a3b4a9ecc72705f14f5e28585a4a7ab043435b849ea59b15c49664f07849e3c1a9e9c56f201921262bb88489f971e7c7e548858a422212066c54d0199108e2908422a75b0d849d6423d841a08f2607cc05181d301e2588c06929b00ec4a64eef8ad23bba896c64d22594ab612c91c8a3630c4495651938a5a464a3dcc4d30f710516269814488970f5c2254f9f83923e7a4bec60712f919ae062866a842f148c8d842038406085a9d3c52b274d4d56299935489df14b427753d18e86418a9e7c2f120354f36174837905120ac29e5c16b24793f7e397839b1fbd4f267f981e8a613127c24e841326114e5e0f981e28d471ca439390210d461e327adc4d51eb512567888fb2819b033424a48a9a72e0ce2237c4bf08de22a492a4e7f8752067a722ce45060a39fa9e3c3a507894f162e285bd276a18e27d5c6ff1f554f0e1b183c4a78314ac2be9006a77f0f741ed810d0935444e1ec83dd22254ef61ec83db0b8a)) (q (ReplayFast.packedGroup 6 0x3a4082813eabff15bc9a18f8f114a166aafecbb1170a3ee462155fb8aee0572afcc1ef145d52a679a82310bda10f29cfc1c9273d51fe635947f10b141760f7809f20b9057622284a50cc205742cd47df8afe52a2095c5370fbe04aaafbd45d056208aaafacee3224557ce477900524a953c610594f1046157c601e95ef8bda08c29ffc52f02fa4ffaaf6c6ef05ed07b60e8839d03d93b962bb80d71dca4ad2a45c32d291557ae0288025022e02021f4c1b5014908662f2880f10b60fa410c55e9abd20af415555e9808e517415e82b0abcf428c7b555e580f212ec66e5427a84e0a82857c52f215d3fce2968ff2abc707cc68e46558caa0a82af0ce371bae0c0472355df8736573aa97c57b1f1e3ed4891952f1fd157763fa88e522464554a97c1532a5d576e7558ee122a937463ce81e29b830ca4a1b4d6b84b6446a6b3cdc11ba2093c6dc4d319ad634c426f8d66882b185420a55d98e7a16043ca876aabaf0ebc75443498e460d2246cc15f1ff114de2b584bf0b3513ee46988d910ee40142cd859d0a6e13ec24551f98ad647e2ae2c14903054d269a4836aa333124424785032331570e3569584ab771e9497c46738f3619ca85bc4b32b8a228cadd95c290ff111425480fd0af2035c0e481e510fe200c40388710fba42daaeac00d00120be42e1823e87d305941f455d3883e0f4a5eac1152b0e2f542638bf4aba30e5cae7c1c91df957362908f9a9f4f13f47d35267a4ce0ccaae5c38f1fc957262b78598ab8f05847fc50f783a21cec87b859cab8b21dc78891d0ab87166c29b887eab8315b42cd4effab2e228c77f534ba6960daa8f2c08f23c956fe1ad8f88819b1584066527b875249ea966c52125994f9e09893e6a7bb14d49ee4fdf8ada3f7a52dc14b14b546a625791a8a2a7148c8a94889894e222244bc89708f119ce1d4927b0d56498c3a386e10ce641daadec5030ef956ce2b6942129b5468637f8bb89dff03f425995b30b3a14ec29b84fb03d2468477f55bb8a76166a43fc0fd10fe123aadcc6b72b5d55d625995b30b360e3c45187911e2221dc3489574ab6f0d3c1da54eda9da22baadac4c513f956ce259859b2b2e228aad8c40d086d4ac61a792b0ab5f0eac90155ad9e223f443bc854503cd22ae1cd88aaab571cbc1a78fba9f570ac4a2e82aa966315b428f8faa9397272c03b8b30ab531d0c1c555a787ba0f6423f4d238e5e1d6a677ccef0246348a41ac743106956969ce8c68ab47136c26c82f891b71adcac2470191b61c02acfc7ed0fe23c44453959eab4315b42b48c54a8030d84a00559b80ea566a917c4c9245d49ee3cd927aab3f3efc29d81e6a73b149c1d18723201a4e7429d8ec0a063149c818559d820a04ea8fdd1fb11f9238603d88e0ab370d640d05599852651ba2fac5f508ed565e788959581fa07aaac9c60f0e55563e315958eab233c04143558f8c4a174a934c4d724d1563633d847ca4cf499c197558b89921672ac4c8112235561eac389eb09922f5aac3c4c5098627ca89dc0fd096644eaa03c211280d5616086957a90bf1a0c3b747e98fd2217aac1c4db09b20bf2ac0c23927d955fe16a8b0eaafb18c421b557b889a127284ec58d213955e61fb84f0a84b1134836410f821e5092abbc85b117155d625991d0aae71adcab8c44d240155be1d592c0a097174c220904aaadb18c478e556b8eda1dac3388716aad3104424f51b58816479a835c58720d5282e25591b5141548362b7920d268553de1b294f6a3871a5c8e19146aacf0e1c0f65565a5be18d2ab1c4bd281d5586174834aa32b3d548ca8022aabf0584272555d82c24472aadc0d10281556634180ed28c5555e007801f030555561638284a61b3a8407b524182a61fca351c73d0f264c343514b9b873a2e6a75dc5870142404c1f68703087618a475d9240aaa7405427b852d1e491a8e351878aaaa317c479e554f9ada090c6bb55379f7a54dc1da554d858604e2aa5c0ed237d55269c28138aa8f130c2ce484f909e2072aa2c3e11b1d4576278915d2029482e9058854aa870e4c1cd8abcaa83161c0768683226d34260ba8d08aa7f0a4c165553d872e07aaa9dc53502fa3fcaa9cc1c903bd54de4298f8f217954d63c986ab0cee1b82a99c5810f3e16a2a98c70d1ed5452e828850d229554be37b8f6a815f07240af80aeaa5b089c1555367849a4d9aa95c3971b1954a63d68d9aaa4f0ec46bd552588164f52a91c211041e0e1284fc70d213d51ae2c2946a95672acc2528ab0a3cf04348f355218cf60ad2a8fd4db114a3e3c88e4425880a128c212551d85a2018e031823eaa3717c42f79006aa33054c88e55178082061243fc87f10160792854d0a92245225e2f8868687cb0f9444b5515843a4c4aa89d3050656404a84ad0950eb554469c282aaaa1f1bdc27a550d873a40ea6fcd28725692d665ac8df9161d542e04e8140aa13041409c55079d8a0792a52c573294954161f684789dbf02843188edf2365540e47790050b2940ee2b6903aaa03110c23e50318ada40c284bd09706ed43a61db90e903bd53fe10e829305021b6c15654fd80520862684c1d31a1153ee3068638a9f31e6439251eda3da11e2a7bc09702f606ea46dc5b511b502160429385027953d67a080dca9e70eaca6754f18b7a008a1fac70f07ea13daa77c7070de9224e449884aa9db) (q (ReplayFast.packedGroup 6 0x72c95a837701a22f12770cee124b14ee617593e321e54de639a81c4866b45540a982e90dee0cd27ddc72f1f75482e1ad815f232f1c8c1cc9536a1ff0a241574e2b8ada149c9058e2a909b1cd442650f785921b8a455c85111563f6c7e884fd232d3eee1ab8fba9f9743fc87b45f58cee1e7c2c0876d0ed23f2c2af85f4a6c340643fa5343873656b47f84a0b8a4a101450552e591be45728edc57d11be51ea8e1c0e701de008a699c4a524b247e44514a599b1a549c6c549ff874a0a824e5d44d09ee4054239852d237d0c466998d990622362a4d2c9a5139601ec03a89fe934b269452c517f8c864d8289fc461083a0f4a2d5c5330b55434e31d85e9228a0c7c377863525be14b438b50878cf611ea71bc069047e019c28d4313874a350a10dc3130435375e2198df29ae318041218ee69ac70a949c04d479ac635ec1218d70860f0c1c69e8dd706163722183c3071a8e0c246a9430786260c1c71b50658d824dda1f5c03507d5406e35f93769f431bac37883369eff06e421a80ac9ebf050c0b84ed580563b54040482782061f64412481d903a209c7acc237000a0a3a71ed139184e10e2715c35720a938761ab819c82db07bc0b690c49be717ac31c4d5f83e2169a6aec52920c9337e29a8f650046023421c48e78cc215ec3978d5d11ce21e265bc1f30b4d324e7d092cc99233c44643c1c9246931fe04f85350b060fb4982953b087205dc7b280e522fd1fa6391948887d705c43f483ea9567091c12c8de6940337646aa83071c712446670841f1cd50c961928e9e919f1b3c2108a008edf07bc46792fd1222233c3b783bf1a852446467876f06ce4ee41b19343122207bc04f8535156631fc0de913f1e6a4b1263fc1ef12224d0c3b7836306ce4ee455988cf0296062456fc04725892ace0748f5f1921233e3b7836302da24440f7809f29c657e407488cf15661c945c64ab386c62e0c5c6809f0a6a53243d2879d27d2100c5ca8b85268e2e4439184a72385233e0f793430ede57e404f94e3122205b40748c870a6a0d8c63f8adf077e2acc61693550c7a1c549f4854f0a2a1bd44678bac95bf07bc3b78363013e05b429a8c7f15bd324604f853527ba06f40c6938495bf1c9499e8e38956714d404f81ef06c631fc1b3834d077e2acc598819f0e2a406c56f4b3197822cc46304ab3813e14d4a6481ef18fe162c9aa87a50f3a1c5409f93e901f6145c201840f2c162acc5848bcb18ca310c63481cb094e38aa559c6ff1565321e29a809f03de0d8c63f836716864d5431e85ab0e2a4fa42a783bf0a2a1bd458988cf163931fe17a9003029a06f2598d2bb15f92b7e4678bc09567321c66f8e1d04ce093473c8df325be08fa52dc14903ad1dbe9a181ef013e3bc40dd818d031e1dbc9dc9385027204140bd95e91be123ee2e08f588edf24443b781ef013e06eca71891123b63bc40c7818d02da4d0c9c293bd131905b648881ef013e538c2c8816d01763bc40dd818d23b623ec07480e303120f3c10e83c504fe0e941d48a5b056e1e9c65b833091f705b4488876f83de027c09c80bb1de206340dd83c501760b0c13f821d043e06220b6d34303de027c9dc816d031a063c9c281408b1339fc58544db8ad215ac2b78ade887b43ec5a6416d813e07bc0b680e9028105b60f7908706c6244404f94e30a6a05b43b78ab309b65544a2e8675087a1444034947f1509136e559876f02da16e40f7809f29c614d448894c9037a054c84383630312006426d814908ae162486986df08760b0479a82ac8b13538c581858915ca2bbc1d187230ad6111425e869711f516262c88c7f0ea21624585858f0aca1cb45548b3115ed31fe5858e7f16112bce2b78aa383922a8a559c1ef013e2acc07d813e9567027c29a81ef037a054caad8f7e954745a42cd476f83de421c1b1809f0a6a06f40b685bb1d3e16e42db94e3122253240a98591268617b431585e70bd2062400a801909b6052411f876f027e050407d80d126262a8c63f8ab31efe2c0c5858ae515de0e8c3918d5e95673dfc55981ed101623fc8798b0709622bca551c14101a2115c2c885890aca1d3c64883a92c1a2acc4678aa299231d246488b0315ca2c2499f86611c7932462b7960918aa30a461c815d189d31fe3cb87688edf163c63586b90ede1e9c63f8c9319221b045a4476f8aaa15243b7416d83de421c1b1809f0a6a06f448894e325ca08c40b6840d087a18349bc960325be31ac542560389b606229bcc60d06c6062426d92df18d62c4c9e58b3e82db07bc8438363013e14d40de89110462538c972816d055a4de433c9602a6f307bc8438363046205b4156809f0a6a06f448881890296538c97295f901a2054c38a93792c0a4b5455456058e2a4b54b048b86a6f3027c9bc843a82db07bc8438363013e14d40de89110312052cafc80d10462054c153960521a6581c1df93132c1a2aa40b68ab8ac1b5824b05cb8702da2ee2b04c51f2419581e37082c9079558160f7809f29c614d40de891125ca580e31a843aac0307247f25343922207bc04f94e30a6a16fc007801f1e7a4d0c1b1913f031206f289fc09f0a6a44fa9a1c09f0a6a3bc489fc517087124469a181ef21a603ec51780d1227e248c0e4856f12214d0e0f7913f0d1e262289fd3b5227d3b5676a82029eff07247bf9342a27f027c0f7913f2bf2) (ReplayFast.packedGroup 6 0x38fa847c1191a55414e2b695f3249d40961938e9b0555325608c8c9498e7072c29483e101ae058445f486582fe423a212c4a3080a13342b883e10fc2223c438886508492a7612b8de694730d445aa493d880a4a8a421c73b27711ce61cf8723108643ca39bc35714751c063918b7487ab2dcc1ea870126aa07d42c087a32ced1c061ea8b7316be1c0408a81f7072e1cdc16d95cf15311cde39b879f16e11cde2998f3a8e0327641ea870103e228ea380cb7303261cdc5af83570e023e341ab8a9d0e464fe2380c79511ad101e2c0879f2cf6168a1eacb7307aa101c38092f90d1e1e8c39bd67d16bd1c062c0870116be1e8c2d4470196ca11ac2038a3b0a5254cc5b8839706ae1c045ba919113a61fb45b481a1021a5112380c79503c659f21eacb7307aa101e2c094de87ab2dcc8128e7f16ea2a644ec83a30e46072476087390e6e14e42358b730f4631cc829851d248e141420383d51b46464444187ed26e2078c38083a514711c0603b9181127a1c045b6502588d62d7c9108b7513b228ec8c88357204959f651d8a992c6e2db2910c46b082e1e54828914b0a1a0e3c8a486910d6e4882b3dc50d220559de2d488d72ced59e63cf8eccacdf09147094701aabe43b42f08700ab2b057c88e4fe385120de2421c8431fc53f561ab8fd48d531e643544fe385d63f8a8d7c65b235d5126b3785369dc7035c29b8ee303b14bd60bf84f4a04b1fb46ae4cfb90820d2267bc39923220d5c812446b96c211ac54c914319f603d45b28cf713b139be3308e6e99ef035c67b508b90de11b280ed2f5109133ee8a190c495374664aca446b88d62d824d7d08b0ef111ae31e846b0b0226bc5b94a93808240740c249af935e1aec8a185810d162a4c07a8b650cc233ea549d14316ca1aec8a185810d1615343308dab094e43045b449af8d76450c2c0868b0a9a2a6c5488661289226bc6d584a721822a4a235c46b16be2dc439290bf0f3228ec5ba8fbb16e511ae2358b6099f733ec4ec446b953211ac392879d16e911ae0e4905f0a62414c5b94425884a01b4235527d880a1a5c07e927d246959de0fb9675875e3472821c52920850fee1fd917b037533a606b8ce8ace741c49745671871e20f2400c57901ae07244008eae9e7716042d144159e7610527bec1c91efa4472b37cee3121959960e49663a20a598c401502b8ae65992192c6ef06493fee7fd819a9d6b20ec75a4f5186a640aa1a1c73f1ea20d0ab36c0c11d3559ae0f79080acd344447accffb20991a7e0158f588cb31a7c32c53ef802e00840c893eeaccf37b412d8de2accb14842724cc59b763312b31cf8f12190fee02483faacc3149cacd565f9f26474a934c01d0042075c934565d8e1a16143f984f72aa648ac6e48336acb717a438896598b8618e2b2bc3bd033d595699893510ed1594e0fa85a8aca307c42d555c78aea571a910ca9913b22d845b481c92441534e2bc94d2a15707248554f0b8b0a1cf4785507d89fa41f270ed02f1c39593e2bc88d8ac9b02ec1de81e2ac97105ca658e66ac93179c36b86869df3159439e8ef8904f17ac8df42918172121c4138290810706540138082ac8f06e4a4c4f638a5e401a01ac0351ec5591602d81ab014908260a18208a66b17fc99a5643807e48aab20c463024a27ea86cc2d521b158fe3f88e1cac7b3c7427a563ba5ca0702b1cc17f1ed5466640588ff100e21ec07e8697233149de2989277240107ae40181eaac4b58949665089809642226adc7a11ab558de1cb963586ae20f2b19c57502c2556e1c98ff89fe30e6c87e8ff088d7556c2355631813a04e2b17c405095e1242b16c73b0ef158ae1cb839d173d58a62c3868312cd43b60b090ecac4f01440cd5625910621dc8f7518d8af6072c44895dc87030e048c6555f8aea557ab11c1c91219588600980f2ac3f15d40b081daac3b16142b24fdf83923f7ab0dc1c90736077c3fa96199e2248a2b0bc097038158561c2838b03a63772b09c65b2129534e0e480d729a5541635b878ca9cb02740e046518cb2531a1f7c65108ad0526ab882c91db903ae0e8903a81cb03ac2b08551260a541463f81492b8a0394a7290a281d715842a883ef01d611e2ae9c44d1dba102c23c8131087137ae6e78deb04863842ab2c5ed2ac9522e2fb948a9eb3175cae94f158c0219147ac489f9e6e120478a85b1113d4cd611b93350c4158462f38684ac1f160c1f68476ac1b568c74f86f30ac93bc60518ef0ac170aac5af56099e3a401ab03c287050a088c11c91949fab3f5481e54fd8a4e40f445391a18fe24672893c11703353da61c794ae8187030c0794ec58c86549c05a8f689d5b46845e54e7d99ea045c6554e7798022fc437f8b7e9ce3178ca7e4e6d9ce23ab473686bd1cdd39c67388e770d9239f2723c0750a463b147d84dc9801a0bf26ddc25d04a236ea6a4ce471a910c261848305061e3722184cdcd061238c2723d1271c8d58161d3819e8133023404c960380463d54a1d52818ce24a02910c405095e03f491055f9869e3e3286dc57521b557a62c386831d9556b62b78f82ab2309cc63b5537836e06a428d55278bbe446a3bac5030ee92dae3308b6aa0af149c82b54c9874a1382a44c09729114fb6045823927da0b4c3088f04a91305ec1119590a8ff0f0c6bd544d897a166a9f1c7a50e494f767d28848978b))))) (q (q (q (ReplayFast.packedGroup 6 0x7cc2d5490781e6241a4b4c9970af6072c39a83d91f36244c84390532d0625ec2cd88a3114a47e427c8968a0a7265c7cd8913210e260c829894906c6265c39a857b130649544528fb50eb6196c7c788a3108a414c4a4911112813e6e0e58f9b207a260c4528f8f216133a62938ce89d4707d40f14d51932e3a8c6a8898c9d4715ec1ec83dd0a4e12cc7518ee5128222944bd867b1f1e160cb3f847ea10f12cc2558905276a25ca80ec4cd0af6072c39a816122461fd478888912b7a1114482897b03ea4be26a8c99707b2078c9d381f502a6241484391228e9f265c493857b039625fc3a78d51288a5a0c4c6897b1092267447784f9200a47126a8c74f124e265c4bf89131f3635444c64f9b83961cd41ec8527207a22944b4897b0b063a5a6a8c3d920391d3e493807112fe004401089831f3626343a78913030a058435d807112fe172c2e28d550f3a266c35c86971aa11d3e4bf8997124e072c2bd8983099a26744bd80711f3626342bf858b06e2172c2e68cb70f3a1d3c9344f9b932e072c2bd89830e6a147c2588f9b0b2e252445188a5108a3e3c7da90b10eb6244c4a0865b06c644460e587350b9a448c95a815301a24f3493350b18ade42c2884c53507b20f6c21b84390146525a850c58f2cf93a5e81e8e971149421e3fa8f112b7940769d393c11f4b054c37b865c8d0f03b43434e978af60f641ee8f8f1f6a077c8d7875a99073e943ad49699f6a3e3c2b781cb0e6a4ad4699875b08ce320a2dac58507b2004401085b509e1197e32f8a0f244a25a248bc50d0b4f0ea4a5744e38f4a169a10ac3d900220f6c00b85312afa5a02038c07112c625fc10a898309c626342b48927122e264c701c4b1135f49242cd4917839608544c183d9122e241425987f701a2035c4bd90871281245e9da8913250e4442456c3912b9d138e4bf896300e2138c4898917115a264a48bd3b5217e03c448b48ad924e072c35d93bd27e62412271c07112fe258c10a89830a4657c4493421587b208544c693a72782054c37b84e3132e249c32ec57b22461ffc4788fe889c747cc2be8371288a438cb3d90bf120a266c4c982db0e760e5434b89ae842b14b410a89270396138c4cb96830e6a25ecb1f84a509f23b949da890489c70f64493856f0b9617342e285bd0b0a3b1c27890071d62054c37b90010ff220dc4564215922614b41ec8011004208540a984e30b0a16d68c6900689c7149c4cb856d29b6442449342158a5a0f6427884f5124e159c2c286f7207a50844cb407192fe0f6403884e3042a16d42c28993131a25cc25885251c06244caa388a51f1e249c2b790a1200219744a44e038a4a0f64297892709e215bc0a991092a8d19760a9915e8c3b47148eb91ee8b6b258c03884e3042a0dc44bf898d1326260c258925511463f44b3b899b0b1e1cf4934897312fe0f642c38e6712f508562718071292a25fc1e887af1c06264c4c6890112e656844cb8983096223a439a9053114a25247c78fb51fd21d6c37d86f90cba250474b861f0c3a1b2c49985b5043a203410a8dc69d2f0f6474b84df2246249a701c99312fe0f641ee898d12e6265c25888e90e6a15b44528fb510921d6c4bd865b0b0611da271c07112c625fc27189931c0640728f9c3d9002200848f9501d87b200440108927122640741ab9669130647ce9d393c1231b1c340c1501d924e244c4cb835720aa59a4429952f1305380e1b8967b288a249c4cb8983039615d41c884cd133a25ec70394e11209267639a84452039138e038899312c625fc4cd967711fa3e4c8e0407192c625fc038897309c6249a48bc97b120a53044cb44e3922e47cc70184e30b9a0dc42e5879f0e9e162c4bd857f24d1138e48b91f31c061e7c4ce844509464ebc0c9899709c632148c653af9c061e7c1ec8913288a399c4c151f38f32380e46b9651122658cc4c144e38af24ebc489898307c2138a48bc0f112f6534c48244498ea20f52078c3d900220f7400e80f080e325cc4bf898d0a4a33a44bd897f131a245c25585250d760f4449381cb0ade16744528f8f1f6a40040ef802d01a24ecc48280d31202265c4a087350eb21d6c33d85db2b4e160c4c184cd09be056c4368a0b089201c48f98664922f12ac292837107b2172c00e811512f64edcb4282a1122e380c2ce88a51f1e3ed406e8b72ad0b03b484356838b064eeab40c0a5087159fe06892b4acf7163cb3d567d8e7a49a2078c57f08ee03c423c557d87b20f6c298957c81e319ec078567b8e7a160493455e18e7a163c2c39268892303f439d84b5092156f60e89234a7fb228ca214309861257828fdd1fb21e5478e8f1922899d34924a21490781fa33a232fc44503a215c432f93fd100647044834491901623fc403887b0d2e0e84ade849081bb1cd42bd92b522461d6c01680b501ba3c9c636499d8e761cd44ce5677872a1de2b1fc4a523f2228cae056238cb60a241565219a43243ca3bcc73b0d2e1de2af9c3571f1157c688881612c7e1fe2ae7c1d11fc9529629194a4a88b15f49dd52f58a5e4bd28e5c27b2be125969da89648ab73e3cb1145558392472c914454b8ab6155428d45498a92152c96f469d9b0e093c6bb45638aa2158a34dc69b0b621a729fcc56f21414ee683895eea547161480346698cea19a2738c30f1ce1493e15e83c6a48f09dc6e052218c86) (ReplayFast.packedGroup 6 0x282e12182492cdd25fe2ef91c88ecf1d9c4bf86c10d8a36b24bfcd830d7a36024b9ce9d0b5a4d624b4c5bb225d25962b7939e91b3212406e41018166040465e41db83e214cca68416985d60e740e8835311b220e429c907c81ab15d406a816903b5250610e836504fd24ce1b294e48b97087478040718b9616f403849078b021d0ca5a49018b0216a479d88e78a6607da45fc69724a122be22290ee865b401c19684f091130c8419184f690f7350ca67832509e11fde0368fe68d0f05848ac4071a2261a1c03847ef83ea1c923a7c4b5153507a60e481e88d2b44144018f8f21b51a4e25a91988a0712942b584fd0a06165c8eb91468cbf027c779453f80da282a26bc52523de21dc9fe44d38e5e3e1a268cfe12b81109e2a783e38aa24b1a1e8c38f2451057630f842681ff03b4acc40f18a4e3872038c3d907ba15fc23c4011924e0f440ae891301fe0f6400883dd00420724038898d207215fc34791430a3a11e44c1818512e603440b088bf2c3e34d43fc841d24e501c60ae89130ade13440e4815d122603fc078807112aa0f8c4cd84d3276e265c39790b11d2e160c4c144d393360f444bf85cb0b8a264c35c86971b2d0f8e48983e321c2258a1f2c0ed0d0622821f1c56f0b220f8a1e8c15d122603fc078807112aa249c1e883e5131a07ec2b783e387c607241d3819f132e134c45889490b8a005c0f280fb128203b414992c50596087411f44d3a50e2632268cf8f114a3efa1f2c1c907b20f742bf81f508f2258c068936107b2587c1f243d19336057448980ff01e20f641ee81c907a226342bf81f508f2258c068839b03ce200cae38f8f07cb260c93581d887a30574489856f07a20f8e78888a31f7d0f460e490cb1335085682288a482bb03fc078897f1c0e4ed44c689730a4a12ac0ae81ef12c6249c2b790d10b2d0576038895501e203fc703898d12fe4ed44b984ab0a4a0574493856f0392165c4518f111d72258c1d3819f132e5a0c4c1911912920d8c6f8415d92fe03c407f8e07131a4ed44b984ab0b8a16f40ae89330c72197c1ec80110b7a5a141178d7f1b52096c6b4415d92fe03c407f8e07131a4ed44b984ab013a05749db950b124e5a0c06881c90fee260a0aec99b12e625fc1ec85cb0b8a264ca4a86b90d2e369c6d7841f196503fe078897b02ba08544c689650ad603fc4b9859b115e202c1e8876f12810f464b18eb9124d03fe10a898d0a4a25fc202815d01e225944bd807112aa135c3a483ab01fe42d493d899712c6426cae0871b11463c4429f888e81ff01c44aa897f01e225ec0ae821509ae0eac3a4898d0a4a10142b58965088a24041ec83d11326471430e88a3114a229c34886950d2621dc43887911c0a0f8c38d810101fe141426884d307ca323a26bc98d133614942b5900c842b05744bd80f100e225544bf84d7042a266a32fc99b12fe172c2e289930d721a5c30f8dae89af07c49da89730a6625ec1ec85cb0b7a52f48288993132e511434286611b4a260a10ad3b512e607c41d189d3132654cc4cb9121124d06663d285aa82bb25fc078807112aa244c0cc898d12f612944938fa911463c4475c896312f612947d488a31e2215ac2e585bd220a266c3a4960524f6265c4c9868502ba250406888a08333249c489897b0332258c0fa821513264ef44b98889130647cc6e8899711ce266a10ac1f50f4a4f8c0f189730946135a0ccc97b0af2244c1ec83db042a264c32f89830a4605843a784a312e614c4abe8439126601b41af81990fde3e3c77681d908c643b23a7c9130cbe260c0b0857907b20f6c26b89730a6255f421c893300da07241af91168cbf0f649e088d70dee1e644cd91f31f3e265a26bc91307b200440108983030a05846ac4215922625ec2e585bd0d76129c9de89731112260c8f989970d0a39ba078c97f0022007448284d70cbe249c3a7896301e2264c16d821510f625ec07980d719e921ee10a897f09ae197c48289130022007400b914312e6029c03b811312d108563a784d703ed03c64828913124e004400e801701e208544bd80f312e6029c06b84a900ee32723a7c01d002e044c4bf807112aa241432f80fd09ae249c0e481e5100e21ec48389930e9e21fc4cd897b0f3a4504a1189730d2258ba483c90501e208544bd922512e51d3e3b9890512fe172c2e289930d7212d434b8d2c8cbf241426b8913131a25fc25980fd124e07248b48fa889af25fc26b898d124e15bc48284b301fa2a8a26bc97f002e0074089853309ae40e4493890500220074483897a89af24144bf81f312c6249c248899301e2534c4bd449185b65742038c9270cbe264c4bf8071131a15bc7014071803a00841b881d70e9e01c432f899312fe00441ee84d70b8a162c9aa91f30b0259ec4898983030a3be44cd81610d2e470469b849103ea241232fc74f00e225fc63989131946266c39d91c1100e3c4443d88a319d226348f98581217e4edc842865f12f533a62939443276e25ea651cc7312260dc4af0967b12f633a44c64c73a6aa26348439355131a07441b885cb0b9a17142de839d23a624dc4018983108e1614763892721423ac4878899a92d303f4651474f932e01c44bf89270e9e264c4b4898d0f4a4444489901d210a41bc48280f112e635444bd8c731305407648987a5124e15f480e8982a22301c4829c7a51f37)) (q (ReplayFast.packedGroup 6 0x40523c0d2dd0a3e148c53541d9911a428405b81d90f0139163a287471fda4b823c0ca410e922e1c9a395c683b342843c081d90af61d1439e87490a9e2e3483d8153268e3fe20ecc0b714821e0485681d89c6b391471a4ee1839615eca6a91549da302b44d28ce09d5b14ac98c4de39bc618ea528c20d041e0b3249bc0d121fd05a60af8168910f00248d3435d82be0d7495240b7a14207647d487812142076405b888714a225140e5857b0e8a1cf4396854f073a474c4018f7d1f1e054c95a9045170e133449b886d08ba08645c14a518a9e02dc8478b8d111b07647dc8780910f1e0485081d9016e22341ce888691d712f47708848910f221c6c6488d875202da443cfb9110e07bc2a7908f171a2e4426489de910f221c2a7908f1f722e32443c57b135d202617b8e388ff7147c88c477f82d6057c528475d8016462205bc78103b202dc7dc8b7e88fb43b418442178af6243433080d70ff5076605b8749174220243a48bc703b21e04850877f08fa064c10b447d8e92153c7688a4a83b342840ec847d0f361d143a3873d0e92153c4a8895514960724297904502a644743fa8f1103ce0e3c3558cb725c111f63bf94fd214107663bf90a10f021cb42bd87490abe153c7ce86ff02d6147c2728eef111a221c3ff88eb03b21d74068865b08ca11f45d64809816e1d245d0874916f21e0485087490a9e20247568ed1a11e2f02756c809042f1d242af8a4b1782057c3ce81c911621fd43fc8f110fe2221c0f2821701f62ee475189e501fa410c5d88ed1174d20263a4880929fa292a404c7450e7a1d242a790f10af61cb43ac875b0dee3ab4330852f175a07244049013114a16545d350f191de1ff49e5911d1772054c82250ed835e0c1a718c3531c6142e626188e0a16b05948b350b182ca2b12850d0a1155142b60e8950ca1431e043a48fd79f722ae265bd51b200e1b723c0c73d16121cf43c080b71fae300439e8cb70f3a317a65bc73d0a9e32dc62f508f8f3a32da803c5eb0bd2401a3c0cfd70f021cf43a4908f0fea3c44914839d1795423e3a2873d0a9e072488e90db02a6411462a4fd78f023f5c39e874902be05a45e54fd78e7a29c27d4c72d073a3ea47eb50878a3e315283ec52321b646843fc4f2b826e0f2a730c56f190349242ca47858a4e0d5c1c8896c8f031cf45c940b78e7a1e1405b8b928eff1d245bc40b7872e32043c28aa90efe1e0474187490e8a0bdc71c8c890e5a02dc0e4857b1f1a574475c833b100637d47c782c3211e077a640c3af0efe32047308d8d20fa07f408a90870e5a02de0e4857b1f1a574475c8f8306aa200c7c78fb510da077c3ad80b708be00b43608f2aa10f1e14554507d8f0a1dfc7308e650e5a1e6472e8aa90af62e4435f86c7215a1d6a7fec3031aa93f2e1758b188f0b0e5c3c2873d1f96137437f90a09f970e5c1d78fcb20fa575c7e5cfcb072e1e1439e87490e8a1cb42a79087069e3ff2850c7151cc61e047425095a2464abc9bc5087869a06bc1da904510a2214c5dc8af7108a3e3c7da81cb06ea15ec85c9154a0fb0dac7fe4fcb872e3f2c6c6507b8a563dc2822c52f1ee14076aab8a009f3b1d245dc4ef5858e37d2404c57b0e5a153c7c78fb503ba3bd43ac4785872e3e743a4873d0e5a2f2c4048eb88eff1e143bf8e649ffb39043c08e489fcf17cc9784fe184420aac156868101e5225e44b868a9f971e046cd4f9d8e7a1d2455d82eb07221cb40e88f9c9f53597c4254f7f813a0a1a7a3c44d233644da7a1c39b03cd3c0e0f891e09c630bac7184ef9830e489a449c7350396224c1bb4ee586721d8c9cc48c991920b8274bc6c10c7e119c3324e71849e4d32737c28104be2c3a70ec2e70c4320b445d86209c2716c414743e9807a09dc1f44e05aaee188a701c7c922a137b609a9454807f00fcaa84af58bb209242ff8622806b137c7a18035096e2bd26f2c6c705c1378e2f584389aa71bfc5b6450980a2047404045078a0e1422604c4c5099230226a4c52120f534f620e964086ff35248d88d3d061e354a1bec37f06f937460128125010137160a581849a07106c01b4cf399e6340a455c39b1155233e3a4956e8ce704a4467421999d219ca019c033043136f625f8ee498e70e4c7e54037806e31ca6dcc02526e51a1e28f86869b6f15ec6914dafac0a428232cc7470cb136b63d092fc9b4f022cac04da583de58c26cbc52321d9360e29591da9ad3177489f4d67854a3d1a6acc25d1ce10c2e1df964c84130c2c1044d518c8e592269bc5232abd34d613e8f7e806b178401a4d2da77e0042066c559019933d601e924686e70aa41b940cf819e5312674d2530021335e004948088df15ac2374ccf83aa3c0a569c59115a5332e2b8929a998f03b4a904cc38a4a551a65ec0a1241d32ce2c094b499470a040da828291db4a7c8e948738ade478a095c4bf0255150e2bc88730a86150484a890c90e715e406b846d235a21cc2a288ed0eb5327601c9204991f09e46e04c738bca3ff41014aa3808e0c9c1154a9b808a100423993032455282e2ef8e9c84d3160cabc4253848218d2128c25104a609a41328263198d094e1288cc31bc6099c6f6425184a2094c126824f19ad094e1288ccb04aa384a128c24b04a60944667425f84be282c6b3824b04a6371212fca9b2cce095c12f8de4953736e46db82651b79) (q (ReplayFast.packedGroup 6 0x16bc34c47418c1a31d4031813e89db13b436b86670cee1e841d78741161e1dac39f8d1d14932d3c63a8cb48ed71e8427686770cce1b5c3a08d07161e1954947804d0ba618349c48b4e8e8319543d0928f0176189c39f8d070ba519561ed83dd09320042276c7a10ed21b8432a80bb06c2001c2c2873f12ce1db417b855f140213b423b901e8cab0ebc1b68b0f0e1a34741e582c5169d0cae13c9386830b082c64f822c809b1e841d791f9009a061419589670b0a3472195c18523f22eaa0c2c04d0f4248143d092fd210219549a5404da41e01348fc86671cfe19c43a0876b20d6083c3d081f5078e0e3c9ca89ff001600641958655030a0afc52493df045e1b8c13d959c86571e8492b804d8cce19c48fc874120d6083c3d08b8f241e0ef4718874327a20a7419592471f4232e493386e305720134751c2ef1e9938c68fc920f17570ebc32a8d1c971f1d04107929a8e830f6c1ee91b9002119562c291f90f422e3c5d5836d1c6219541de82bd057e483c8a781388cab2eac5c787a123f2083c32a9477003a4a6a32ac73f0b0a083c3b4876d0e121d0432a91f3003a509c36e860d0ba538c60628f730caa1db25d5cb8f0f4239fc751876b0e1a1da490783bd28e239925c7c7a10b0a47e473f873f041e3c6c751876b20d60f1c1c782bd057e3f2452492810e1a418c8ad8a8d221a0604943822e94930a248d08b8f1c62292455a964f175538c67188a6a971f2e3c8f78b76a53719c43d0836d26961cfc8838cb9250f189c37152738d4e1894371476ba3f21dac51d514f84fa1b72835c7a1106a19dc78d86e1229e41aa935c73f0ba51dae3b591f91531494e1608138a41f1e841e591f90cce4e544ff80cb02791dae8fc920f0cce19c410787a1075e1dac7b99477003a032c935813d077a494c933526ba41e1dac8fc87a1078e0afc1e794770026032c00e800b1ee60ebc09d86e30cce083c93580ab0c4e494c883526bab1e494e39f8d1ca48f1d0c9234f7b9a3a0f3a3b5c7a10ade149c3b593d10b32435c452838f1f1e0f1caca93488ed747e49078667075e3dec3b589ff0196347409e476b8f42494a195c74306560c743b54f7b8f42483c33386710cee47e41078975272a031433592fd24ae3dec099926726963e863a182f10e0a3e8437a52678ba632e4169860d0dc5491e194831b0ed742343b5520f841e1e84923926712ce1da42a686e10ca60b047e4920f24ad499e8fc8f1b248e083c3d087690dc2194c1608fc9057e483c1e35253875e34741e55247841e1e843b4873f244f1c2465c86e0a44b02ec31c43d1a12634dc1a68883078e3c441e8520fa03a531c9a54d498ae235228fcd1f9241e4d2c3d086790ed21c2439f91fca41f1e8433c92058ed24a0438291fd8dc247ce1078cb8966332e436e40af966247f429391f3015e2ae28feca4b144e4aec53951f98f4219e41e382bf0dc147ce7a892bf161547be39d9096a03b1b9430386e08e7f161439f87030ed50a4632282909f930f6c24d8010926b084480e89348c9f1e847e491f70cee193a65cc6ad00224e42026c6670f421b5c16981350266043408480110046563c65c804c9eb3003c00f8185280d34fe0e48f592c3d341e00d938a8c9f193c3704cff896e21ca64fc6272219135e5c28b83171a135c5c04c97992e093c1268c9e992f325c1338cfe99fb326467e82551a0d0c0e7078d3f060638328f4c13b05821b827ecc019001a03da6bbc4d52c392d5e5878d871aee2d3c1278fd91b612d3eaa78d8695172d4c5ab8a8b21f62d3a8f1c18d0311476e3d192f8a3af161427b51b1a07a292a8d7d1910fe946b696f863886bb0d7450c51a7a1fa1fd284bc1d1212e474a8d0c2f705ea172400c82a0a2eb04a408e8cee9e8716dc8ba43178eba571418b4e63874e18d47998729240538ce2f686348d671acc39495ae9bab06fc0c693de9b6f054ca1944d189921342188c715062134e61c28d390715217e2c3885e861f16ec11842fb9c8237546db830f061a398c17d8d4e9b6f39046ea83011c65206617f8363000e02b2390c1ef012206ea38ec68308f519061cd91650e3a1c84280872f0af607247cf8f432c36200c7da886d1b6e19042ed845f10313d0e0e48f42a3374f7487951998ada212425e91fca0232c745a1856d073a07445428f7d23a63f940a988031e222cfc7c78fb51146077c2b6873522aa1664ae0875b0dee1474232901716713fa637b88ec8fd71cd40e4839d1d72200c42383771f6a3e3c42495d105b603720b8c39d1efa474c401884726f2050c7c792b5005a1cd40e483771e22228c7da857b1c564044ae08fe51fd21d6c23281710bb6190c33287bd0fd5463e1ce8eb91006211c9bc82e91f6a15ec7c181531f1a528c7f4477d8932126c34880fb2ace1df2399c73323d21d6a8c6c4df0ea946260fa868ea2d30d94199516785ae0b5450a4fcb963a2cac5a188ad167d2c467e58b10a2c7061c6e28330a2bf2aa4ad68b8ca2b30d54888481b8b0a206a8a8c3652c2d3b3e3d78ecea28f15ec8b14ee982d6436c77492cc8d7b1af49bb513f8bba00c41e9512f8d7a463a88cd32d0d1d44465198357165543fe2ec82611d3943c63e38dd0a1db160c89b50a1883a00da7fcc01125961ae230bc05307ce108401386169f5304748bf92b905c13e766138ce09ddf072c9fb488d8e1e) (ReplayFast.packedGroup 6 0x228207fcaf714ce0e941d785910e8202ec1e281f901fe34723a0c52722d603ec0e4903d114e1fc44528f8f0ade149c59f83592cc20684507806d102d1c0692f8c568d4b383c338d47f1c3d1906320867115ed1a76aac8a0e8ce3299c333d0e117e119065dc860b273a299a308c5910f02299c57b903d114e1fc48ce8b868c17581462b45f794d2581452345c78742074442145b59f0e24ec07d82350595165e39a8bc48ac71ab493b4553869e0e444b6905509fa3ad4428454b870e19021d9cfc506ae0eca2a4c2b50556546ca2d453d9e4a0cb2276c72f19063f0a274d1b70a7a1f8a26dc3a10ef10576294807b02b9135e2bf909c803f007c00781af0305115e10782111ea50dee352956884a3097c128803d28b90d1602195ee860f354c5aa41b98422082c18341b38efe42c451041a5896e27f20a3c13f007204f2049c4db0b3101363d0802103de0f2c0d2814703660504b3583670e82013433886390cf2416c9988093071e0d349aa8b0f18d60d1433886790eca1d841bd92ea8367051c010966b06ce01340d286710c72182c2e1912901261e840f7905b012206cc0d581b90a92152c8ae956a868b2d945aa8b6116de15ac96a8525096e0ba42cb88a310760d1473f870086f714bc18bc4d526024c320a3c7a1004207bc82d966b034a19e41b3933106ce07bc1e590f7028e04f20d2c7a1034a1b9212ec6eb0e5506963d0876901260084b35836703de013482d9355251e44a431c85c50b8e4bac30585850a5e3c2c9dc89670eda57b42a581a522ba13c402292ef14022a2a049c0212cd60d9c02687a123ee19dc80e8092846716ecb2c422d83de0d9c8f040938b0e18e46f985e92165013601081ef145e013407687a120b647dc318874116ad013601081ef0ede4312010c0930042013433c87a10ed2158c973874312ce0e342c28a048127008402692e7041619e415880e90f421da4049901d02661b8412b822d286e1a84a63422d80420134973820b0f4219e41588093203a1da42fb813304ae44346ad858501d21b9464786e103ea03b41d786bb022a090410e863104de57b40c384ed030a1a4435684d6830b3ff471c40938042013497387a10cf21da42fb820b056203a41e78dc10176323c39f8b3080431e840c280210126010c1199281045e0d841e78137045908cea2092e90ed108b637286e3259e0d849c784e081271e840c280210126051a0ebca9b08750646004801301ed051e587819103ae38bc12482611bce051c66841d784b609641218ce7028e37ea0c8cddf1b8e099c1278cbf1b7e051e09b837b079503367a2934c81271e840c2809301761cfc1b08007004247dc80f8a011fb20be2049c457078d00860c287a1019a0084116873f03ae51841198361000e24d43ae92d50e1213a42da80930ec24c3c12e86dd028e184c969828281271e840668021030a08b439f81d728c208cc0038c8d25aa13a42da870906c224d42c284d523ee1db433388cb220e0c5c004800d01260a0c0c8861484bb1d8498786dd0c22183c2a542338f420614066804d03ae08b439f836d161e4a041198859169e0ef409a82ca8467083465c86e283af0f1c1bd8e6e8043075c02680cd0f4206148fb822d0e7e08cc010825d078e115c72c8a39161d115e140837b858a1b8a12ec3bd2692280417c82f7029e56a2010c7a1019a06148fb81d7045a08cc49a873f0b0a199c33883cf07964d241b68a0122f20be417b837b00320034010874322ba232c22b850684671cfc9e8965c845b0ebc68e83cf01762c3c6b68db104b6361a0ebc1850f421b92066c1850f420ebc105825d0bee033436e869d030a1e84066825d0dba17dc1168233007a0f2c1648138819b09742fb822d046600f40a087a1030a47dc12e85f7045a08cc005803d019a1d943b0800d1e5201345248f5303ad03362a986e3019a04ea524c3af0a0e59cc68e422d84ba08b43d083af06c21c347bd4909871a15847e48f5484bb08b43d0818523ee1da412e804b24564534050927906c2555409d425d8f421da4338820b030a0ebc12e9487064e0f3c371869d9a3a1cfc65c464f8e860e3212ec7a1045a475c05d83af1ef5095e1ee8fc8845b1e84b2a9281045e011c01e8f1d030a47dc11683af04ae0f3ca358d1c84af0ebc19491d71a3a55341e5422d8f420614b2a9281045e011c01e8f1d075e2c3c128832923ae347434e8db0830b1e8412b825d04164a3c1d7875107aa34742c2873f14920f1c1c789090c9e2a8c11681850c4e441c3b64aa39492082c947906328d606048868627045d29262c282792caa2a8c78e832909ed09769c083cf0656050212bc7a104ba2c3c524825d04ae01343d083af077a34741b6870d0ed21b5c16682d1153b1834031425d84ae013412e87a1251e02ec1b0827304fa1cfc0a083bd126a25d665c82cc84af01343a883d50f420ebc08a83cf078e34741c789090b0a1cfc12b8b0f175604d463a83af1c3e1aec1738829090234ac7048f6f22fe227c6ff86d71bf913b67008e151a4a37bc173889f1051095e276825718ea25d470a82431bdd25d61228a9c89db374c6e38263049632fc63a8dbe84bb1e841d784ed079e25d409b8d1d0b0a1cfc5d58b0f04ae374c6e38263197d095e12e8cd904ae334212ec25d24612eae947862704fe083488392f6971f040c3ec882e8ed7)))) (q (q (ReplayFast.packedGroup 6 0x840f784ff106a17dc60b8c4b177612dc4d745f7804207bc1de84ff106a04340e48c29177215e42fb8c4e906b027c8b845f78e6a17dc1d486b705a20a2442488e5108a0e741bb45f7989a3064a81884889ff30a427f8c35186e2ebc8cc8c3a89ff30a42bc85f709fe312c4d78bba89ff07246148835013e13fc3b78b5a89ff17dc0f78579189e11143308849133a239447784ff10ee21d48044835985217dc0f781c9106a2ed45db8ba50a4a198430e8d7f1b5651643628da8906b30a42fb85790e6a20d46238c130a4a31c46994835990a26722fbc4a5094e311a010c02115ed11ae33a862b0dc9008641a846b0bee00843d292fc906b008423587a5106a1ab493b85f70dc249fc2f383a52cea50a472f94fa906b17dc41a854f0aa24b1cb3a4835804211ac3d2906f077a30a42fb8835141e035c1d28e5f134a02b46508a6301824c2c0894a63804211ac3d2906f077a30a450780d70bee0e9453182931cbe0b4416589a5015a4dec6508a6580125882531c0f519e2342c0908d1a906b11ac2fb80210f4a298a308c0d70af21114648908a88d717dc23580210c2217dc01087a30b0241bc01087a3074a397c76846118f46298a235cc550bee11ac0108a650c2220d45e24a6588d6283c1de8543185120d63ce94190a1a1d2496385510b4511ae01085f714ca20d462b81f52242305c31e854f0aa24b1c235483580421e7441a4a65804229943ce81f5077a315c683912118a1341e6148b6b89723642532c0210bee298e0fa92fc906b00840fa90588bef17dc5dc93711cfe315a2fbc1c90bee417c62a45f7877a30a401085f714c6283c41a83bd1852298c50780d70bee00845b586a914ca2ef25b5c3bd1852298c5078b6b29a62eba531c0210bee07d43d28d9a8bef00841de8c290bee1e745318a0f177231545b5c0d714cb493495a4a63804207d46cd483598b21aa4a698c3a8c230ef46148a0f01ae1a2c07a8b6b1a2517de5de8c590f16314a010caf70c2217dc0108d53106917de68385f714c904ae06b812a8bef341c53183bd185212f4308883506e217dc2bc926c9aa707e46d64d258fe2566a683cc49106a1844b02939d18ad339e0208dc48a87198426085428c23299c624939d18ae31243088b87106a497c41a83bd18920e9ca91903d114620ec2938c2922d603ec5b6831305260ba417882d105961a4435b823500223fb43af822901a20ab4906943502a60ce41a683470a0630e2672c21d27265442663c2352ac132d6a248a0e9547492429b483595ee2ee4624878110691e2ea5f8848877b2a8c1de878b0ea21e8cb1483d4993f2fbc62a4c8382be410a635cc192242305a5f9c55f0ac24b1a3c5c78b15ed13a629484050d2e1c8c274478b95460ef462a878b17df448462b478b874e1d243ce878b0a1a3b325e2d12118a50ef61de8bb897570724625925f20be31325cdcde3087d2e2619990c70561245e3ce89171d992d5e3ce8c56969f387c1e08e1696630e74a1843bd877a2a8c2bf8a698a6607cc2d243bd94d22a8c3ce914116624be405d934b03ea0ef440c89a5073a3392598ca6915462be63ce9412954711645178c4894d34dc462b4a49a10e24da517c0ff15ed24de924958a9237196c49b4855a1fa228cac584fd214d1de60e8905e8d3b049c2cd41718ade4aca07fcc2901fe246c3bc8a6903261a740b882ff149205c417f81cb0ade0dc45f98bef1736474c39a88031e223df484b8f8f108e228c0ef93790b3600b405a8f5f099253d20b8c8550aa605c45c4485596fa3ee45f9469d94d22db41b885912cbe28bc42a8bf1072241541db8c4f06aa0b6c34e8fca92cb072c2b783931fb60edc54581df024e04644b24a8b892a1fd2534ca05145e54d45f8918f18a929260b88c54945f1d945f8477981fe246c517856f1cfe29241b1965f1096474c3bc8802949331547dc8b86948f076493d4a398f36366a517c0ff140b43ec62b49679e460aba49ac4c923f51de662a877916d9246e07f93a314cd1de67da8f8f0e6a448c3ac8db703961de41bc4919878636323bcc2890ef1161e2c3868328d920d62b792490b3103fe07f8af68eff0b6ca7692b281ff03fc5dc467786ca088c04b827e81ff30a407f8bf10cee1dfc0e4856f1d7220d44018f8f12322db23bfc1c90ade1dfc62b46778cee433441ac7730ade3ae478888a30b3620d462784b1141e236c61c4765abf22e1a33bc39703923f6c75c8f111146572462b84fd0a4a1d949288c150cee1a44a539061167d246614989188e0307f46cd40ff81fe1c0461449198cf6403c15848cb8d2250a2421c4a100211de67c78fb503be1d6c06894388e031de438047e58d665454a7586810cde49d2380c7010fca283c41acc4f18ae132457980fb01fa30e440bc44d0d6e471cad747e58e0207bc0e4856f189e315c73f88db18aa30e425895c115e6229407d8f8f03be034409e47e39e46331a3bcc56f03921de43bfd00d20be421a3bcc8350ecb15bc391900d24a2149462786910d2e3054ab88c388ccf174c34094b88c8303bca964611a07a22947c781c9116231520ceca05055903fe61486410c22299c07f819c839b03b4450419d8a4e0bfc333891912362be456294db06ae0e5cacf88a3033a068481d8f11004e07340e7953d02e601443f247618cf6545207fc0ff17711d06076875f269e) (q (ReplayFast.packedGroup 6 0x4eac1cb8fe5171922163cc8ecc8e17187c44245c598a617146a5873d0b1e160493487950ea225ac4c8880112f21c2a4c8c73d0f2a1d448ab83d492d7314c20385c5274a352c39e858f0b0249a40f887950ea2240c385c3d50e1657624b3c61f085117166a5896b080e314c2e283971322264cae884070a660b5462887991d9a072475c8f8d10060d347c788471f6a24346188bad12ce2ce2628cbc718ca1f7c75c8365043a2ed64018baf9f1e211c5da4993872e279450b8eb91f1a200c1a68baf18a126460ed89931322156c7c68355169117166a5896b18a6101c2e284911adb27943f58a168b8b1aec6a98d4d013a171410689409aa70d547c645c586ca156c10e85bd0b8a4ef43198f7e9a9b2d2c3f58b1c9a9725ac2ba8d139d72200c7c78c709a171a049a7496b98a6101c2998d0b0f3252f40ed8ecd01ea34544b5918f07a9342e62984070aea07247c18f8d174a054c1a6835519e23c0c5b88d0785b6276265ac3ab196933c69fd8b48996b32d40e48eb9072e2e944018e5d1f1e077c09389d8996b07c4a954ca18a1a14644994c598e0a4f3a328d49d0ca1314e2ba840718b2314c19a4c718e920eac35994eb0526548c178838b038e077c068875f05562edc10e8c6baa3a50a219ac3af131226340e48eb91f063e341cb8ba51006054c1a683551f1e211c7da8b4303be08740688c3503fa28448f882db121a316c61691030fca317c19a8bc0986b08744c68989091e02747bf8bc1128218345338c5f290a0ad433694c687770d341b28c35077531662ba8b6f18a7147c868859898a30d544e84423880a128c21143b19cca0ec47244c4f82f6454261ad57f13b11f7e16d91671691101e2039637148205ac1d7836b2bae13740c38c35189a1f7c5384c4d89ba1d4437f8d4a8fbf1e546a64407986a58dc62687df080e29c23efd637189a3ae44018f8f072e072461a86a914c20ebc2ba84dd03be03446278c4b14961cd484b949f0512297c3ef8a3a989f1aa453081f7134e5364a698a5e989b58dc2ba8a6d1896292c3f58a71186a16043ca8f8302a61cf44878913075e3e341a6915914765214385c70b293a2ef43b64c4bac6e15d475c88031f1e0e5c0e483af1f16077c51d9159188f0344acc4c3b8afe44da61ac397186930de2f8843a986b13743c08c3502c20d5c41c4c35ac0229aa60cc0110045305e2ba90db03ba304e0b08a4097df154c5204bc5883a363a5ded1490cda41da308c4a90c2109566b78d8104aa32aa1a2c2ad068a0ac25ddc2ad29360ac25dbc6b700223fb25dacfb506692ebe7c788471f6a259a5d5c35521d52e961cb8efc91b33e3c7da88d906ed2d6e8088b448f830e5c3e04a6787220cd2517c2e901ba0de24fec4bd0da5259e10e833491ab3ed4438866127ea137c7cc4335a6f20cd4891486b8ea2241c1ea47df8fbe5a1433d8966906b1164613460b989e0ef4305802117e23ae47888851072e07244c189812bf2437c5c38b3f16da156c50787c185b63bf22adc21d06ca07c4781809d272653dc0ba855a8c1700845f88c49145e15bc25e90d10b35156e9c29508891f0a4c684836519c906661188198877b0664533823186ae3e3210bc3ab0d6e4f5428a9202833300845f8416d8da6234c46a88771f6a3db4247415d91ca348a05bc15d00f61f04435402180422bda048c1ef033100861de8c29042e0244010804d0ab500861de8c29042e072465a83bd1852008405b8217012205b492f8c6b096e27f44518f1117de2d6a048c3bd042e02442ad8c288123085c1de8021016e08c40f781c9185215e441a859b114a3e3c0ef8a49017607bc30580d116da0a4c7d58091028120d625284bd174a20d461b460b94c6283c6148537114646443054ba5897a12dc6094231842e0ef461485790462283c06b8537114a3e3ca9c455b941e14dc2ad88a496b7441462c4b5784522a8e77282ac84630ef401080b7042e07bc11885910f4e4bf2118c3a70e92298c52480bb16da0a4c963838503a60be42dd944b11424c4c0748230842f008405b83bd1852085c5519355009a5814507966518992a8e10b802120a6085c5d580b6842f085c01093551891298e1b18a49874a37c20cec19d1d95085e10b83bd18aa313c61485790cc213b462b4a05843a518c4d7d099055926960c781c2842f00841de8c29042e31243ce9059016d085e0f981ef188e312c2a18a0e816f085c1de8c290af2008405b9355009a283c4d28bb5097e39fc5de935524da2ed205bc1c9042e00844d280b720a62ed205bcbbb016e417c5de40b7877a30a405b8cb4934b4dc410b802120a626945078c49077a2a8c61449a5842e00840f78199016e281462640b7804207bc05b821690eb07bc82d40b7a4f60f341b180b689ff469c95a4217842e008427f935510ea2edc87d8c4690eb008427f9355042e0ef4614857910ea2ed425e926c90eb4dc410b44ff989e13fc5dd9121042d13fe10b83bd1852466c62a42178042085c73f83bd177a4d5473f8c4d18a630a425e8579135d085e62a8217177200841de8c2909fe283c43a8c5329a6423c3ce8c370a9e17da43ac4ff077a30a47778a0e8bef0ea4a8244ff80422d5cb284217877a13fc5078217189631445248bba842f283c61481c90bee2ed45db84bd042d17de06b92b51f1e22947778537188d13fe1de8c290af2) (ReplayFast.packedGroup 6 0x2e0a62cc153066a2fbeafc915e866b03c41d781c50c163b1c19a856f02fe426c5f795d10d3a354c6898cf1194228525f7c56f038a182c0bf8d532ba2344c6788ca11a0d0cd60e2860b01e23b1c62f857b066a2dba545cbc10f0b4dc463040f18f0a2a2c0788a6b178256fc5c64a8b931215bc3c281c9038a182c5f78a6d14960e4c5458f8920023f6c1db834d02a628ec16b8a3318b21fac5384c598e1a52125f7d0e1131308c45354785875e26243d6878517de3164870878497df071430593d121c229cc5338a708f0b1e144c4cbef13123166afc8a40931343844c44bef93120ebc0fd8bef0f5e366a5f7c6b307561d240e2860b18b2427ca9190e112263adc51d4989875e07ec35983ab038a182c5f7898918bb57e45c64bef875e1ebc1cb8da2931326244c6874918b2427c75b8b6e8f0b317453540f181e22fbc52540f18f0a03c40af8b7898d73adc84f4c5d838a182c1d787ad18c23eec9058c5f27a22e32629d10d1965135e90b8f5509ad305e0f8868e97870a4c5dd47e38fc631725bbd37116ed2efe2b7955a97172e2c50748e38dee238a34ec56f03923ae44018f8f03be3c44451869d2ba12e2ea2480fe93fb15ec7c1496d852631aa4a3c4a322f9250e9b88bc291bb0eb41cb8e6488bb15bc22e48d987b6126a468c17d04d1222e1c2888b0715151e39a81cb0ade151a43ed3cf0ffb2edcad743b387320eca2a2c5371dc651243fe88a502a615141ef8fb52a1e1d623fec0d71d4e14da1f9c3f309e91f8e5c592bb177d1f7e26a951b1e61151e82a896d10a6215c27c8f8f1f6a151ca6b92b48d7f09346fa445d897a166c4528f8f10e23ed422e45c5908a2364452445da7ea1bdc330845d0eb5152e8a688d088bb3e6485e83df11b90fc61f884f4880f19844fe4305a60a3e9480940f181e240f2157c5750b8907a6b4291430fc5071618282af10fa07241cd845d0d7e571c16d81e9038a1ff45e58a4b178e42fc3cf8533174e3b347748bac83d321f422e84070d7e0b6c182839b2b8e072415785751286251c5208b79172207a429990fd17261fd43cf890d18a51176182845d055e21f42038575060a250c4a381e917260f544838b9105b6577c18241e98736586caef811905b6152c0f446bf860a0e6c0e4887d0aea3fc49a193c921d21a4407d80fd01ae2ec4abd8bac880f0abc43e8305182e0f546c387df0736072420383af0e4636ac9b883ad1d821cb46598bc705b6388426086bf175a1a0c7114d878fbe0c1460b8c4ba6e22f2a3efc2af10fa0c1460b83d50392311c4838ba50392045416d87df2a2a598c3418c2e988f0724ae896631bde0b6c61895150cf6319260bd12106092eae2bf958c90fb0c1443e8bab08ba277a5d5c87d17560abc0f88533182e16042d24c17a7560c148908b92975721f418281c9235e305a59ec2931a120d946c3487d989621f41578305167a28549b8912113ca285c48389d8967b312c43e8b3d1756274259ecc4b10fa07241828575232257449b887f51a0e279462381de90fb0c1443e8de31f1a4dc41aa8b1c90fb0abc0f883051a1221f4a998b3d1bdf3e34890835516952cf61b2809d29ee23548b8813f12630044082487d9bc60abc6968d0903e20c141cd85330aea1c8c6d58eb91f0657447c686911016054c1a6835511fe06fc0dd8b49126233c46a08517210636c443e8b3c9bc70abc0f8857527c2054c7c14c4b860a0e6cae38c4b1a974dc45254a6787360e560e49040860b101c18293ab17290c16203830514320e545e68b75055e58dc53985331d7257447c6880110060b6c16a834d18663e3c4238fb518ce2d34766821d0f3e299c6344395872a101c1828a192ba2200416a8b7518661d845a64395880e0c1450c849118cd0c16203963714e60abc0f884070aea3e0c7c68153069a0d548f08b4c838b1cec1ca816b0aea40043fa8845038a3e3c4298fd10eee0ed427e8305118531461a789de855f31449418c51055e11745c64c359a960cc2157c2af25063142157cc35142231441cc87230aea378c5e081cb0e7643cc7de88f711fe2dbc1a683551f1e211c7da8857168649741bb83b7043a034414482db14ce0abc62d867918bd378e61a8a11080e378c62f8def16de574433c82d52a2a2d0a6f7c3af1bcf07f4a944de3a242314261acb6f18a20e64b1a8a6b039215d48c887f503be03447c6835516863ae4401884711ca0d347c181531869377e29a92d898a3101c6288c609ba70b6c70f4b7ba7962dea6dbc17b044e0cba6d8c109020a4e1411392c4839b19ec0e64415a13a10526d5c72324a1363e15b827e917f1c8c45f4d87813a23546724d6f8afe3d1a6a5d0c9065d25e60b5897897570b5c5d5496ba93e23da46ac20d041609fa3fec5750dfe3e9c94545c59f2e4b3222ec16b069e465a203d3ab0b8a101c4b5853308ba277c3fe86a9110a2e14a698b828ffb25ac2e288d508ba277c20387fd0f2a14cc4008c539d9a2e0a3fecb9116f21fac5c9445d8b8a23545bc81cb12d6101c2ba84cd03b6381c0f88b9117064e945c987351092239447788910ffa497422e8d9091ab4eac4b594bd11aa17144ef8491172123569d585c511aa085c5c248d5880e25ac0ed85c5172207c49d28b931c0e2e0c25381c90aea3abc7c188d5100531468688eaa932718c437249798dfe451a4b5c5c50392))) (q (ReplayFast.packedGroup 6 0xe5c75c8d53101623fc11891dd1726311c5b9423198ce33c45a6876116e9078e049888518ca57e42bd8b911a2632d2078c49100e1027e0388093022a0ebc0fb849103c6027c3cc86a281cb12443514071812601c4078809301ca08c460b8a1706d7448450c423181ca01c404981db297a285c4f281bf892a5772072c0710126235c3cc809f8126039439b40718126027c0388ec7182e3532038c09f00e2069604981a52a62054c1188f830af2297a0d2c3af1d523e3204fc071013e06945048a15142e15e4ae88d4d224235b46838d131431069604981f10d1e024a04fc0710f0e024c39b809f01cb06fc1188a72813f1cdc2bd81a5013e03920d2c0930e6e06940df8cf0834b24cc39b86a301264c741d7836b1d5203942be82170d3a154c0e981a524123ab20d2c661094e395a038c09300e206947038ec71a99069603880930a560ebc0d281f7207106961d780930a5606943f58ecd07ca55040768397075a44c435185530a8e12b472e47eb8ea20f540494071812601c470396831206285450b95d11a9a44848b38d07143235b43f289d080e3039403887878462269a072c6a30e6e08c43f58a4a80e301c40728737846229c2351c23114d903962bd83af012614ac76687a9013f3e34689873680e30ebc049852b1d9a1ea446d80710afa2a9c754836b263a390c2a9869d01ca151c256809f18c91a763a483ab0711154e1188a608a8f08c452e409f813e27f21ddd0070c6509a60c08268872315f426a858b22820fb4a9d91311d42337a1c3c38709b506fe2bd81c907363e7c37b8f6b02a63fda0dec80310f247420d2c7951d9903c63cf88d6813f29b40af8b908127219404981c5013e03c45dc81cb171503fe507960e81e3027c04980f10d3a2792078c0f101fe027c4b2918f142d03fe04f8f8912ca3142078c09313123b1c0d28093072e26247638585075e027c0fe852f01e20e442c791030f261cf428c872724d24ffc17b80ff0f0e2efc0a981bf037a13c49f2836904fa481c36e40ff8d4603fc6c4439193123b1c87d8cf081ff0bac4a2409f81260e5c0e480ff1312027c76385850ade03c40d292451fb633c488195350a320eea0d2d5f916f1027e4c480ff0a5e069404f80931f120d341c88bbf02a615bc4c480f1013a477c65e8fb31e22228c2cc85250aa62e0204fc0ff034a024c7c4809f07230d548088b4a813f15bc0d2898901e2027c7d98f1111461664292918f18410696049856f131203c45e58eb92bf2354c7888b792022228c04f85990a4a2e9a07fc0f10ade024c0e2898313022ee407f924518ae1aac881879322561b8207fc391038a03fc22c8c550aa6151c5c3834d06aa2db459f821d1dbe2ebc60a88a5034921960498bc1038a31244c48c5d1d8e463c62f43bb8a5e3df41da8153069a197cb1d409390ca0eec0498c5d1a9a57e42b7839927a636ac9368eff0a4a1a4425f8b85170255c449943bb812631742b7886507762624078900d24da57e42928945170246d463f8b85094a24ca432c865128e024c34e8d4c941f114498283ed02ee337a4a3c09310ca33c4078856f13120eec2978093075e433484d85192bf23e346a98f83069a2c4c0a994e4926757e45c14865812631723b2c445128d123e4008a0e877707143b2809393120ebc1dd877301263b1c3d5870107761dcc4c480931d8e34240788bef0ade123c0e68fdf201a36ac9368997132a30c429286911b6212946108ed31885123e4c48ec70ee631645f743bb98720eec247869d1431123e4c483bb091d027e04f817f0a5e0d948ef8cbc877726240498ec701e20ebc35586b321360eac28c83bb29e60a4c4b68ed92a464eeca3782ed0fca309a1ddc989075e24cc0fe8865077640644284933931205fc29789331aa62c3a61cc09318c226247638c5f1d72200c7c7857b18e22dba049c0f1038a312407f856f1d723c4445184590126166c29b8525094a283c60a91b5187132867a88b949313262465083971faa1a744d34ca193120ebc1cb81fb1941378e86b8a70994315bc7ea8d5303923ae451988031e223e3c45181df0b32149406894e914b9246e8108790866b0ddc48d875a81e30cd40e2860b01e2328462d8c671fbe22ac1cd8c651d8e56dc5c84da385b63fc2650c3af066a1eb465083af11b9361e1d68e649a9b57e44ef4ca1866a32846788c5d0ade36ac93686c72ba133c6afc8b9499430ebc19a80f1038a182c7638bef1bce07143058ec7091e32847ef89969943316459e8dee98b33f7c5b9448f933626646a98b4d091e2dd25f7cc612242317a3bfc3db07ba210a19ac33501e21dfc5e38c5b038a182c2a98b911d8e463c632477f866a071430580f118b23b1c1cb8c5d0ade1dfc5f781530ade57e45bc89df1f123ae46a9834d1e222c4c451809d0b36477c25893d5170931660e2860b01e214bc1d787af18b20e5c62e8ca119e24c1480b92151cf6387c3678e7299e3054c7be4c5981e20cd41cb8c590ade1dfc0e2860b02fe35b46a98d4d06ca02748ef8eb91e22228c2cd84b127aa2ec43f58c4298b32f043f58c5e903739149604335838a182c62c833501e216142978cf110364054afc87030d660eac3a48eb1053e222a678c15317dd316619a8c59196757e45c84c59838a182c078852f066a0ebc62e8ca10b06426c62c872720893286afc8b9308ba) (q (ReplayFast.packedGroup 6 0x1dcc644878b15922adc4de8ae3160a07441c98735298215dc57686b71d061a6c8e99097119a200c322882110da111c147478b8f162aec4e0895715991e2e51f8ab10f1626c2558cdd30f162aba51fcab1158226dc4abc1d10f8113b651f95431b0d0576276895702b92d4e57f8ae1156a1e2c57d4ac385b22d3a4abc95716622aea4abcb0315ca1e2c55c468b8d16255c74044ed89da2b0c5818b0915722ba6424929d1f652b0e55895f3144513b62768ac719122b045668ac9155e15dc0e88849133a239456192230886235c8608ac1159a2b244818abf0cc20f8455ece81299639aa51fcac1159a2b24557919b159d13b60fb8d9a82bb2ba42768ab715c62c140ae8b0689db2d4c51f857709da1e2c55e4b779a563e7468a4ae995d22adc9b88b0695d32ba45a9cabb26e22c32574c661147f2ba49b88ab092af2a5c91983d482bb15dc87e815c920f0744a554879927e17cc7048db3016a3a0c06c8f2726bd1dd62ea9334866b01c42bc857b17cd07860e5857b21e60e7c47b8f8f108e3ed419a81e08917111434b84a70915136e39d949f11ee136a245c86d10f223dc3ba848a9197060cae2945e8c1700e48e6454b849a36fa115d3510a9608aa1c8c07117e103fe46880fe81cb03941c88b75119607245a9905f07a90e46072890712ae28fc3058b77120e0e444ab460b8c1644845c987a302c200842958f3a948b3e048b74a3f81ca232c4abc957172924661ce891893434e14962495781ca241c63081c912ae41f4010495782be064c4ab81691799255e295857d05260e941c289570f464c724abc29319663552483c0e518aa01c45bf88cb82be182a1c8c3a505260e141748dab119624ea072c0e507222dba34ac91912ad0e461c88907004203945c6869518c1241e0728c6b0722039448389a10e860e942a3c29308ae151c2e6888a92333ffc48c49a198c20e941499317070a12440a9860a892314bc24845478e861614297854692b73d54011844128751246248901492af362c72483c11c81241e0728a6a8c1707243f591910fea42f21c8cc5d01cb31643a883d507224d5430580e48fd70e8c816460b8f464d540e487432c52182c5229349147e598c4d081f5079d182e3d193550b02162c624852b2312123c68a8a5f01ae269a1c8c75107220f52247c4d5091d0e460388b7f18a214cc62a839122021fac34a860a8fd7315462b8c51072231541d18533209e07248c8902d0fea14e485e81df02a60a4c06884f30ec60ac21c8cc510a6631544ab83910d2a182c48387ea92af07c464a43918722315a3f5c1c900e21e7c76692ff2cc62e621c8c391039201c4b318be487231d0c48384d500e21a0c88988d107221fac4ab895a8fd7234488984d5039201c44b08bfb0fd6135c5f64391a2261d0c5c3839092af01c44ab83a30e9e135c5e9495b92b62f5c1c8c39102ee4c1262cccbd18b2347c68d912100422e4c34ac1c90d29347e8908a7098b32e5465e8a7303e6346c010871518b2366268dc1f30d1d344e87e95dc9a0f44845f34cfb8d2648d2678ccdf180532f665e8c5499bf44846004cbd839201c482f8c00923324647324cb582c2008259fc441167d32ce1c283252635327e3d2906e993b1cbc39a8bcc89d312b42744c5780e2315a64ac07113e9151e14983a51a863b5c2ab888b0b761bc438195e9202a4a8c0be85471e11202639f880898e3074c7b34c6b98c22e3497f8bc0919708d44654c5d80e22fda62cc6ff18d125ae4b590f298af4bfc5d04c5580e2300a628c07114a5312e8e58ce098933be40104c3997f619845f2413f843a04fa328c6b30e860a4c75b8650978719e45e18c388ca319447654c4789be182a61cc6791d9530a691582b4982b08746514bbf8aea15e461449018f3e24025d7ce9523ea346a157c161055d04fe8b19484810b021409f4b8b8736350447e8f9303cd2e1eb078561256d2db68868c6a967f4b0c1c54ac5874633ea34cc6010d312a9e32a930894cf1e841e546bd8baa1af238ec0ed0e39283e1d7915889c707cc27149fd805243fa4c4c467227d260e0988c9c930307d48ed43238646513a4b2c5751b2d251e0158d68928b07d4add49338bb235aa481c0211589234629788d091ab2354b034099aa460262432c8d528e5200622c964a8fd712d493e478786ca52223b0d52323291cde1b0941c8c3b149430e434386861da2351c5fd225d1a7668f8e7d023a32522a9c57d0a560ad415680c529cd151ea3c8f54892b19ec36f44918dde4112247cea129cd11466a1829305de36c416841e383aa114482541c58d660eac3fe85d30a320a7c0e0831f070906fe3658e7a81270ca47b54071838a024c038860b077a14cc0f18c55037e44020f1c071038a06fc04983bd0a66182ca688a6718ad06fe03881c5012606fc61483bd03e2123a0dfc3bd0a66182cb3c8885193d069697f8a1881cb292c52092ff14e5027e3938fea80e3039404f8071034a3b1c400893281cb024c04f852b2cf201c40728ec7092232ca072c093013e14acb3c80e500e103c638794dc813f027c038809301e23ae44008803186254bc5d640f180e2027c2488093100230bc61894bd224230ca04fc09f01e2024c29581bf110a078c118cc4b18d1078e75c880301264484a978bcc837f024c63281bf178d027e078809f00e2024c29581e32bf2) (ReplayFast.packedGroup 6 0x34ac4138d9b1cf61b940998672923b0b8441688291176120414785af0b62188a1a2c0250fa61f241a280d89213009456694b10a11233670f8d151ce62206231812700621f3c07085af0bae1f3473d84811ac621e671f8e088f9f00c4093846324720382392c05308cf3bd46954341882e338409184671d0217cc105803107be39cc21d846301c21f443e6885d09020f4c2d785e11d0a38fc704864d127e0a9434686250c6224e4a63834088cf00c423389891e3e0382345cd151c3e048c0188dd904b2080c76a8813000a4daa30bc2c11d05132e01880e309961f443e6885d0902185c73d85d708360f4a30bc6d71ac63a0c215ce09016a4d7a207cdd9040624cc2074089816a00c409384cb01121f3473d848108564d7c74144cb824e038c070442b8c0e09ec7d74345800a3742145c39b1cc9057615c8d2a807f00fc25e94048113106c04440db81c23c8480d408988c6175c06d403f940e130c4fd4033919a00cc570803f1c3e0224145815d01422a041a283731bb2096c207c2431cf60dee63a8df4868b39cc74086e508c2252c735415d811223341458e1f007e00cc48e891f02ba33841a2837b0c6246cc37184010be2011454d8647081a103c2e984411eaa1cfc34682a7270a0bcc1c6437b95020dcc12c8dd8868b3384044828b1ce6387c01f803315c2057474089930dca1b842308a811cd609641268263008a10c42158dd91bea3924a54866b058a0c6c1c2428b811200fc019891d15c2247c466815d15aa0d1409880391ce62bac1bd828b245639ac20d8e7b0bce1b5c220849f154e017c7ec82a70cd20bcc484428b9ce63a043728461051511262f891be868b338401f803315aa39cc148c421083a39ec145c8271cd5022670f8033119a2bec0448e730d9a1b3c363828b1d0239ec74180a10bce3cca145cce10112105c0198afb1c3e00fc466815d06e21b3436786c71d0239ec74185e7239e0a9c1548e091bb209640148be7012b34ac0998d9a811300cc57d8ae115aa12e4739403f80662b84466815d1a2a0a2c01f80a1011202545408e1f05222bec73984631cd6252c73d86e3049e4dec6fa429195020b5c54a8ac705264b147d583a506260c6c1e3428b9a2a00fc0198ae11ce6038e23284631d02590c735403f80663454466815d152a33840128115170d00ce466811502ba0dc422486bb2ca2235c739868b20de1c9401f81370266387c6708d2b00a2038c5498d550066382498b82911d060b146fa824d0c2e3ea473d86d71d0100ce466868b0e4a00fc09b8ce10892235cb2880e31526355401381331a56387c20b80c50cd603dc6ec804504b239ac8d98509143600cc3e240e38d162334392803f0266112412b813719c2387c0ae906f0a9e154495b853111ae11ac07480e31e7a4fa473591b3087610347b28b5310f21d341778344807f23343458725082e112473988d70d76045468a828b026a00fc69584cb016622043e780de85173454466868b089242fc08a815d06e233840128a2302760a2c16086e10dc60a7c2f3868c94472e6468a468b919a1a2c67086bf1a2a2af454888cd11ae1a2c670917b1cd634540188c068d17387c46684491ce6235c0ae868b1a2a47d4735841d15a211847408a8f10f339cc20e802b0d7604541b882a7055238246ec825917ce3b54695800500a604cc83c8df50b523a0c16293168d17112473988d714462af45688421083a39ec735862d07f111264668e1f08921a2c8378725014215f40fa81371ce6345401f8ae315820b5c53e468b889223343458d150d7f04dc6cd468b9c3e39cc55e8c2515c63a0436786c71cf6303474144499c3e233408a815d06e2338422484170a6241bc3928f3b0a9e15442be81f11ce61a2c43c813301d234ac02882931c124c5c1c692c9052237144118e831aaa1f1c16280270d7e142243cce7319c2387c466811502ba34540128c251d0230dc43c829b055530de3429611186d309623286cd15c5112667084491a2a387c46b8e7323ea39ac20e8ad70d9e1b1c3668e7b1d063a04606c607294111265cc8448980f04545c3815c94472334b288abd15a2288c03d8a7c807f2ddc2318e81007e39aa5f3c50927064b225cccce11c3e05740918025170f0dc4149828b9c1202d41458f2701b12dde2328e72889311243454a7b935a286c03b8a7a96a70a4c0ae4abd91ae2af47394b319d062c161608d2a959b02cc08b80d8851b3cdc24092c905160a3469580050b62191411b8ef51d052b263028057046d10962908424957b11942318abc956331bc6704a3f9e0e37d23e0c03928a9111e6038c0d097230920aec15d088e1f0457e48dda85a0434356849f1003153428585a28f831f0435486ab11ba235c5658a3f0dc61b843188ae515de2bdc4008ad891bb1aa4b288ae515de26fc254c4a91ce51f0646e87c0947f283c4abc36f1c91111e6cd844703ea233670f89bf1ce61a6e093812102522dda223c4470d3520861278243049a39ec6258dd8888f0574223927b0b4e153c28685a2888f2cc455a415d82ba111c5658a272be62ae23e0c3ad17463992223c4470f172c2c9b88ab882bb1e2c0ae8afd0b02357c581882103a22b2c3e089be904326c46e98aae8f17111c0ae93550d372ad49b88b00888f39fc0aec44702ba3e6c5a9444782ba111c57e44ed8dfe3a12223d65109da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x105c131804f010502267408e1f1ce61b340448a970dc21b940198ce11c3e17b49c3832b2486090405080951c123ea41648d2a8113387c6708e7302523a043668033004e03b415189bd1c121b8437280891a5645fc7d48481049a20a43558df505c6270c162828a811300cc6708e1f058e37d412689ad04f20b2404440a19c3e0ec41e38b5e812b031432982a1057e53241d88b5e8113387c1d883c7136500ce6708e1f004e11646ec802904b200cc0448d15024603843e887cd0fa639cc40887b7090220bc8e485ad0b5e0254741887905820aec69593591be902560918de48113387c6ec825908b211cc73990a11cd500ce70f8e811bb2338401482591416203c415891e804f025401380331c3e02c42f9803d011239ec739869b0d9e038c063822f014226dc4de84a50dc61ab44dc40c78162041c04a802701c6105c4668e6b23b2137468a8e1f011239ec73986cf0d3600f42f982a51c1202d448e824104ca3eac72482ff291a0c6c6aa8e39005a050c0638f4102e5038e0838d151ce6022473d80b1012a3c940718e6b08362b42083c0890162025401382a906e605bc05080f4811302c470f8095004e358c9c0894b1c120aa47358d151ce6233420b84cb011102c670f8095004e376473980b11a2a00bc0838e6b1296590c73d84170d9e24cc12d87711026205474187d311363d7457a8466820f3764017869b012a118c07087d11022103a058ce1f1ce61a6c6ec8095004e00cc61380391a5602c473d85d90d9e096c0b7841703ae03d407b80a1020e0ff20ebc2a71c1202e4170882d105222ec2408e130c4505be70f8e731cf61b3c04a80270066590c735841b15a22b5c93f8ad2816302547398dd91c3e009c01986bf06f603d204acce11c3e02540588d151ce60a4473d82670d9e075c20b8123068a05ba148ce731c3e009c1488f751d061b1c6708095016234540eb8341152e55b4735429199c202540588d151ce6075c70f8123004a009c2f9820b054a031c1a08e090f9a39ac05a848107b247649af8e830dae181c6d9873f1d6d075e7928e6b08c6107456840d99dee3552063c2a501b202d470440b1812a387c67080270cd60aa402192cf06e638244bb91771a5602c473980c708762a6c8ec840d03ae191c32486e320c6514a0ebc5f3041649ac34640c79eea09bc7418df50d8e1914243884e812b387c6708027191632346ec8259012a045406384171ce6075c68a868b068a39ac40983d90be224cc88d93111cf6178c17f84311d0a3bdc6aa8a01061a08443778e49228a1c5c96f84eb0ba60be4af681d31e5d075e6708095018e105c6ec8e1f03ae39ec12c8029052227f20ebce1f004e075c01943fd94fa129453f41d7882e04546ec82590052322c6468a070c96075c73583d90522472410985e305fe3a1477b8d5514020c3410886ef1c92434c3148eb724110a4640987c915a9075e08a8a22818f02546708e730162345408a8e1f1bb2096401980c715a20d1425e816f905e0b82063c033096e2b92058ce7319c20a4456c409599c2387c6ec82590066025468a8123136e26b405884171ce60d1425e8813137a24cc3188e7a816300cc4db89b5096e39ca04acdd91c3e33840138033012a39cc34d89b7094a12f44dc89bd0816281c0eb40959c3e3384739869b052226d2013c0271a2a3a040198e1f1ce6119461286e10dca02544a58e6b0bba1f3c25586ad15b902560138d151d02387c739846515220ad461286e50bda1b8404a811519c204ec01282c701c237d43e8824d10ba29f44a3821f0c620ff473540959c3e009c68a8e811ce61a6c23289b6804f009c35f8027184e00e470f8e81006603cc0638e730d361b344db89bd094a45b44dc40279c3e3a0467088270cd6010c70480b11ce61b340138e7b04ce3ea404a40279d02387c0198ce1104e19ac7048043016239cc3668115040e17b44308241049a098caf78df51c920bfc194831b291a3a143b48e391aaa050c01387d91a5601448bf80b91046120441987e70f6a20a4104816f125238ac17147d9858e1f62430ce811c3e3384413866b1c12010c0588e730d9a04547d48d2b0fb20b1c6fa80530f960b8420b882d10521f1c2408081000631b23ecce811c3e39cc36680330dc22b8c252810d15d902c601980f301620304695811d00a245fc4db88250fb2040c2528e72904f338470f8e811bb200a412c897f102621843e48acd1c3e209c20b8ad58a120252566cce11d02387c6ec825912fe204c43080f5055a031407980451cd6251c7394ac7858e34aa55ec6cf01992a562ec85ff15ea22dc45c8f37101e08dc0008e9c95274d7c0018e9c86f70a9c704894b1cd60dec74186d7152609044be4a93807e105c4a58e6b006e12f454a437b8d8e2a4c20b8a9504860dea54ad2d7006e203c25f9362952700e44c48241048602a402e8df493134b5c4068f3709023c547b78df51a5609d49f348bd99c239ac488802b0bae142445e935c8c97179c7398a070d12473c3258e8324021b1c4c44a2384b23b540288094940f105c12c80290d761b5c3188e83161e0a9c704907905c200149a049fb87d2366a4c9c461006d00fe01f84bf18111f2e79282911cd600ac3e5894693132d8c2528b66927317fc311889b1039213e9b3884f0d31247e73986cd26b5209e70f8e811ce60a444a385091cd6) (ReplayFast.packedGroup 6 0xbfc193831b0bda33d46aa8e391d0a050c2ed901d1ce6375c31c8e6b086a118426f84f503320faa1f3cf2d07cd10ae060805927ce309c0a48112881f01c459541b3836628f21ffcbf500e22bea1fec1ff1b350fa6000807116bd02862e683dd176e0282123c9c500ee28b2122c245198a37a2122c245048e36ec6e642459976091466942bf857e206a1d8c40b1c790cae136826b06550bf679290ed1e45031e17e80c6870719cc6c8437b85ea1bd21a2c5ed1e650d064fb89dd0e3e268a195d38f078d0bf609481231a210b8630385ed0c710a86307851a8113022466e812119490a461c186f305f90a2e3058286845f00f49c641d78e32142c76640e1a0222a1a06fc043009611fa06dc0df00060382030c11300c23cfa052c05b2c8a02940d383ce818f326c0938cdc80c3018408940a99e5a4d9a050c3db10850226094811d1a51020e15b83c6806f105c3e38dd11ce500d62fe8ce108b211cc7398e6b12221b0c2eb8e050d3d00ce63a8ce0804f014408f81028003387c73980891cf61b3c01b8083006a00cc01384590002345409380a11c1202d406f87d3105e0b84120824f1bea01749bd40a18be600f415282c1045e34ac1368a3e8003387c367845908e60dcc735824104da175c20d8df50bfe188c45b88b91e6e216c11b800107a5022601b80831ce600d40198e1f270209ec1548f571a2a105c21988811cd500de6ec8e1f006e39ec12d8e73006a009c22c8088806f376470f8027006600d404180a91bea090c73984590142382401b8d15005e049c07087d10f9a20442408e9d0b5e38fa01bce1f015237d412186d70c0e11642398e6b006e105ca5040a98dae181c2f38647041a09d47ab82c7018d02860418e73006a00cc70f802708b2028468a802f024e03843e888110f6e0b0469582bb1bea090c4b940a1841e1b5c30385e70c8e322c646847108ea3dcc153837d05823fe40508edd04fa3d5a041ce731c3e3a0c36380350066009c22c808301b639ec0eb8e090c8a02a423983731cd60904136841b0bae24e46fa41d79d06020c06d86e3006a39cc70f86c7054a2a5a06dce73006a00cc70f802708b2358c9c08e09055202a63228d151c7e049c05a82911049020e73980351c3e009c22c8dd9010639ec12d8089851634542398d031cd5020e6ec8e731c3e3a0c36380891a5604840418d711be902267398e1f1d061b1c01a8033004e11640418df5048602a468a8473011239ac7048037082e2622054c02f024e23240704089854e2c3c15e827d014100d670f802708b23a0401a8e7b0d96175473980891a2a049c06d8e83015237d412785ff1e0e075a09ac1351b35036e2ea86bd01b6231c00182918fa6037a044ce731d0200d473d85d51c3e1b2c0138459011202a46fa824f0bfe05bc0eb40e385823822054c0e31d0102564c18d2a81133a04741863f0caa00d43728e731c3e39ec3658033012a00f4105802708b2022435e80c10262016446087bd0046226441880a91bea093c34c86a3095e0b82054c059007a322c646826d0152515429a818d2931039e08c8f06806b0254019802704f600d407386071bae11ea073c035012a00cc13d80270dc211ec219863a806b00cc04a938104f617b47408e1f004e116407682a31c12190c63a8df51ce61b34073824b1c9233d4a468d351d0a405c6aa8ecd0bb60ffc3328e6b118a217401a40e79d02387c0198095052239cc3669381041600f413d802701da31d46fa80e72396116448a89ad150605bc35686ab1a56366c53f805927ce515416483e90966008c8a08d091cca0f1c5ce42919c3e0254019938104f6009c0768c751bea3a0474186c10dc22a0c044824b00b227ec724428b824e00bc47a893283af34ac1608e0902e7190c938881c812b3a0470f8e730d9a009c6ec85df08b202546fa8243020e3a0c0b78d2b05823824321866511822314240881118da000c505416f8d9a048477382e11e72218a083c2430bbe406c46088c51e6e20449ab8001141502567408e1f1ce61b346ec85df004e116404a80e3858e0aec6958e090c863c648bf40959d02387c73986cd0dc2022415c82ad152d02267418e73004e34acabd848715d9020e63a8032809f0afc7324033809e00cc6708e1f004e116473981290106345401280e10fa21f343db87c70902022404a8e7b04ce10846e889090e4902560138033009e387c67080831a2a009422c8e73025203843e887b70f9a120404480951c1238fc2d880e31bea014c126823681c71b5c30386470be6082c163826f1eae031e76e80b1858a3fe204ac04f004e00cc70f8ce10106345401284591ce604a407087d10f6e1f3424080890dae1f5c15282c11ace34ac09d82bb0ea201440598df507aa09344eb89090956040a044cd1519c2387c74193671bea10ac7418e1f19c239cc09482a5057234ac09d957b090e2752041cce11ce604a4013845908e60aa41b98e6b083a020c21d8a8e810700ac120826f1bea014c04087c30f8a3cdc42d83d30b5a08da027c03319c2387c01384591d02022468a8025024603843e887d50f6e1f1c3de847b0bf2012c0278d15004a009c22c812301c21f543de87cd0fa21edc24092211c1239cc3668863057637d412693591609013e7398e811c3e3a0c370901b26ce1af42ed8df51cf63a14306826f191e522c31b8e491aaa)) (q (ReplayFast.packedGroup 6 0x37642ef8e1f00fe0154741405d84e6017203fc2df105a20a440884811525015602a827100bb0b141e340558482338403e8ac6809f20b440892ac806f382400080711d0200940278e1f00fe0ac402a82c71a5645fc05e84811cf620a416f82e304ca099c08a8e4919c200dc6cd4055804a3a04704804f1c3e01fc15880550c86081c000807119123a0c05e8e7b0baa17f402e8b41125e198c16f882d105220ac45d88b311320a3444e86230e623afc0e590650a4a34ca02ece1f191a322c012826504ce392467080cd00ba06acb2340cd804a1afc11740bd804a013c02a80a58c1a38ca03fcf1d161e39ac03f8095a70e1ba473d85b704ce2ac202ace1f1c1200040388e81004a0154370407f8f663452027c0251bb2387c1568b0f0067096412d8032800b00940028241009e09bc1368ce100fa34ac1638e811cf6175470f8241000201c474185fd0c420b7a002ce09000201c474080251c3e001402ac2c71a5645fc240882905c604847394005809e00040388b5f0562010c70f8e091d02322474180551c9237043b48e850dc22fd45fe856f0ea6025408a80ed05c62f8c41688290f8e12049af917f0006001405f80bd1a56224409888a31ce6338481e84b700fd02560008071004a015472486e11c3e323464589f31b3608040ff81a9036e338430a811d00c634aa02ac00100e2387c01286e1165209941318033806639ea027c00100e20ab45af4037836a44ca012c0a5048200047408df500e200dc70f8095009e34540128e7b0d96066469580550866039a012ce811c3e345412080251a56015413c924e80ab3a0470f8d15000201c46ec95270582203c741882b0d820b7a012c205000201c4644824100aa02cc7a7882d105220443db87c72a4e4d645648dd90b66180c0e4827b04f2338472480251b720cec3d88197032a1ee43f0404f9c3e00040388df51d0209040278e7b0d96033469580f705c204c4160840f19c103de73d8df5048237641418281026200e41b38a95082e46aa066c00100e20662027ce1f1d02050c70f8241009e34ac19e8ce104fa493a04ace1f000201c474080a50482382432180951a2a02d471f8ec520ce12046ec81231052338416f827b037d02567048e1f000201c46fa8e81014a090404a8e7b0bfe17543658107033205cc67088351a55025604a82ad1bea387c01b800100e23a04052824104f609e467083c700fa0fac69582c91d05025670f800100e237d474080a50482033473d86cb020e066404a8ce0819b382470f8df51d0202940a18643000201c412082df009e20b4414882b1a5620443db8481113a260c060828f19c200144bf82371bb2218c021845901ed00de00080711bea3a040528241006e39ec2ff85d51c3e1b2c0668d151c3a049c73940e781ce34ac000807119c202a430b40cd806e39ec7408e1f0d9600040388df5014a090412583e70dca39cc1ff83fd05460b844c18115019a34aa1fece811c3e1b2c2ea85ff1c12190c0b984b712710f9e12580371cf63a0470f86cb000201c46fa80a504820a040cc8d2b02620ff2125c0371cf63a0470f86cb0baa37d4052824119c2014c99a41079d02387c365800100e20f9a03ece1f000201c47408e090c86092a01bc00100e202941208e1f020e34545af82b504f633840918037105a0b7201bc00100e2387c6fa8e81020e3454052824116be0ad413d8ce107d63a0c30380250246014c13c82b10f8e00dc03e8f050326366c8f48200820f387c74080a5020e050e3668e72820f00040388df5020e2fec13d8ce1048218c40298e1f000201c474082df105a20ac3db889d1ce608dc09481430f95041e7408df51c3e013c695800100e209046ec8b5f055a0cf46708c2708b20b0474181071ce50cf6000807107d6185a027c00100e2090421a8dd904f609e46708e491f52047470482e5105a1edc9b38e83067a013a21ac00100e2177c16f882d105620443db889d2392080c9ac8ce11cd6218c22c894a886709dc9274431826e3e8a215cf4526cd0d1644f8f4885c30314151929482df149467f414388b2218a09ac73d22ad02966fa8143014a39ec170816f1c3e093c68a8e810d9639cc0938f07139e04d4695416f9c3e39ec1278b0f02863a0436582e1068a2d042ea82a31ce638240b78643082e24e21a2ce1f049e3a04365800100e2376458782b5152a0b7c20b882d27ce1edc7388d2a85c3387c670824f00a63a043658774814b37d40a180a482df1b3459993e7096e05bc695424b823a4caa052ce811c3e00041258b0f191a322c038863b082e0b846708433086a39cc73586cd08c2264c5948b371bb211ec8cf80ed014a5592170c63b082e3a0470f800104962c3c03882e1068a103e74183eb8d8202a2170ce1f1d023764156802912fe20344098f370f924d9c2848b308497090c126824b1bb2338472485ed19ea52346aa8e850c7610cc21a8e6b09ea311a0a1c1430dc906667968e708287387c740800100e2050c0cc8ce10dc2181c6eb8e731cd611840b78d2b026a39cc3038dd71cd60b848e5803d161e0004a2a840f06c60f1c927842b05610b865878e811bb20ad44c9841727cd066658786bb00a602a47418e7302520b9c416882910221f1c240897f1bb20b8420b80370102345400182a318da38220a1ce1f1d020004121824d049620846ec8ce11c92) (q (ReplayFast.packedGroup 6 0x904013826f04e6392415c8dd91c3e000c670800100e2582c40f8029000a080c1098d591cd60c34742847301b1009e739801f0482387c0018ce1000201c46fa80271d062d7c0718053000201c400282dd010220b441485ad0b62204424092ad1c7e37641548d14803f387c0018ce1000201c40028d2b023a007c73d8e730d9e10845fa89f317ae04ec21d847315362f8c205940e809f17fc040401f9a56090470f800319c2000403880050bce007c741803704de00d43268e730d8e121c5f580552af61a2201bce1f1a563a0c670811d00a200040388df50c02020200fcce11a56090400f8df504de0aec01acdd91c3e047400080711c124cac16e85af009d007e30380050c8e179c70f8ce11a560474028824104ae00d4107801f0ba635447ba83431d7a3b7406386b8806b03dc70f401f800201c400282a7054a020416e8d151bb216b4ac4882c8007000c670800100e2001470f80350d7600dc00f825904ce376473d83730dae34547418e730066017469582b91c1219149ba8e3e80bb1aec03880510166121c08187d710520b8a00fc037006a000c00f8d2b058e2a74371401f806e00d435d8e1f19c200040388005023a02e4741805d05ca20b441488110f8e1f5c00f8e7b117a06dc1528f1c803f014400285e71ce6121c00f8103082e10740598e6b1a2a11cc8df40b9823a014435d800100e2001436b8e73020e39ea01bce1f19c200dc0948e72806f000c01b80350d7633840ae81bf1cf500de01a8e1f00063384695811d006e1b8c6958e1f023a065401bc241000a1b5c0a18e82806b387c0018ce1006e39ec13381ab006a0b1c74186c51691020e293916a806b06ac70f8ce1006e39ec1338003000201c40028d2b023a020c74186c5139e0b94416881100ba02e401a813a817306e400240839c3e04740288267000201c430982bb058a382405c81731c3e0004038800506e6020c68a8483032d06ae70f8ce1006e39ec00181ab058e3a0c3628e73025206fe70f8267000201c416182e5078e20b41358811036d06ae70f8ce1006e39ec133800100e234ac08e81ab1d0617f436282e5105a20a445d88991ce61084243876b26b906e649f81b793fa37620d5ce1f19c234ac08e8037032a000a0ccc0b3032f2e3c7a741959c3e39ec133800100e20cac0b9cdd9103e27f201bc003000a18342f382530006183470f8ce1006e39cc094817300c605760ae800282e7387c7418e730d8e00142f3860d1a56121c0a18b3b1da618da0aec27305860f1a0a1c273078e0adc02ece1f000201c49a98e08806f001402e8f78800737d467080031c3e00dc73d85ff049a014c00080711ce604a40404037849a000403880050dae00da001cdf519c200040388e1f049a000c01bce83004e39ca001cdf50006338470f824d00a6000403880371cf639cc09486cf020f1084173933b003d02067a58236806f387c1268053000201c40028f571ce6105c0948e03003f00146e880811a2a00a41b98dd88007000c1208ce11bea014c0008071000a387c7398129004e3a0c00f8e7b05061b3c210803705ce3454878882c804f04a4013401f800a181c32382c9003e0f1c1e586b906ce04340fc4003800201c46fa82411a56387c670811d1ce62af473d80271d0600147f38002804f1b1c2154003823a191c00f86070d7218cc241841705ba20b441487c70fae1424001802681ef000403883451c11039e2868cb68163184c10686b7016103365fd80711605031e35b8011041e0afa062cc0f183630ac2518c3c817b2fdc0388afc812b571c010401f87520f2c1e386b7002239fc2f3881b12fa13840038713003e06e2041c647041617cc7fc407f980a111a025c07f0096020a03fc07f19d9020e690811b1c3101fe68081211a2101f600992888097049c08c8d28806f4b3c93283728067031c6668d01024a3862012c67f177900160128005057600cc0128037000a09ac0418033004a00dc1378e7b1d063a0431f80050dba175470f86cb02ba0004038895912ba257c1378e7b1d0617f41368ce10482387c106811d117a0b942fc823b056e20b43c78e6511662ffc1cf86e71f822e7a01bc025000a0aec012800502ba001401282b71d02009400280331c3e3a0c360800100e200dc03f82a31a2a0464171882d106601f47358f35009639941e38dc1064e0c6c7428d551c720e74104407f9c3e000403882b91e3a34ac735807d1a2a0b8406293870dd2025473d85b9117a27fc795407d8bba1b0408c8e971e720b8a01bc2bb07d20a8c68a800100e23a0470f8e830d821b8415c8d2b02320b8c415889d014a39ec5bb86bc8067001401282bb006e00cc6ec8e811c3e00140128e830d82090470f800100e20adc16f83c7105a09c4408897f19c100de0028025057600040388e811c3e2d7c00280251d061b0401b8055856e0a4cb158e64806f3a0470f8e830d8200cc1208dd9000201c401286dd04ea33847b0897e806737647408e1f000a009415d8e830d8200cc58782b501a200dc5a080010ade387c58785df05763a0c31f86c100e2322416f8663052620b44158b1b102222740e58735256a3b8410d90650fea116caff403785761b82019cdd90066387a002ce81000a050c70f4005804a001401b824100aa09b41358ce1078e01f41618d2a80ab00dc12080051d0238240008071004a) (ReplayFast.packedGroup 6 0x1adc3a0834714c2140c52f40318c1e182c082824100423aac45387f1114a3bb47c788a31e22072428f84cd03ce45ac1c780870e923a8c23d81610d0e587c4b292a90336589c01880b30bc20cfc20c95eb0f861f143eb885b020618041e9447b9eb2244c51d822385263392043c10509c2506c7ac80211d562294776851f0ade16443d3899b14e61d0c23d8086820b00841119605169a0414539422380423aac4518f110392079c1c783c524ae16443108eab11463c440e4851f22d603ec0f3838f114a3e3c111955d1465088e0828071122634747ac84512a7e350c3c1937b05e21ff4289822927324c4a082c359255100f601e803b0671021e0438f590e86144c0828c350712088c7aa410580e20bbca8b95991a39021e1d2833328020ce417882ef04461d8408280870472235416982cb0c0e48da310c7a724ad0846108820b1869183e214802103921884010860f0c4607245bd87fb16f1188e307861b13ca00840e4860386c6180a310d5cb033d186e30781c900423e445254617a4c23f9230ac1ef079d10a630780210a3e4f4c5e64263885238a41318e528c1f492c010460ba5060082301cfe5071e37c2300d0bd1a6517fe0a995fe8bfb14bc1768c4f266d178e2098da680f301e44b345458ade15122efc4b711d1108eb12861b0845001626480048bbb12cc5f545dba5fe27e22ecc21121b9175e4d782b48bab43cc63445cf807a53c22e2c5910f4e000a12ec5b904ba1cac37883308b7f08442df820b0b9e1c4419845b98b863d0c54645b38a1a1c9c7b845b187860a1a14cc2991a7116be81e88a51f1e3d444588bc88b5b3c9461444818aa240da22fc70f06710b8e36c94b91971037678e8888816b15bc39a903d114a3ed43ad8f8f11462114293844702a60ffc37b8df9039601c42d6833305d20de405a80dd18da117c24082df10520b8c63d448d891a27922d6c5270ade072c39a8dbd2b6640f42238df90dee228c452815301a60ccc4228fb505d21d6c78b83788ae323dc2a7cf8f108e3ed41bb453584760aec48d45098e1e060419c450585b219c2173d0f313c90b7e2bd82de857f14bc15f40a9849a02a2124c249152903163ce82e680ff01fc062413182621f02224c4730891040607e8100816f14a405b44eb85fe31320f4c68f03d1137e64b8cfc89b717a4912425184820942267c3612805132e2be907a865701c4195447b8dee1c3423d448dacc22c72244c2270672010415543778e5e072c9bc8f851a460ddc17486f70cb60a245c444838f4e366a23fc7a7079511ee343802088eb3aac57b4419899a05844b2888f0832066a238cfd321e5116e290845a828f479c0869171028e104c055445b8e46133422d916088d301c455c4467a73a292a230d39d143d116e26681d10a4210142828895100a12240f64447abea536a21ad121157110ce35b849c885b072c39a85c5114510ae292893688432ed48e9440f873a425a1ffc56d1f290f5e1eb84cf05bd0ff675595b501b10fde266857310d90fd60bf834287e749240b843f182a605fc88e8fad00410fae93d80e70a9e4eea1f4c52d07e50f9e2bb899c870f33a4073437383920e747f240e78d560ea4528879b0d5649ec1d492631036153c0734219875208643558a5086ab1c3c1a2c52d07e10d0e2c183f4867b3ee45254165944e0d4c0b2433b9fae2c22164caf7144e2bbc56c84cd0ae2148c1f082c886570d54542430d8a2a14345cd42e7a4f6153c83742af83920aba172c8d700410b860e48a4485bf1cd40e5889085bb3baca6586e48593111420284a3111e21bc23442c58e5e1cec55d41b389ba01c40b081b28587101424642bf835a4b92146c07115c909d60388ad884e707445574271877a2bda130cb0900e23002129c3971745092e68c8e8f024e389a11bc0fd1f0d0836766850b2375029e0e4820c80bf237c982805b814e016c02f8efa845f14e43f5421b88061df2109d1211805083629190e502c23fea092c12513ed0826926890c840b162c9d38d83085a3d6a100c105010907fe4f180711361078e4f58071136906fe0e884da83732dfc1a88b2a836f2c2c1d08ab883571a4c882419980f6324a0cbccab1b0209846b041959afa33e40918cae82db03f40b6417387ee078c011416595522c2451381651899057639c8a2882870e1c8e04125a24227e208ec161263e4132083c071144d03de9b88a1e81c70f7c4388fb51f3103665d393051771031e11c95488173474c5e640b180e22c22040c10d00510176ad58aa880ab01c47dd8b0880a71c8c8d18fc680a31efc3b2404f824a33aa01bc3bd120500a6014849e806b27d45ec84bb17c900a624e850b0a9a1692013c02700ea01e452e4027940601ec4d3401f965601e45ec4005897a27b2000c003004e007c70f800319c200040388005005237d41638e83006a39ec13386c5165100d6002801f00522a746fa402980060004038801f19c2387c12689c9164e2ca40028e73096204345924005803e387c0018ce1000201c40028d2b00a200a401b8e7b04ce2ca43628e830c8e0aec30980350be60dcc0588d150d72120c0cc40378052007c7bc80048053338469580511c3e00040388df5049a00a40278e7a8053338470f8df5049a007c002897d006d007e001801f004f0454380401f803e39cc70f8e7b0d9e000c066401f803e)))) (q (q (ReplayFast.packedGroup 6 0x1e4b4180310b0642bc37b88ed02a904ee09d8215179504ee01680790276066e018895502ab039c0ad413b8b2204540fc90fb1b361e6c09d407980f22f2c0168079006205540bf930502cf31942158c2080f300b4018858302aa14bc1fa8363215e05fc27896830dee1c1c982940707be059c0ad8031260a2f1c5d383fd0992149445188a71e2221dc434916b235248a403c80fb17620e3c5db8b1d089a0b4c16884a10a2a14d20b3c19b22aa3784477900502e1055601681150b2207e40aa8a4b207a435c453838f0fe20566a0d848c82ab05542c8802d022a07e41d4931482ab1644016811503f2120a080d1211499036629683ed2ba500b606c821901b21164018856f039200b40aa89e5178e254c4a7895103de31fc5d385250b2a130c4528af310e63e3c1c788db17624f0c5bc911d03be059c0ac810082ab00c40aa8a17132a319463f8e6118410556018852f0b060c140cd852502aa0f4e7dc8b8082ab3fa4857402d81b205544f28a4b11b62ec40e4894f12a600b20b5d393214500b6293916b207a22947c784590ade447401681de82ab03640b583d302aa29c47a88b9282ab00c418281550ade16541ce842c82ab055450143d3839229b42d78b9082d703640b58215873a378a0b5c16b215a269a0b5c1c900620c1448c816a840f0e7434a416b8e6a0554103873508b2055429295c9088e228c4528153108a3e3c7da8a2f0665055622c8a5d12e225bc46d85271bf23044223916b005b00b40aa810081b300c406c852f02d628646348999179a31fc6118525033756cc471844681b303646348bcd027742b453940d9833600c426e90fb13ca292c293903d22d6229407d8f8f0276546406c413bab862ec42b78b5d01da5a1409d83df0a7d081e37b852507fd066e018856f02d631a46338bcd060a3204611416ba1f6056c5e5412d842a40f2081c743258d00c606982070f4200c408a80210a3e164405c8e7f025a36b492b81f9036a06bc081816b0335040e9068d45024632a205cc0210a3e15bc018859911463c4410380d3022a164473f8103201a02e2081c7a124ae040c6d642078042147c018856f0b32072445180d31cfe081c1e9842902d622d495586f708121d0c73f885f083110a601080d3040e39fc28f819a87a74f2c5ca833fa1f62de2103c0d3025a5814010851f0ade081c8068c66840f04b41d280210a3e00c42b78599067e034c3a19605022a08441b1841906260a4c96394cf078e081c0ce87630cfe122479e80c32b320aac190900d18662d3406b83d2883340345ba4207874a081a204d19118650f4e16c8cf2840f57a434193a8825b034c73f842881a700849e580d3025a081c3a480210ade00c40e483a507a61adc901872716aa0fc6149888a87a7147c2cc8749074a228c78883d30526222c393957517090f4e91a8b50840f008428f819b025b034c103812d07a6008428f916b01f605ec5b94207825a008428f93d318d104b6069812d24be04b41e9836301a6008428f856f074a495c22b900d22d603ec5ba829306260b4417882e2825b0f4c06980210a3e04b4103916b01f605ec5b84207806200840e4851f0ade16644518f11040e45ac91a80fb07ae05ee1d3952301421acc3a4858f1a120d8ca7583c7258e4f1c14980b30aba0b2c168817b035a06c419087830ec248fc71b43d796ca205c5b440b38d660e9ca9194eb078e0a4c05943738b221882103c4c90a3e15bc2cc88a510e2035c33091ff040d0a3e2f382ac840f147c2b78599114a3ed406b866108de4634955412d81a60f4c1d2859106c61e9c1e340d585b204b2069c0d306e62de2069c0d306e62f2a069c3d306c6008401880d501a650540adc43517990356010803107a60d8c0698bc706c6008401881c901aa132428f856f0b32229406981c910e2228c788916b246a03ec5d886b7093a110c2269069175903562c887a70c2d034e28f856f0b3222947c781c901aa3ed44518877108a3c4426695db088e1cd41eb8dbd24464ad437b86fb0df2054c0ad873301a60ccc1748379040e0a3c41188250f6a22cc225840922750dce1b9802087a7008428f80311d560cfc30d8a410ade008428f80311d56228c788833f03920f4c1f8836108320e9c359923512da1adc53044198a3e08421f8c0310b22045408243d38042147c0188eab14760cfe45387f1114a3e3c4518f11039205848b791272c3d04160fc93c6806300849e5803113be00849e58105004200c4307851f067e497c5ca433f8ee6066a082c02127960412108d00d14e504160108eab114a3e3c88e810502a608b401881ef17222c4c5aa876f1702187c848419ba7a62e52082c021247a00840188c1282070d8c0fc40318042183c018810324be147c9e98a18820700c4307925f0042072430180211d5622947c7860b2aba29ca050c5bd014102ce1788aa3043a08a45db896c806300840e4860f0062182c0598d0906c6147c50c89052b961d24b02916b01f6040c3c38761031e47949f641038c1e182c0188a1900423aac0e486b30a3e572c2b780b306c622947768211078e0fc44ec8d43052625b41788b57176d02ce75588a51f1e55744d340878222178a018c60f14c6183c305802100620d3475588a310763c440e4851f03ce45ac954838f01f6243c53989130d6628ec6a1953f08a20ba417882350d22) (ReplayFast.packedGroup 6 0x9940b9429f86461bbc4324173874e1d2496381d305260e149ec92030d5e548c0ea80a125a64c5c359858f09ee4c6c445852d0b763c3478290e7047205ca14ec0790b22041403c8155012e00c41d395230e920a4c96380a1262e0e140e98ddd025a099644388cb008e2682096c4f71e6a04b2127cf55270a070684492c482ab0dcc03c40978266025c03c925f049d04ce04b8133006201e405ac36302fe501c29783a524ae0a4c18994cf14c60bc485784f105c64ea419182d10cf644e41554097826600c403c81c504ca1acc3a483a706c605fca038d090a5e02d404b82ed23be14640c792030d6e004446a91d50ec215448c983ba812f1d2404b808b0ec216f41ed85cd07ba00445db8498816b1acc1b1817f280e14bc0aa80b50e0e1c3c3fe851903824dfc6378e6e84cb0714127d12116e902d619c80b50665071609980790062164403141558c76398c2db815480c70d8c0bf94070a5e13541d28313078e533c53182f1215e4eec44687a727520c8c0e286b3199e342c7d18062847f0e941498313299e0c7c18e831b202a13dc15682ab0a5a1122099c133002e01e492f816ba24229ca099c23f02d6005c03c81c90062164481d8083071e03eca918293062604cc16882f103f20b8c97e416b82d608fe00b807924be15bc10cc527083105ae00b80790b2203d61d2845724ae4f1c5f98293062607e4a1682f100220b8c22840178b22005c0fc8079006215bc10c834d047e05ac2c8803100f2005c0fc8219047e28ec2c8803100f2005c0fc8219047e0d341d2941b0ade020c0ac80fb01ea18ec33883831b2503d62c881f90062544c07a869d13b108fe1d28bf305260c4ca67831f063a0c6c27b847f202a0aac15680450e92141c112c473018508662c8801703f208569e3807883370d646c5401780f20e9400b41919b5235d41278d7e82df548cb0141559cc63ddc1a24017802e0d3403c80310ade04cc0aa816b80da28ec0acc527226a3efa0aac591002e0d840ac863b02aa000c33883c3195a364c1338a3282ab16440e4856f1f7e020c45280fb1f1e05548054159806201e400b81330b8a28eca9180a10e92163c0188133069a020c81880fb02a6056409c83c306aa233a0acd3051d4614b40c883170ec2423418f83e882670c4ca67831f063a0c6c096c4f7202a4b1498985f10a5a552a031c2ab056a0a6c342401780f200c42c883a508ae495c1e287a7002e018c06ec707279d018e22b80a10d660e94031829d053e174c387822502d65002031c0a10e923a8c35984d5262e333c96988d500c60b3413f8225176d018e11c826f2146008c19c8ff31d79005e2c887a7014204cc3a48063053e005c84680dd240653bc5db870f06660cc40a98f1d02de0cb206ec50d20ee1c3c09640a18022043405040178b221e9c0998063002e0bc414f86b30ba61c3c0ac80dc82df1474a8f415985e21acc14f85d30e1e0c8471980b506860d1428692030d6e303c5ac4017853e1acc15d823f2b5e005c28690770e1e02d406ec33902a62c3c8928a3a80c716443d387491d461acc26a9317070a0e2c66782f10ac2037403182cb059a04240868bb70a123062031c5910f4e163c26a8069047e018c03382d10f061abc5db8e371eb61c3c28e863b0672054c273920d0bf6034444b41338d660564228896d0efe04ccacc4159a9d60bc414994f30d661adc3578bb70022199c3af870f0452456c06881372626054caff8c37181d04b6b048330816b0c84b1e4079805a02d403c8214805b02d40e58079005a30c41ce91d302de200c6108f8f121a2dcc3b78a16816b2f2c03cc12d016a01e40168fb903922e0ca24839d16aa277c0b7876f07a504b605a80791f7242b452040e3994229ca05ac19b005a00c405a852f175a11745e340b580f207245bc812d149501e60e4802d006201e405a90f902b2038c10c944907d6286210cd0f9006225ec0738c3281c70d8c018817f0a5e07bc82e8dd527863c941c792f50dee038a0acc591039200c40ac82192332512450a421994120fcc617415986c605fc0f7905d045a362c31d90111b2609946bd40b5806201e405a83eb02b502d603c836302b602d40e4856f178e12f433095c115e6228c45280fb1e2221c40f3838f1be2279406b923508da2ec42218432816b00b45d64079805a00c405a8079070e42b452f919914d901e60cd8a4b236222940168bad114e1fc44518f11016a435c8b780fb071e164403c81f902b101e65ae8bc710e200b4018856f00f22c741b08bc712aa254410c8bb10d6e0b441698297052a04ec11d90a4843308749c984bd088a57ec87780d1052e0a54a3190a308be1a1203cc661097a3ed42b788e1224a2e9c2968078816b056c48c815b21f200b410c9199016a29ca10cd0f9186505561e180028277087411c90a30671038e8aa961911c901e63ab86f702a6038c27a402d82aa01e40ec927b00f205540ec813b005a00c42c18bc7099205c44528af31f1e03f41d4911d2bfa054c35b85b30f21059e28a879082ab059c09d815482cf04ec0ad4155979e00b42b793d324da36ac29284b30d222ea4ab88bb2827701e409d8a4702a904ee018813b005a059c98281532509055609d90fb18d104ee03c8031005a0c142b783d3249240fa03cc15517960554018813b00f25a0c87d803101ce31a20aac13b0062)) (q (ReplayFast.packedGroup 6 0x8431d8258830703a40c189ca82631d0c42f85851ec613cc7658449021701242d6403f807e030408585810f4604c4814410b874a0304085803f2c0a01ac1a68d43047e0ba454280310fd22d1a085c03f021604c618f831282170e9401f823f007e0d8c0fc83cb01821d0c00e885f00d6008476b82931a86442c812831b055610047d1825926fa25f4a14404384860dcc559854a807f03043a1960500d60e9476b82931a8609ac1b6801d0aa2074c4458bc310be12049aa85c30b9217344b483c312da1a4435c810b059604443b083f500860aac79a85cf09be10ec0c88255024e00fc5098dab1375010e0218fa310b1042e9bd95d514ca3eaa060c197074a115c5f98293262e0e1408583a505260e1422b819700d608441c182f106360aac15683e907e201ac1d2838305260e14177831b0556065c22b821105e20ab41f480c107e61a44035813104220fd65a68dab150904c61d28293070a4c5c5f98457032e04c4085c1f5210a0f7c69683f505de0c6c6d8845105560ab4a9f93850c8e184c08586b887eb065c1d28293262e07d403594df06d90f8ea25922c82630e94149838508ae065c035821107c60e0c17782f106360aac15683e9018204c41fa83f307e31e941f843f5858e502a1f9c29312da50a42e0864104790e0e1f1838287e3030433d867514ca25d40898c7724fd0fa616883e90cea32e21f4c2d10596184c323806926f61ae476d8a6487c70e94149931714d2065a108c3a505264c5c22b819700d61d243ce86b30bee423c8d2878d003a0db400887270d5e2edc33382110ebd0f7e1d3879d07950f760108187243d090e1b98cbf048633221b9ccd11566371a15dc3a313850a660ea801905310a7629184e4835f2c0c91789be832f065c14981af053a0e941c2834d06e6039411f831b00420aac06882ba86e7065c14981af053a0d8c072429d874a0e141748b0115fe0d341aa41af832e0dcc06981af047e0e0a0d7c23f074a0a4c1c2931700d60a7424882ad035e51841e585c30f4e1b644b643d3961a4e74514438786aa2c2a1c1c06b06d90dce1d28293070a0ba40cb834d06e61fa45864373874a2c2c149838505d20d561d192bd208d0d169ce8a2686672a249ce8a1a85932d1c54091211689065e1d38197234a1c9c394871b0a2a14343a4878d2a460d3414986b70d5e2edc44580110ebe08a41b1823f0cce034498980210cb652cc15d82c915c90aee0698d3f14d508060108715030e0ccc0188b09155242d4513419787860e9ca91874900d60aec0cb823f258e09ac050812d06da074c0be8200863b14946f084bd18150c2e58184bd15c9065e15d83c3074e548c3a4806b00420a4c35992c712da09ac050838503a61e0c185836d10fa36c418e831b0ebe54fc1568c6f080225f4698819706872d0c0188a8486170e9c359806b12da1adc3488749258e074c14983852a460284135879b078600741b1876f2106222c06385bb04025754a9f834301f60c2c5a143438f360f0c063806b0c7600841d3953f10b203eca46830b06672bf462f921d17190c2e010803124aa2bbc49e8ad885771e6c1d3806b057608fc132836c85771e6c1d3806b0d6625b434886b705762d0c176cc5b0a0a284215dc03104b726fc85b8aee803b007412d429d8a5e0aec14e425b8026002c00c816e84b334c40cbc19704b60964658421194ca4deca5b40c7a9c601fa035c0bb06c20d9c035852b0afa0c2c06387430421031e035830b01760d9c1b082ec80d701ac1b380c72c0a0b8a063c06b06ce031c171432d9f0e08d407d83a52a7d0c5ead28a7085c72c2c513939d15f9031e0358afd074e548c3a4806b06ce0d8405d834d144e149c14992c704d62c2449393171116071c0e9830f0ada536c2dd852d02b2228c40d8ad900da3c441e192a703ca26fc07d80c72a7d01ae1d2806a842309ac187406b85c601ac1b08211074e0392108c06b06c2084407242eda63a350a108c74907c61d24035826b0e920d9c003836101760d34187851d0a5629ac8558c5e80d70bb403583a7042101ae213806a842307241b38211000d01ae176806b06ce001c18b874904d70a4c9638c71070901ae0e4952305da15bc1b3800706c202ec18b8749061e142c287851d2b9222947c7832d04d609dc10f88cb09ee0f64149838b1eaa01ac07d916a865b077c06892c4862f0724108c2110a4e29c482f8a72842315bcae488a51f1e5654108430fa6363d3498c42ed874a0b8e05d85850e860d9c1b082e320523b2c42f82ed225a093a176c74305da232c02092c485db161476589cb25890b8e3a1870307e10b4ea73854885773cd4a45943709e200346ee908c853b14bc79a8f6309ea42340be830f1d3d0996297855705264c5c1c28225064a1bbc6ee9409177613c40e982ab08e61f7a112d3170a5e3d8c80a8f35009246f41558225055905ce06187de82ab01e41d2817300f2055404b80310b220f1c1e281f9039b0a4c0e6838504ca0c8c1274265a58a4c4c09b93ea849f4c5c10f95532b8a46f20b9c079074a01e40aa809700621644a9183c503f22fcc149942d070a00440b98bbb0dde484c334417385260e1498b9523025a46f4443814b049d04b614993170259055603c8097006216440aa83a7053a0f140fc83a72a461d2414992c701420e140ea81d327b24b4c90186af053e) (q (ReplayFast.packedGroup 6 0x6c99480728037010c037801b007e02fc05780e7023a02ec1b0858517f2039208ec03f003601bc02180bf015e039c3d086790ed21bdc0c9834d06da424c386802081cf039c1b08007178238ec5238c6081cf0d345a28b19023a008434a892d073e039c5a340af817e00fc0578078817f02fc0038361008601bc01f8ab90e72291c58540bf80362a12021c06f003600fc0a287a10cf21da402180af04160d8405f420b94620d8c58895ed1c7102be037803f069a00c42c28bf900e6001c1b381f914ce0e3c05740438036010a0a2c06f003600fc0218079028a02ec1b083671216039c07241458522010a037c20b000e0d840a2806f069a0c5494b80be862b2bf40a2831b007e2ae44df89371605082e0a2819300de006c01f834d04160db418a8b43006215bc29392a7206616640a988a30fe63c448e98b1686531cf48314315938e4e8c4e6420b828a006c01f89ad14ee2a045418527126d051601f834d00e60d9c0a241598f2e366a0a2c207149502fe07287972cae366a039c03f0036246458e406f803600fc105807900de0d845a1406f80f205641a68291000e057c4c3898b14222f0462f933d039615ec39a91232532445c3fa87f909f201cc0378845028a20dc16f83791d660c5405f86fd25410a4603c8b428417006c10583611509082e1a6803f003605641058ab9063602ec5848afd137e2c0c2b692a72b6623ac56c86f720262b92105c193135a29d453b8a8715022a0c39a85271d4a56cc47594a5114e1bdc53e80210fe2404c53d918082b3010c0ac807914d5056603c83671685010e51383671509006e10582910036010c0ac8329068601d41a683a3220a20f440280210fe2443ca984343807e0d8c6a542918036010c0ac8e7f04160d8c01f834d134e1e8c2c082910a5241bc50143298036056473f87a30b0200fc1a6832906862f348e988050fe241bc6ae8c228687006c0218e7f06c629ca194ce7f14310a464f4883918f209a60a9953100410566021801b069a0a440ac87a127621bdc386802121261c34018836314d50566148804306c6006c01f834d1cfe05641948255068601d413490f30a3a1e0447c85850e1a1fc48879014868743ec508432986c6292c87d8a6a82b3006c02182911cfe0d8c1a68a73143201d4630856f02b10a46021801b007e0a443d0867925024ec4194870523fa4b9a148c3631cfe0a4419bcb0b144e26fc134831b8a4e2bf2148cab513622adc50f85272cc240bcac5426b83962e541ae8a728087006c120804326aa0db2021c20b0036010c01f826b001e0a443d086790ed257b4177c2ef21f60392177cfef17290a4601f826b0f4219e43b48955178200c42c287091ab64074886426b84aa09ac5c689df17222e542b7893484d7069433882d925fe319a12acbcd178e27945e084c90ade49b2105c043035f00fc3c540439cfe006e105801b008606bc01f834d04aa0d8c50b8bcb04d631a4538839f220a20f440280210fe215f46ae906f184109ae01f81af0036082c50b8bcb0f4a0efc1e18c6905de3192134c26b21e509560d7804300360102105c919007e010c00d81228233089c005852b0afa0462091d1211799046613482d280831644072401b807e06bc3ce83a9079607cc00d8bcb142e29c40d7834d073a391c148401b808606bc3ce824107520f2c0f9836d00360104049c39d23a6385c4018f8f108e4ad42cb81230232089c66d8ded1a4d010600d8043035e1e7412083a9079607cc1b6839d23a6095440180211f1e211c891859702a6024a00dc03f035e1e7412083a9079607cc1b680410086279400d834d04160a4688c8020841701d40e485231a7e2f1ca83811b05b238b200dc79d07520f2c0f98a4a801f006c007820b041e51d4079867b05590956ae389a6832328ac2e38a1c818b287c38f8a9e80830ea435480c524f61aac2d380110e8a29443c7850d0e52039c33482291d9a1b7c15a82ad0bae136c020800d05220cda021c03f0f1606bc0c887a504aa1aa400883a9018a49ec35585a710321d1c3a28a510a1a1ca483b86691d9a08a436f82b500862994ac84191807e064455c831b07520c7e9b88b0a863726fc58182d926710bbe1cf82d91af90bb64cf82d9144909560d7824105da1e9412a42ed835e0644120825586da4e5c0108715155213b45844191807e2ae412a8191137d09560d7879d077e385c1cf8b0a835f06bc12a825884d7349447c4259807e0d345e0825918c1095612a8363035e09ac1764255835e076493d82ec835f00fc03c81af06c6090c1778255161a270451490f3230e598212ac03f00f206bc177836304860c6c2b68255073e1c8c82b8a26863701e44df42ef807e06bc1b18079018209ae1d4879b03f20f2a0aecb0d02ba2aaa12cc39f0d290956515852725a25982121ca1f13622aec2939661205e536a0d7c1af00f20d345848079047f4cfc1c341af84820db40d783c3036a000a0d7c079137e076493d8d7b03230b6458140c1961215b40d78a2680d71e8c0fa83ca807f0e94060803f0e8609aa01fc3a501823b5c88581d31a860a4c3a1801d2a4600fc035819106da0bc418d92c501d2065c1658211821a00446d84197847a24aa0c8c0c11dae442c24087a30786074c1498743003a548c42f803f009a01ac1b1876f111604c4a6585cd2106050499782a90686) (ReplayFast.packedGroup 6 0x162c51482ed0e5e0e8c9b8905f1f0e287c0e380fb074a0a4c96383c718fa0b44165874b0b42184cac98e3683c327044e182bb133e21049b8872f06b20d2419689b0812303040fc8133028e0e94149838505d207840998b0b0fd202441a88021016a2aa20f0c133000207820f4c06304c907863d383c7074a051a099c00115f203040fc80c1026607844e08abb15fe474c1ce81d11dfe3c447f28af111460084ada85370a5e2b6c573840b260a0fb40d6843883c30004a0a813300372bf44df8b0300362ae20a0c001282104ce1d386b312da1a4435b825b15f90256aee8094818f228c0b840c1818204cc0a08001079e1e7406341afa2422d320cdc38f146a0e5451b4141950a04ce0608001078a0e3c0738141035e515c099819b03c10516000814483c305146bd82d914d9050609980c1144e0004a2b89bf16060d640a041af80022be4060c0c1035e0b240008215035e0304099800114362a1c54485270ada11c49e38a76835f030409e81a580020f24a3240c18266039c06081a514d60d6405f41a580f20cdc12140c1947204cc0608001002e362a0ccc00107520f1200bc359063229c400b8a6a8183030457e40d5898e03520a3cafd16122ae49b78b0a8267000409983c50752031c0a34159963e4484590414782662a1209ecb5b00f20382099c0e7027a04cc0e4800128ae0f141c783a9028a079c40588ff028e17545e541478392417c63382d91af5051650b89e514320b9c0d2857b11ee153c4ef413381ce04ca0a0c2d91af104f6073813300f22f0462f8fb9171a4f0c1d4878482672c2455c8fb903a22aa482f93c307522c2a073c001278d031e5a69121169502ee6308c6902662e52048cb0b16123f3c57e407b8e923d541c5406f874e1d2400e40598a16145c0e14043a6e2278201fca1926e2279200dc4d123a5001e4f28bb119f62f32000c03f003601641b08007000201340218079148e0392021c04d0675000600d8059017646241b3800706c200fc1a6806f078601ec000965701ca1cfc17b82ef008501ee003834d00f60cea037c05901760d9c0038361007e0d34037800101220564072409180863d4497f82eb10121e5c5394043a52e292a000c0590176006c8c48afd00b202ec000801b23120d9c0218a2706360c2c572924924b101ae0b48bc08003006c07680010cf601aca7183c323d20ac2035c0010cf6006c076805904ee0ad2000c0590176006c076918900de1a0c15a827700d60f0c000406b80b202ec2c1806f0b0e006c07694750d06569c75d81af056a09dc13c954123120d9c0038361007e0d3403580c7012203949fc90fb0ece29ba048ca4b252e1d9c3f1406f807e01bc00d805901764624073407b80f202fa037cb0900b200fc55c8fb9000d01ae02c801b056a0ac413b925280b3006c037918900420d3402c8a85062a07d48c48d7b00f62ce403580910f4a4f8c51982dd1b222cd40b08bc5192501ae59c8b4b169219846ca88fb00d501ee0f491430c762d24035cd910d9e364a02cc01b00de462401081f5069a06641038145027a01643d2823e80b304f41a680592ce201aa02cc13d06c607d41a6814100b2096411f8161077e051c0f08c65184201ec38541e18a4605841a690a8828305840e581f50fde18f48a183bf0f3a15348c18147028231a41a18c42828305840e584cd0282319c1f38c44828f30c461981418e6a0e7c0f083271a9d04f61b181f5231204f43d2894527c6297c16e8a5d1cce051c530413d86c604f418a8a70827b0d8c53681f5231204f431d8a5d00b2187c52f866107c239d4a658e68827b07d43f791430f3a297c8cd8a7280b303b409e814100b202ac11386410572351a1a1c73b12d5051610383630332006c0378145062b16043d19652828b289c8c4802103ea05143d2894527c60f2c5728ad907522c2c3918425028e2bba0a2cb090e6a46240108523099a07d458181451616486420181bf0c762b6430f84e915de44f48b88ae522f63a4a0dfd189004207d431e91430a9a2b948c181bf15dd081e1b6801b00de462401085910ede02449aa8715040e051407242078c762aa45848b0315b21bfc30f8e788333006c0379189004207d401f834d040e0d8c55c8a4b02c20d0c5e38315179616044c0863d03310d0e0fa894527c606665d68199174d0c5601f834d03ea096464e8bcd02c215d42668315174e06642748bad176203b4a1e431583ea18f48a1854d175a460c5d881c9091509663ce823face20f2a103c01b00de4624010804306da00fc3b79355028a2f2c64e8b792b9a2e9a0a2c1f50f3a4bca037c06f028a0962037c145047e00fc037843d163901be11f803100360514037804d007e081c1a6836d0522474c40287f1062a29b429390230342054c03d87f3183d0c562b790fb14e642e4811924118450a462338bcc840f00fc1a6876f040e2f349b68ba6847f2bf40a2823f06c6289c9ce8b0a847f0514021803f069a082e99f8b0b036e1c8c81a41459cfe01ba08ec07901c901be01f806f01cf01e41a680bf840e2f02057c07918bd01be037804316122bf41b190ad144d01be1b6803f069a01bc039c23f161101be021806f007e2bf400d876f16124cfc56c856d0e6a07441ce837510960fac8028595160501be01f8afd004215a45848aa9267e1bfc0e8839d1099010e01f8ab88037))))) (q (q (q (ReplayFast.packedGroup 6 0x2c1a062c59102b200841ee80c520fe0642061c01b03e61a3c061416f81ca26fa061c01b0f3a16440ac801b0e2a01d400081f3078a0e3c3ce80110b22051c10f816f018607cc188416f81463bc48f181ba82b3039455440c382a6030a0a3c30920060dfa005c57d0a56056400582d28187008407281471615026e0c286948023006c03a80c30022016c3d294c880b701d410e8001013605bc295857d02321cdc1dd86090c1a016c13f416f80ea0874000816f275a335c145918b2732518a0b7c21d0b96461407095172b31026e03a821d0a62026c08c81592286450480983ed078221ea0acc57d0b16154c0b98548813701d4a64821d000205649d6809b074a0a4c6a18dc51545056600085cb074a350c67395988023006c008808f8f4a0512008c0e70186006c2c58075000200441d2814517e60a4c6a182990b42167cad1931d011e0564110821f02d603cc1588f31289634ea0b5cf2308ee0aa48f6415985160aaa047c58b011e0884147408f8c66170cad182f9029a524a00ac58b09aa4c947b590072926005497640118036030c000807502f6162c29883a508ae350c14c95a302d6023c0088221043e05bc0ac8023047610340a682a1285105be1ed83d9086d00466a1931d030e1c5414c829305020a1c1bf82ad055608ec7d18681002105ae6a1931d030e1c5414c82930c5218bc0b5837f055a0aac00883e301e5004633780ef0022485c4a481588023004435c8159047250a20b5c6291a86568c14c82930a62162c10f827b04de05bc9f494290596102c0b5416f8c5e18a46a195a305320a4c298858b043e09ec1379429059605ac90b94bb07b205620b5c6b900c21724991408f811e511a0acc29908823d54011838905e62cfa061c0010186006a045c08b1349051e3918b0b22ca23dc5548ad91dda1bfc81540ff8002030e0f993c6807b01d410e800106720cc401e918b02663712059c7350166584c89140b38e6a072c10e800128c60ab406882891dc24ad437b87f506622114a334091a12a197417486f70661006e07f80750002006c0488079043a15ec5e081cb0e6a02cc0a9865d22461bdc3fa87ff0662211447882e906f2588c3ad40b38e6a072c10e832f06720ba437b91551dc2239406888451fc651ba048c3a501fe02cc03a800109c2548c04887a6816703fc03a8001282206941d3874903f2548c03187872b324b1c05980c3035a1f949d691092929018e000941100c503fe00d8147023a051c00d80e501ce05640a3801b03f2003c1d280310a5e0dac2a2836b0062072482f899b186619ec07f85831846350c45084c5092203442ff41598126051e0ec927b028e006c0a08b8d1f722f020a3c1a503f20e9ca9181d900ea000414992c70d66222c0e985bb0b9a056410f80c10116063c11c8f05028e062477941598b9a0ab4155944b2386052e045923e828307642c78075000201e401881a502820e9c26a81f90a5e0a4c6a192c7262e222c24881d3277616ec393817d034605bcad7851b028e125c9f64147aa46163c2a881d3277605bca3c872720ee0a6c44540919a8653fca8a82f104761b6432a86688037052c57e81470036052c4df8bf316161cbc8c88f87114603ec8b68090829703dc00d413380ea08740008a8d2026512c50240e18672052c198401b803605143d38afd0e924b1c0e9806f00024f1c0fc83a51a86115c03a80e12b32018c0598e9b124e1f92070d3d92b5e1a4435b825a8183548c110821f12b502560bf8dd481271e9c0a2407580ea2d2c0708075018204cc0f98159012607840cd838f0f4a051404a41598f4a07845448723214e051453b4133818201d4070816b026603de3cd80f681c301d40708b4a812b48a40ac8f110129038603a81b1035e078407041b181c201d44d68a8303c22a2439783a31f0e4dc43a780fb14ee29fc5f98293074a0b2c034849a82d701d454240e181c201d40b54133859204cc0fc416b818207e40998b4281c301d44d68a83150213242b680e12b8249b44518a891e220a4c35983a50e920e2c4b681c70d6e48d453f41458002495a07bc0012825024e00081b080eb05ac0a280f703c206f4060807504620d640008e49224215ec0f983c10246024c135414581ee07840de807513d205120b5c0f703c203040f9816b00e907860008af8837b06f407b83a500020f1c3d28d4305d205ec1ac81e103d20b64633835518c907a60de83590d4907860de80f7074a00046a182e902f60d643f48a18837b03dc00080c100ea07cc0bd816b82d629c20d8c7a5078d05ee1d3879d078d03de06081f900ea03dc5f7813380f200c41d282931a8607a498b80b5044a0c9424840f7818201d400080f728261e6c09980791782316c1ce8ac282670004a09879b075203dc06081f900ea1acc4b686910f061adc0f4802101a604cc61f8b8d18b6317c25a8979037904ce3a492c70aba01bc2c78001026503de03a80f700f2284207bc00128261e6c1d4858f018207e403787490d664b1c4b6855d0f061adc07b8063026702cc0bd81b100c103de13280d314210246ae084b315dd01d60998091018207cc00081e116161c8c10387a524ae0f1c162838f0eee23e43f880f700ea0d64acd8cd90a4602b4010857d193d081e0998b0b040e2c2410a82e926e20c4c55c421586b20d52103c001018204cc04881f31616) (ReplayFast.packedGroup 6 0x1b602d806315fa01b4035c06b14d501b63d38065800e07bc0cc406380f20cea02dc7a703b20e9c02d82932c29016e02d8007000251940f787a7074e076400e952304024b1c14986b30aa2074c445830f25a616ec2968f050c6608e406085b080bf00040aa8a4280b71e9c003800128ca07bc1d381d9040204b446580e915bd0126af6904905ed010e2fa852b2cf100fe02189da8077443499040198a5e3cd483894371ec5001e02d80490032001c0008e7f00c62a2c2c087a3078e0e3c032803f00764dc48c88ab910de07243f5872d22ae356c3b68bad00be2f1a01dcbcd161607448e9816910062e547c7803b1866035c2aa961f04d100ee58587a30d0645043b4803b0e1a32d2032cd4b14e5017e32d805e80c7001c0a287a303f1017e06b84c123fd016e02480190b2207e2024c0071cfe01249aa805b028a2a2a02dc0071cfe016c024935500320f04630884126e20e8c6d5872317821a446a18cc72851016e024800726aa2bf2024c049000e017c0188001078e0e3c0e480631fba0e3c77f873f2b92016c33c800f244e1da202dc17100b637840a48c4080c7001c02481451cfe00fa02fc049028a001c73f878a80b705c429b8c2e809300641e080070f2e1e840248b030062019402f4049809200641e080070f2e1e84264805b006205c44518f1100c5019676387430a8d018e2b7926d23a62bcc07d8bcd1d8e1d0c1498d431116585416885c30b921bc409884f30d72068ca15405b8092001c3cb878b0206071c2648b0b045e49b2024c0070f4228540038797137e15bc50c9245201a36ac4f285250d221a5c5f98a032402283200cc00700921e8c00c4049809200040039081278e016c02fcc6726e22f1a02dc00700020f141c793c700b60124840878b04aa07240f393711e22031c630405b809200049e3803e809339fc0034041aaa60dfa01ecb4f1af500ee5e68c2323a63b0c8214033874a0a4c6a182e90b69006600083ce802b29c419e8a40801700041e64007802a002c0f080070461002e005803b0029002e0008075001600540f983cf043a00cc00c805e806703fc00ac049000e02bc00a8033002a002c00080f4806700040fc9464802b012400380af028a00cc003801518be002c02480b5006100560058d09009201d410e8007000251943d383c100de018ca91878701a6263c00a403b8016023c02d40158296008a005c03d00920054005800700022e4c020803b078e0e3c91488050fe229c40af8c830aaa30c48a08c208077164401d4041935205a44f3403d8092002c000859103e60f3c01dc79d01c900560248001001605ec020400b80160054003803c8017002c0a24033800e00ca008c0012521002e003803b0f36002c008800b00020412024c0071611002e01d879b000e002c01ec11d1611002e01d800b074a01d40078001078a14bc26a8bf30526350c2ab931709223a7c9dd960d034605f43788f550a3608e403282ca807700543d3403398be006e03c8b08802b001c584814118bd002e003800b16110046008807902ba2aea008c0e515fd002e0698c5e800f006c00388d70036004400a800700761bdc03a858b0a56000410e80190f4a046400580f10066054c3ce878b0cba048a01dc0750f4a0464000821d00324f0454681330b863c3439b403389aa0874000832f27be4c140a694930e6d006629581f30129001e03a801b0002001c1e3838f002a0f3c0f98021043a00440f0801902a600cc37b803b07a2024201dc573144e2ae414e88831e223ec2019c21d22c6122401d8d8e803308749ef88a90b960064006948f1fc1001e0108573002a01d40368153011202cc000801b0022005403a821d00421e7402f806d02a6022404880070dee34dc4418f110392432c5e640078002006c008801500ea08743ce805f006601b4044851325da16843d2858b066200f454691632b064eb42dd8049292652ec0e48007178d024608090750121022600d879d063e004455c406d8036004400a805f0b16000403a821d0f3a097401985a127de167c3d280210ae60cbc19c93df11524e64ac186f728a20a7c0a7948328c601b42b280d108860224770810102c2454a044c573099a06dc55c8735120e3ec2019c05f00ea087400085b90f4a0f140448513130a00cc8c58f0528d20adc24491628067000403a83c501121e948a180331d36133c15b946e8113087455185cb291d017e3d2807503e614cca7b9039006701d410e8001140a512ca1a8a8c802b006c2c8803302b2006c00a805f00020f3c0f9931d002239249a28e3880bf006c0008015079e004401981f3018900ce0f0801a802b004400d858b0b2201d4000879d0f4a030c062852b0afa1a3c1e0816f02b203940b980150016087c02f875d2b8a03cc3ef803280bf002c2be852b0b16132c7b5944b0dda123c019c2b10066012c160827b1cd900562c8815902de15f429584d50b16017c3ae888725da296c044918b002a484c376947d082a3c1200ac52b0afa1644072803302e64c749e0801508e60a1471a81851c321b2470d40898b2203940b7931d0afa13548099213264e1bb4a3e909d1df6044c35c82d102e6012c15182a71cda10bc0448dc31c1e0c04706405f8b2205bc98e857d0a56132c7b593a7260a372ca3e805f050a0c0c072818581120b1c0b9803308e639b20b9cab70b8e)) (q (ReplayFast.packedGroup 6 0x134010801528e215ec17f8001178202ec64e85711f85005e0108afd0017002c0038011009a00cc00d400b800e0044026803300f2002c00c800b000e0044026803300f200043cd83c7071e005c513400b800e0044026803300f215b40f7876f001601240ad8ad921e61c8c29288fd2476401425580412b862bba024c033000e07bc008800b009a01e45854033802a0004008802100be03d200ac03b002a00840728afc802b001c008804d009200cc03c800101a600540a293c7074a0732019c03300762ab40198049273a2872019c0070022013403180490066000400380112822013418b4033809200cc0008007002201340aa403380ca1cbc019406580020044a088b0a8093001c008804d0092017c0374049800e0044026805f00f2019458585c71571010656c85df15c90056020801500760392020c0150076001c008804d000201e452483170002001c008804d002a01e45248154802b00540108afc802b001c008804d004200ec020813d002a01ca020c0070022013401d8001074a29246a183d306660ba400a8386807703dc00840218022001c00081f528ad006651381b7002f03ac55c401586a22aa2008c0150076004401080191782010463090f3073e23f47c99228802b012403580110b0a1c34af4800122b605e40c085d90e86427c9e8800701ce0f0400e8d43002e0bc4a9f819704ae0052035c05f009200047ac8011000e040c0a283a50526350ca6781d503a60bc40ce87630912005c09f81972a7d012601d801100420064024806d00d62e32036c0490076004401080192c0a2e346308a6b108236ac1d1835306921a4411a83a52851012600c8011000e000430a879701ca00ee008802100322bf2010c007000207d43d183ce803300ec00c8011004200c42b780491d8e016c0369245052101b6018805b1d8e29cc9d18bcc80b71e5c194404980b60cfc024405b800e000430a83c7071e435c52040498f2e2e52010c06d0092008401d937108c1008601d8011000e00040f78ec7078a00841c78ab90ede2c0c2b4873b21ea2b62024c0191551010673f80108077004401d80310b0a1d0cb02800700020104386909f0bb257a48ad867f0cda06040bc8103074a0a4c5f98d43002e075416582f105a208f435c88d916d90106008803b0062161402f8743000e0f9408183a50526074cb0a8ecb03064b1412790892bed00ee01d805f068900ee00896051615006602d8041003200ec3b990fb052100ee17f805b006200640088089008201d400083c7071e1cfc2c282ff0b1e1cf42c3946d1b5e012433f809b2aae1d7452d803b004a35dc35883ee8113010400c801100b60bfc3cb807581c62f32020c00124ae039c008874300b600c400c82ff000e00041e083e502060a4c0e996150e86161417f8ecb0082060c0e088ca8033004402d80310b0a0bfc003800103de18541e2876f00ea0224047810b1ec61d8c15882b500320af46d2408f8a5e001c000872122b9022629780e90112457203ac00703de1614076868311a2569ca3a82b5003208b404e80748113054c068920d063a57fa02dc06d00b60d12036c5890021016e581805f0022001c00086150f2e07bc1e2805b0ede0e3c036822d013a524455c892715b21c8c39d88f30ad615a4572802101da234403ac1772a1101b617f8ab9150a0d44105405b800e004400086150f2e2c2a00bc10d1261004600880070002005c02d806d00ea02240fa9189078a0084118838f0392417cae38a72811301e40008bc118be318487e91c1074215ec3fa88e51006211c1bb4075802e001c000809303ea4f1a036c05b002e0044003800103de1dbc43a87a7231234b470380210b7e156c02f863b07f601b46328c6917962d2c6188c210e763f0c1f084b90a42187c47c886904c501b60e483fb20be30ccaa28c2280bf001c0008a4880b7005c008800700022c2402d81f5078a001c8c480210ae613341c78b0b0e5e2c0c8ee872311ee0e9455c81d1037e0fdc56c844308b61484577821b2435016e00387a710ea0b8a00bc01103c2016c000805f00f2317c5e0839d002e0874210401783c201e45a18065002e02fa02fc01103c2016c003800128ca0e9ca91874903de3a8c03680750446078462d8007000251940f7805f074e1d2475195231686005c1498d430d6611446d882cb05e21d0435b86af176e31bc6168c3f0452129c05b9313186e307203ac1e1000e0004a3281ef00be0e9c3a48ea32a46034c81e80dd114620ec0e2808301f60a4c6a186b308a254fc67282e90e821a4435b82351696005c6188c430a060d1a02fca6b038a29c202dc06500da2bf45138b090a4e536c45288710ada248c0088007215a2ae41d382931a861acc22882f10e821adc5db830b15ca2bbc11488ae802b087409d80e1052a3392008c0070002016c1e383cf03de004403a8aa9071e039486b805e8023001c000805b078e0e3c1e781f503de004417180151bc6317a00ac00700020f3c0f7815501c90046003800100b60f3c0fa81ef0022018c5e0801502d22bf203ac0012826016e02d85910f3a056402d879d0b2203940039189004200045858b0916061cbc37f8075030e059203ac007231200842b9876f1c0e2b645728661223e3522036c001132e26340aa892680b71e9c02d80070ba2028202dc05b00da2e34037c0791551) (q (ReplayFast.packedGroup 6 0x21640da8d4681232a140388b231aae272202cc00104be39041958b2a809b00041b7825f2222373c6868e4f1c223934499812726c900e600080630d52094c02382b9057a043408886ad0b220da401c86df04a20394542403981960164082804d007214c4ab883b08073041400083690c72104401c871901e5013602c81050dc200041b4862b0bd217ac9f38147007201340488533031a070c0c7859f1d91024600083691d52373c6f58cd51ca23934725824713250166000810b1ee61b6c93b80ff11ae0da41fc8639198215342d185331d5202b40d140398d521644082803905f609140728a74808f0ae415e810d02221ab435486bb032e018c08c86e10dbe1e7c3d2811d1876016424c854d0ab21584048825301360da4af78f352396011c9d394bb0e2a068c1958e7719c637dc74880a91c49026e08e80cb041e048c026809b0a1e06340fb85a4813702ac28693230dd61bc489485a5013605444a693e88157162c28d8efb0b4214c429991d901560dbc0d1819514b244441ac89a281231ab4354810d057a018c08c86e10dbe1e9408e8c3b294e09ec17e82531a1e397472d82531a7a336a02cc119023a30ec2c5820f0a16145c288840b092646b417e810f025a09e413d825301221a3c52c8059032a0d0401b409184a6144407d858b0b3e068c75491df012215943968d0f1cba396c2318f871865068e7268d0d19aa34f472541978be6065a0d0c49f100212720cec4a31d2904861d78956823f01c454240f980e20d6c51340db8bd246b2017c127005e1794231820301f2204c03887d301b5046e090811b1931045e08f8116809f33bc094804e80bf099c5f34005833a001402f419d833a27c42608c5a833b12fc25e89f2800b06840ce9571000a2f8a0cec19d0bba27ca0d0cc5b17c255c40ce419f80f256ba080c28d17c9004635d84bd09620044080419d833a2fa425a89f0833b132425889ee8203558c2588bde80ff040c0808c3700fd066e03889be83331114665865b0845045e8ba8cef022e34120cbc5ed0dbd025604a86e282d70004066400382d6000a0c8cd430005003e007800281bb0374001418f8bae000a0c4c9410005007600e8002830b12240014135826a000a064c0c90005060e60a8002830336dc001417da99a000a042c085000505ee4b68002818f031c0014179aa7e000a0bad599000505ce2a98002818b0314001416f892a000a0b2d46f000503060608002817f02fc00141638422000a012c025000505765d5800282b70674001415788d6000a05dc0bb000502e605c8002816f02dc001415587ca000a0a6c71d000502be0578002829743bc00140998132000a0a4d42900050516450800282834c4c001413fa58a000a09ed4f3000504eea8a80028127024c00141398aae000a099ced9000504c63378002825b087c0014123844e000a08ec2a3000503be077800282330a940014113852e000a087c21d0005042e33d8002820b0ad400141038d02000a080c67f000503fe33a800281ef08a400140f58556000a078c85f000503a63418002802f1cbc291835723222b141d980170fda03a2076c0ed000503a612681a081cf0e6485d40e3873622acadb40e182ea008a01dc03b021d037601d91c281a700ec2fe40c980761942042c03b0109031e01d8c52818b00ec22840c38076135a060c03b1a1502fe01d8b3c804b00ec01240bb8076156a05cc03b0e8102de01d87e4816b00eca0f40b38076206a057c03b0cd1028e01d94c6813300ec04c40a18076233a04ec03b0ec1026e01d95e6812f00eca0b409580764fc2049c03b2709024601d80c8811f00ec7aa40898076443203dc03b214501e601d907680eb00ec810406f80761102036c03b0e9901ae01d85d2804700ec0114065807601ea031c2930005017eac38bd513e1016e33c800280af0ab4001405386ae1fa2026c03b041e4a4a024cb7f008301c4554403d957243cc585403b807600044b1403b80e2249a000c001000500ce397939a80630ac4001402d875a094c6be40218566000a00dc8ab21a9006635a8718802f1cbc29184cd06ae2b140298fcd20be3e1c02b860502ae058c0e787bb26b1000e54c801b00060394010801b153201c4016801700e22d7c3ce8b7300321c541838db4805b000c5b74021953201c45af8e7f1532000c00d80e480072a640388b5f0062006c5aa81c929fa28ec001802d16e6417c5ba83eb0d662dc401089d90066130c25884bd16c22da4ab98b64806701c45af81ef006214bc0e4856f0b362bcc45280fb1f1e07740ef815301a208b409c8b0f045631bc6a3402183921324a248af301f603f41eb4003953201c45af80030d2a0e3c1d1819f16e9000e54c807116be00842928b6100362d54a7e8a3b0ade16441a88b0f014600cc5ba83a31b5649b4001803d0f421b1c5b8403380e22d7c3cb8002804307242b7807116be1064ae4928d033d006e54c807116be006c5b780b90ade0084763805b043228ea010c07116be025c5b9401b953201c45af801b003200845ae8d9b0f3a4dc45ba402180e200641ea807116be44841ef8b7480372a6403883d52242005c5ba4019abc62d7a00bcb5f0f3a235a00ac071124500460388adc801711a45d04007896a12bc5eb4001800e004402680210016000401d8c630066250a000c017001600cc01d80070022) (ReplayFast.packedGroup 6 0x1c40018ae7002e12a457840178012158a009c3e1033900360048071075e248449289bf2ca2235c5138271001a2b6485f801704c1003603880030012594446b8271001a2374577400d80e22b941f0841709460b7474a4009801a000c01d8043007a58e400a8009002648443b983af07320eb41958e40802705fc022857d0a6614f4a3d8dc9065d0036038879f002a002416290268013009c01785770e5e00ec021803d0d1e58e437b857d09aa14cc001858b001241c49808fc711ee3ed43aa80130cb606a40108181001a033c1c040138afa14cc838953b0aee58e437b8c1709aa000c2c58c4f01b6004c36c8172801300ec021803d0b16000c3b985330afa01146848009005e1a3c0bf888d09aa4574047802300961034312843f034e011a025c06f08aa01aa023c03b007a010c1cc80270aee1cbc0bf93a72c721bdc0228773000608144a5871b2b264594009c8f71f6a1d5432d86de801305fc004801322ba3d94046930728f100f63cf83af04c200ec29980270ee601c41d7872f15ee011c542804b0016074402a804f0b4a1534a168aef293e23dc01e404f80e2013a02ac07103e2013e7f882d5137d012e01d80431a1201c4542839b1246477447f8857009607c40b18084809701c486c89be808f01c401d89230e5e010c3cf8003008e342408780bb0f0e26fc0c78f870db203ec07e8aa715dd011e1d787790015010e017807100b900ee0388a271f7600be3cf80b0804f01c45728003809600ec0c980030afe010c4fa89bf0f4a327c01788d72b8e029c1c780271cbe2742021c04b0afe42145658043008e33c2025c04700e22c2c01d804300a900ee025803b00e2000c0278e07137d013e02581070075012e00180470afe010c4a284e31356267c89089a8807700ec0218a55008e295c8908a208077000c02380431c0e04944d940038096509408a804f001a000a007c27517b1000e085800f00ae15fc226815d01de000c26a810b1d9217e4299858b237647ac3568517007605bc0bb91ad04f609e48ef404f841a1e9435681f727ad012e0238043009601c40008cf08097000402680fd0096011c027953d101623fc7e38b0a809f013407e804b008e134c567404d95de01c40008bec8097010c621804b009a010c130404d8afe010c64f8c20809715fc021804b09c60982025c04314e203f42578417022a01dc66e807d266634a2023c917008e1e642bf8028808f1e6446b88850a66011c01b857f210a14345658a531ed2571a023c799110a1434038804712461aac04a8788808f22142998071144e2a141af8799024100be3d282e4805b4444507802e8053168c47385a8801b013c35486ad005a4f6c014957b093e104c24e854d08a60034026804700e2012c0f88b0b00b324844928a27002e2bda025c6ad005a55ec014849d08a60034026843100e2012c4df404f805a1ab40d0879f0f4a0982023c20f057e360c03d8071144e2aa41ad8046809b1ab401681a10f4a2b2c35486ad005a55ec24e844303421e7c3d2833505120984601806300160e844498d13099a2fc2006c6ad005a06843d2879f00521aa400681f1007e01c45138357008f01c47c48063157100fe6788aca805f0d64529400d801a1ab401681a10f4a1e7cabd93db0d5200bc01f804d008e27245978b2d1646035c27f8063162901360f18bd117ba2f6c06b84ff00c62e5a023c0471a0e30ca023d5e513e900fe4d98ac1157e579453c402f801a1ab4016957b27b601c454289bf15b25794572400d8d5a00b40d087a500521274229849f0826083c006802f03ed00e664a89be805f145c2858365189e03848ef400d8d5a00b40d087a50f3e127422986570abe153424f84110a2a142cabd86a9001a018c0ff803f005e0d3c039402f8bb626ca006c063041e094c1d6804d005e03cca73800d0e2a0dea017c02f19ba046c653402f822e013a016c113008e0ae408686ad041e00e4016804d0822189c66086190a9a143402c85a4805b018c01c804705720af408681110d5a083c2dd85c3018e00bc04880010d52094c35d809b0d1e02a40168d9f1ae6359405580ad295a0a0c7db8da12c86092420d8d9c815b18c413e8eeb195e3674094841d03c502ae13f82811e0218c48c540a986ca19dc2d582810db6063a04dc00103ee06240c18ddf06ca19dc0d6947b1e0102462dd800102164f5cab88d6f03ee01163839638805f083c2e185bb018e00043548253005e042c36f8045069a09f4039859101ca336c70b8e5d025226ca039c07100e501162c882fb02b100be10785c30b76031c00086a904a6363400086a904a6090435d81f71bbe328c02288d70dc20b7438a8f73005e092c78740458b221b6c0828173031e0114b368715001a0bd423e80e5278a2a9202cc001194607da017cd171c4a376c743802f1d190136057806b0c5a1b7a01cc0630002011c08680cb0d5a00e402686e10dbe04143cf805906de024434793d72cda3c02048c00103ed0166370879f020a1b7c29980590b3e024438c95711d9210446f94091820a539c613818f1d3644e400694bb0466596c33e40598a6640e42d28c271d361534861404d8072018c000804705720af408686ad0b16016c08580ff1ee6013436d88d724ee08cc89486392cb610446608a8d0a9a15641b795370b51013600086a904a61aec02680590122)))) (q (q (ReplayFast.packedGroup 6 0x3a049c00100e2300cac288bf17d90216000801b00e20044678406d800201c410940538002006c03880110d2200c66d58c028023000400d8071002a018c0298bf7002201b434886ab0d6e03345f690b7096213ec4fa86d301da196c018406d8e920eac031838b03a606443c893d9016e021a008c001003601c40298bf70e920eac031838b0ac22f9400889f5025603ec07e843317d90046000801b00e22f940298bf70756005401080870d221aac35b80cd17da004427d806d010a3002043c6b3075605ea042c3ab00c64c5c0c886b30d221abc369865b1d9601bc0ad406d80021d4420386911d9d014e00094bd019a006c038805317ca1d241d580630716158400a807b04c230e403689f5042e2fb42538e1880db00040e480710982035c3088bed2b721adc28a8f130941014e00094bd019a006c0388015005e27d4029806d000e04ec8a18047001e18ec263861f1b5101b6000801b00e21d2400a802f297a0eac031838b03a606449ec95b900523862029c001003601c400a802f13ea01ec130857b297a0334359865b0182040c0988727033e56e43488bed005205b2017c07b0e920eac031838b0ac24c5c0c886b3004203b40a280f508f2030419193cf1e69006e0008acb00c6006c585874907560e2c0e38ba480370004565801b0ee6026c0668cf7144e0e5c00a919110a21f6c46983b9069a0d3c1958041017604ec0ba810f1a1226fc32d80d10e9e2bbc04380dd15ca130436a87f7025d002600080711246002406682db05ae26fc0238021005e2c2a010c0630e920eac0c880210716053c0328093012900be0008009019a0b5c023807105b626fc031801b12460e6c017815515ca014c577810d00b2071c32782e90fd20d5c1a78a270176010202cd19110de1c8c86587eb101614e42a088ff0ef61a4436386c1059e47fc0a5826d219d014e00d8581073601c439189d31716003c0e390e30c9e289c1748052805f00043b980090f5201c458480cd05b626fc00d965111ae0162004c071003652f40018b0b15ca0e6c00680170012003c25d82c315de49fc46b8eeb281a2bda00dc07100362c2c1d5874915fa00bc020834f072e4ac41da8f8b09fa21440e3883b20e60e22017c07100362c2c1d58397000e363200dc07115fa006c000807115fa1dcc01787ab00da010404e80f880db01c49ce9191144e228c7638474805f01c457e8345000201c457e88ab0736248c8c8884111463aac01580e300823b1c584905f29b6071c292802f001e011c19590df01ce0334174927302ae018c036402f80e22bf40718041017e01c457e89bf005e0214023409d800201c457e8b0b0f5601c404e834f00810276763926f15ed026e0388b0b001a000c00b800915ca003c25d8e2c81331e6446b80010d520264007809d17da00040018bbf0056000401c800301362f9204ec7990132003cb2883bd00021e64b288003013a2f9400087992ca2027c0b08a52813f128c0cc409d80021aa40018bdf055e293a04dc0d719220f8443794c2813300045654057821e02bc02b4095825a03d2019d1c1074200ca007c001001d024600487a8811b00048e28ae50b3a3aac2cc84b10056159c06c8aee811715e4436408980022402042c00100e20e6c0cd8eff15de4e7402f8a27098a13240078ddf02d5011e000804680eb17042c594350bde15f403a848e8033104400c407f81d2015a00ac01512c101f63a2809e8073000401c40498b02012203dc7490b021e547fa80490bde028201ec3ab2a46028201bc071006e098473b8ea903664d2c01e818709d500169ea800480f311342bf8f35222a4b3c23c40778b8616ec04480f080e74c740c8406f8e061c24035405fa4da14ec11740278a5a009c1f686252b6101760e4827280ab09bc052404f8f262fdc56590fb180500ae1c88af6803f1bdc0be40078756548c3a48ea30d6604f4031819107160bc42ae85610192001c5db80f7003e02e40b1813f02820b2c0688137012608e435786ab186e584403183ab05961adc0008371009e14343c1951b0b4601fc7168baf1d3234bc66e8e0b083e00ac02f404f8d66163c84d88670b4238da00fc3ab03220bc4a918007176e03dc35b813d0e92007400086b30b1e07f40fb8533003e219c0278365027605d405b951b1d363b92027c00103fa07dc299801d00c60e2c2ae80611c6e0b2a014c9f517da12d4066401f800207f4003813d0f0600a2003c3ab0002548c3599203018a14640fb8007069a01540bd4007809e00041d59523018a1d240fe81f70072018c1c585612406145424c94bd0d6601bc1b281b500ba001c00f8cdc80df146400086b307561d2402a805d0c76001c72a80cd1656187c5ec4007800e2fac2638bd280bb14542868ea301320c3431a843e80ab0eac0c882f12a4604f43a4806307161584064801d1d46043c09d8175016e034c74d9398809f0eac3a492030e36018c1c581c703220ba41cb8eaf100a20fc1a582350599012e6848365011653dc04e40498f2a50ba023c11f1655011603a865900f21e22021c39d072e2e8201ec03d008601048498b7c8087010451e403d80822a8201dc001009100be1cd919110a24362013c3ed2026062c2778703089e01aa011c56b2899008608492e2802f002400b906f0a9a41b40388aee802f005c39782370019005e00490bf001a) (q (ReplayFast.packedGroup 6 0x1c4002800b03a20e4c00994e1137d004e00080110a66003470381f10012414400d8260801b00040068005001601c418f400d8002004c00680cd000a002c5658c0303961cec0a1804d0742079c85388031016140447f962d0d2256148b980090886022a009c001000a002c009807126e2300a009c001159600140058b0b001a03346d189be801b004400b800d022a0222006c001002e004485f800f000600243cf803911ae0b7446e802b002631140068bec802f000401f800104c200440388b0b003200740668003001a005c004800f097639ca00ec001000a002c0388b0b1ce63fc43638032803700040028ae90015006600080908023000400c8261000a002c00e801b002200047c4839303a21cd42b6834f065622b48e980410056200c0bf88471f6a0dd43ac82e90dee45a200ec00100360014005801904c21cd4008856d1596017400e91d31f7223b47f288031e222dfc37b802b1f1e3ed445190af03be1d6cae0858308ca002200ec001000a010a00dc0010022006413080050016006c529804301d5006e000801904c20044002800b00e238ac5134019800200440028019003601c400e8a530086435a00ec001000a002c0669249000201c400a817100463aac66189f5001200ac63f800e8037000400c8011003600743d6800115960334002800b03a20e4c7ee800115960014005839300463aac004802b2ae60fb4577814d1dfe26fa00ec00100362b2c00c80cd00220014005801d161631cc922885521fa164c4df88a3011900760008005001604d400492490045006e0008019019a0044000800f0a4a130c5658005001607441c98fdd0b39006600c80010f260044002800b002a0074038801b161600ac9228c730ad60024013800f0956131457795c3137d0076000804e8033000402d8011000a002c00a87690dee001c00c86a10d4e028c037803b0056147c00d88c31595006e03893691615006602d86e08023000405e400980020402003c05b0d56452404b92fb00fa1ca42a6928f00d6044c02240058002008400e80110012006c0668acb0392001460183a3232236ac3f5886f0d221b1c36286c11d12001c5f280192ae252847454007a3fe0344031814900aa03d2002c0010022002456581c9000a008400e801b002a1d2435982170d6e56e403d89f500c6143428a872702f6052498b838b05a2222c38c813b0472023c07d80070096059403a81e50c7a294c0c28805001e0d343f88d5c800b0004010801d0022002400d80cd15962fdc0148c030d6e56e428a80050d6e014c579402180020044004801b019a2b2c1d58c0300422fdc014cdab0d8e017a010c0010022002456581c90756300c00e858d002a00845f2857f089a4b6c89087eb0a223004396837d018601fc096812300f10086000801100122b2c0e483ab18060e3c00e801b019a15e48c88dab0fd621bc34886c70d82150423680d700c627d408682cf00b201a424f401d80020044004801b019a2b2c5f6801d0756021200ec001002200240148c03003a27d400d801500420554076802f0f5e0514081803c8043000400880090052300c00a801d13ea0084043869103220ba40318bed003603345658be50af2129c222803117ee166c579861d0a06228c45280fb001e20ec4388179029608d49bd834700ce0d340dc802d0642197a018c001002200240148c03002a00744fa802100c64c5c043869117ca011c5f6801b019a2b2c03d8261187200c400790e30c7a001c03980368063111425384050c3e1b42014c001002200245f6801b019a22fc565401d800200440048bed00360334565801505b2011c03180290322007417482cb046a08e4000893b10fe300c5f2806501de0252014c001075606ac601401d800203ec00d80cd002200245f684b5022a2b2c00a8139032200a426c874b05e21bbc378801d00c221fc5798be517ee01dc2958533006d00a6000801b019a004403182d9008e00245f68acb002a321c43f869317ca300c3a480b71115006e000801100122b2c014925b1806337c000802924b60044004801b00622fda014c0010022002400d8bf700524334018c00118062b2c00a805f27a636ac28f85250d2200ac0078035004e2f92014c001003600543d5909b0e4e1aac3a486b30756018c04380571115006e4358001002200245658261297a01b2008c001003600440148083006238b43cf8cbc80a703ec09940318002006c0388011180600c44fa80532cca2f92029c0010106014c008801b00e200542bf806301262fb438c81d7089a14443d4807f0e8603a406f80c28127000400d807100220334042c8bf180500c6000801b00e2004406680531806018c018869717da45cc086855f0ac20b3c1c68235274100c6000801b00e2004401840838002006c0388bf70052004402f8c0280530004029801b00e200a45fb803517ca020c4fa84b3098a026c5f640838002006c038805300522fdc01a8be52b0a2fb40428a5303f6020c2438d84810b00040088029003601c40298bf7006a2f94ac28bed0956003c601801518fe4a0c5f840358002129425f84b7012500a60008053003601c4042802917ca027406690bf0f3e003c01a84a311ba2fb204ec001094e130425c809397da27d4a1f800e805300040298011003601c400180cd0126000406689f50052131c04dc44d2402) (ReplayFast.packedGroup 4 0x294c8b782e11e22058400ed5dd0055004e000800d002200743cc80cd0032043402680fb000a005400d82610016381c0f8800900262124028800e803b000400c80fb000e2b2c00a8011001a006c130857b01660074b288a52803b00040038acb00220b840a9816102be00ac5bf852b0afa223200cc001002a004400680190037576402487950bde02ca00cc00100220034010804d000e00640f88a53000a098400e801b0002004400180cd000e2b2c2bd80050016072c256800f060a00ac26690e502c21fd4170848505bd008635b9173093e157c0b3401d800200140058261000e2b2c0e580090022003400a801d004203343cc8157016900861f384a7190900760008009000a003c251801b8086397200cc00d0022452c00bc00100220034003826100260264066800f16d6002446d804d095a3642009c001000a002c0038acb0396003400895250d1e53e48a1804d0056033400484cd07cd001e0008071000e289c00295f30015001e0008071001a0044002800b002a004c06680030d521e640ed8009009a00e4a6080071611004e000800d0022004c02686b7002e098400c81f1010100660008005001601c4006839303a21adc4df82db27920edc07d88532af63ed44248008802f00040068013009a1adc008801500921e5401240138002))) (q (ReplayFast.packedGroup 3 0x1adc0eb82090011000e00080071596004c4fa80050016005413087350022534c07e800900064504066800f002e1f6c3fa80d5256a011c0688fb9081e2dfc1448164803300043fa912302a62394aee9155003e39da00bc0010086565a00ac001000e004c4fa800500162b2c0e5800d0022005400d838f2452200c7c7890d13220022009c001000e0034009838f00222b2c002800b002e30042c0873d0f2a357c52995c702d200ac8318b7e802f000400380110ea2006452981f1002d00660008007159600140058013071e004491495c71e220072009c001000e00440068acb000a002c00a801b04c215ec00c80fb0026) (q (ReplayFast.packedGroup 2 0x72c2a180090afe003c02680fd0086565c0f587f511ca577495a875b0056034432d950107ed003e000800d0022000c3cc80cd002a09840038acb002627d42a18009000a002c35b957327ae55ec00781f701f607b44038f110fba006406a804680070004003801313ea00140058acb039600340088003009a) (ReplayFast.packedGroup 0 0x4006801100061e64066800715960054130857b000a002c39a801313ea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35599 : (runProg 6 (evenMask 217) (s35599,get4 s35599 0) p35599).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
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
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z1996 := (m.sepC 38 (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4611 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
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
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6573 := (m.poolC false [29, 33] [40] 0 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6629 := (m.poolC false [33, 39] [40] 0 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [30, 33, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  intro h15 h16 h22 h27 h30 h60 h64 h78 h79 h87 h88 h91 h94 h104 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u43 (R u15 Z2395 15) 43) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u11 := (R u43 (R u27 (R u15 Z531 15) 27) 43)
  have good : Claims4 f s35599 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3460,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z829 u78 78),Z4872,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1782,(R (R Z5786 u60 60) u124 124),Z1782,Z1782⟩,⟨(R u49 Z2588 49),(R Z7596 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z164,Z3690,Z164,Z164⟩,⟨(R Z1037 u88 88),(R Z5083 u78 78),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z1995 u104 104),(R (R Z6569 u30 30) u94 94),(R Z1995 u104 104),(R Z1995 u104 104)⟩,⟨Z2779,(R (R (R Z7793 u30 30) u64 64) u94 94),Z2779,Z2779⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z3962 u60 60) u124 124),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1309,(R Z5186 u78 78),Z1309,Z1309⟩,⟨(R u43 Z2217 43),(R (R (R Z6973 u30 30) u88 88) u94 94),(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R Z2968 u60 60)⟩,⟨⟨Z505,(R (R Z4682 u60 60) u124 124),Z505,Z505⟩,⟨Z1509,(R (R Z5622 u60 60) u124 124),Z1509,Z1509⟩,⟨(R u109 Z2358 109),(R (R Z7338 u16 16) u88 88),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3241⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3519,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z922,(R Z4911 u78 78),Z922,Z922⟩,⟨Z1856,(R (R Z5814 u60 60) u124 124),Z1856,Z1856⟩,⟨(R Z2650 u60 60),(R (R Z7661 u88 88) u104 104),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z186,Z3756,Z186,Z186⟩,⟨Z1093,(R Z5117 u78 78),Z1093,Z1093⟩,⟨Z2048,(R Z6730 u64 64),Z2048,Z2048⟩,(R u87 Z2817 87)⟩,⟨⟨Z363,(R (R (R Z4177 u60 60) u78 78) u124 124),Z363,Z363⟩,⟨Z1341,Z5372,Z1341,Z1341⟩,⟨(R u43 Z2244 43),(R (R (R Z7109 u30 30) u88 88) u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u43 Z3016 43)⟩,⟨⟨(R (R Z590 u11 11) u16 16),Z4738,(R (R Z590 u11 11) u16 16),(R (R Z590 u11 11) u16 16)⟩,⟨(R u15 Z1588 15),(R (R Z5714 u60 60) u124 124),(R u15 Z1588 15),(R u15 Z1588 15)⟩,⟨Z2480,(R Z7372 u16 16),Z2480,Z2480⟩,Z3305⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3578,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z989,(R (R Z4988 u60 60) u124 124),Z989,Z989⟩,⟨(R Z1889 u104 104),(R (R Z5847 u60 60) u124 124),(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨(R u49 Z2687 49),(R (R Z7733 u30 30) u94 94),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3810,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1190 87),(R Z5149 u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2065,(R Z6794 u88 88),Z2065,Z2065⟩,Z2844⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R (R Z4360 u22 22) u60 60) u124 124),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u27 Z1371 27),Z5408,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u45 Z2309 45),(R (R Z7232 u88 88) u104 104),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u109 Z3139 109)⟩,⟨⟨Z615,(R Z4766 u78 78),Z615,Z615⟩,⟨Z1661,(R (R Z5744 u60 60) u124 124),Z1661,Z1661⟩,⟨(R u113 Z2511 113),(R Z7424 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3639,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1005,(R (R Z5039 u60 60) u124 124),Z1005,Z1005⟩,⟨Z1955,(R (R Z5867 u60 60) u124 124),Z1955,Z1955⟩,⟨Z2748,(R (R Z7773 u30 30) u94 94),Z2748,Z2748⟩⟩,⟨⟨(R Z273 u22 22),Z3866,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R (R Z1224 u22 22) u23 23),(R Z5167 u78 78),(R (R Z1224 u22 22) u23 23),(R (R Z1224 u22 22) u23 23)⟩,⟨Z2176,(R (R (R Z6855 u30 30) u64 64) u94 94),Z2176,Z2176⟩,(R (R Z2890 u88 88) u104 104)⟩,⟨⟨Z472,(R (R Z4578 u60 60) u124 124),Z472,Z472⟩,⟨Z1450,(R (R (R Z5478 u22 22) u60 60) u124 124),Z1450,Z1450⟩,⟨(R u109 Z2326 109),(R (R Z7295 u16 16) u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3189⟩,⟨⟨(R Z696 u30 30),Z4837,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1742,Z5763,Z1742,Z1742⟩,⟨(R u49 Z2530 49),(R (R Z7492 u30 30) u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3401⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3465,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4880 u60 60) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u43 Z1804 43),Z5792,(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R u113 Z2603 113),(R (R (R Z7604 u30 30) u64 64) u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z174,Z3712,Z174,Z174⟩,⟨Z1042,(R Z5087 u78 78),Z1042,Z1042⟩,⟨Z2012,(R (R (R Z6597 u30 30) u64 64) u94 94),Z2012,Z2012⟩,⟨Z2783,(R Z7803 u104 104),Z2783,Z2783⟩⟩,⟨⟨(R u87 Z332 87),(R Z4064 u22 22),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1316,(R (R (R Z5190 u60 60) u78 78) u124 124),Z1316,Z1316⟩,⟨(R u107 Z2227 107),(R Z6980 u88 88),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z2989⟩,⟨⟨(R Z510 u78 78),(R (R Z4698 u60 60) u124 124),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1515 u94 94),Z5641,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R Z2381 u78 78),(R Z7345 u16 16),(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3258⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3545,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z927,(R Z4919 u78 78),Z927,Z927⟩,⟨Z1863,(R (R Z5825 u60 60) u124 124),Z1863,Z1863⟩,⟨Z2664,(R Z7668 u88 88),Z2664,Z2664⟩⟩,⟨⟨Z190,Z3761,Z190,Z190⟩,⟨Z1140,(R (R (R Z5124 u60 60) u78 78) u124 124),Z1140,Z1140⟩,⟨Z2053,(R Z6763 u64 64),Z2053,Z2053⟩,Z2821⟩,⟨⟨Z372,(R Z4183 u78 78),Z372,Z372⟩,⟨Z1348,Z5378,Z1348,Z1348⟩,⟨(R u43 Z2251 43),(R (R (R Z7139 u30 30) u94 94) u104 104),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u107 Z3042 107)⟩,⟨⟨Z597,Z4749,Z597,Z597⟩,⟨(R u87 Z1607 87),Z5723,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R Z2485 u104 104),(R (R Z7383 u16 16) u104 104),(R Z2485 u104 104),(R Z2485 u104 104)⟩,(R Z3312 u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3593,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z993,Z5007,Z993,Z993⟩,⟨(R u45 Z1904 45),(R (R Z5854 u60 60) u124 124),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2712 113),(R (R (R Z7740 u30 30) u64 64) u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3817,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u87 Z1194 87),(R Z5153 u78 78),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2069,(R Z6805 u64 64),Z2069,Z2069⟩,Z2852⟩,⟨⟨(R u65 Z437 65),(R (R Z4460 u60 60) u124 124),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u27 (R Z1385 u11 11) 27),(R (R Z5412 u60 60) u124 124),(R u27 (R Z1385 u11 11) 27),(R u27 (R Z1385 u11 11) 27)⟩,⟨(R u109 Z2313 109),(R (R Z7248 u30 30) u94 94),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u109 Z3147 109)⟩,⟨⟨(R u45 (R u15 Z622 15) 45),Z4789,(R u45 (R u15 Z622 15) 45),(R u45 (R u15 Z622 15) 45)⟩,⟨(R Z1674 u94 94),Z5748,(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨(R u113 Z2515 113),(R (R Z7435 u30 30) u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3654,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1009,Z5046,Z1009,Z1009⟩,⟨Z1964,(R (R Z5872 u60 60) u124 124),Z1964,Z1964⟩,⟨Z2764,(R (R Z7777 u30 30) u94 94),Z2764,Z2764⟩⟩,⟨⟨Z285,Z3875,Z285,Z285⟩,⟨Z1254,(R Z5171 u78 78),Z1254,Z1254⟩,⟨Z2197,(R Z6885 u16 16),Z2197,Z2197⟩,(R u49 Z2902 49)⟩,⟨⟨Z477,Z4600,Z477,Z477⟩,⟨(R (R Z1461 u91 91) u124 124),(R (R (R Z5491 u22 22) u60 60) u124 124),(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,⟨(R u45 Z2330 45),(R (R Z7301 u16 16) u104 104),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R Z3206 u94 94)⟩,⟨⟨(R (R (R u15 Z748 15) u16 16) u47 47),Z4858,(R (R (R u15 Z748 15) u16 16) u47 47),(R (R (R u15 Z748 15) u16 16) u47 47)⟩,⟨Z1755,Z5769,Z1755,Z1755⟩,⟨(R u113 Z2550 113),(R (R Z7522 u30 30) u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3491,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4895 u60 60) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u107 Z1827 107),(R (R Z5799 u60 60) u124 124),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2613 113),(R Z7644 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z178,Z3718,Z178,Z178⟩,⟨(R Z1068 u23 23),(R (R Z5094 u22 22) u78 78),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R Z2021 u47 47),(R Z6700 u64 64),(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨Z2787,Z7815,Z2787,Z2787⟩⟩,⟨⟨(R u87 Z345 87),(R (R Z4111 u60 60) u124 124),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1323,Z5347,Z1323,Z1323⟩,⟨(R u107 Z2232 107),(R (R (R Z7003 u30 30) u94 94) u104 104),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R Z2993 u124 124)⟩,⟨⟨(R (R Z559 u79 79) u91 91),(R (R Z4710 u60 60) u124 124),(R (R Z559 u79 79) u91 91),(R (R Z559 u79 79) u91 91)⟩,⟨(R u27 Z1573 27),(R (R Z5647 u60 60) u124 124),(R u27 Z1573 27),(R u27 Z1573 27)⟩,⟨Z2435,(R (R (R (R Z7364 u16 16) u30 30) u94 94) u104 104),Z2435,Z2435⟩,Z3263⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3551,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z933,Z4947,Z933,Z933⟩,⟨Z1877,(R (R Z5835 u60 60) u124 124),Z1877,Z1877⟩,⟨Z2673,(R (R Z7688 u30 30) u94 94),Z2673,Z2673⟩⟩,⟨⟨Z194,Z3765,Z194,Z194⟩,⟨(R (R Z1145 u88 88) u94 94),(R Z5140 u78 78),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z2057,(R Z6774 u16 16),Z2057,Z2057⟩,Z2830⟩,⟨⟨Z380,(R (R Z4302 u60 60) u124 124),Z380,Z380⟩,⟨(R Z1355 u94 94),Z5384,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u107 Z2273 107),(R Z7173 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u45 Z3111 45)⟩,⟨⟨Z604,(R Z4757 u78 78),Z604,Z604⟩,⟨Z1630,(R (R Z5735 u60 60) u124 124),Z1630,Z1630⟩,⟨(R u49 Z2495 49),(R (R Z7391 u16 16) u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3614,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z997,Z5015,Z997,Z997⟩,⟨(R u109 Z1925 109),Z5858,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2719 113),Z7744,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z247,Z3825,Z247,Z247⟩,⟨(R (R u87 Z1198 87) u88 88),(R Z5157 u78 78),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z6828 u64 64) u88 88),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R Z2861 u64 64)⟩,⟨⟨Z455,(R (R Z4542 u60 60) u124 124),Z455,Z455⟩,⟨(R u27 Z1415 27),(R Z5436 u22 22),(R u27 Z1415 27),(R u27 Z1415 27)⟩,⟨(R u109 Z2317 109),(R (R Z7262 u30 30) u94 94),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3158⟩,⟨⟨(R u45 (R u15 Z634 15) 45),(R (R Z4796 u60 60) u124 124),(R u45 (R u15 Z634 15) 45),(R u45 (R u15 Z634 15) 45)⟩,⟨Z1678,Z5753,Z1678,Z1678⟩,⟨(R u113 Z2520 113),Z7448,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3375⟩⟩,⟨⟨⟨Z148,Z3672,Z148,Z148⟩,⟨Z1023,(R (R Z5054 u60 60) u124 124),Z1023,Z1023⟩,⟨Z1979,(R (R Z6269 u16 16) u104 104),Z1979,Z1979⟩,⟨Z2771,(R (R (R Z7784 u30 30) u94 94) u104 104),Z2771,Z2771⟩⟩,⟨⟨(R Z294 u78 78),Z3879,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1287,(R Z5176 u78 78),Z1287,Z1287⟩,⟨Z2203,(R Z6900 u64 64),Z2203,Z2203⟩,(R u113 Z2934 113)⟩,⟨⟨Z483,(R (R Z4611 u60 60) u124 124),Z483,Z483⟩,⟨Z1466,(R (R (R Z5503 u22 22) u60 60) u124 124),Z1466,Z1466⟩,⟨(R u45 Z2334 45),(R (R (R Z7311 u16 16) u30 30) u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R Z3210 u94 94)⟩,⟨⟨Z821,Z4863,Z821,Z821⟩,⟨Z1771,(R (R Z5776 u60 60) u124 124),Z1771,Z1771⟩,⟨(R u113 Z2554 113),(R (R Z7531 u30 30) u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3501,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z907,(R (R Z4902 u60 60) u124 124),Z907,Z907⟩,⟨Z1841,Z5806,Z1841,Z1841⟩,⟨Z2626,(R (R (R (R Z7654 u30 30) u88 88) u94 94) u104 104),Z2626,Z2626⟩⟩,⟨⟨Z182,Z3735,Z182,Z182⟩,⟨Z1076,(R (R (R (R Z5099 u22 22) u60 60) u78 78) u124 124),Z1076,Z1076⟩,⟨(R Z2043 u104 104),(R Z6719 u88 88),(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨(R Z2810 u23 23),(R (R Z7836 u64 64) u104 104),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z356,(R Z4165 u78 78),Z356,Z356⟩,⟨(R Z1330 u30 30),Z5368,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u107 Z2240 107),(R Z7015 u64 64),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R Z2998 u124 124)⟩,⟨⟨(R (R Z586 u11 11) u16 16),(R (R Z4726 u60 60) u124 124),(R (R Z586 u11 11) u16 16),(R (R Z586 u11 11) u16 16)⟩,⟨(R u27 Z1579 27),Z5709,(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z7368 u16 16) u30 30) u94 94),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,Z3298⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3569,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u87 Z968 87),(R Z4955 u22 22),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R Z1885 u104 104),(R (R Z5840 u60 60) u124 124),(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨(R Z2678 u124 124),(R (R (R Z7704 u30 30) u64 64) u94 94),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u1 Z206 1),Z3794,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1186 87),(R (R (R Z5145 u60 60) u78 78) u124 124),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2061,(R Z6781 u88 88),Z2061,Z2061⟩,Z2834⟩,⟨⟨(R Z400 u88 88),(R Z4340 u22 22),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R Z1359 u94 94),(R (R Z5394 u60 60) u124 124),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u45 Z2300 45),(R Z7186 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u45 Z3119 45)⟩,⟨⟨Z611,(R Z4761 u78 78),Z611,Z611⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5740 u60 60) u124 124),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2507 113),Z7401,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3620,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1001,Z5023,Z1001,Z1001⟩,⟨Z1943,Z5862,Z1943,Z1943⟩,⟨Z2731,(R Z7762 u64 64),Z2731,Z2731⟩⟩,⟨⟨(R Z268 u22 22),Z3831,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1220,(R (R (R Z5162 u60 60) u78 78) u124 124),Z1220,Z1220⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6847 u64 64),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2868⟩,⟨⟨Z465,Z4573,Z465,Z465⟩,⟨(R u27 Z1421 27),(R Z5456 u22 22),(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨(R u109 Z2322 109),(R Z7272 u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R (R Z4810 u22 22) u60 60) u124 124),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5758 u60 60) u124 124),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2526 49),(R (R (R Z7460 u30 30) u64 64) u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3388⟩⟩,⟨⟨⟨Z160,Z3682,Z160,Z160⟩,⟨Z1030,(R Z5078 u78 78),Z1030,Z1030⟩,⟨(R Z1991 u104 104),(R Z6356 u88 88),(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨Z2775,(R (R Z7789 u30 30) u94 94),Z2775,Z2775⟩⟩,⟨⟨(R Z299 u78 78),Z3883,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R Z1304 u91 91),(R Z5181 u78 78),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u43 Z2210 43),(R Z6924 u16 16),(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z2952⟩,⟨⟨Z495,(R (R Z4638 u60 60) u124 124),Z495,Z495⟩,⟨(R Z1491 u30 30),(R (R Z5605 u60 60) u124 124),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u45 Z2338 45),(R (R Z7333 u16 16) u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R (R Z825 u78 78) u79 79),Z4867,(R (R Z825 u78 78) u79 79),(R (R Z825 u78 78) u79 79)⟩,⟨Z1778,Z5782,Z1778,Z1778⟩,⟨(R u113 Z2558 113),(R Z7552 u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3462,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4873 u60 60) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1784,(R (R Z5787 u60 60) u124 124),Z1784,Z1784⟩,⟨(R u49 Z2590 49),(R (R (R Z7599 u30 30) u94 94) u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z165,Z3707,Z165,Z165⟩,⟨(R Z1038 u88 88),(R Z5084 u78 78),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1996,(R (R Z6573 u30 30) u94 94),Z1996,Z1996⟩,⟨Z2780,(R (R (R Z7795 u30 30) u64 64) u94 94),Z2780,Z2780⟩⟩,⟨⟨(R Z323 u23 23),(R (R Z4038 u60 60) u124 124),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1310,(R (R (R Z5187 u60 60) u78 78) u124 124),Z1310,Z1310⟩,⟨(R u43 Z2222 43),(R Z6975 u88 88),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z2978⟩,⟨⟨(R Z506 u78 78),(R (R Z4684 u60 60) u124 124),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1510,(R (R Z5629 u60 60) u124 124),Z1510,Z1510⟩,⟨(R u109 Z2360 109),(R (R Z7339 u16 16) u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3242⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3521,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z923,(R Z4913 u78 78),Z923,Z923⟩,⟨Z1858,(R (R Z5815 u60 60) u124 124),Z1858,Z1858⟩,⟨Z2651,(R Z7663 u88 88),Z2651,Z2651⟩⟩,⟨⟨Z187,Z3758,Z187,Z187⟩,⟨Z1127,(R Z5120 u78 78),Z1127,Z1127⟩,⟨Z2050,(R Z6732 u16 16),Z2050,Z2050⟩,Z2818⟩,⟨⟨Z365,(R (R (R Z4178 u60 60) u78 78) u124 124),Z365,Z365⟩,⟨Z1342,Z5374,Z1342,Z1342⟩,⟨(R u43 Z2246 43),(R (R Z7112 u88 88) u104 104),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u43 (R u27 Z3018 27) 43)⟩,⟨⟨Z592,Z4741,Z592,Z592⟩,⟨(R u27 (R u15 Z1591 15) 27),Z5716,(R u27 (R u15 Z1591 15) 27),(R u27 (R u15 Z1591 15) 27)⟩,⟨(R Z2482 u104 104),(R (R Z7376 u16 16) u64 64),(R Z2482 u104 104),(R Z2482 u104 104)⟩,Z3306⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3579,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z990,Z4989,Z990,Z990⟩,⟨Z1890,(R (R Z5850 u60 60) u124 124),Z1890,Z1890⟩,⟨(R u49 Z2688 49),(R (R (R Z7735 u30 30) u94 94) u104 104),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3811,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u87 Z1191 87),(R Z5150 u78 78),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2066,Z6796,Z2066,Z2066⟩,Z2846⟩,⟨⟨(R u1 Z414 1),(R (R Z4457 u60 60) u124 124),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u27 (R Z1381 u11 11) 27),(R (R Z5409 u60 60) u124 124),(R u27 (R Z1381 u11 11) 27),(R u27 (R Z1381 u11 11) 27)⟩,⟨(R u45 Z2310 45),(R Z7236 u88 88),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u109 Z3141 109)⟩,⟨⟨Z616,(R Z4767 u78 78),Z616,Z616⟩,⟨Z1670,Z5745,Z1670,Z1670⟩,⟨(R u113 Z2512 113),(R (R (R Z7425 u30 30) u88 88) u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3641,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1006,Z5042,Z1006,Z1006⟩,⟨Z1956,Z5868,Z1956,Z1956⟩,⟨(R Z2756 u22 22),(R (R Z7774 u30 30) u94 94),(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨Z276,Z3868,Z276,Z276⟩,⟨(R (R Z1225 u22 22) u23 23),(R Z5168 u78 78),(R (R Z1225 u22 22) u23 23),(R (R Z1225 u22 22) u23 23)⟩,⟨Z2177,Z6861,Z2177,Z2177⟩,(R (R Z2891 u88 88) u104 104)⟩,⟨⟨Z474,(R (R Z4580 u60 60) u124 124),Z474,Z474⟩,⟨Z1451,(R Z5484 u22 22),Z1451,Z1451⟩,⟨(R u109 Z2327 109),(R (R (R Z7298 u16 16) u30 30) u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3195⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4849,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1743,Z5764,Z1743,Z1743⟩,⟨(R u49 Z2531 49),(R Z7502 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3403⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3467,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4885,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u107 Z1815 107),(R (R Z5793 u60 60) u124 124),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2604 113),(R (R Z7622 u64 64) u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z175,Z3713,Z175,Z175⟩,⟨(R (R Z1063 u22 22) u23 23),(R (R Z5089 u22 22) u78 78),(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨(R Z2017 u47 47),(R (R (R Z6598 u30 30) u64 64) u94 94),(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨Z2784,(R Z7804 u104 104),Z2784,Z2784⟩⟩,⟨⟨Z333,Z4104,Z333,Z333⟩,⟨Z1317,(R (R (R Z5191 u60 60) u78 78) u124 124),Z1317,Z1317⟩,⟨(R u107 Z2228 107),(R (R Z6981 u64 64) u88 88),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z2990⟩,⟨⟨(R Z511 u78 78),(R (R Z4699 u60 60) u124 124),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1516 u94 94),Z5643,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R (R Z7353 u16 16) u30 30) u94 94),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3260⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3546,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z930,(R Z4920 u78 78),Z930,Z930⟩,⟨Z1866,Z5828,Z1866,Z1866⟩,⟨Z2666,(R (R Z7673 u88 88) u104 104),Z2666,Z2666⟩⟩,⟨⟨Z191,Z3762,Z191,Z191⟩,⟨(R (R Z1142 u88 88) u94 94),(R Z5125 u78 78),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z2054,(R (R Z6767 u16 16) u88 88),Z2054,Z2054⟩,(R u87 Z2822 87)⟩,⟨⟨(R Z377 u16 16),Z4292,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1349,(R (R Z5379 u60 60) u124 124),Z1349,Z1349⟩,⟨(R u107 Z2269 107),(R (R (R Z7144 u30 30) u64 64) u94 94),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R (R Z3047 u91 91) u124 124)⟩,⟨⟨Z599,Z4750,Z599,Z599⟩,⟨(R u87 Z1613 87),Z5727,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R Z2486 u104 104),(R (R Z7384 u16 16) u104 104),(R Z2486 u104 104),(R Z2486 u104 104)⟩,(R Z3313 u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3595,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z994,(R (R Z5009 u60 60) u124 124),Z994,Z994⟩,⟨Z1913,Z5855,Z1913,Z1913⟩,⟨(R u113 Z2713 113),Z7741,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3818,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R u87 Z1195 87) u88 88),(R (R (R Z5154 u60 60) u78 78) u124 124),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2075,(R Z6819 u88 88),Z2075,Z2075⟩,Z2853⟩,⟨⟨(R u65 Z440 65),Z4520,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u27 (R Z1386 u11 11) 27),(R (R Z5415 u60 60) u124 124),(R u27 (R Z1386 u11 11) 27),(R u27 (R Z1386 u11 11) 27)⟩,⟨(R u109 Z2314 109),Z7255,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u45 Z628 45),Z4793,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R (R Z1675 u88 88) u94 94),(R (R Z5750 u60 60) u124 124),(R (R Z1675 u88 88) u94 94),(R (R Z1675 u88 88) u94 94)⟩,⟨(R u113 Z2516 113),(R Z7438 u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3359⟩⟩,⟨⟨⟨Z139,Z3660,Z139,Z139⟩,⟨Z1017,(R (R Z5048 u60 60) u124 124),Z1017,Z1017⟩,⟨Z1965,Z5972,Z1965,Z1965⟩,⟨Z2768,(R (R (R Z7781 u30 30) u64 64) u94 94),Z2768,Z2768⟩⟩,⟨⟨Z286,Z3876,Z286,Z286⟩,⟨(R u27 Z1255 27),(R Z5173 u78 78),(R u27 Z1255 27),(R u27 Z1255 27)⟩,⟨Z2198,(R Z6889 u88 88),Z2198,Z2198⟩,(R u113 Z2921 113)⟩,⟨⟨Z478,Z4604,Z478,Z478⟩,⟨(R (R Z1462 u91 91) u124 124),(R Z5495 u22 22),(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,⟨(R u45 Z2331 45),(R Z7305 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R Z3207 u94 94)⟩,⟨⟨(R (R (R u15 (R Z749 u11 11) 15) u16 16) u47 47),Z4859,(R (R (R u15 (R Z749 u11 11) 15) u16 16) u47 47),(R (R (R u15 (R Z749 u11 11) 15) u16 16) u47 47)⟩,⟨Z1756,Z5770,Z1756,Z1756⟩,⟨(R u113 Z2551 113),Z7523,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3420⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3495,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z904 u22 22),Z4897,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u107 Z1828 107),Z5803,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2614 113),(R Z7647 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z179,Z3719,Z179,Z179⟩,⟨(R u87 Z1070 87),(R (R Z5095 u22 22) u78 78),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z2035,(R Z6708 u64 64),Z2035,Z2035⟩,⟨Z2790,(R Z7818 u104 104),Z2790,Z2790⟩⟩,⟨⟨(R Z348 u79 79),(R (R Z4112 u60 60) u124 124),(R Z348 u79 79),(R Z348 u79 79)⟩,⟨Z1327,(R (R Z5349 u60 60) u124 124),Z1327,Z1327⟩,⟨(R u107 Z2233 107),(R (R Z7005 u30 30) u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R Z2994 u124 124)⟩,⟨⟨Z565,(R (R Z4712 u60 60) u124 124),Z565,Z565⟩,⟨(R u15 Z1575 15),(R (R Z5650 u60 60) u124 124),(R u15 Z1575 15),(R u15 Z1575 15)⟩,⟨Z2446,(R (R (R Z7365 u16 16) u30 30) u94 94),Z2446,Z2446⟩,Z3292⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3557,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z934,(R (R Z4949 u60 60) u124 124),Z934,Z934⟩,⟨Z1879,(R (R Z5836 u60 60) u124 124),Z1879,Z1879⟩,⟨(R Z2675 u124 124),(R (R Z7697 u30 30) u94 94),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u1 Z195 1),Z3769,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1146 u94 94),(R Z5141 u78 78),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2058,(R Z6776 u16 16),Z2058,Z2058⟩,(R u87 Z2831 87)⟩,⟨⟨Z381,(R (R Z4304 u60 60) u124 124),Z381,Z381⟩,⟨(R Z1356 u94 94),Z5386,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u107 Z2275 107),(R (R (R Z7179 u16 16) u30 30) u94 94),(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u45 Z3113 45)⟩,⟨⟨Z605,(R Z4758 u78 78),Z605,Z605⟩,⟨(R (R Z1647 u30 30) u64 64),Z5736,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u49 Z2497 49),(R Z7392 u16 16),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3615,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z998,(R (R Z5018 u60 60) u124 124),Z998,Z998⟩,⟨(R u109 Z1931 109),Z5859,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2720 113),Z7749,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z249,Z3826,Z249,Z249⟩,⟨(R (R u87 Z1199 87) u88 88),(R Z5158 u78 78),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z6839 u30 30) u94 94),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R Z2864 u64 64)⟩,⟨⟨Z459,(R (R Z4543 u60 60) u124 124),Z459,Z459⟩,⟨(R u27 Z1416 27),(R Z5438 u22 22),(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨(R u109 Z2319 109),(R (R Z7263 u30 30) u94 94),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3163⟩,⟨⟨(R u109 Z663 109),(R Z4802 u22 22),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5754,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2521 113),(R Z7452 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3378⟩⟩,⟨⟨⟨Z152,Z3675,Z152,Z152⟩,⟨Z1024,(R (R Z5055 u60 60) u124 124),Z1024,Z1024⟩,⟨Z1988,(R (R Z6289 u16 16) u64 64),Z1988,Z1988⟩,⟨Z2772,(R (R (R (R Z7786 u30 30) u64 64) u94 94) u104 104),Z2772,Z2772⟩⟩,⟨⟨(R Z295 u78 78),Z3880,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1299,(R Z5177 u78 78),Z1299,Z1299⟩,⟨Z2204,(R Z6905 u88 88),Z2204,Z2204⟩,(R u113 Z2937 113)⟩,⟨⟨Z484,(R (R Z4612 u60 60) u124 124),Z484,Z484⟩,⟨Z1477,(R (R (R Z5506 u22 22) u60 60) u124 124),Z1477,Z1477⟩,⟨(R u45 Z2335 45),(R Z7312 u16 16),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3211⟩,⟨⟨Z822,Z4864,Z822,Z822⟩,⟨Z1772,Z5777,Z1772,Z1772⟩,⟨(R u113 Z2555 113),(R (R Z7537 u30 30) u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3505,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z908 u22 22),(R Z4905 u78 78),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1849,Z5807,Z1849,Z1849⟩,⟨Z2628,(R (R (R Z7655 u30 30) u88 88) u94 94),Z2628,Z2628⟩⟩,⟨⟨Z183,Z3737,Z183,Z183⟩,⟨Z1077,(R (R Z5100 u22 22) u78 78),Z1077,Z1077⟩,⟨(R Z2044 u104 104),(R (R Z6722 u30 30) u94 94),(R Z2044 u104 104),(R Z2044 u104 104)⟩,(R Z2811 u23 23)⟩,⟨⟨Z357,(R Z4167 u78 78),Z357,Z357⟩,⟨Z1335,Z5369,Z1335,Z1335⟩,⟨(R u107 Z2241 107),(R (R Z7026 u64 64) u104 104),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z2999⟩,⟨⟨(R (R Z587 u11 11) u16 16),(R (R Z4728 u60 60) u124 124),(R (R Z587 u11 11) u16 16),(R (R Z587 u11 11) u16 16)⟩,⟨(R u15 Z1582 15),Z5711,(R u15 Z1582 15),(R u15 Z1582 15)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u94 94),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,Z3299⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3572,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u87 Z969 87),(R (R (R Z4963 u22 22) u60 60) u124 124),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R Z1886 u104 104),Z5841,(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨(R Z2679 u124 124),(R Z7718 u104 104),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u1 Z207 1),Z3795,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u87 Z1187 87),(R Z5146 u78 78),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2062,(R (R Z6784 u30 30) u94 94),Z2062,Z2062⟩,Z2840⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4352 u22 22),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u27 Z1362 27),Z5399,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u45 Z2301 45),(R (R Z7187 u16 16) u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u45 Z3121 45)⟩,⟨⟨Z612,(R Z4763 u78 78),Z612,Z612⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5741,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2508 113),(R (R Z7402 u30 30) u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3633,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1002,Z5024,Z1002,Z1002⟩,⟨Z1946,(R (R Z5863 u60 60) u124 124),Z1946,Z1946⟩,⟨Z2734,(R (R Z7769 u30 30) u94 94),Z2734,Z2734⟩⟩,⟨⟨Z269,Z3842,Z269,Z269⟩,⟨Z1221,(R Z5163 u78 78),Z1221,Z1221⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6848 u30 30) u94 94),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2877⟩,⟨⟨Z466,Z4574,Z466,Z466⟩,⟨Z1425,(R Z5458 u22 22),Z1425,Z1425⟩,⟨(R u109 Z2323 109),Z7276,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R Z693 u16 16),Z4827,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5759,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2527 49),Z7466,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3392⟩⟩,⟨⟨⟨Z161,Z3684,Z161,Z161⟩,⟨Z1031,(R Z5079 u78 78),Z1031,Z1031⟩,⟨(R Z1992 u104 104),(R (R (R Z6457 u30 30) u88 88) u94 94),(R Z1992 u104 104),(R Z1992 u104 104)⟩,⟨Z2776,(R (R (R Z7790 u30 30) u64 64) u94 94),Z2776,Z2776⟩⟩,⟨⟨Z300,Z3884,Z300,Z300⟩,⟨Z1305,(R Z5183 u78 78),Z1305,Z1305⟩,⟨(R u43 Z2212 43),(R Z6928 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z2963⟩,⟨⟨Z499,(R (R Z4640 u60 60) u124 124),Z499,Z499⟩,⟨Z1504,Z5606,Z1504,Z1504⟩,⟨(R u45 Z2339 45),(R (R (R (R Z7334 u16 16) u30 30) u88 88) u94 94),(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R (R Z3236 u47 47) u64 64)⟩,⟨⟨(R (R Z826 u78 78) u79 79),Z4868,(R (R Z826 u78 78) u79 79),(R (R Z826 u78 78) u79 79)⟩,⟨Z1779,(R (R Z5783 u60 60) u124 124),Z1779,Z1779⟩,⟨Z2574,(R Z7560 u64 64),Z2574,Z2574⟩,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3463,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4876,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u43 Z1789 43),Z5789,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2591 49),(R (R Z7600 u30 30) u94 94),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z172,Z3708,Z172,Z172⟩,⟨(R Z1040 u88 88),(R (R (R Z5085 u60 60) u78 78) u124 124),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2000,(R (R (R Z6577 u30 30) u94 94) u104 104),Z2000,Z2000⟩,⟨Z2781,(R (R (R Z7796 u30 30) u64 64) u94 94),Z2781,Z2781⟩⟩,⟨⟨(R u87 Z329 87),(R (R Z4040 u60 60) u124 124),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1311,(R Z5188 u78 78),Z1311,Z1311⟩,⟨(R (R u43 (R Z2225 u11 11) 43) u47 47),(R (R Z6976 u88 88) u104 104),(R (R u43 (R Z2225 u11 11) 43) u47 47),(R (R u43 (R Z2225 u11 11) 43) u47 47)⟩,Z2979⟩,⟨⟨(R Z507 u78 78),Z4696,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1513 u94 94),(R (R Z5635 u60 60) u124 124),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2361 109),(R (R Z7340 u16 16) u88 88),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3252⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3524,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z924,(R Z4917 u78 78),Z924,Z924⟩,⟨Z1859,Z5818,Z1859,Z1859⟩,⟨Z2660,(R Z7665 u88 88),Z2660,Z2660⟩⟩,⟨⟨Z188,Z3759,Z188,Z188⟩,⟨Z1128,(R Z5121 u78 78),Z1128,Z1128⟩,⟨Z2051,(R (R Z6739 u30 30) u94 94),Z2051,Z2051⟩,Z2819⟩,⟨⟨Z366,(R (R (R Z4179 u60 60) u78 78) u124 124),Z366,Z366⟩,⟨Z1343,Z5375,Z1343,Z1343⟩,⟨(R u43 Z2247 43),(R Z7136 u64 64),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u43 (R u27 Z3019 27) 43)⟩,⟨⟨Z594,Z4745,Z594,Z594⟩,⟨(R u87 Z1600 87),Z5719,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R Z2483 u104 104),(R Z7379 u16 16),(R Z2483 u104 104),(R Z2483 u104 104)⟩,Z3310⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3589,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z991,Z4990,Z991,Z991⟩,⟨(R u45 Z1892 45),(R (R Z5851 u60 60) u124 124),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2694 49),(R (R Z7737 u30 30) u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3813,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1192 87),(R Z5151 u78 78),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2067,(R (R Z6797 u30 30) u94 94),Z2067,Z2067⟩,Z2847⟩,⟨⟨(R Z429 u11 11),(R (R Z4458 u60 60) u124 124),(R Z429 u11 11),(R Z429 u11 11)⟩,⟨(R u27 (R Z1383 u11 11) 27),Z5410,(R u27 (R Z1383 u11 11) 27),(R u27 (R Z1383 u11 11) 27)⟩,⟨(R u45 Z2311 45),(R (R Z7237 u64 64) u88 88),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u109 Z3143 109)⟩,⟨⟨Z617,Z4786,Z617,Z617⟩,⟨(R (R Z1672 u88 88) u94 94),Z5746,(R (R Z1672 u88 88) u94 94),(R (R Z1672 u88 88) u94 94)⟩,⟨(R u113 Z2513 113),(R Z7429 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3652,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1007,Z5043,Z1007,Z1007⟩,⟨Z1959,(R (R Z5869 u60 60) u124 124),Z1959,Z1959⟩,⟨(R Z2757 u22 22),(R (R (R Z7775 u30 30) u64 64) u94 94),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨Z277,Z3873,Z277,Z277⟩,⟨(R Z1226 u23 23),(R (R (R Z5169 u60 60) u78 78) u124 124),(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨Z2178,(R Z6862 u64 64),Z2178,Z2178⟩,(R (R Z2892 u88 88) u104 104)⟩,⟨⟨Z475,Z4592,Z475,Z475⟩,⟨Z1453,(R (R (R Z5485 u22 22) u60 60) u124 124),Z1453,Z1453⟩,⟨(R u109 Z2328 109),(R Z7299 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3201⟩,⟨⟨(R (R (R u15 (R Z746 u11 11) 15) u16 16) u47 47),(R (R Z4856 u60 60) u124 124),(R (R (R u15 (R Z746 u11 11) 15) u16 16) u47 47),(R (R (R u15 (R Z746 u11 11) 15) u16 16) u47 47)⟩,⟨Z1744,(R (R Z5765 u60 60) u124 124),Z1744,Z1744⟩,⟨(R u49 Z2532 49),(R Z7507 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3488,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4886 u60 60) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u107 Z1818 107),Z5797,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2605 113),(R (R (R Z7634 u30 30) u88 88) u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z176,Z3715,Z176,Z176⟩,⟨(R (R Z1064 u22 22) u23 23),(R (R Z5091 u22 22) u78 78),(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨(R Z2018 u47 47),(R (R (R Z6600 u30 30) u64 64) u94 94),(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨Z2785,(R Z7806 u104 104),Z2785,Z2785⟩⟩,⟨⟨(R u87 Z336 87),(R (R Z4109 u60 60) u124 124),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1321,(R Z5192 u78 78),Z1321,Z1321⟩,⟨(R u107 Z2229 107),Z6993,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z2991⟩,⟨⟨(R u107 Z542 107),(R (R Z4700 u60 60) u124 124),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1517 u94 94),(R (R Z5644 u60 60) u124 124),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R (R Z7362 u16 16) u30 30) u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3261⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3547,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z931,Z4939,Z931,Z931⟩,⟨Z1867,(R (R Z5829 u60 60) u124 124),Z1867,Z1867⟩,⟨Z2667,(R (R (R Z7677 u64 64) u88 88) u104 104),Z2667,Z2667⟩⟩,⟨⟨Z192,Z3763,Z192,Z192⟩,⟨(R (R Z1143 u88 88) u94 94),(R Z5126 u78 78),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z2055,(R (R (R Z6770 u16 16) u30 30) u94 94),Z2055,Z2055⟩,(R u87 Z2823 87)⟩,⟨⟨(R Z378 u16 16),Z4296,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1353,Z5380,Z1353,Z1353⟩,⟨(R u107 Z2270 107),(R Z7160 u104 104),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3105⟩,⟨⟨Z602,(R Z4752 u78 78),Z602,Z602⟩,⟨(R (R Z1621 u79 79) u91 91),(R (R Z5729 u60 60) u124 124),(R (R Z1621 u79 79) u91 91),(R (R Z1621 u79 79) u91 91)⟩,⟨(R u49 Z2490 49),(R Z7388 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R Z3315 u124 124)⟩⟩,⟨⟨⟨Z87,Z3596,Z87,Z87⟩,⟨Z995,Z5011,Z995,Z995⟩,⟨(R u109 Z1918 109),Z5856,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2714 113),(R Z7742 u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3820,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R u87 Z1196 87) u88 88),(R Z5155 u78 78),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R (R Z6820 u30 30) u88 88) u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2856⟩,⟨⟨(R u65 Z446 65),Z4532,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1413,(R (R Z5416 u60 60) u124 124),Z1413,Z1413⟩,⟨(R u109 Z2315 109),(R Z7256 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u45 (R u15 Z631 15) 45),Z4794,(R u45 (R u15 Z631 15) 45),(R u45 (R u15 Z631 15) 45)⟩,⟨(R Z1676 u88 88),(R (R Z5751 u60 60) u124 124),(R Z1676 u88 88),(R Z1676 u88 88)⟩,⟨(R u113 Z2518 113),(R (R Z7444 u30 30) u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3372⟩⟩,⟨⟨⟨Z141,Z3668,Z141,Z141⟩,⟨Z1018,(R (R Z5051 u60 60) u124 124),Z1018,Z1018⟩,⟨Z1967,Z5976,Z1967,Z1967⟩,⟨Z2769,(R (R (R Z7782 u30 30) u94 94) u104 104),Z2769,Z2769⟩⟩,⟨⟨Z289,Z3877,Z289,Z289⟩,⟨Z1279,(R Z5174 u78 78),Z1279,Z1279⟩,⟨Z2201,(R (R Z6892 u30 30) u94 94),Z2201,Z2201⟩,(R u113 Z2924 113)⟩,⟨⟨Z479,Z4608,Z479,Z479⟩,⟨(R (R Z1463 u91 91) u124 124),(R (R (R Z5496 u22 22) u60 60) u124 124),(R (R Z1463 u91 91) u124 124),(R (R Z1463 u91 91) u124 124)⟩,⟨(R u45 Z2332 45),(R (R Z7306 u16 16) u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3208 u94 94)⟩,⟨⟨(R (R u15 (R Z750 u11 11) 15) u47 47),Z4860,(R (R u15 (R Z750 u11 11) 15) u47 47),(R (R u15 (R Z750 u11 11) 15) u47 47)⟩,⟨Z1768,(R (R Z5771 u60 60) u124 124),Z1768,Z1768⟩,⟨(R u113 Z2552 113),Z7526,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3496,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z905 u22 22),(R (R Z4898 u60 60) u124 124),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1833,(R (R Z5804 u60 60) u124 124),Z1833,Z1833⟩,⟨(R u113 Z2616 113),(R (R Z7651 u64 64) u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z180,Z3722,Z180,Z180⟩,⟨(R u87 Z1071 87),(R (R Z5097 u22 22) u78 78),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2038,(R Z6715 u16 16),Z2038,Z2038⟩,⟨Z2793,(R (R Z7822 u64 64) u104 104),Z2793,Z2793⟩⟩,⟨⟨Z353,(R Z4128 u78 78),Z353,Z353⟩,⟨(R Z1328 u30 30),Z5363,(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨(R u107 Z2238 107),(R (R (R Z7008 u30 30) u64 64) u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R Z2995 u124 124)⟩,⟨⟨Z579,(R (R Z4722 u60 60) u124 124),Z579,Z579⟩,⟨Z1576,(R (R Z5651 u60 60) u124 124),Z1576,Z1576⟩,⟨(R (R Z2456 u47 47) u64 64),(R (R (R Z7366 u16 16) u30 30) u94 94),(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,Z3293⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3563,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z936,Z4950,Z936,Z936⟩,⟨Z1883,Z5838,Z1883,Z1883⟩,⟨(R Z2676 u124 124),(R (R Z7701 u30 30) u94 94),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u1 Z200 1),Z3773,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1147 u88 88) u94 94),(R Z5143 u78 78),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z2059,(R (R Z6778 u16 16) u64 64),Z2059,Z2059⟩,(R u87 Z2832 87)⟩,⟨⟨Z384,(R Z4318 u22 22),Z384,Z384⟩,⟨Z1357,(R (R Z5387 u60 60) u124 124),Z1357,Z1357⟩,⟨(R u107 Z2277 107),(R (R Z7182 u16 16) u104 104),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u45 Z3115 45)⟩,⟨⟨Z608,(R Z4759 u78 78),Z608,Z608⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5738,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2505 49),(R (R Z7397 u16 16) u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3618,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z999,Z5019,Z999,Z999⟩,⟨(R u109 Z1936 109),(R (R Z5860 u60 60) u124 124),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2725 113),(R Z7754 u104 104),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z258,Z3827,Z258,Z258⟩,⟨Z1218,(R Z5160 u78 78),Z1218,Z1218⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6840,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R Z2866 u64 64)⟩,⟨⟨Z460,(R (R Z4544 u60 60) u124 124),Z460,Z460⟩,⟨(R u27 Z1418 27),(R (R (R Z5440 u22 22) u60 60) u124 124),(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u109 Z2320 109),(R (R (R Z7264 u30 30) u64 64) u94 94),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u109 Z664 109),(R Z4806 u22 22),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5756,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2523 49),(R (R Z7453 u30 30) u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3380⟩⟩,⟨⟨⟨Z158,Z3677,Z158,Z158⟩,⟨Z1025,(R Z5075 u78 78),Z1025,Z1025⟩,⟨Z1989,Z6296,Z1989,Z1989⟩,⟨Z2773,(R (R Z7787 u30 30) u94 94),Z2773,Z2773⟩⟩,⟨⟨(R Z297 u78 78),Z3881,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1301 u91 91),(R Z5178 u78 78),(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨Z2205,(R (R Z6920 u16 16) u88 88),Z2205,Z2205⟩,Z2942⟩,⟨⟨Z488,Z4624,Z488,Z488⟩,⟨(R Z1489 u30 30),(R (R (R Z5507 u22 22) u60 60) u124 124),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 Z2336 45),(R (R Z7314 u16 16) u104 104),(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨Z823,(R (R Z4865 u60 60) u124 124),Z823,Z823⟩,⟨Z1774,Z5779,Z1774,Z1774⟩,⟨(R u113 Z2556 113),(R (R (R Z7538 u30 30) u64 64) u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3506,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z920,(R Z4908 u78 78),Z920,Z920⟩,⟨Z1850,(R (R Z5808 u60 60) u124 124),Z1850,Z1850⟩,⟨Z2634,(R (R (R Z7658 u30 30) u88 88) u94 94),Z2634,Z2634⟩⟩,⟨⟨Z184,Z3739,Z184,Z184⟩,⟨(R u87 Z1082 87),(R (R Z5101 u22 22) u78 78),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R Z2046 u104 104),(R Z6725 u104 104),(R Z2046 u104 104),(R Z2046 u104 104)⟩,(R Z2812 u23 23)⟩,⟨⟨Z359,(R Z4170 u78 78),Z359,Z359⟩,⟨Z1336,(R (R Z5370 u60 60) u124 124),Z1336,Z1336⟩,⟨Z2242,(R Z7033 u64 64),Z2242,Z2242⟩,(R u43 Z3011 43)⟩,⟨⟨(R (R Z588 u11 11) u16 16),Z4732,(R (R Z588 u11 11) u16 16),(R (R Z588 u11 11) u16 16)⟩,⟨(R u27 (R u15 Z1584 15) 27),Z5712,(R u27 (R u15 Z1584 15) 27),(R u27 (R u15 Z1584 15) 27)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R Z7370 u16 16),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,Z3300⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3574,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u87 Z981 87),Z4981,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1887,Z5843,Z1887,Z1887⟩,⟨(R Z2680 u124 124),(R Z7719 u104 104),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u1 Z211 1),Z3799,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u87 Z1188 87),(R Z5147 u78 78),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2063,Z6788,Z2063,Z2063⟩,Z2841⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R (R Z4357 u22 22) u60 60) u124 124),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u27 Z1365 27),(R (R Z5400 u60 60) u124 124),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u45 Z2306 45),(R (R Z7193 u30 30) u94 94),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u109 Z3134 109)⟩,⟨⟨Z613,(R Z4764 u78 78),Z613,Z613⟩,⟨Z1657,Z5742,Z1657,Z1657⟩,⟨(R u113 Z2509 113),Z7406,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3635,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1003,(R (R Z5026 u60 60) u124 124),Z1003,Z1003⟩,⟨Z1947,Z5865,Z1947,Z1947⟩,⟨Z2736,(R (R (R Z7770 u30 30) u94 94) u104 104),Z2736,Z2736⟩⟩,⟨⟨(R Z270 u22 22),Z3854,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R (R Z1222 u22 22) u23 23),(R Z5165 u78 78),(R (R Z1222 u22 22) u23 23),(R (R Z1222 u22 22) u23 23)⟩,⟨Z2155,(R (R (R Z6850 u30 30) u94 94) u104 104),Z2155,Z2155⟩,(R Z2888 u88 88)⟩,⟨⟨Z469,Z4575,Z469,Z469⟩,⟨Z1427,(R (R (R Z5461 u22 22) u60 60) u124 124),Z1427,Z1427⟩,⟨(R u109 Z2324 109),(R Z7281 u104 104),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R Z3183 u30 30)⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4828,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5760,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2528 49),(R Z7474 u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3395⟩⟩,⟨⟨⟨Z162,Z3686,Z162,Z162⟩,⟨Z1035,(R Z5080 u78 78),Z1035,Z1035⟩,⟨(R Z1993 u104 104),(R Z6462 u88 88),(R Z1993 u104 104),(R Z1993 u104 104)⟩,⟨Z2777,(R (R Z7791 u30 30) u94 94),Z2777,Z2777⟩⟩,⟨⟨(R u15 Z309 15),Z3885,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1306 u91 91),(R (R (R Z5184 u60 60) u78 78) u124 124),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R u43 Z2213 43),(R Z6947 u88 88),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2964⟩,⟨⟨Z500,Z4656,Z500,Z500⟩,⟨Z1506,Z5611,Z1506,Z1506⟩,⟨(R u109 Z2356 109),(R (R Z7335 u16 16) u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R Z3237 u47 47)⟩,⟨⟨(R (R Z827 u78 78) u79 79),Z4869,(R (R Z827 u78 78) u79 79),(R (R Z827 u78 78) u79 79)⟩,⟨Z1780,Z5784,Z1780,Z1780⟩,⟨(R u49 Z2576 49),(R Z7563 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3464,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4879,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u43 Z1792 43),Z5791,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2602 113),(R (R Z7603 u30 30) u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z173,Z3710,Z173,Z173⟩,⟨(R Z1041 u88 88),(R Z5086 u78 78),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2006,(R (R Z6594 u30 30) u94 94),Z2006,Z2006⟩,⟨Z2782,Z7801,Z2782,Z2782⟩⟩,⟨⟨Z330,Z4048,Z330,Z330⟩,⟨Z1315,(R Z5189 u78 78),Z1315,Z1315⟩,⟨(R u107 Z2226 107),(R Z6977 u88 88),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z2982⟩,⟨⟨(R Z508 u78 78),(R (R Z4697 u60 60) u124 124),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1514 u94 94),(R (R Z5640 u60 60) u124 124),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 Z2363 109),(R (R (R Z7342 u16 16) u64 64) u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3255⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3525,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z926,(R (R (R Z4918 u60 60) u78 78) u124 124),Z926,Z926⟩,⟨Z1862,Z5819,Z1862,Z1862⟩,⟨Z2661,(R (R Z7666 u64 64) u88 88),Z2661,Z2661⟩⟩,⟨⟨Z189,Z3760,Z189,Z189⟩,⟨Z1131,(R Z5123 u78 78),Z1131,Z1131⟩,⟨Z2052,Z6740,Z2052,Z2052⟩,(R u87 Z2820 87)⟩,⟨⟨Z369,(R (R (R Z4180 u60 60) u78 78) u124 124),Z369,Z369⟩,⟨Z1347,Z5377,Z1347,Z1347⟩,⟨(R u43 Z2249 43),(R (R Z7137 u30 30) u94 94),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u107 Z3037 107)⟩,⟨⟨Z596,(R (R Z4748 u60 60) u124 124),Z596,Z596⟩,⟨Z1602,(R (R Z5722 u60 60) u124 124),Z1602,Z1602⟩,⟨Z2484,(R Z7380 u16 16),Z2484,Z2484⟩,(R Z3311 u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3591,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z992,Z5006,Z992,Z992⟩,⟨(R u45 Z1899 45),Z5853,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2708 113),(R (R Z7739 u30 30) u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3816,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1193 87),(R Z5152 u78 78),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2068,Z6801,Z2068,Z2068⟩,Z2850⟩,⟨⟨(R u65 Z434 65),(R (R Z4459 u60 60) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u27 (R Z1384 u11 11) 27),Z5411,(R u27 (R Z1384 u11 11) 27),(R u27 (R Z1384 u11 11) 27)⟩,⟨(R (R u45 Z2312 45) u47 47),(R (R Z7239 u30 30) u94 94),(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,(R u109 Z3145 109)⟩,⟨⟨Z618,Z4788,Z618,Z618⟩,⟨(R (R Z1673 u88 88) u94 94),(R (R Z5747 u60 60) u124 124),(R (R Z1673 u88 88) u94 94),(R (R Z1673 u88 88) u94 94)⟩,⟨(R u113 Z2514 113),(R (R Z7433 u64 64) u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3653,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1008,(R (R Z5044 u60 60) u124 124),Z1008,Z1008⟩,⟨Z1962,(R (R Z5870 u60 60) u124 124),Z1962,Z1962⟩,⟨Z2762,(R (R (R Z7776 u30 30) u94 94) u104 104),Z2762,Z2762⟩⟩,⟨⟨Z283,Z3874,Z283,Z283⟩,⟨(R Z1227 u22 22),(R Z5170 u78 78),(R Z1227 u22 22),(R Z1227 u22 22)⟩,⟨Z2196,(R Z6877 u64 64),Z2196,Z2196⟩,Z2893⟩,⟨⟨Z476,Z4596,Z476,Z476⟩,⟨Z1456,(R Z5490 u22 22),Z1456,Z1456⟩,⟨Z2329,(R Z7300 u16 16),Z2329,Z2329⟩,Z3205⟩,⟨⟨(R (R (R u15 (R Z747 u11 11) 15) u16 16) u47 47),Z4857,(R (R (R u15 (R Z747 u11 11) 15) u16 16) u47 47),(R (R (R u15 (R Z747 u11 11) 15) u16 16) u47 47)⟩,⟨Z1754,Z5766,Z1754,Z1754⟩,⟨(R u113 Z2549 113),(R (R Z7511 u64 64) u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3489,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4891 u60 60) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u107 Z1819 107),Z5798,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2612 113),(R (R (R Z7643 u30 30) u88 88) u94 94),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z177,Z3716,Z177,Z177⟩,⟨(R (R Z1065 u22 22) u23 23),(R (R Z5093 u22 22) u78 78),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨(R Z2020 u47 47),(R Z6629 u104 104),(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨Z2786,(R (R Z7807 u64 64) u104 104),Z2786,Z2786⟩⟩,⟨⟨(R u87 Z342 87),(R (R Z4110 u60 60) u124 124),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1322,(R (R (R Z5324 u22 22) u60 60) u124 124),Z1322,Z1322⟩,⟨(R u107 Z2230 107),(R (R Z7001 u30 30) u94 94),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z2992⟩,⟨⟨(R u107 Z547 107),Z4704,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1572,Z5646,Z1572,Z1572⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R (R Z7363 u16 16) u30 30) u94 94),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3262⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3550,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z932,Z4946,Z932,Z932⟩,⟨Z1873,(R (R Z5832 u60 60) u124 124),Z1873,Z1873⟩,⟨Z2670,(R (R Z7681 u64 64) u88 88),Z2670,Z2670⟩⟩,⟨⟨Z193,Z3764,Z193,Z193⟩,⟨(R Z1144 u88 88),(R Z5138 u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2056,(R Z6771 u16 16),Z2056,Z2056⟩,(R u87 Z2828 87)⟩,⟨⟨(R Z379 u16 16),Z4299,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R Z1354 u94 94),Z5381,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u107 Z2272 107),(R (R Z7162 u64 64) u104 104),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u45 Z3108 45)⟩,⟨⟨Z603,(R (R Z4753 u22 22) u78 78),Z603,Z603⟩,⟨Z1625,Z5732,Z1625,Z1625⟩,⟨(R u49 Z2491 49),(R Z7389 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩,(R Z3316 u124 124)⟩⟩,⟨⟨⟨Z88,Z3613,Z88,Z88⟩,⟨Z996,Z5014,Z996,Z996⟩,⟨(R u109 Z1924 109),(R (R Z5857 u60 60) u124 124),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2718 113),Z7743,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3823,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R u87 Z1197 87) u88 88),(R Z5156 u78 78),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨(R u45 (R u43 Z2113 43) 45),(R Z6824 u88 88),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,Z2859⟩,⟨⟨(R u65 Z449 65),(R (R Z4541 u60 60) u124 124),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u27 Z1414 27),(R Z5432 u22 22),(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u109 Z2316 109),(R (R Z7257 u30 30) u94 94),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3153⟩,⟨⟨(R u45 (R u15 Z633 15) 45),Z4795,(R u45 (R u15 Z633 15) 45),(R u45 (R u15 Z633 15) 45)⟩,⟨(R (R Z1677 u88 88) u94 94),Z5752,(R (R Z1677 u88 88) u94 94),(R (R Z1677 u88 88) u94 94)⟩,⟨(R u113 Z2519 113),Z7445,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3373⟩⟩,⟨⟨⟨Z146,Z3671,Z146,Z146⟩,⟨Z1019,Z5053,Z1019,Z1019⟩,⟨Z1969,(R Z5984 u88 88),Z1969,Z1969⟩,⟨Z2770,(R (R (R Z7783 u30 30) u94 94) u104 104),Z2770,Z2770⟩⟩,⟨⟨Z292,Z3878,Z292,Z292⟩,⟨Z1286,(R (R (R Z5175 u60 60) u78 78) u124 124),Z1286,Z1286⟩,⟨Z2202,(R Z6895 u104 104),Z2202,Z2202⟩,(R u113 Z2928 113)⟩,⟨⟨Z480,(R (R Z4609 u60 60) u124 124),Z480,Z480⟩,⟨(R (R Z1464 u91 91) u124 124),(R (R (R Z5500 u22 22) u60 60) u124 124),(R (R Z1464 u91 91) u124 124),(R (R Z1464 u91 91) u124 124)⟩,⟨(R u45 Z2333 45),(R (R Z7308 u16 16) u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R Z3209 u94 94)⟩,⟨⟨Z820,Z4861,Z820,Z820⟩,⟨Z1770,Z5775,Z1770,Z1770⟩,⟨(R u113 Z2553 113),(R Z7530 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3498,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z906 u22 22),(R (R Z4901 u60 60) u124 124),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1837,Z5805,Z1837,Z1837⟩,⟨(R u113 Z2617 113),(R (R (R Z7652 u30 30) u88 88) u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z181,Z3733,Z181,Z181⟩,⟨(R u87 Z1072 87),(R (R Z5098 u22 22) u78 78),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2041,Z6717,Z2041,Z2041⟩,⟨Z2795,(R Z7826 u64 64),Z2795,Z2795⟩⟩,⟨⟨Z354,(R (R Z4132 u22 22) u78 78),Z354,Z354⟩,⟨(R Z1329 u30 30),Z5364,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u107 Z2239 107),Z7014,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R Z2996 u124 124)⟩,⟨⟨Z585,(R (R Z4724 u60 60) u124 124),Z585,Z585⟩,⟨(R u27 (R u15 Z1578 15) 27),Z5708,(R u27 (R u15 Z1578 15) 27),(R u27 (R u15 Z1578 15) 27)⟩,⟨(R (R Z2457 u16 16) u47 47),(R (R (R Z7367 u16 16) u30 30) u94 94),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,Z3294⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3566,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z959 u23 23),Z4951,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R Z1884 u104 104),Z5839,(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨Z2677,(R (R Z7703 u30 30) u94 94),Z2677,Z2677⟩⟩,⟨⟨(R u1 Z201 1),Z3793,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u87 Z1185 87),(R Z5144 u78 78),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2060,Z6779,Z2060,Z2060⟩,(R u87 Z2833 87)⟩,⟨⟨Z390,(R Z4326 u22 22),Z390,Z390⟩,⟨(R Z1358 u94 94),Z5393,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u45 Z2299 45),(R Z7185 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u45 Z3117 45)⟩,⟨⟨Z610,(R Z4760 u78 78),Z610,Z610⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5739,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2506 113),(R Z7399 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3322⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3619,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1000,Z5020,Z1000,Z1000⟩,⟨Z1939,(R (R Z5861 u60 60) u124 124),Z1939,Z1939⟩,⟨(R u113 Z2726 113),(R Z7755 u104 104),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z262,Z3830,Z262,Z262⟩,⟨Z1219,(R Z5161 u78 78),Z1219,Z1219⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6843,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2867⟩,⟨⟨Z463,Z4554,Z463,Z463⟩,⟨(R u27 Z1419 27),(R Z5442 u22 22),(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R u109 Z2321 109),(R Z7271 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R (R Z665 u78 78) u79 79),(R Z4808 u22 22),(R (R Z665 u78 78) u79 79),(R (R Z665 u78 78) u79 79)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5757,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2525 49),(R (R Z7459 u30 30) u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3382⟩⟩,⟨⟨⟨Z159,Z3680,Z159,Z159⟩,⟨Z1029,(R Z5077 u78 78),Z1029,Z1029⟩,⟨(R Z1990 u104 104),(R Z6304 u88 88),(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨Z2774,(R (R Z7788 u30 30) u94 94),Z2774,Z2774⟩⟩,⟨⟨(R Z298 u78 78),Z3882,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1302 u91 91),(R (R (R Z5180 u60 60) u78 78) u124 124),(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨Z2206,(R (R (R Z6923 u16 16) u30 30) u94 94),Z2206,Z2206⟩,Z2946⟩,⟨⟨Z489,Z4636,Z489,Z489⟩,⟨(R Z1490 u30 30),Z5603,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u45 Z2337 45),(R (R Z7319 u16 16) u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R (R Z824 u78 78) u79 79),Z4866,(R (R Z824 u78 78) u79 79),(R (R Z824 u78 78) u79 79)⟩,⟨Z1775,(R (R Z5780 u60 60) u124 124),Z1775,Z1775⟩,⟨(R u113 Z2557 113),Z7544,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3517,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z921,(R Z4910 u78 78),Z921,Z921⟩,⟨Z1853,(R (R Z5811 u60 60) u124 124),Z1853,Z1853⟩,⟨Z2647,(R (R (R (R Z7659 u30 30) u64 64) u88 88) u94 94),Z2647,Z2647⟩⟩,⟨⟨Z185,Z3741,Z185,Z185⟩,⟨(R u87 Z1083 87),(R Z5116 u78 78),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R Z2047 u104 104),Z6726,(R Z2047 u104 104),(R Z2047 u104 104)⟩,Z2815⟩,⟨⟨Z360,(R Z4172 u78 78),Z360,Z360⟩,⟨Z1337,Z5371,Z1337,Z1337⟩,⟨(R u43 Z2243 43),(R (R Z7056 u16 16) u88 88),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u43 (R u27 Z3015 27) 43)⟩,⟨⟨(R Z589 u11 11),(R Z4733 u78 78),(R Z589 u11 11),(R Z589 u11 11)⟩,⟨(R u27 Z1585 27),Z5713,(R u27 Z1585 27),(R u27 Z1585 27)⟩,⟨Z2477,(R (R Z7371 u16 16) u104 104),Z2477,Z2477⟩,Z3304⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3575,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z986 u91 91),Z4983,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R Z1888 u104 104),(R (R Z5844 u60 60) u124 124),(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨(R u49 Z2682 49),(R (R Z7722 u64 64) u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3800,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u87 Z1189 87),(R Z5148 u78 78),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2064,(R Z6792 u64 64),Z2064,Z2064⟩,Z2843⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R (R Z4358 u22 22) u60 60) u124 124),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u27 Z1367 27),(R (R Z5405 u60 60) u124 124),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u45 Z2308 45),(R (R (R Z7229 u30 30) u88 88) u94 94),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u109 Z3137 109)⟩,⟨⟨Z614,(R (R (R Z4765 u60 60) u78 78) u124 124),Z614,Z614⟩,⟨Z1658,Z5743,Z1658,Z1658⟩,⟨(R u113 Z2510 113),(R Z7410 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3637,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1004,(R (R Z5033 u60 60) u124 124),Z1004,Z1004⟩,⟨Z1953,(R (R Z5866 u60 60) u124 124),Z1953,Z1953⟩,⟨Z2746,(R (R Z7771 u30 30) u94 94),Z2746,Z2746⟩⟩,⟨⟨(R Z271 u22 22),Z3861,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R (R Z1223 u22 22) u23 23),(R Z5166 u78 78),(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨Z2175,(R (R Z6854 u30 30) u94 94),Z2175,Z2175⟩,(R (R Z2889 u88 88) u104 104)⟩,⟨⟨Z471,Z4576,Z471,Z471⟩,⟨Z1430,(R (R (R Z5470 u22 22) u60 60) u124 124),Z1430,Z1430⟩,⟨(R u109 Z2325 109),Z7285,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R Z4835 u60 60) u124 124),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1731,Z5761,Z1731,Z1731⟩,⟨(R u49 Z2529 49),(R Z7482 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3399⟩⟩,⟨⟨⟨Z163,Z3688,Z163,Z163⟩,⟨(R Z1036 u88 88),(R Z5081 u78 78),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1994,(R (R Z6492 u64 64) u88 88),Z1994,Z1994⟩,⟨Z2778,(R (R Z7792 u30 30) u94 94),Z2778,Z2778⟩⟩,⟨⟨(R u15 Z315 15),Z3886,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1307,(R Z5185 u78 78),Z1307,Z1307⟩,⟨(R u43 Z2216 43),Z6954,(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z2965⟩,⟨⟨Z501,(R (R Z4664 u60 60) u124 124),Z501,Z501⟩,⟨Z1507,(R (R Z5614 u60 60) u124 124),Z1507,Z1507⟩,⟨(R u109 Z2357 109),(R (R (R Z7337 u16 16) u88 88) u104 104),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3239⟩,⟨⟨(R Z828 u79 79),Z4870,(R Z828 u79 79),(R Z828 u79 79)⟩,⟨Z1781,Z5785,Z1781,Z1781⟩,⟨(R u49 Z2579 49),(R Z7565 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3458⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35599 ok35599)
