import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s31457 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227941) (lf 116009617260582) (lf 57349)) (node (lf 319523) (lf 954862087988478004) (lf 8560054952304818077732) (lf 319523)) (node (lf 15503777927) (lf 94561892663324) (lf 15503777927) (lf 15503777927)) (node (lf 1990887) (lf 139650057355316) (lf 1990887) (lf 1990887))) (node (node (lf 79791760605869320014209030) (lf 3457359) (lf 7231754255613330292744) (lf 79791760605869320014209030)) (node (lf 10994736881380184383522) (lf 9663905808) (lf 1044949469739221040) (lf 10994736881380184383522)) (node (lf 100949364644900102929432590) (lf 1144027563506122780) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 136904835670185) (lf 7379562419573154644020) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 17043571204103) (lf 3441023) (lf 6272631652368769122316) (lf 17043571204103)) (node (lf 7852171285) (lf 10200776728) (lf 7852171285) (lf 7852171285)) (node (lf 102762974726248130400632900) (lf 139646432919582) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507124957392) (lf 8265060184905422045248) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 117110136316053) (lf 139648916504604) (lf 127552879132686) (lf 117110136316053)) (node (lf 4362444829) (lf 9371756720948718764056) (lf 4362444829) (lf 4362444829)) (node (lf 1007691) (lf 9371954888128416448552) (lf 1007691) (lf 1007691)) (node (lf 2056435) (lf 950350790235832332) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1335435) (lf 3260721) (lf 1044957720505810986) (lf 1335435)) (node (lf 99517413499013) (lf 116561319460922) (lf 8781532974780047196196) (lf 99517413499013)) (node (lf 99135754527527676485861384) (lf 16107044892) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16443580645) (lf 16107044922) (lf 16443580645) (lf 16443580645))) (node (node (lf 7379382255801213173892) (lf 3318163) (lf 738665108900970504) (lf 7379382255801213173892)) (node (lf 3020201997) (lf 1116971880478392336) (lf 13959299128) (lf 3020201997)) (node (lf 44535523123217) (lf 1144006672784883742) (lf 44535523123217) (lf 44535523123217)) (node (lf 1974507) (lf 9371954894725486215220) (lf 1974507) (lf 1974507))) (node (node (lf 26939175854089) (lf 878307490117713936) (lf 801717702841729036) (lf 26939175854089)) (node (lf 93696104703966975552176150) (lf 810731499300306968) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 974919) (lf 1117005965339246622) (lf 974919) (lf 974919)) (node (lf 16443662549) (lf 7822347338732888768584) (lf 16443662549) (lf 16443662549))) (node (node (lf 10268893319) (lf 116559171977246) (lf 107762072190996) (lf 10268893319)) (node (lf 69823216672799) (lf 1143997876692008984) (lf 69823216672799) (lf 69823216672799)) (node (lf 9224371956932425629850) (lf 8264952087519248678956) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1148553160883421374) (lf 116009215311886) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 9463472261) (lf 3178813) (lf 1826864) (lf 9463472261)) (node (lf 1384489) (lf 1144019866924613667) (lf 127554489745446) (lf 1384489)) (node (lf 7181279307) (lf 900819985864507420) (lf 7181279307) (lf 7181279307)) (node (lf 16040927463) (lf 116561923440716) (lf 16040927463) (lf 16040927463))) (node (node (lf 10403045515) (lf 3309929) (lf 1044909887320358920) (lf 10403045515)) (node (lf 11216124835161333661736) (lf 9371720687753653223440) (lf 130857453863016) (lf 11216124835161333661736)) (node (lf 114912858316945) (lf 12885426206) (lf 114912858316945) (lf 114912858316945)) (node (lf 69826572574823) (lf 9371900852629469298742) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 114909770817679) (lf 83567380480024) (lf 8781587004781436207116) (lf 114909770817679)) (node (lf 35737953558553) (lf 7822176175558769311768) (lf 35737953558553) (lf 35737953558553)) (node (lf 1630359) (lf 109962437656616) (lf 1630359) (lf 1630359)) (node (lf 16712130803) (lf 9150593983432754987092) (lf 16712130803) (lf 16712130803))) (node (node (lf 88520954912905) (lf 954870334929666092) (lf 11409817642) (lf 88520954912905)) (node (lf 565315) (lf 8855446045267516456984) (lf 565315) (lf 565315)) (node (lf 778319) (lf 7527172396562072010796) (lf 778319) (lf 778319)) (node (lf 3326217) (lf 116008409301012) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4765048839) (lf 3293509) (lf 1071979319612260414) (lf 4765048839)) (node (lf 57727112224777) (lf 1008919579315667022) (lf 8560172049193664806954) (lf 57727112224777)) (node (lf 12249052440094493458444) (lf 1008911876090232860) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 66527500509225) (lf 136355548954736) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 81000834017453136398098442) (lf 3252619) (lf 720654015100207116) (lf 81000834017453136398098442)) (node (lf 1089971177462849698) (lf 1008885487811117072) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 8855446076609906966728) (lf 1116991671687872542) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1144046262788341966) (lf 1080977167783411770) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 12013707411) (lf 548892) (lf 7231889366900686536718) (lf 12013707411)) (node (lf 94300641436780481776877592) (lf 112160387203096) (lf 94300641436780481776877592) (lf 94300641436780481776877592)) (node (lf 16711885013) (lf 7379562412976084877352) (lf 16711885013) (lf 16711885013)) (node (lf 13872496543863466033208) (lf 950357387037261832) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10478164980977407000588) (lf 13087801408) (lf 13959954512) (lf 10478164980977407000588)) (node (lf 112713432342661) (lf 136347495153692) (lf 112713432342661) (lf 112713432342661)) (node (lf 1013431976714764448) (lf 8855446056262632734764) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3424537) (lf 1310803) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 155659) (lf 3162407) (lf 950373881725190182) (lf 155659)) (node (lf 1368227) (lf 1144013269854871604) (lf 855774093315014692) (lf 1368227)) (node (lf 40136939708425) (lf 1080958476085461020) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925315) (lf 112162400469046) (lf 1925315) (lf 1925315))) (node (node (lf 110510650499207) (lf 3391829) (lf 6124958618387998687240) (lf 110510650499207)) (node (lf 1053936882281627786) (lf 1008885487810871312) (lf 15972810800) (lf 1053936882281627786)) (node (lf 8781650092566125297862) (lf 1144037459110920220) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9150666052579047833768) (lf 8855301945472603127860) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 9961593089371192508422) (lf 878285499884830736) (lf 8560027917512914272268) (lf 9961593089371192508422)) (node (lf 134702322458773) (lf 864774695634042904) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002018649834406084) (lf 954868679756480542) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16443662515) (lf 8265069192104676802624) (lf 16443662515) (lf 16443662515))) (node (node (lf 954862087250813074) (lf 94568939094046) (lf 738671706507608084) (lf 954862087250813074)) (node (lf 1423169371576303644) (lf 7822239225953552613400) (lf 1423169371576303644) (lf 1423169371576303644)) (node (lf 1827037) (lf 105564659515436) (lf 1827037) (lf 1827037)) (node (lf 2056437) (lf 950357387305697292) (lf 2056437) (lf 2056437)))) (node (node (node (lf 7158066364012550996100) (lf 3195187) (lf 14966669354) (lf 7158066364012550996100)) (node (lf 8412526040113556504708) (lf 918841539252813888) (lf 134151425392676) (lf 8412526040113556504708)) (node (lf 114912455598217) (lf 98959939239964) (lf 114912455598217) (lf 114912455598217)) (node (lf 1876165) (lf 112163071557696) (lf 1876165) (lf 1876165))) (node (node (lf 7379454317793767399556) (lf 3473761) (lf 90169080578056) (lf 7379454317793767399556)) (node (lf 11611185293) (lf 7600815242275805528080) (lf 7674728344649111994430) (lf 11611185293)) (node (lf 53331750395977) (lf 94561892663326) (lf 53331750395977) (lf 53331750395977)) (node (lf 1974501) (lf 1008906378532044854) (lf 1974501) (lf 1974501))) (node (node (lf 44531361882121) (lf 1144021517400522768) (lf 936825693676109836) (lf 44531361882121)) (node (lf 135802505322675) (lf 918817891967811608) (lf 135802505322675) (lf 135802505322675)) (node (lf 1777875) (lf 1144030862041055262) (lf 1777875) (lf 1777875)) (node (lf 16712114389) (lf 8855446071655795523656) (lf 16712114389) (lf 16712114389))) (node (node (lf 819738705199775878) (lf 131954482479134) (lf 130851816718356) (lf 819738705199775878)) (node (lf 17047224511) (lf 7822284261949826400280) (lf 17047224511) (lf 17047224511)) (node (lf 6510321693) (lf 7527091331768779194412) (lf 6510321693) (lf 6510321693)) (node (lf 3227907) (lf 122605076414478) (lf 3227907) (lf 3227907)))) (node (node (node (lf 10000375941) (lf 3326269) (lf 1071979318806954034) (lf 10000375941)) (node (lf 57727112241189) (lf 918844288233209928) (lf 855777391849898026) (lf 57727112241189)) (node (lf 13893214411) (lf 1116992771199516700) (lf 13893214411) (lf 13893214411)) (node (lf 16577847527) (lf 116562057658446) (lf 16577847527) (lf 16577847527))) (node (node (lf 13624500363) (lf 3285391) (lf 1044909887320424456) (lf 13624500363)) (node (lf 91882494649641645356941328) (lf 105562780467216) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 132506252353743) (lf 14227767326) (lf 132506252353743) (lf 132506252353743)) (node (lf 13503584177088541573198) (lf 900825483422728250) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 114909770817673) (lf 900827138058944536) (lf 6272559595874242691086) (lf 114909770817673)) (node (lf 66524279136281) (lf 6641602569237720039448) (lf 66524279136281) (lf 66524279136281)) (node (lf 6510288981) (lf 131952670539816) (lf 6510288981) (lf 6510288981)) (node (lf 17114783987) (lf 950336496316022792) (lf 17114783987) (lf 17114783987))) (node (node (lf 720660063086346376) (lf 1144008874291871788) (lf 127554087092272) (lf 720660063086346376)) (node (lf 1630403) (lf 92361661333532) (lf 1630403) (lf 1630403)) (node (lf 1827023) (lf 9150485875051465343020) (lf 1827023) (lf 1827023)) (node (lf 3293453) (lf 14966489108) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13355786375) (lf 3424585) (lf 1071979320820219984) (lf 13355786375)) (node (lf 57728185999369) (lf 1144030866671910996) (lf 127554758180906) (lf 57728185999369)) (node (lf 14027432133) (lf 927851479636181020) (lf 14027432133) (lf 14027432133)) (node (lf 132506789404841) (lf 7084369478396991160372) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 112709673787531) (lf 3449251) (lf 639588116658765836) (lf 112709673787531)) (node (lf 1482805) (lf 8265006115321614434320) (lf 1482805) (lf 1482805)) (node (lf 8855446076609906933904) (lf 954863182198259742) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 62129856913457) (lf 1144030862041055290) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 46731190542357) (lf 100066497314844) (lf 936826793187737614) (lf 46731190542357)) (node (lf 8254906427) (lf 131951596797976) (lf 8254906427) (lf 8254906427)) (node (lf 15101272217) (lf 8265006128515753967656) (lf 15101272217) (lf 15101272217)) (node (lf 136905708437736) (lf 1044951121154342920) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 10551960982613777367054) (lf 14228676692) (lf 16375873652) (lf 10551960982613777367054)) (node (lf 8412634141899923931268) (lf 819747494782369820) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 876645) (lf 9372026947921477763116) (lf 876645) (lf 876645)) (node (lf 3375389) (lf 1004396186398179364) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1204357) (lf 3326247) (lf 1071979318001647654) (lf 1204357)) (node (lf 88255274414894044227608610) (lf 864791194952532022) (lf 11006246948) (lf 88255274414894044227608610)) (node (lf 44535120437257) (lf 12214255644) (lf 44535120437257) (lf 44535120437257)) (node (lf 1876069) (lf 136351656640566) (lf 1876069) (lf 1876069))) (node (node (lf 92918464454789) (lf 3359063) (lf 8781316786604770230280) (lf 92918464454789)) (node (lf 26941055131685) (lf 774698303697960976) (lf 104465550524466) (lf 26941055131685)) (node (lf 8781650092016033906830) (lf 11274616862) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1958123) (lf 9371846808334429126708) (lf 1958123) (lf 1958123))) (node (node (lf 927820697673220230) (lf 774708755769425936) (lf 6567806579146423091212) (lf 927820697673220230)) (node (lf 1098977826827436180) (lf 954846689523630104) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9003002017000365523092) (lf 1008916274136809502) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007157) (lf 8855392024062220468288) (lf 2007157) (lf 2007157))) (node (node (lf 1677910035) (lf 98966985670686) (lf 93468420816916) (lf 1677910035)) (node (lf 35738356244511) (lf 864774695634288664) (lf 35738356244511) (lf 35738356244511)) (node (lf 1810587) (lf 116559775957036) (lf 1810587) (lf 1810587)) (node (lf 14093884496544902529118) (lf 1044951121422778380) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 2483101701) (lf 3359031) (lf 122608297689136) (lf 2483101701)) (node (lf 100616656707719) (lf 954868685058244672) (lf 1044926379994775590) (lf 100616656707719)) (node (lf 8560262142083443769540) (lf 927840484519739420) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15369543845) (lf 131954281152576) (lf 15369543845) (lf 15369543845))) (node (node (lf 5033271307) (lf 3162467) (lf 765686706665242632) (lf 5033271307)) (node (lf 35737416605713) (lf 6715389541134645952528) (lf 130854635290686) (lf 35737416605713)) (node (lf 53331750395921) (lf 954857684640038942) (lf 53331750395921) (lf 53331750395921)) (node (lf 16174915757) (lf 7600923349557583544374) (lf 16174915757) (lf 16174915757))) (node (node (lf 10035389090457605750796) (lf 774708756306296856) (lf 7674647252368028483596) (lf 10035389090457605750796)) (node (lf 1107989974220161174) (lf 1080947480969068568) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1777815) (lf 1117024657037197342) (lf 1777815) (lf 1777815)) (node (lf 16443547861) (lf 8855446073854818779212) (lf 16443547861) (lf 16443547861))) (node (node (lf 10330428896601853558792) (lf 1008913530189774888) (lf 1071946882005975076) (lf 10330428896601853558792)) (node (lf 4362592313) (lf 7822320290746845429784) (lf 4362592313) (lf 4362592313)) (node (lf 15101305045) (lf 9150404810258172526636) (lf 15101305045) (lf 15101305045)) (node (lf 3326211) (lf 1071979316391034894) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13221666949) (lf 3473729) (lf 122609505796152) (lf 13221666949)) (node (lf 31338833174537) (lf 1080973874818842696) (lf 1071950177184907306) (lf 31338833174537)) (node (lf 8634004080183119200394) (lf 116553870163996) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15503777959) (lf 139651802185806) (lf 15503777959) (lf 15503777959))) (node (node (lf 42333143932939) (lf 3457393) (lf 7674701293364533772296) (lf 42333143932939)) (node (lf 63225878470707) (lf 136349106503696) (lf 63225878470707) (lf 63225878470707)) (node (lf 132505178579145) (lf 17046683678) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192058063) (lf 1008911876090232890) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 936836693155233932) (lf 1080971123154092056) (lf 10738581518) (lf 936836693155233932)) (node (lf 31339638497305) (lf 8264916047727113371672) (lf 31339638497305) (lf 31339638497305)) (node (lf 6510288969) (lf 8264952085320225423400) (lf 6510288969) (lf 6510288969)) (node (lf 16577781943) (lf 116009215262728) (lf 16577781943) (lf 16577781943))) (node (node (lf 972865490711134344) (lf 13087719478) (lf 104464342564920) (lf 972865490711134344)) (node (lf 55530505183301) (lf 100059182252060) (lf 55530505183301) (lf 55530505183301)) (node (lf 12986944728738600517712) (lf 8855355984270085161004) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3490065) (lf 14966587440) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1122313) (lf 3342667) (lf 15571083368) (lf 1122313)) (node (lf 128104447385737) (lf 1144046259834699888) (lf 114354578456624) (lf 128104447385737)) (node (lf 14832738445) (lf 954875276826345500) (lf 14832738445) (lf 14832738445)) (node (lf 136905372803301) (lf 864790088797077556) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 774698310208405636) (lf 3187075) (lf 6272559594774731063308) (lf 774698310208405636)) (node (lf 3557187621) (lf 8265042144118633463824) (lf 3557187621) (lf 3557187621)) (node (lf 679955) (lf 105557411708958) (lf 679955) (lf 679955)) (node (lf 1657386792662138928) (lf 1144046255204073530) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 83417800140907063963435012) (lf 109964249595932) (lf 855761998687174670) (lf 83417800140907063963435012)) (node (lf 4362559541) (lf 810731499703140376) (lf 4362559541) (lf 4362559541)) (node (lf 9150593986187708924056) (lf 7527172394363048755240) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 136905574121688) (lf 14161084424) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 123708011454617) (lf 16107724912) (lf 7674593222366639472676) (lf 123708011454617)) (node (lf 5302198343) (lf 918826688060915740) (lf 5302198343) (lf 5302198343)) (node (lf 942115) (lf 105565196386356) (lf 942115) (lf 942115)) (node (lf 3359007) (lf 122606552809508) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1204359) (lf 3309867) (lf 122606955462698) (lf 1204359)) (node (lf 95119098552453) (lf 954870335600754742) (lf 1044925280483213348) (lf 95119098552453)) (node (lf 99135164195684672269221896) (lf 13690830876) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7852564549) (lf 13690830906) (lf 7852564549) (lf 7852564549))) (node (node (lf 110511187435657) (lf 3359067) (lf 1044923083607834632) (lf 110511187435657)) (node (lf 3020251149) (lf 79168729759760) (lf 12751192120) (lf 3020251149)) (node (lf 62127843434573) (lf 864783491727163422) (lf 62127843434573) (lf 62127843434573)) (node (lf 16846282987) (lf 9150539922645040398388) (lf 16846282987) (lf 16846282987))) (node (node (lf 1187857) (lf 878300893047848976) (lf 7674611223571009454092) (lf 1187857)) (node (lf 31339772796967) (lf 1143997876691763224) (lf 31339772796967) (lf 31339772796967)) (node (lf 729111) (lf 1117004865827602462) (lf 729111) (lf 729111)) (node (lf 13724918087124272316468) (lf 9372026958916594040896) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 2080563219) (lf 13086703646) (lf 9932505108) (lf 2080563219)) (node (lf 69823350956063) (lf 954846689523875864) (lf 69823350956063) (lf 69823350956063)) (node (lf 2056403) (lf 139649520484396) (lf 2056403) (lf 2056403)) (node (lf 115457101795695841518534718) (lf 1099000914021089292) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 4630618117) (lf 3211577) (lf 127558314950704) (lf 4630618117)) (node (lf 1035927981128999074) (lf 1080969471201902627) (lf 1044926379994841126) (lf 1035927981128999074)) (node (lf 8560262142083443769480) (lf 1116991671687872540) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7047274535) (lf 123158724870216) (lf 7047274535) (lf 7047274535))) (node (node (lf 9597722763) (lf 3309923) (lf 93467615510536) (lf 9597722763)) (node (lf 62126769446953) (lf 7822194185559232315408) (lf 130855037943876) (lf 62126769446953)) (node (lf 62127843385361) (lf 1144008871808172062) (lf 62127843385361) (lf 62127843385361)) (node (lf 1080992568731861164) (lf 9150449851752004452406) (lf 1080992568731861164) (lf 1080992568731861164))) (node (node (lf 88520417992845) (lf 878300893584719896) (lf 1098955282677432332) (lf 88520417992845)) (node (lf 31339772813353) (lf 6641584554839210524696) (lf 31339772813353) (lf 31339772813353)) (node (lf 1827015) (lf 98967321215016) (lf 1827015) (lf 1827015)) (node (lf 8523817079) (lf 9371900865823608832078) (lf 8523817079) (lf 8523817079))) (node (node (lf 10330573028832560988168) (lf 900814494413422636) (lf 1044926383753330726) (lf 10330573028832560988168)) (node (lf 12953567392) (lf 8265096191712208519192) (lf 12953567392) (lf 12953567392)) (node (lf 1810645) (lf 1008900880973905964) (lf 1810645) (lf 1810645)) (node (lf 3178761) (lf 950349691261059092) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1006706695) (lf 3178821) (lf 134154579509304) (lf 1006706695)) (node (lf 26940786647049) (lf 954875284275494988) (lf 1044928579018096682) (lf 26940786647049)) (node (lf 51132458639373) (lf 139646432919580) (lf 51132458639373) (lf 51132458639373)) (node (lf 62129454227529) (lf 139652204838996) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 42333143932933) (lf 3195253) (lf 8781587002582412951560) (lf 42333143932933)) (node (lf 92487031319405306755432466) (lf 8264952072126085890064) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 132506252353737) (lf 900818886352863262) (lf 132506252353737) (lf 132506252353737)) (node (lf 9372026984762366017742) (lf 1008916274136809530) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 3422724115) (lf 13086474268) (lf 8781388847497343172622) (lf 3422724115)) (node (lf 66524816023593) (lf 100065759117336) (lf 66524816023593) (lf 66524816023593)) (node (lf 5973286937) (lf 9150404808059149271080) (lf 5973286937) (lf 5973286937)) (node (lf 66528440295481) (lf 1004393985495842824) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 2080595987) (lf 1597498) (lf 12751994942) (lf 2080595987)) (node (lf 97926681115941660810297348) (lf 113254932398108) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123709890896033) (lf 8265069181109560524844) (lf 123709890896033) (lf 123709890896033)) (node (lf 3178773) (lf 127554087092307) (lf 3178773) (lf 3178773)))) (node (node (node (lf 40134926016521) (lf 3457357) (lf 6051162634893771505672) (lf 40134926016521)) (node (lf 127554691580040) (lf 6641512492847125954576) (lf 12751192112) (lf 127554691580040)) (node (lf 61028197523471) (lf 1144026463994478620) (lf 61028197523471) (lf 61028197523471)) (node (lf 128108474212521) (lf 1008905279020417076) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 918828891447050372) (lf 3416479) (lf 87970325856268) (lf 918828891447050372)) (node (lf 3825639445) (lf 8855364976076177129488) (lf 3825639445) (lf 3825639445)) (node (lf 1728659) (lf 116553870163998) (lf 1728659) (lf 1728659)) (node (lf 16175194345) (lf 8855337980866691924032) (lf 16175194345) (lf 16175194345))) (node (node (lf 117108257235091) (lf 116561319460892) (lf 8781532962685419290638) (lf 117108257235091)) (node (lf 3959857181) (lf 7600869289869380583448) (lf 3959857181) (lf 3959857181)) (node (lf 761883) (lf 8855355982071061905448) (lf 761883) (lf 761883)) (node (lf 8523833403) (lf 1004384090159480844) (lf 8523833403) (lf 8523833403))) (node (node (lf 123158188531864) (lf 864790095440904244) (lf 765702100364902436) (lf 123158188531864)) (node (lf 15503794375) (lf 1116985074618007580) (lf 15503794375) (lf 15503794375)) (node (lf 1990885) (lf 116560312827956) (lf 1990885) (lf 1990885)) (node (lf 3490079) (lf 14966620196) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 90117) (lf 3260709) (lf 122606687027238) (lf 90117)) (node (lf 352291) (lf 954870335466537012) (lf 8781415881189735350308) (lf 352291)) (node (lf 8486430125394151096454) (lf 918828887084204060) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892547) (lf 12214288438) (lf 1892547) (lf 1892547))) (node (node (lf 79791760605869320014209028) (lf 3490127) (lf 76974940848136) (lf 79791760605869320014209028)) (node (lf 10994736873683535806474) (lf 819734300642738192) (lf 13959299120) (lf 10994736873683535806474)) (node (lf 100949364644899552838074382) (lf 1008922871206674460) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9150666052579048063176) (lf 7527136372163099492404) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 43432789811215) (lf 3473791) (lf 738667307924226060) (lf 43432789811215)) (node (lf 99517816152213) (lf 810731499300290584) (lf 99517816152213) (lf 99517816152213)) (node (lf 102762089264516544363790356) (lf 900825483422728222) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8255348851) (lf 8855355995265201438784) (lf 8255348851) (lf 8255348851))) (node (node (lf 117110136283269) (lf 139651063988252) (lf 87970862727188) (lf 117110136283269)) (node (lf 3557138461) (lf 819738698957897752) (lf 3557138461) (lf 3557138461)) (node (lf 614427) (lf 98967589650476) (lf 614427) (lf 614427)) (node (lf 2056427) (lf 1004393985764278284) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1597579) (lf 3309873) (lf 1071979318270083114) (lf 1597579)) (node (lf 8412526040113757855906) (lf 123158389325882) (lf 8781587017975575740452) (lf 8412526040113757855906)) (node (lf 128106595147973) (lf 16643981340) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638241477) (lf 16643981370) (lf 15638241477) (lf 15638241477))) (node (node (lf 7379454313395251101828) (lf 3375457) (lf 7231862342004387381256) (lf 7379454313395251101828)) (node (lf 95119232770189) (lf 1143993478645268496) (lf 15570108472) (lf 95119232770189)) (node (lf 62128917192783) (lf 11543085086) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175161517) (lf 9372026952319524274228) (lf 16175161517) (lf 16175161517))) (node (node (lf 44531361898505) (lf 900827137522073616) (lf 76969572433932) (lf 44531361898505)) (node (lf 93696104730989123407757334) (lf 819738698689265688) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 581655) (lf 1144027563506122782) (lf 581655) (lf 581655)) (node (lf 16443662517) (lf 8265069196502723313736) (lf 16443662517) (lf 16443662517))) (node (node (lf 12282175639) (lf 116561319460894) (lf 8781587009179482718228) (lf 12282175639)) (node (lf 140200686117047) (lf 7379562404179991855128) (lf 140200686117047) (lf 140200686117047)) (node (lf 1810525) (lf 9371756731943835041836) (lf 1810525) (lf 1810525)) (node (lf 9408965512754617893054) (lf 122606285078542) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 10000343173) (lf 3195197) (lf 116010422566962) (lf 10000343173)) (node (lf 26940786663461) (lf 1144019869408149568) (lf 130853024677926) (lf 26940786663461)) (node (lf 5167996939) (lf 918834384642424860) (lf 5167996939) (lf 5167996939)) (node (lf 16577798375) (lf 123158993305676) (lf 16577798375) (lf 16577798375))) (node (node (lf 11476787339) (lf 3342697) (lf 1071931485487235080) (lf 11476787339)) (node (lf 11216124826914660876304) (lf 98965710602256) (lf 134156391448686) (lf 11216124826914660876304)) (node (lf 123709085573321) (lf 13422362654) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129856897103) (lf 9150593966940080570422) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 88520417976457) (lf 107212584730648) (lf 114358605185036) (lf 88520417976457)) (node (lf 66524816023607) (lf 8264898033328603856920) (lf 66524816023607) (lf 66524816023607)) (node (lf 2023575) (lf 112161460944936) (lf 2023575) (lf 2023575)) (node (lf 17114800375) (lf 9371954912317672259668) (lf 17114800375) (lf 17114800375))) (node (node (lf 119307817394325) (lf 1008900885470511148) (lf 97867272699952) (lf 119307817394325)) (node (lf 581699) (lf 9150593950447406153752) (lf 581699) (lf 581699)) (node (lf 1040479) (lf 7600959372857044434988) (lf 1040479) (lf 1040479)) (node (lf 3178765) (lf 1004410478975811604) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9597689991) (lf 3342661) (lf 14966833214) (lf 9597689991)) (node (lf 31339370061833) (lf 1008922877850550356) (lf 107763548586026) (lf 31339370061833)) (node (lf 12249052440094493409292) (lf 1080969471201902620) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 108807456308923179341512744) (lf 139654083887216) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 81000834017453136196747268) (lf 3375481) (lf 6051171644292049518604) (lf 81000834017453136196747268)) (node (lf 8929043885775664726162) (lf 1143993478645497872) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8265082710607389065360) (lf 1144013269854748702) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1144045712696983758) (lf 1117005965339246650) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1220629) (lf 1597468) (lf 9002776797980024717326) (lf 1220629)) (node (lf 94300641436780481642561560) (lf 113259898847256) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 14564368537) (lf 7527136365566029725736) (lf 14564368537) (lf 14564368537)) (node (lf 13872496543862660726840) (lf 116007603994632) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 10551960965571011592206) (lf 13423370312) (lf 1099005863165591656) (lf 10551960965571011592206)) (node (lf 117111478853765) (lf 139646432690204) (lf 117111478853765) (lf 117111478853765)) (node (lf 1013431976714698912) (lf 9150593961442522431532) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3473689) (lf 1728672) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211559) (lf 1004417077253636134) (lf 77978150488493595035746308)) (node (lf 1400995) (lf 1144021519816441908) (lf 936838887815643172) (lf 1400995)) (node (lf 57729796874311) (lf 1116987273641295900) (lf 57729796874311) (lf 57729796874311)) (node (lf 1925283) (lf 116560447045686) (lf 1925283) (lf 1925283))) (node (node (lf 92919001325703) (lf 3424597) (lf 639585917098639368) (lf 92919001325703)) (node (lf 1053936882281627786) (lf 1080943082922541072) (lf 16375513136) (lf 1053936882281627786)) (node (lf 8191291231262545068174) (lf 1117024657037197340) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9150666052578913616040) (lf 9150449850652492824628) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 113809185431691) (lf 107212047613968) (lf 8781388846397831544844) (lf 113809185431691)) (node (lf 99517749035156) (lf 900803493189877784) (lf 99517749035156) (lf 99517749035156)) (node (lf 8117540287063797563540) (lf 1008911876090232862) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16577880243) (lf 8855365002464456196160) (lf 16577880243) (lf 16577880243))) (node (node (lf 954862087049461892) (lf 94562496643102) (lf 9002749779680795328532) (lf 954862087049461892)) (node (lf 1423172670111186972) (lf 8264961083723387158552) (lf 1423172670111186972) (lf 1423172670111186972)) (node (lf 1810643) (lf 109962706092076) (lf 1810643) (lf 1810643)) (node (lf 2007261) (lf 116007872430092) (lf 2007261) (lf 2007261)))) (node (node (node (lf 1089541) (lf 3227955) (lf 116010422517808) (lf 1089541)) (node (lf 1368103) (lf 927847081589604387) (lf 765703199339659302) (lf 1368103)) (node (lf 128107668906181) (lf 864790088797028380) (lf 128107668906181) (lf 128107668906181)) (node (lf 1876133) (lf 113262583201856) (lf 1876133) (lf 1876133))) (node (node (lf 1138699) (lf 3490145) (lf 747672308155727880) (lf 1138699)) (node (lf 95119165653132) (lf 8264898028930557345808) (lf 8560172060188781084734) (lf 95119165653132)) (node (lf 62127843418185) (lf 900814488306286622) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175112365) (lf 1116992771199549494) (lf 16175112365) (lf 16175112365))) (node (node (lf 44533509398541) (lf 89620398440472) (lf 1071933684510490636) (lf 44533509398541)) (node (lf 100617327796375) (lf 927825091356770328) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827033) (lf 1080987063388209182) (lf 1827033) (lf 1827033)) (node (lf 16712114357) (lf 8265069198701746569292) (lf 16712114357) (lf 16712114357))) (node (node (lf 1253401) (lf 139651063988254) (lf 90170691289124) (lf 1253401)) (node (lf 139650863194294) (lf 8855301930079440338968) (lf 139650863194294) (lf 139650863194294)) (node (lf 6241820749) (lf 7600878308063751618604) (lf 6241820749) (lf 6241820749)) (node (lf 3252619) (lf 1004410478573158414) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11074117765) (lf 3350935) (lf 14161428530) (lf 11074117765)) (node (lf 31339370061863) (lf 927851487487967304) (lf 882798990016774186) (lf 31339370061863)) (node (lf 13758980235) (lf 1144014369366392860) (lf 13758980235) (lf 13758980235)) (node (lf 16040911047) (lf 123159127523406) (lf 16040911047) (lf 16040911047))) (node (node (lf 7453250302387237781643) (lf 3375473) (lf 1098953083654176776) (lf 7453250302387237781643)) (node (lf 1466419) (lf 116557896908816) (lf 1466419) (lf 1466419)) (node (lf 123709085573265) (lf 15033171998) (lf 123709085573265) (lf 123709085573265)) (node (lf 13503584176538450182222) (lf 918839882200645690) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 720655664502898824) (lf 918841536568459288) (lf 666610813397794830) (lf 720655664502898824)) (node (lf 35737953542185) (lf 6715389545532692463640) (lf 35737953542185) (lf 35737953542185)) (node (lf 5973385289) (lf 136350717116456) (lf 5973385289) (lf 5973385289)) (node (lf 16577880247) (lf 1004379691844468744) (lf 16577880247) (lf 16577880247))) (node (node (lf 7969714099905612644488) (lf 1144021519279570988) (lf 134151156957232) (lf 7969714099905612644488)) (node (lf 1663171) (lf 94560953024540) (lf 1663171) (lf 1663171)) (node (lf 2089183) (lf 9371846803936382615596) (lf 2089183) (lf 2089183)) (node (lf 3162383) (lf 116009483894820) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11208351879) (lf 3457353) (lf 14966980688) (lf 11208351879)) (node (lf 92919941079177) (lf 1080987068958376032) (lf 134151828045866) (lf 92919941079177)) (node (lf 114912724033677) (lf 1008916274136809500) (lf 114912724033677) (lf 114912724033677)) (node (lf 136904835915977) (lf 8264961099116549947444) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 95117487743109) (lf 3473785) (lf 7674485122781442850828) (lf 95117487743109)) (node (lf 3825639475) (lf 8855301925681393827856) (lf 3825639475) (lf 3825639475)) (node (lf 8855446076609772716176) (lf 1008906378532012062) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 62129856716849) (lf 1080987063388209210) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 46732801155093) (lf 107214597963804) (lf 1071934784022118414) (lf 46732801155093)) (node (lf 3959840811) (lf 136349643374616) (lf 3959840811) (lf 3959840811)) (node (lf 16711885001) (lf 8855301938875533361192) (lf 16711885001) (lf 16711885001)) (node (lf 136905708437720) (lf 1044957718224109576) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 86441664369572064459407374) (lf 15033172003) (lf 6272640672762163413028) (lf 86441664369572064459407374)) (node (lf 8412670170696942895236) (lf 92362869375004) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 942181) (lf 9372062976718496792620) (lf 942181) (lf 942181)) (node (lf 3391773) (lf 116009482977316) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1335429) (lf 3162411) (lf 14161330214) (lf 1335429)) (node (lf 88255274378863047984037892) (lf 878307492667850806) (lf 801730897383931940) (lf 88255274378863047984037892)) (node (lf 57729259970569) (lf 475164) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852597349) (lf 139650191573046) (lf 7852597349) (lf 7852597349))) (node (node (lf 110510650499205) (lf 3424599) (lf 81372987424776) (lf 110510650499205)) (node (lf 3288703019) (lf 9663922192) (lf 8560226096787239862322) (lf 3288703019)) (node (lf 1712209) (lf 810740295393411102) (lf 1712209) (lf 1712209)) (node (lf 2056427) (lf 8265060178308352278580) (lf 2056427) (lf 2056427))) (node (node (lf 113259362508938) (lf 878296495001272336) (lf 765688906225369100) (lf 113259362508938)) (node (lf 134152566636692) (lf 1008889885857382424) (lf 134152566636692) (lf 134152566636692)) (node (lf 729171) (lf 1144024264971190302) (lf 729171) (lf 729171)) (node (lf 66528306159701) (lf 9371900858127027437632) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 2080579607) (lf 107214463729694) (lf 801722100888240148) (lf 2080579607)) (node (lf 69823350956091) (lf 900803493190123544) (lf 69823350956091) (lf 69823350956091)) (node (lf 2056415) (lf 123156845821996) (lf 2056415) (lf 2056415)) (node (lf 14093884496544902398014) (lf 1044957718492545036) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 4630585349) (lf 3424567) (lf 116011630624816) (lf 4630585349)) (node (lf 127005875314855) (lf 954870336271843392) (lf 11140464678) (lf 127005875314855)) (node (lf 7969930299079227113608) (lf 954862082686615580) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1892455) (lf 136352327729216) (lf 1892455) (lf 1892455))) (node (node (lf 2885804043) (lf 3195235) (lf 7231889363602151653384) (lf 2885804043)) (node (lf 62126769446957) (lf 774698304637599760) (lf 8781587035567761784900) (lf 62126769446957)) (node (lf 62127843418129) (lf 1008900880973791262) (lf 62127843418129) (lf 62127843418129)) (node (lf 1876173) (lf 7822284278442500816950) (lf 1876173) (lf 1876173))) (node (node (lf 10035389090457605750792) (lf 878296495538143256) (lf 9002812825677532119052) (lf 10035389090457605750792)) (node (lf 1107986125593821334) (lf 1116976278524903448) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1728711) (lf 1144046255204073502) (lf 1728711) (lf 1728711)) (node (lf 16443547829) (lf 8265096221399022469198) (lf 16443547829) (lf 16443547829))) (node (node (lf 10330573011789929414664) (lf 1144021519011135528) (lf 11007164452) (lf 10330573011789929414664)) (node (lf 4362592305) (lf 8265060162915189489688) (lf 4362592305) (lf 4362592305)) (node (lf 15101305037) (lf 9371765739143089799212) (lf 15101305037) (lf 15101305037)) (node (lf 3350935) (lf 14161133582) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221798021) (lf 3506497) (lf 127557509644344) (lf 13221798021)) (node (lf 57728185999399) (lf 1144024269602144328) (lf 1098971775351783466) (lf 57728185999399)) (node (lf 1679437) (lf 123151745237020) (lf 1679437) (lf 1679437)) (node (lf 9076870068535266164902) (lf 123159530176596) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 15944059559941) (lf 3482023) (lf 8560145008904202862600) (lf 15944059559941)) (node (lf 92484965266054652776169490) (lf 139647641436176) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 114912724066449) (lf 819754091852234782) (lf 114912724066449) (lf 114912724066449)) (node (lf 140203907735759) (lf 1080969471201902650) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 936836693155233928) (lf 1116999920173121560) (lf 6125057700878335901710) (lf 936836693155233928)) (node (lf 66524279119913) (lf 9150359763266782461976) (lf 66524279119913) (lf 66524279119913)) (node (lf 8120967257) (lf 9150395800859894513704) (lf 8120967257) (lf 8120967257)) (node (lf 2039929) (lf 950349690455752712) (lf 2039929) (lf 2039929))) (node (node (lf 972865490711117960) (lf 475171) (lf 127554087092280) (lf 972865490711117960)) (node (lf 42336097181701) (lf 3892559900) (lf 42336097181701) (lf 42336097181701)) (node (lf 1585320401457348696) (lf 9150503889449974857772) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3522833) (lf 116011631378500) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13745036271623) (lf 3375437) (lf 15973736558) (lf 13745036271623)) (node (lf 92919873962120) (lf 684626310076760080) (lf 127550328602672) (lf 92919873962120)) (node (lf 8117504253868195217548) (lf 1008918473160097820) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132506789388489) (lf 918833285130829876) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 918813498284261508) (lf 3219847) (lf 666609713886167052) (lf 918813498284261508)) (node (lf 3557187605) (lf 8855337954478412857360) (lf 3557187605) (lf 3557187605)) (node (lf 1745107) (lf 109955995090974) (lf 1745107) (lf 1745107)) (node (lf 1657386792661942320) (lf 1144050653250650170) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 83418980840614172431630340) (lf 112161125400604) (lf 936826793187803150) (lf 83418980840614172431630340)) (node (lf 4362559533) (lf 7084360455804573614104) (lf 4362559533) (lf 4362559533)) (node (lf 761939) (lf 7600959370658021179432) (lf 761939) (lf 761939)) (node (lf 2056315) (lf 14966390792) (lf 2056315) (lf 2056315))) (node (node (lf 123708011454609) (lf 16644595832) (lf 8560036937906308562980) (lf 123708011454609)) (node (lf 6912811079) (lf 954855485616750620) (lf 6912811079) (lf 6912811079)) (node (lf 106994141370981130044981282) (lf 109963242962996) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3408159) (lf 1044951123033391140) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1335431) (lf 3178801) (lf 1004407181917274154) (lf 1335431)) (node (lf 125905692598437) (lf 1008913531129298998) (lf 1098968476816965668) (lf 125905692598437)) (node (lf 99135754491495030974873608) (lf 13825064988) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 7852564517) (lf 13825065018) (lf 7852564517) (lf 7852564517))) (node (node (lf 110512261177481) (lf 3391835) (lf 10738532360) (lf 110512261177481)) (node (lf 3288703013) (lf 918813493921300496) (lf 936856480001851448) (lf 3288703013)) (node (lf 44535523155985) (lf 954855485616750622) (lf 44535523155985) (lf 44535523155985)) (node (lf 16040943819) (lf 9371900851529957670964) (lf 16040943819) (lf 16040943819))) (node (node (lf 9346855575561) (lf 878301992559493136) (lf 8560054939110678544396) (lf 9346855575561)) (node (lf 93694038668630720082395158) (lf 756688302966554648) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 680007) (lf 1144026463994478622) (lf 680007) (lf 680007)) (node (lf 13724904574675183108148) (lf 7600977402648716738632) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 2080563207) (lf 107215269134366) (lf 97866467393556) (lf 2080563207)) (node (lf 34638576148511) (lf 1008889885857628184) (lf 34638576148511) (lf 34638576148511)) (node (lf 1728667) (lf 6715425585324827770924) (lf 1728667) (lf 1728667)) (node (lf 1148555360443678942) (lf 14161117196) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 2483200005) (lf 3277113) (lf 130856044576816) (lf 2483200005)) (node (lf 1035920284480454790) (lf 1080969474624847936) (lf 11140530214) (lf 1035920284480454790)) (node (lf 8560262142083443753096) (lf 1144013269854748700) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449927751) (lf 136352864600136) (lf 7449927751) (lf 7449927751))) (node (node (lf 10403029131) (lf 3342691) (lf 74770549178376) (lf 10403029131)) (node (lf 62125695639569) (lf 8264916043329066860560) (lf 127557308317776) (lf 62125695639569)) (node (lf 62128917192721) (lf 12080021534) (lf 62128917192721) (lf 62128917192721)) (node (lf 1957999) (lf 9371810780636921724982) (lf 1957999) (lf 1957999))) (node (node (lf 114908697059469) (lf 878301993096364056) (lf 9395699724) (lf 114908697059469)) (node (lf 31339772813337) (lf 6715371531134182948888) (lf 31339772813337) (lf 31339772813337)) (node (lf 2023647) (lf 100066832859176) (lf 2023647) (lf 2023647)) (node (lf 8121147447) (lf 8855446074954330406990) (lf 8121147447) (lf 8121147447))) (node (node (lf 10330573028832560971784) (lf 900827139401121836) (lf 11141382182) (lf 10330573028832560971784)) (node (lf 1581246) (lf 8855392002071987912728) (lf 1581246) (lf 1581246)) (node (lf 1810637) (lf 1080958476085575724) (lf 1810637) (lf 1810637)) (node (lf 3211529) (lf 950350790772703252) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2617319431) (lf 3195205) (lf 1728568) (lf 2617319431)) (node (lf 57727649128485) (lf 1008918479804039244) (lf 11408965674) (lf 57727649128485)) (node (lf 12249052440094493458500) (lf 918839882200645660) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 66528037642313) (lf 131956428636256) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 42334217805837) (lf 3228021) (lf 114358336749576) (lf 42334217805837)) (node (lf 100617462112403) (lf 819734300911386640) (lf 100617462112403) (lf 100617462112403)) (node (lf 123709085524113) (lf 918833285130780702) (lf 123709085524113) (lf 123709085524113)) (node (lf 1144046262788374758) (lf 1080973869248479290) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 82814444134824463330082835) (lf 94568939094044) (lf 90169483231246) (lf 82814444134824463330082835)) (node (lf 66524816023577) (lf 10201022488) (lf 66524816023577) (lf 66524816023577)) (node (lf 8120901657) (lf 864783491727310888) (lf 8120901657) (lf 8120901657)) (node (lf 66528306077753) (lf 1004396184519131144) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3959676955) (lf 12885426211) (lf 936856485370658884) (lf 3959676955)) (node (lf 97926681115943859833552900) (lf 116553869934620) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 123709622460577) (lf 9150512896649229615148) (lf 123709622460577) (lf 123709622460577)) (node (lf 3277077) (lf 127557510103144) (lf 3277077) (lf 3277077)))) (node (node (node (lf 40134926082057) (lf 3359055) (lf 6272523563778688778248) (lf 40134926082057)) (node (lf 127554691563656) (lf 684626312090026000) (lf 936856480001851440) (lf 127554691563656)) (node (lf 100949364644900102929465414) (lf 954876376337989660) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 136905372803273) (lf 1080962874132086836) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 918828891648401540) (lf 3359103) (lf 87970325921804) (lf 918828891648401540)) (node (lf 7852204085) (lf 83564897206296) (lf 7852204085) (lf 7852204085)) (node (lf 1744981) (lf 123151745237022) (lf 1744981) (lf 1744981)) (node (lf 16175194321) (lf 9371846814931498893376) (lf 16175194321) (lf 16175194321))) (node (node (lf 117110136283283) (lf 123158389325852) (lf 107761669537806) (lf 117110136283283)) (node (lf 3959791645) (lf 8264952076524132401176) (lf 3959791645) (lf 3959791645)) (node (lf 680011) (lf 8265069178910537269288) (lf 680011) (lf 680011)) (node (lf 8255266875) (lf 116009215295500) (lf 8255266875) (lf 8255266875))) (node (node (lf 123158188531856) (lf 864790088998453300) (lf 7010528450110397169700) (lf 123158188531856)) (node (lf 13490512007) (lf 1144006672784883740) (lf 13490512007) (lf 13490512007)) (node (lf 1876163) (lf 123157382692916) (lf 1876163) (lf 1876163)) (node (lf 3522847) (lf 116009617195046) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 155653) (lf 3309861) (lf 950367284655325222) (lf 155653)) (node (lf 417827) (lf 1008913530995081268) (lf 93469494558756) (lf 417827)) (node (lf 1646665) (lf 927836086473162780) (lf 1646665) (lf 1646665)) (node (lf 1892515) (lf 105565330604086) (lf 1892515) (lf 1892515))) (node (node (lf 84122371432583) (lf 3539279) (lf 720654014831771656) (lf 84122371432583)) (node (lf 90068884532266470469812234) (lf 79168729743376) (lf 1099005860212703280) (lf 90068884532266470469812234)) (node (lf 131405666967695) (lf 1144030862041055260) (lf 131405666967695) (lf 131405666967695)) (node (lf 9150666052579048063144) (lf 7600923348458071916596) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 43432789794827) (lf 3506559) (lf 7231862344203410636812) (lf 43432789794827)) (node (lf 134702322573477) (lf 819738698689249304) (lf 134702322573477) (lf 134702322573477)) (node (lf 102762974726248130400632852) (lf 918839882200645662) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7852679219) (lf 9371864829330008408128) (lf 7852679219) (lf 7852679219))) (node (node (lf 810731505810817156) (lf 107213658325022) (lf 1044923084413141012) (lf 810731505810817156)) (node (lf 11658630516849915559964) (lf 7084369463003828371480) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 1007643) (lf 100067101294636) (lf 1007643) (lf 1007643)) (node (lf 17114816755) (lf 116007872364556) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 1335443) (lf 3326257) (lf 1099000916034355242) (lf 1335443)) (node (lf 8412490009117514285188) (lf 900825489529700416) (lf 114360215797796) (lf 8412490009117514285188)) (node (lf 110514274869385) (lf 17046683676) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638241445) (lf 17046683706) (lf 15638241445) (lf 15638241445))) (node (node (lf 7379454317793297612932) (lf 3408225) (lf 8560027915313891016712) (lf 7379454317793297612932)) (node (lf 11611234469) (lf 7084306408210998558736) (lf 15972810808) (lf 11611234469)) (node (lf 53331750412305) (lf 810742494416699422) (lf 53331750412305) (lf 53331750412305)) (node (lf 1925325) (lf 9372062981116543303732) (lf 1925325) (lf 1925325))) (node (node (lf 44533509398543) (lf 918841536031588368) (lf 855760899175481356) (lf 44533509398543)) (node (lf 105015642841255) (lf 83566776270872) (lf 105015642841255) (lf 105015642841255)) (node (lf 974871) (lf 1080980466318344222) (lf 974871) (lf 974871)) (node (lf 134706483601589) (lf 8855365006862502707272) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 12282159251) (lf 123156241842206) (lf 114359142055956) (lf 12282159251)) (node (lf 12886466742) (lf 7527136356769936703512) (lf 12886466742) (lf 12886466742)) (node (lf 6510321749) (lf 819749694074175532) (lf 6510321749) (lf 6510321749)) (node (lf 3162371) (lf 1004392886386851854) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11074084997) (lf 3244349) (lf 1004410480989077554) (lf 11074084997)) (node (lf 31338833174565) (lf 1144019866924638272) (lf 801734195516145706) (lf 31338833174565)) (node (lf 5302214667) (lf 927841584031383580) (lf 5302214667) (lf 5302214667)) (node (lf 15638257863) (lf 136353133035596) (lf 15638257863) (lf 15638257863))) (node (node (lf 13624270987) (lf 3162479) (lf 9127198728) (lf 13624270987)) (node (lf 11216124835161333661712) (lf 100065222246416) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 132505178595529) (lf 13690830878) (lf 132505178595529) (lf 132505178595529)) (node (lf 69826572574799) (lf 9372026953419035902006) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 114908697043081) (lf 864780748853870616) (lf 127552744914956) (lf 114908697043081)) (node (lf 31339772715033) (lf 9150341748868272947224) (lf 31339772715033) (lf 31339772715033)) (node (lf 9076798002143725928598) (lf 113260972589096) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16712130791) (lf 9372026969911710318676) (lf 16712130791) (lf 16712130791))) (node (node (lf 119307280490633) (lf 1008913530458210348) (lf 10737877040) (lf 119307280490633)) (node (lf 614467) (lf 9371954879332323426328) (lf 614467) (lf 614467)) (node (lf 778271) (lf 8265042159511796252716) (lf 778271) (lf 778271)) (node (lf 3195149) (lf 1044957719029415956) (lf 3195149) (lf 3195149)))) (node (node (node (lf 10134560903) (lf 3375433) (lf 1099000917779185732) (lf 10134560903)) (node (lf 57728186064937) (lf 1080980471888609364) (lf 8560226092389193351210) (lf 57728186064937)) (node (lf 112713566560397) (lf 1116998268757737500) (lf 112713566560397) (lf 112713566560397)) (node (lf 136905372803303) (lf 139654620758136) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 81000834017453136398098436) (lf 3408249) (lf 6124958620587021942796) (lf 81000834017453136398098436)) (node (lf 1089970077883973778) (lf 7527136352371890192400) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 8855378520966094717072) (lf 100059450884126) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1974385) (lf 1008922871206674490) (lf 1974385) (lf 1974385))) (node (node (lf 46731190509587) (lf 98966985670684) (lf 78069084061710) (lf 46731190509587)) (node (lf 4228341811) (lf 116558433779736) (lf 4228341811) (lf 4228341811)) (node (lf 15101272265) (lf 7600923341861002149928) (lf 15101272265) (lf 15101272265)) (node (lf 13872496542763149099064) (lf 122604673761288) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 10551960982613777399830) (lf 13691805772) (lf 15570567272) (lf 10551960982613777399830)) (node (lf 8412670172896167502018) (lf 11274616860) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1013431976446263456) (lf 9371954890327439704108) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3490073) (lf 1826976) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1106053) (lf 3227943) (lf 1044951123167608870) (lf 1106053)) (node (lf 1466531) (lf 100066497347638) (lf 1044925280483147812) (lf 1466531)) (node (lf 57729259986953) (lf 1144008871808172060) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990851) (lf 123157516910646) (lf 1990851) (lf 1990851))) (node (node (lf 110511187370119) (lf 3473749) (lf 8781289765007005958152) (lf 110511187370119)) (node (lf 128654337392778) (lf 1116971880478375952) (lf 1044932977064607794) (lf 128654337392778)) (node (lf 8781650092566125297806) (lf 1144046255204073500) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8255299691) (lf 9371810779537410097204) (lf 8255299691) (lf 8255299691))) (node (node (lf 113809185431687) (lf 89619861585936) (lf 90169349013516) (lf 113809185431687)) (node (lf 134152566751396) (lf 918817891967795224) (lf 134152566751396) (lf 134152566751396)) (node (lf 9003002018649834406036) (lf 1144019866924613662) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16846315699) (lf 9371873836529263165504) (lf 16846315699) (lf 16846315699))) (node (node (lf 954862087250813060) (lf 107213926793246) (lf 765693303735009300) (lf 954862087250813060)) (node (lf 1564735) (lf 9150404799263056248856) (lf 1564735) (lf 1564735)) (node (lf 1810635) (lf 112161729380396) (lf 1810635) (lf 1810635)) (node (lf 16779215068) (lf 1004407179904008204) (lf 16779215068) (lf 16779215068)))) (node (node (node (lf 872488965) (lf 3277107) (lf 14160429104) (lf 872488965)) (node (lf 10847144912192706764834) (lf 927847087293972544) (lf 91263223595046) (lf 10847144912192706764834)) (node (lf 128106595131529) (lf 900818886352863260) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443547845) (lf 116561118134336) (lf 16443547845) (lf 16443547845))) (node (node (lf 1006739467) (lf 3514795) (lf 747672308692598792) (lf 1006739467)) (node (lf 35737416605737) (lf 8855193839290336739344) (lf 107764890763326) (lf 35737416605737)) (node (lf 44535388905489) (lf 918828887084204062) (lf 44535388905489) (lf 44535388905489)) (node (lf 1974477) (lf 1144014369366425654) (lf 1974477) (lf 1974477))) (node (node (lf 44533509398537) (lf 107212584484888) (lf 1098955282677366796) (lf 44533509398537)) (node (lf 105015642742935) (lf 954846689523646488) (lf 105015642742935) (lf 105015642742935)) (node (lf 1777863) (lf 1117015860944044062) (lf 1777863) (lf 1777863)) (node (lf 136905641205941) (lf 8855365009061525962828) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 31337759301641) (lf 878301994170105896) (lf 90170691354660) (lf 31337759301641)) (node (lf 17047216310) (lf 9150449835259330035736) (lf 17047216310) (lf 17047216310)) (node (lf 6241820701) (lf 8264961094718503436332) (lf 6241820701) (lf 6241820701)) (node (lf 3285391) (lf 1004417075643023374) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221601413) (lf 3375425) (lf 14966734898) (lf 13221601413)) (node (lf 26940786663433) (lf 954873085252239432) (lf 936842186350526506) (lf 26940786663433)) (node (lf 15772278987) (lf 105557411708956) (lf 15772278987) (lf 15772278987)) (node (lf 16040911015) (lf 131955220676686) (lf 16040911015) (lf 16040911015))) (node (node (lf 1155085) (lf 3408241) (lf 9127264264) (lf 1155085)) (node (lf 32439284441139) (lf 123154966773776) (lf 32439284441139) (lf 32439284441139)) (node (lf 132505178595473) (lf 16107044894) (lf 132505178595473) (lf 132505178595473)) (node (lf 140203907735787) (lf 927847081589604410) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 7674566190327676371080) (lf 954870333587488792) (lf 87970460073998) (lf 7674566190327676371080)) (node (lf 35737953542169) (lf 774702702684110872) (lf 35737953542169) (lf 35737953542169)) (node (lf 8120901717) (lf 139649252048936) (lf 8120901717) (lf 8120901717)) (node (lf 17114783975) (lf 1004380791356112904) (lf 17114783975) (lf 17114783975))) (node (node (lf 972865490711134356) (lf 12080930868) (lf 1310768) (lf 972865490711134356)) (node (lf 1613893) (lf 245788) (lf 1613893) (lf 1613893)) (node (lf 1843297) (lf 7600977387255553949740) (lf 1843297) (lf 1843297)) (node (lf 3375377) (lf 122606956314666) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11208417415) (lf 3539273) (lf 1071984269629177960) (lf 11208417415)) (node (lf 128104447402149) (lf 1117015865977405536) (lf 97860293378096) (lf 128104447402149)) (node (lf 14027432077) (lf 1080973869248479260) (lf 14027432077) (lf 14027432077)) (node (lf 136904835915945) (lf 9150404814656219037748) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 112709673787525) (lf 3506553) (lf 8781289767206029213708) (lf 112709673787525)) (node (lf 31339638579221) (lf 7527172381168909221904) (lf 31339638579221) (lf 31339638579221)) (node (lf 696403) (lf 1116992771199516702) (lf 696403) (lf 696403)) (node (lf 62129454063665) (lf 1117015860944044090) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 46731190509573) (lf 105564055535644) (lf 1098956382188994574) (lf 46731190509573)) (node (lf 8254873643) (lf 139648178307096) (lf 8254873643) (lf 8254873643)) (node (lf 14564270233) (lf 9150449844055423057960) (lf 14564270233) (lf 14564270233)) (node (lf 1121531563521933528) (lf 1071979315988381704) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 106113677861009) (lf 15033172035) (lf 747687701318516772) (lf 106113677861009)) (node (lf 8412670172895966150788) (lf 864783491727163420) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 876647) (lf 100067638165556) (lf 876647) (lf 876647)) (node (lf 3440925) (lf 122606552743972) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1597573) (lf 3195179) (lf 14966636582) (lf 1597573)) (node (lf 88255274414891845003001860) (lf 900827140072210486) (lf 97867541135396) (lf 88255274414891845003001860)) (node (lf 57729796874249) (lf 12885426204) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047258181) (lf 12885426234) (lf 7047258181) (lf 7047258181))) (node (node (lf 92919001325701) (lf 3490135) (lf 87970057420808) (lf 92919001325701)) (node (lf 26941055131661) (lf 810727101253795856) (lf 114361155321906) (lf 26941055131661)) (node (lf 44535523156041) (lf 819747494782369822) (lf 44535523156041) (lf 44535523156041)) (node (lf 1925323) (lf 9371864822732938641460) (lf 1925323) (lf 1925323))) (node (node (lf 113259362508934) (lf 13087408144) (lf 7010528436916257636364) (lf 113259362508934)) (node (lf 1499191) (lf 1080947480969052184) (lf 1499191) (lf 1499191)) (node (lf 729159) (lf 1008918473160097822) (lf 729159) (lf 729159)) (node (lf 66528306045013) (lf 8855446067257749012544) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1677910023) (lf 100066497314846) (lf 81367618945044) (lf 1677910023)) (node (lf 35738356211743) (lf 918817891968040984) (lf 35738356211743) (lf 35738356211743)) (node (lf 1826971) (lf 131952938975276) (lf 1826971) (lf 1826971)) (node (lf 14093884496544365527102) (lf 1071979316256817164) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1409392645) (lf 3506487) (lf 116012436029488) (lf 1409392645)) (node (lf 127004935774343) (lf 1008911880586788928) (lf 801731996895559718) (lf 127004935774343)) (node (lf 8560226109437932765320) (lf 1008905279020367900) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449944167) (lf 139650862661696) (lf 7449944167) (lf 7449944167))) (node (node (lf 2885902347) (lf 3228003) (lf 7674611221371986198536) (lf 2885902347)) (node (lf 62125695672337) (lf 7379472327789397770256) (lf 114362363281476) (lf 62125695672337)) (node (lf 62128917192777) (lf 1080958476085461022) (lf 62128917192777) (lf 62128917192777)) (node (lf 1876141) (lf 8265006136212335362102) (lf 1876141) (lf 1876141))) (node (node (lf 10035389090457605734408) (lf 13087473688) (lf 936825693676175372) (lf 10035389090457605734408)) (node (lf 1107989974220062870) (lf 1143997876691779608) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 2023635) (lf 1144050653250650142) (lf 2023635) (lf 2023635)) (node (lf 16443416757) (lf 8855392031758801862734) (lf 16443416757) (lf 16443416757))) (node (node (lf 10330573028832560988180) (lf 878300894926897196) (lf 91270202916902) (lf 10330573028832560988180)) (node (lf 4362543153) (lf 9150503878454858579992) (lf 4362543153) (lf 4362543153)) (node (lf 1843421) (lf 900814488306401324) (lf 1843421) (lf 1843421)) (node (lf 3514795) (lf 14966439950) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7231862348606289805445) (lf 3522881) (lf 127558314950712) (lf 7231862348606289805445)) (node (lf 57727112241161) (lf 927853686511222860) (lf 11408900138) (lf 57727112241161)) (node (lf 42336231399437) (lf 131948912001052) (lf 42336231399437) (lf 42336231399437)) (node (lf 1908841) (lf 131955623329876) (lf 1908841) (lf 1908841))) (node (node (lf 24740957921293) (lf 3506545) (lf 7674728314962298044424) (lf 24740957921293)) (node (lf 92487031319406406334308386) (lf 6715425569931664982032) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 132506252353741) (lf 98959939239966) (lf 132506252353741) (lf 132506252353741)) (node (lf 140203773485263) (lf 1144019866924613690) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 936836693155217544) (lf 1144021517937393688) (lf 6272631653468280750094) (lf 936836693155217544)) (node (lf 66524279119897) (lf 9371720692151699734552) (lf 66524279119897) (lf 66524279119897)) (node (lf 6510288921) (lf 7084369471799921393704) (lf 6510288921) (lf 6510288921)) (node (lf 66528440393833) (lf 1004392885984198664) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 2080612379) (lf 1335354) (lf 130852622024760) (lf 2080612379)) (node (lf 55531042086981) (lf 109955994861596) (lf 55531042086981) (lf 55531042086981)) (node (lf 1585320401457348688) (lf 9371864818334892130348) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3358995) (lf 116012436684880) (lf 3358995) (lf 3358995)))) (node (node (node (lf 22541666230281) (lf 3391821) (lf 5239505895649074839560) (lf 22541666230281)) (node (lf 127554691580068) (lf 6346364587667236257808) (lf 134148203675696) (lf 127554691580068)) (node (lf 1695823) (lf 1080976068271767580) (lf 1695823) (lf 1695823)) (node (lf 136904835899593) (lf 927840484519788596) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 7527046280383705464964) (lf 3244411) (lf 7674512144379207122956) (lf 7527046280383705464964)) (node (lf 7852171315) (lf 7600977371862391160848) (lf 7852171315) (lf 7852171315)) (node (lf 1728707) (lf 112155286781982) (lf 1728707) (lf 1728707)) (node (lf 13577312605488242360368) (lf 7527172407557188288576) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 83418980840616371454885892) (lf 112163272884252) (lf 9529917454) (lf 83418980840616371454885892)) (node (lf 4362559517) (lf 7379508360984463310872) (lf 4362559517) (lf 4362559517)) (node (lf 761931) (lf 8265042157312772997160) (lf 761931) (lf 761931)) (node (lf 8523833459) (lf 1004380791624548364) (lf 8523833459) (lf 8523833459))) (node (node (lf 105563922038928) (lf 17047249022) (lf 91270471270436) (lf 105563922038928)) (node (lf 4899528711) (lf 1008898681950502940) (lf 4899528711) (lf 4899528711)) (node (lf 1892581) (lf 112162266251316) (lf 1892581) (lf 1892581)) (node (lf 3440927) (lf 1044957720103157796) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1597575) (lf 3211569) (lf 1004410480452206634) (lf 1597575)) (node (lf 99517145063557) (lf 1144021519950659638) (lf 11006312484) (lf 99517145063557)) (node (lf 99135754527523827993837576) (lf 14227767324) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 6778560549) (lf 14227767354) (lf 6778560549) (lf 6778560549))) (node (node (lf 110512261243017) (lf 3490139) (lf 6125057697579801018376) (lf 110512261243017)) (node (lf 26941055082509) (lf 1008885487810887696) (lf 13153894456) (lf 26941055082509)) (node (lf 53331750412361) (lf 1008898681950502942) (lf 53331750412361) (lf 53331750412361)) (node (lf 16040943787) (lf 8855446060660679245876) (lf 16040943787) (lf 16040943787))) (node (node (lf 26939175854093) (lf 89619861815312) (lf 9002776796880513089548) (lf 26939175854093)) (node (lf 93696104730989123407855654) (lf 774702701744472088) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 679959) (lf 954876376337989662) (lf 679959) (lf 679959)) (node (lf 16712114419) (lf 8265060189303468556360) (lf 16712114419) (lf 16712114419))) (node (node (lf 3691241495) (lf 109964249595934) (lf 1098959680723943444) (lf 3691241495)) (node (lf 69823216705591) (lf 1080947480969297944) (lf 69823216705591) (lf 69823216705591)) (node (lf 2056395) (lf 810742494819418156) (lf 2056395) (lf 2056395)) (node (lf 1148555360443547838) (lf 14966423564) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 4630683653) (lf 3359035) (lf 134154579509296) (lf 4630683653)) (node (lf 8486322021408760414342) (lf 1080969471201927232) (lf 7674728331454972461094) (lf 8486322021408760414342)) (node (lf 1663051) (lf 100059450884124) (lf 1663051) (lf 1663051)) (node (lf 7449927719) (lf 139651399532616) (lf 7449927719) (lf 7449927719))) (node (node (lf 11476770955) (lf 3211625) (lf 882780298319101960) (lf 11476770955)) (node (lf 62126769446929) (lf 8855211853688846254096) (lf 9003083079038570184784) (lf 62126769446929)) (node (lf 114912858317001) (lf 12214255646) (lf 114912858317001) (lf 114912858317001)) (node (lf 69826572574827) (lf 9371846809433940754486) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 88520417992841) (lf 83566776311832) (lf 7674728317161321299980) (lf 88520417992841)) (node (lf 66524279136309) (lf 756688304174596120) (lf 66524279136309) (lf 66524279136309)) (node (lf 1826967) (lf 11274764328) (lf 1826967) (lf 1826967)) (node (lf 8523800691) (lf 9372062995410194464846) (lf 8523800691) (lf 8523800691))) (node (node (lf 88520954929301) (lf 918841537910636588) (lf 93469226172458) (lf 88520954929301)) (node (lf 12953567392) (lf 9150539907251877609496) (lf 12953567392) (lf 12953567392)) (node (lf 1826911) (lf 1116987273641410604) (lf 1826911) (lf 1826911)) (node (lf 3227913) (lf 1004396185324437524) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4764803079) (lf 3227973) (lf 1826872) (lf 4764803079)) (node (lf 31338833158153) (lf 1144026463994478627) (lf 104465013653546) (lf 31338833158153)) (node (lf 100344237589254090412032012) (lf 927847081589604380) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 66528037642281) (lf 136354475212896) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 80999653353768227677749252) (lf 3277173) (lf 127552476479496) (lf 80999653353768227677749252)) (node (lf 133602945179827) (lf 7084369458605781860368) (lf 133602945179827) (lf 133602945179827)) (node (lf 132505178546321) (lf 954862082686615582) (lf 132505178546321) (lf 132505178546321)) (node (lf 1080995317913796814) (lf 1117004865827602490) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 10134659219) (lf 107213926793244) (lf 7010510423617259749390) (lf 10134659219)) (node (lf 66524279021593) (lf 105563317338136) (lf 66524279021593) (lf 66524279021593)) (node (lf 15101272277) (lf 1008898681950650408) (lf 15101272277) (lf 15101272277)) (node (lf 13872496543863466164312) (lf 116007603929096) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10403070090) (lf 12886237248) (lf 13154648132) (lf 10403070090)) (node (lf 117111747322053) (lf 123151745007644) (lf 117111747322053) (lf 117111747322053)) (node (lf 1013431976714764496) (lf 9371873825534146887724) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3375385) (lf 127558315409512) (lf 3375385) (lf 3375385)))) (node (node (node (lf 79791760605864921497911300) (lf 3408207) (lf 630578717843881992) (lf 79791760605864921497911300)) (node (lf 1400875) (lf 79166850695184) (lf 1044942872669356080) (lf 1400875)) (node (lf 100948774286038799349235726) (lf 1008919572671741980) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 136905372803241) (lf 1116991671687921716) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1171471) (lf 3383707) (lf 10738565132) (lf 1171471)) (node (lf 3557072917) (lf 756688302966538264) (lf 3557072917) (lf 3557072917)) (node (lf 51132995510293) (lf 131948912001054) (lf 51132995510293) (lf 51132995510293)) (node (lf 132507192074449) (lf 7600977398250670227520) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 99516071190661) (lf 131954482479132) (lf 114358739402766) (lf 99516071190661)) (node (lf 4362510381) (lf 8855247886883911794712) (lf 4362510381) (lf 4362510381)) (node (lf 1007699) (lf 8855446054063609479208) (lf 1007699) (lf 1007699)) (node (lf 13946306040905086091322) (lf 122606285062156) (lf 13946306040905086091322) (lf 13946306040905086091322))) (node (node (lf 1008911880453030032) (lf 878307492533633076) (lf 7231889378995314442276) (lf 1008911880453030032)) (node (lf 15503843527) (lf 11543085084) (lf 15503843527) (lf 15503843527)) (node (lf 1876131) (lf 131953475846196) (lf 1876131) (lf 1876131)) (node (lf 3178789) (lf 122606686961702) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 90119) (lf 3326245) (lf 1004410480183771174) (lf 90119)) (node (lf 1351843) (lf 1144013269854748707) (lf 90163711967268) (lf 1351843)) (node (lf 44535120453701) (lf 954857684640038940) (lf 44535120453701) (lf 44535120453701)) (node (lf 1990891) (lf 109963377180726) (lf 1990891) (lf 1990891))) (node (node (lf 92918464454791) (lf 3375445) (lf 6051171642093026263048) (lf 92918464454791)) (node (lf 128654404575394) (lf 918813493921284112) (lf 15570108464) (lf 128654404575394)) (node (lf 131405532717199) (lf 1117015860944044060) (lf 131405532717199) (lf 131405532717199)) (node (lf 8855486620552901755048) (lf 8265006135112823734324) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 43432789794823) (lf 3539327) (lf 7674584201973245181964) (lf 43432789794823)) (node (lf 134702322573461) (lf 83566776254488) (lf 134702322573461) (lf 134702322573461)) (node (lf 134704470204565) (lf 927847081589604382) (lf 134704470204565) (lf 134704470204565)) (node (lf 8255332403) (lf 7822347334334842257472) (lf 8255332403) (lf 8255332403))) (node (node (lf 954846693886673028) (lf 94560953065502) (lf 10738630676) (lf 954846693886673028)) (node (lf 1423172670513905708) (lf 7527091320773662916632) (lf 1423172670513905708) (lf 1423172670513905708)) (node (lf 104576584825608356753915930) (lf 11543199788) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17114816747) (lf 122604942131212) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 1597587) (lf 3162419) (lf 14161362986) (lf 1597587)) (node (lf 8412526037914533249156) (lf 900827140743299136) (lf 127554355527716) (lf 8412526037914533249156)) (node (lf 128107132035269) (lf 819754091852234780) (lf 128107132035269) (lf 128107132035269)) (node (lf 2007269) (lf 109964048269376) (lf 2007269) (lf 2007269))) (node (node (lf 7379454317793767399558) (lf 3440993) (lf 8781388844198808289288) (lf 7379454317793767399558)) (node (lf 11611234445) (lf 7527028265980833103888) (lf 16375513144) (lf 11611234445)) (node (lf 62127843434513) (lf 819749693805658142) (lf 62127843434513) (lf 62127843434513)) (node (lf 1925293) (lf 864791188308705334) (lf 1925293) (lf 1925293))) (node (node (lf 26939175837705) (lf 1008913528579162128) (lf 882782497342357516) (lf 26939175837705)) (node (lf 105015642841239) (lf 900803493189894168) (lf 105015642841239) (lf 105015642841239)) (node (lf 103367511432038938879508502) (lf 1117009263874179102) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16712114405) (lf 8855392028460266979400) (lf 16712114405) (lf 16712114405))) (node (node (lf 12282159239) (lf 123158389325854) (lf 127553281785876) (lf 12282159239)) (node (lf 139650863194294) (lf 7600923333064909127704) (lf 139650863194294) (lf 139650863194294)) (node (lf 6510321741) (lf 7379517379178834346028) (lf 6510321741) (lf 6510321741)) (node (lf 3195139) (lf 122605076348942) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221568645) (lf 3277117) (lf 1071972721737187378) (lf 13221568645)) (node (lf 22542605918217) (lf 1144021520621748288) (lf 93462246850602) (lf 22542605918217)) (node (lf 99740291179273090748661770) (lf 954863182198259740) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15638257831) (lf 139651667968076) (lf 15638257831) (lf 15638257831))) (node (node (lf 11476885643) (lf 3260783) (lf 936823494652919816) (lf 11476885643)) (node (lf 11216124835161333628944) (lf 9664151568) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 114912858284177) (lf 13825064990) (lf 114912858284177) (lf 114912858284177)) (node (lf 13503584177088541573222) (lf 9372062982216054931510) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 114909770817677) (lf 878307490654584856) (lf 134149814779916) (lf 114909770817677)) (node (lf 66524279136297) (lf 94568200896536) (lf 66524279136297) (lf 66524279136297)) (node (lf 1777753) (lf 123156577386536) (lf 1777753) (lf 1777753)) (node (lf 16712130743) (lf 9372063005305799114848) (lf 16712130743) (lf 16712130743))) (node (node (lf 119307817394313) (lf 1144008871808172067) (lf 104464342564912) (lf 119307817394313)) (node (lf 1614019) (lf 9372062965723380514840) (lf 1614019) (lf 1614019)) (node (lf 1843423) (lf 8855337969871575646252) (lf 1843423) (lf 1843423)) (node (lf 3244301) (lf 14161182740) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11208302727) (lf 3408201) (lf 14966882372) (lf 11208302727)) (node (lf 57727649128457) (lf 1144030864524427348) (lf 114360618450986) (lf 57727649128457)) (node (lf 13758980237) (lf 1144019866924613660) (lf 13758980237) (lf 13758980237)) (node (lf 132506789404873) (lf 819754092120686644) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 95117487743115) (lf 3424633) (lf 639588116121894924) (lf 95117487743115)) (node (lf 1089971177395601554) (lf 7600923328666862616592) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8855446076609906966672) (lf 864791188308672542) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 62129856913489) (lf 1117009263874179130) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 29139004497941) (lf 107214463729692) (lf 882783596853985294) (lf 29139004497941)) (node (lf 4228341803) (lf 123155503644696) (lf 4228341803) (lf 4228341803)) (node (lf 16711950553) (lf 7822284270745919422504) (lf 16711950553) (lf 16711950553)) (node (lf 1121531563521933528) (lf 1004417075240370184) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10551960982613777399822) (lf 13826023502) (lf 15973220462) (lf 10551960982613777399822)) (node (lf 7822338331541218279556) (lf 810740295393411100) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 843877) (lf 9150666019036560490540) (lf 843877) (lf 843877)) (node (lf 3522841) (lf 1004393987374891044) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1138821) (lf 3309863) (lf 1044957720237375526) (lf 1138821)) (node (lf 88253503491431971867082756) (lf 107214597996598) (lf 1071946878650023972) (lf 88253503491431971867082756)) (node (lf 57729796874309) (lf 12080021532) (lf 57729796874309) (lf 57729796874309)) (node (lf 8929278100447367282850) (lf 131953610063926) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 84122371432581) (lf 3539285) (lf 78074452492296) (lf 84122371432581)) (node (lf 1417261) (lf 1143993478645252112) (lf 11945836594) (lf 1417261)) (node (lf 8781650092566125265038) (lf 1144050653250650140) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7449960491) (lf 8265042163909842763828) (lf 7449960491) (lf 7449960491))) (node (node (lf 79174434898054) (lf 107212047630352) (lf 765688905688498188) (lf 79174434898054)) (node (lf 134152566751380) (lf 927825091356753944) (lf 134152566751380) (lf 134152566751380)) (node (lf 9002984002601856041108) (lf 954873077803057182) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9224480056519836713138) (lf 8265096213702441074752) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1237015) (lf 1597470) (lf 7674611227969055965204) (lf 1237015)) (node (lf 35738356244535) (lf 9371765728147973521432) (lf 35738356244535) (lf 35738356244535)) (node (lf 2056413) (lf 113261241024556) (lf 2056413) (lf 2056413)) (node (lf 2089087) (lf 1004410478438940684) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1409359877) (lf 3309875) (lf 14965735472) (lf 1409359877)) (node (lf 10847144904496058220550) (lf 927847081589628992) (lf 936839987327270950) (lf 10847144904496058220550)) (node (lf 128107132035209) (lf 918833285130780700) (lf 128107132035209) (lf 128107132035209)) (node (lf 16443547813) (lf 123158187999296) (lf 16443547813) (lf 16443547813))) (node (node (lf 2885787659) (lf 3539297) (lf 8560036922513145774088) (lf 2885787659)) (node (lf 26941055115281) (lf 94567664025616) (lf 8560226103384309628990) (lf 26941055115281)) (node (lf 62128917192781) (lf 927836086473162782) (lf 62128917192781) (lf 62128917192781)) (node (lf 1974445) (lf 7527136373262611120182) (lf 1974445) (lf 1974445))) (node (node (lf 10035389073414974177288) (lf 107212584501272) (lf 9395634188) (lf 10035389073414974177288)) (node (lf 135802505322663) (lf 1008889885857398808) (lf 135802505322663) (lf 135802505322663)) (node (lf 2023641) (lf 1144037459110920222) (lf 2023641) (lf 2023641)) (node (lf 136905641074869) (lf 9150539935839179931724) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 31337759285257) (lf 878307491728326696) (lf 1044925284241702948) (lf 31337759285257)) (node (lf 1581121) (lf 9371810764144247308312) (lf 1581121) (lf 1581121)) (node (lf 6241755165) (lf 8855256905078282829868) (lf 6241755165) (lf 6241755165)) (node (lf 3293443) (lf 1044957718626762766) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11074183301) (lf 3440961) (lf 116011630624824) (lf 11074183301)) (node (lf 57727649128487) (lf 1008916280780783688) (lf 1044928579018031146) (lf 57727649128487)) (node (lf 13893197963) (lf 109955995090972) (lf 13893197963) (lf 13893197963)) (node (lf 16577781927) (lf 136353267253326) (lf 16577781927) (lf 16577781927))) (node (node (lf 15944059559947) (lf 3441009) (lf 7231979435594699227144) (lf 15944059559947)) (node (lf 32439284424723) (lf 131951059927056) (lf 32439284424723) (lf 32439284424723)) (node (lf 123709085556937) (lf 16643981342) (lf 123709085556937) (lf 123709085556937)) (node (lf 140203907735783) (lf 954868679756480570) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 936828446616682632) (lf 1008913529116033048) (lf 855771899660582926) (lf 936828446616682632)) (node (lf 66524816023605) (lf 7822194189957278826520) (lf 66524816023605) (lf 66524816023605)) (node (lf 5973385241) (lf 7084360464600666636328) (lf 5973385241) (lf 5973385241)) (node (lf 17114783927) (lf 1004384089891045384) (lf 17114783927) (lf 17114783927))) (node (node (lf 972861642219094152) (lf 13087703092) (lf 11946688562) (lf 972861642219094152)) (node (lf 46734412161093) (lf 98959536406556) (lf 46734412161093) (lf 46734412161093)) (node (lf 12986944728738600517712) (lf 8265060173910305767468) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3440913) (lf 14161281072) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13356032135) (lf 3162443) (lf 1099005867393450088) (lf 13356032135)) (node (lf 128104447402121) (lf 1144037463741677664) (lf 1044932977064558640) (lf 128104447402121)) (node (lf 13758931085) (lf 1144024264971190300) (lf 13758931085) (lf 13758931085)) (node (lf 128108608430249) (lf 9371765743541136310324) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 112711552868493) (lf 3539321) (lf 78074720927756) (lf 112711552868493)) (node (lf 64325255864371) (lf 7600959357463881646096) (lf 64325255864371) (lf 64325255864371)) (node (lf 942163) (lf 1144014369366392862) (lf 942163) (lf 942163)) (node (lf 1657386792662138960) (lf 1144037459110920250) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 46732801187861) (lf 107215269134364) (lf 9529851918) (lf 46732801187861)) (node (lf 94905178124557991190806554) (lf 6715425574329711493144) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16711884953) (lf 9371810772940340330536) (lf 16711884953) (lf 16711884953)) (node (lf 136905708339416) (lf 1099000913752653832) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 123705863905425) (lf 15033983072) (lf 747687701855387684) (lf 123705863905425)) (node (lf 1630279) (lf 900812289282998300) (lf 1630279) (lf 1630279)) (node (lf 942187) (lf 12080070708) (lf 942187) (lf 942187)) (node (lf 3522845) (lf 116009483042852) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1138823) (lf 3244331) (lf 122606955397162) (lf 1138823)) (node (lf 99517413531813) (lf 918841538581725238) (lf 936838887815708708) (lf 99517413531813)) (node (lf 99135754527527676485877828) (lf 13422362652) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7047258149) (lf 13422362682) (lf 7047258149) (lf 7047258149))) (node (node (lf 92919001391241) (lf 3539287) (lf 87970057486344) (lf 92919001391241)) (node (lf 3020251173) (lf 819734300642754576) (lf 134152364916786) (lf 3020251173)) (node (lf 53331750412365) (lf 92362869375006) (lf 53331750412365) (lf 53331750412365)) (node (lf 1925291) (lf 8855392017465150701620) (lf 1925291) (lf 1925291))) (node (node (lf 113259295359110) (lf 810737552788455440) (lf 7231889365801174908940) (lf 113259295359110)) (node (lf 34638441930803) (lf 1116976278524887064) (lf 34638441930803) (lf 34638441930803)) (node (lf 974937) (lf 1080976068271767582) (lf 974937) (lf 974937)) (node (lf 66528305913909) (lf 9371954901322555981888) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 3691192343) (lf 107214597963806) (lf 936830091722620948) (lf 3691192343)) (node (lf 69823350956087) (lf 927825091356999704) (lf 69823350956087) (lf 69823350956087)) (node (lf 1728715) (lf 136350985551916) (lf 1728715) (lf 1728715)) (node (lf 14093884494345342271550) (lf 1098994316951322636) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 2483134469) (lf 3522871) (lf 127557509644336) (lf 2483134469)) (node (lf 819747502366670982) (lf 1008913531800387648) (lf 936839987327336486) (lf 819747502366670982)) (node (lf 8560262138234951729288) (lf 1080962874132037660) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7047274567) (lf 116561655005256) (lf 7047274567) (lf 7047274567))) (node (node (lf 5033517067) (lf 3260771) (lf 8560054936911655288840) (lf 5033517067)) (node (lf 35737416572945) (lf 7600833256674315042832) (lf 127556503011396) (lf 35737416572945)) (node (lf 53331750363153) (lf 1116987273641295902) (lf 53331750363153) (lf 53331750363153)) (node (lf 1679533) (lf 8855301946572114755638) (lf 1679533) (lf 1679533))) (node (node (lf 79724190736521) (lf 810737553325326360) (lf 1044912086343680012) (lf 79724190736521)) (node (lf 35737953558581) (lf 92369177608216) (lf 35737953558581) (lf 35737953558581)) (node (lf 1728663) (lf 94569274638376) (lf 1728663) (lf 1728663)) (node (lf 2023543) (lf 9150539936938691559502) (lf 2023543) (lf 2023543))) (node (node (lf 84628054252196339615170568) (lf 94568939208748) (lf 91270202982438) (lf 84628054252196339615170568)) (node (lf 1441187619047669808) (lf 9150512885654113337368) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 14832804045) (lf 918828887084318764) (lf 14832804045) (lf 14832804045)) (node (lf 3547567) (lf 116009215361044) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1105927) (lf 3547567) (lf 130856044576824) (lf 1105927)) (node (lf 31339370061861) (lf 954875282128011340) (lf 97867943788586) (lf 31339370061861)) (node (lf 44535388872717) (lf 136347495383068) (lf 44535388872717) (lf 44535388872717)) (node (lf 66528037642343) (lf 136353669906516) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 42333143965709) (lf 3178869) (lf 107761266884616) (lf 42333143965709)) (node (lf 92487031301390908245950482) (lf 810727101656629264) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 123709085556881) (lf 864790088797028382) (lf 123709085556881) (lf 123709085556881)) (node (lf 140203773452495) (lf 927851479636181050) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1204243) (lf 10938990620) (lf 7231862345302922264590) (lf 1204243)) (node (lf 35737953443865) (lf 98966247473176) (lf 35737953443865) (lf 35737953443865)) (node (lf 8120901705) (lf 8264961092519480180776) (lf 8120901705) (lf 8120901705)) (node (lf 66528440393785) (lf 950350789967396872) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 3959660571) (lf 548922) (lf 1310776) (lf 3959660571)) (node (lf 97926681079912863791333380) (lf 112155286552604) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1585320401457315920) (lf 7822347323339725979692) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3391763) (lf 122609506451536) (lf 3391763) (lf 3391763)))) (node (node (node (lf 40133852274697) (lf 3440973) (lf 720652915320127496) (lf 40133852274697)) (node (lf 1044928033423917192) (lf 83572547584016) (lf 458800) (lf 1044928033423917192)) (node (lf 61028331806735) (lf 1117004865827602460) (lf 61028331806735) (lf 61028331806735)) (node (lf 136904835899561) (lf 954862082686664756) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 918828891648401546) (lf 3277179) (lf 81373255860236) (lf 918828891648401546)) (node (lf 3825639461) (lf 8855355968876922372112) (lf 3825639461) (lf 3825639461)) (node (lf 1990867) (lf 113254932627486) (lf 1990867) (lf 1990867)) (node (lf 1657386792259289136) (lf 8265042170506912530496) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 99516071190675) (lf 116559171977244) (lf 7674728318260832927758) (lf 99516071190675)) (node (lf 3959857197) (lf 7527082313574408159256) (lf 3959857197) (lf 3959857197)) (node (lf 1007709) (lf 8265060171711282511912) (lf 1007709) (lf 1007709)) (node (lf 8523833451) (lf 950340894631034892) (lf 8523833451) (lf 8523833451))) (node (node (lf 123156108083344) (lf 98966985719860) (lf 765702099828031524) (lf 123156108083344)) (node (lf 13893181639) (lf 1080956277062172700) (lf 13893181639) (lf 13893181639)) (node (lf 1925349) (lf 113261777895476) (lf 1925349) (lf 1925349)) (node (lf 3473695) (lf 14161313828) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1204363) (lf 3244337) (lf 1004417077522071594) (lf 1204363)) (node (lf 125906229469349) (lf 116559171977274) (lf 7674728330355460833316) (lf 125906229469349)) (node (lf 99135754527527676485877768) (lf 15033171996) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1908965) (lf 15033172026) (lf 1908965) (lf 1908965))) (node (node (lf 6198790635083801870468) (lf 3539291) (lf 6272631650169745866760) (lf 6198790635083801870468)) (node (lf 3288702989) (lf 1080943082922557456) (lf 1044949469739221048) (lf 3288702989)) (node (lf 62127843434569) (lf 1116985074618007582) (lf 62127843434569) (lf 62127843434569)) (node (lf 15772246187) (lf 9150593965840568942644) (lf 15772246187) (lf 15772246187))) (node (node (lf 44531361898509) (lf 107212047859728) (lf 93467883945996) (lf 44531361898509)) (node (lf 93696104730989123407855638) (lf 10200793112) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778263) (lf 1008919572671741982) (lf 778263) (lf 778263)) (node (lf 136905641320661) (lf 8855355999663247949896) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10268893331) (lf 112163272884254) (lf 9932570644) (lf 10268893331)) (node (lf 69823216705567) (lf 1116976278525132824) (lf 69823216705567) (lf 69823216705567)) (node (lf 2056347) (lf 7379508371979579588652) (lf 2056347) (lf 2056347)) (node (lf 1148555359906676926) (lf 950340894765252622) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 4630814725) (lf 3391803) (lf 1728560) (lf 4630814725)) (node (lf 1035927981061849222) (lf 1080971125838446656) (lf 114360350015526) (lf 1035927981061849222)) (node (lf 5302231115) (lf 864791188308672540) (lf 5302231115) (lf 5302231115)) (node (lf 6912794663) (lf 113263388508236) (lf 6912794663) (lf 6912794663))) (node (node (lf 13624254603) (lf 3228009) (lf 936823494652854280) (lf 13624254603)) (node (lf 11215908654132547092496) (lf 9150359758868735950864) (lf 130855843250256) (lf 11215908654132547092496)) (node (lf 123709085573325) (lf 475166) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129856929871) (lf 9150539923744552026166) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 114908697059465) (lf 89620398686232) (lf 107761535320076) (lf 114908697059465)) (node (lf 35737953558569) (lf 7084306412609045069848) (lf 35737953558569) (lf 35737953558569)) (node (lf 2023623) (lf 105564391079976) (lf 2023623) (lf 2023623)) (node (lf 8523800631) (lf 8855446078252865290324) (lf 8523800631) (lf 8523800631))) (node (node (lf 88520954929289) (lf 954857689941966892) (lf 93469226237994) (lf 88520954929289)) (node (lf 1581216) (lf 9371900836136794882072) (lf 1581216) (lf 1581216)) (node (lf 794719) (lf 1144008871808286764) (lf 794719) (lf 794719)) (node (lf 3293449) (lf 116008409235476) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2617368583) (lf 3260741) (lf 1004417078864248894) (lf 2617368583)) (node (lf 57728185999397) (lf 1144026468625399884) (lf 7674728333653995716650) (lf 57728185999397)) (node (lf 12248998395249496195084) (lf 954868679756480540) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 62129453998121) (lf 139653010145376) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 81000834017446539126980612) (lf 3342709) (lf 134149546344456) (lf 81000834017446539126980612)) (node (lf 133602810945683) (lf 9371765723749927010320) (lf 133602810945683) (lf 133602810945683)) (node (lf 132506252353681) (lf 1008905279020367902) (lf 132506252353681) (lf 132506252353681)) (node (lf 1144046262788374734) (lf 1008919572671742010) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 10403094675) (lf 1335324) (lf 765690005200125966) (lf 10403094675)) (node (lf 94298575369917379513745432) (lf 109961363914776) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 14564368585) (lf 1144006672785031208) (lf 14564368585) (lf 14564368585)) (node (lf 13872496543863466164280) (lf 122604673695752) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1946329101) (lf 12885450816) (lf 1044949473497514064) (lf 1946329101)) (node (lf 125907840344261) (lf 131948911771676) (lf 125907840344261) (lf 125907840344261)) (node (lf 8302034753247350751392) (lf 8265096202707324796972) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3408153) (lf 130856850292846) (lf 3408153) (lf 3408153)))) (node (node (node (lf 79791760605869319544422404) (lf 3440975) (lf 630578718380752904) (lf 79791760605869319544422404)) (node (lf 10994520700901422022666) (lf 774698303697944592) (lf 13153894448) (lf 10994520700901422022666)) (node (lf 100949364644900102929465358) (lf 1117005965339246620) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132506789159081) (lf 1144013269854797876) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 17043571204107) (lf 3408255) (lf 6125057699778824273932) (lf 17043571204107)) (node (lf 7852171301) (lf 774702701744455704) (lf 7852171301) (lf 7852171301)) (node (lf 64327135043605) (lf 136347495383070) (lf 64327135043605) (lf 64327135043605)) (node (lf 16175145169) (lf 7822338327135587500096) (lf 16175145169) (lf 16175145169))) (node (node (lf 117108257235077) (lf 136352529055772) (lf 8781695092272004923406) (lf 117108257235077)) (node (lf 4362510365) (lf 9150395792063801491480) (lf 4362510365) (lf 4362510365)) (node (lf 679963) (lf 9150593959243499175976) (lf 679963) (lf 679963)) (node (lf 2089211) (lf 1004392886252634124) (lf 2089211) (lf 2089211))) (node (node (lf 303139) (lf 918841538447507508) (lf 7674611236765148987428) (lf 303139)) (node (lf 13893165191) (lf 810742494416699420) (lf 13893165191) (lf 13893165191)) (node (lf 1925351) (lf 136351522422836) (lf 1925351) (lf 1925351)) (node (lf 3195173) (lf 950357389050527782) (lf 3195173) (lf 3195173)))))))
set_option maxRecDepth 524288 in
private def p31457 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16cc26b85dea7fb167c3c653fb85fe4852419c8e910654fe62d48555277e06d49fbc8a727eb23a43f053f38e8a1d0430751d18ef247440e993c0a7e3213442988fd115a1fc445581e50af2174a9cdd39b11f5236e47088daa7df1b4c24453d7a7ae1fc2242c4850db91e1e3c387850c1d4fb600f80f8a7d713dc3c2870ea7d316fc25485d0a7cf13cc2db850ca77713cc286450987ba14228e8c19d2775471e8e883b5238d4f962798508a7c722b445553898b761a4437c9388a7c31fac3ef52e9a5d206d2054c1932775029e053800d01514f7e2da878ca75319c49d448df8c82187c46f53dd8a32174a9edc7430b961c74393877f0f364f6636686cf0c1d4ec62e193b0a7af23f445153d58e6e1dba9d8c5d3114623f43f888fb27614f4e2b793a6a76b153c27693b4906f215c41b53d1915622b442953cf8ad619ec3b753cd88aa161a9e5c8a3279323f447d53c7823607829e2c5c30e7e0e5c3c953c391464b429e0c5c30e7e0e843c953bf8aaa174a9d6c5c727594ef61fb8438a77717141c881db03c94ee621088899112219e47c8866a76f13b42a4850525fe4b429dac505036a4ece44488f90fbd4ec60f285250f254ebe44488f90fe54eb62b393a2a75719043cd53a98e86172c332860f0f0e1b343cd53a7834607329d2c71d0e4e183a3fcc8ad0ff11fae47c87eaa74716d42f053a18ec24e7e45588ad11d94e763f8939b91fa21329ccc7f111fa1fa2992c5c726494e5e3a193958e5e4e4e2b0876a842700fc10953918b6e0f74285538f86b6156c0dc480980fa202447887b88ca319443278544a71b23b43f2c8ad0fc94e2e30f8684a713187c35c428b8d2e02f4153828aa6cb0afc9a4d3490ffd2366323936481f7031c2d040f781ee003c07d480191b220029c3c697050d4e061069380902b1a3c05945e780be07fc40a822f0bce17b41089375016520560ff8809101623c447987fd102a08442f480b28bb714b429785da908f232442353858efe1e329c1c6410db54e060b08307266102ce0598282a6ff16c4286537d8e8e4dee2b586810ed94de60618288a6ef16e43c644658b424b2423280f8a6eb204c3fe4861914221829b9c845070d4dc645d87fc88e3119c23885a0a6df0fe421c43fb87f600a29b3c0b326cd4db610685ff0c0e08fc00c82e6a6d7083400b801f047e18041735369815a047406e417389fe05ca9b3c1ff052209fa983c55f0a89237e37c86868f67014498347718f66237a3b4c7690a5e1dc245fc81f11c222fa9b2c06b047d1f1647987c4a6c716ec3c65361902e1eac991535f8c0e1b6a3d2c7a500154d760ef8bfca6b7047415f5359901223c440d82be8f4f1e9c00548d991c2211245ec8d911e622f29abd345058d0fb61e3846f07d94d561e0861909fe0f6a9a9c55f0a19209e47888268f6f1edc3f35351878e0fb29a7c06f0a894d36320868491bb232446e5339a6720e1a9a5c06b04754d26479881ca653081c99448b38be6202c47988b2917723c4404480d840e014c31882268f571eac40646958be61ecc45d46938d261a542d053478d221b6a9a2c80911e2206a9a1c1a706694d06103862f0e1208a400882e2a67f02bc14a827ea67b202c99dc8f3102920b634b82888f5b1eb4416438583be02bc14c838504fe4ce64098840a66f0f1c029863107d14cd61e380530c620faa409c8f1102520a640588f310511f2645087c8a6671f1c42ec8e110b94cc638482e4a65f081c029863104494cb64708800a6571a7c064828aa65318bc38482e5002208a245ac7ab116a17ca993c69d05114c962d8855d0bbd4c8e101805f045d2be63e68af791fa1fc257ac6230d05045629387f511d2224a089c113002e0452577caef15ee2bd4255849515f12bbe9918af515e612645775323a6463c7c24d8f24a64712cc2538f1aa6430d641a1835b16754c7e1a3835d17092bde25c84ad09423cb257acaf515ee127c576531d80b618e4117531b84f209cc3128682a633183c36886b8a62f030c34b828ca62b193434886e2a6271ce43b19311876e239c474884e8bb7171c2ed879b0b3a1222987c29306d6361a435c8d310d51a2e2e3856509b6177a344c68b0bea1a22986c5c709e615742a2530b8b8e159c2f052f38b8e12fc224848a8857172497944238856108c2a253098d3a1b7221dd3050db110d621d852d08694c1e1e385070c5a0fb2982c69b0d321682981c56d039d4c062b681d0a5ff229497ec8f91111222e2d6850303c2222c97dc8e90fd94be62d481e10ba24bd63f588f91149220e21f845c8f6b1ed444152f18aca130c1fb92f125ea10e422686410cfe1b6a28fc5250a3e1e4a97bc5c907ee112425e848aa5eb171c26192f387ee123a978c3f70b8e130c24552ef8b8e133c2d985dca5db42ac85d825321811b8634e828c8dbf1b842ff86dea5d706e4974c7f111fa1f72973c56f03a14b962e281db0ef2079c971c79303a71fe445689048393074c29881c8a5c3188434152df8d4a1acc30752dd8b8a075496952db8d4e1ad430752d9859a0c7a96bc09d086d4b562ad83490ec14b4e1ca92cca5a316fc2a485a50ba54b3e96892cf1d720cec74552d1975a2e3419b8b7ea59f0d341a08e6ca59b06740f252cb8aaa173a964c0bb017e1682963c1ff04254206963803700624202963d105005a428a962c04901e5) (ReplayFast.packedGroup 6 0x21bc22347d590e2111a0adc7d502b51ec63eb815a80171ec400547a98f52002aa8fc73928d31de40ed94688b9f16fc2e7551d833a07962e281e4aa3715542e8c5bf0ba1546600f82e48a13157c2db85088f2f170c3cb52d58e764b52969c5c525a54eae2e593aaa7ff171c9ff54cf8ade533aa8bc1f328494e8e2e593a2a6ab00f49aa48d98412236240ac20310294de61059378a69708249a5531784164c5a998c20d26614ca61829328a6830c149a053098c9a4c22370c20b0dc108a61038228844f081c11343e5878e0f921f5c3c707d51c3e27b870e8447081c1114225840e089211ec209047908fe104823e8bc7171c2f145e18b8e17822efc5c70bbd17762e385dc8477082411d4239841208e211bc209046d144627985108a1713cc285450f89e6143a228c3cb08a10f9e1e383e687d30f1c1f4448b8b92122a2f2c5c70bc9100e1e48402851b082c146428784160a1a144c20b051112362e4848c89131724244448f8b92123a248c5c909211e8e2e587a28f37172c3cd479f8b961e7a172c20d05c90b9e10682e685c7083417142e1841a0b82973c1a325cd1e762e5879c8f43172c3d055038aca540aa3cc77f28f1513e1d1944ea7d71d249f5428b84160a2a995c20b26554bbe2b292eea98712b4a615515871a53d2a89c3f90a8954460f1858308f94b2e0cb85550b7e06e49fb92caaa1f510c3b0550d8292029aa85c19706454eae3a693aaaa131cc439093d8a97305aca5c55078d4250faa82c5c907ee1512a81c5c70b66133c2ef547d8b7e0d14a3e550185761bd2a08c5c7282153fe1f888830832219e4338874a9cf189434353bf8346073a455c889082d1f862df93bf1156229c45688e911da1f84a7354038b7e500aa73c55b06ba01ec33094e6a9fb10d421986210c8a1a12a7dc0990865174e2df85d2a9f30d1c39d8760a9ef156c1ae807b0cc206e49c68762a9eb17140c981e4a9e71274a545409840e50223f8c65d0fe153c69cd83b6a9df058c9dd54ed8a321fc2a75c7830f02183a434c8e910d153a637c8768a81f4fdc0d848578d52503a3f3c7e70832215c43654bfa97e105a3f7c8570fdd539ea5881b8a9cb53846c454e38b6a50e2a70c3751b0d537e24a8dcea9bb1d8c47188fb91fa170c47d8792a9b7171c9d1482b91c220aaa6cd39f0ec5535e3a394d58e561daaa69c7790b860e7439f8792a9a316a43bc81d7073e4ec69d885190a2e4b8aa67c7470edd53363958768a997172c369879b0f3e1d3c1d254c98aa61de41cf93b0a98f0d1ca62c73b0ec5530e330807929830f3c21054238ac6508aa5fc82d10c952f60988263025d03b607680288a0713b428154bb81ae12c48a154b98e2e4ed2a5bc5ad296b05a49da54b380f204d29cec5c527391fc62e283b7109a213c47e88e90fe2239c0f294b18a4a1d8aa57c35924ed52b643488e90f9d52ae1e792b6a9530fc420f54a78b5e5172a52c8e711d2233aa51c2bb250d52863f888fd11c61d8a9bbc72926ed50bea1781b51bbe058ca02c5612809527e19f82b9076d52762b7876aa937081c18654998ede19142a254978e861daaa4ac3cf082d521e1869487061d524e41787af801622843d754918b520754a00c5c52801508e39a9422a64f082c993548f832606d2286c4f30b721432a46cac101ae3752a45cab101ae36a2966c5c507424b32a44c4ed02c61412a43c04f04494fbe1fb93eea90b15040e54dd790d61f8a43dc0f701ae44ba3e9c8570fa520b647e887a8377082c41641b1837614640d84ab9957212946eb540589e65012a41c4ed0a9a05bc38b85ad0a0914262798508a72313cc9c854818cc2155c03c83f10942107a468c8d311a151fe29885430ed551f60cb93f8a8f719743b1546f8b7e51baa3cc5cb0e861e729a9c4f30b721cd49a95473a8e61daaa02c729280951de41888a2a8eb153ca17542389e616e4a1152eda46209a497654738d521a849f9547186fe360a215c4c5085551bea1e942aa8db13cca11546b8ef251a61cf92e38b864b8aa2bc55b28ad519e0d985af01ae4bee3f092fb03c15196a248760a8c71c443c6546182c606caa2fc18302f600a2a2ec0d703c1516e22485a0a8b305e401453a18aa64b4438b93a0a8af06d49c68760a8ab16b40b4945383264ed2a28d4150eb94b8e97181e4a89f1d3ca1a544d8346158c0e654358b9650d29cec1e5273a0edaa25c099260150962e39424a8934bf44725447811e0214014483f91f220faa22c4ed079e1402418c8fd1061510e9e488e2a8830fc4448c8fd1122149aa1fc7490e9a183aa1ed3d1076d50ee2c293c08a1b158c28654398b8e13642b285dc90ab215c42a5437920622064698880a86b1dfc3ce543380ee06e2a18c73526ed50be0b481b4a85b035c87e52d98e760cf496c542b8aa616a42e954298d8a1bbaa13c5bf0e761de41ce87932796174aa12c4df0bc5508e0c0850ca843155ca0fc65b0ec5173e2a884b50b9d50763238686a8374b2401454198f021e32a0bc4cd091d5056290841ea8271d1c3b554118b6613542ee540f8d42183aa06c52303654f363f887f311fa23e43f48887113607849e68502a81701dc0d954098c4a088aa03c551096e1742a02c5b90a19500e2d493bea7bb213442988fd115a1fc445593dd03c94dfe279937ea8034efc0c988af03ca1fee42b87faa7ff)) (q (ReplayFast.packedGroup 6 0x15546ef56358a9e15245a852cb80ea4b2ab19c863100d58c693f84ff233158be36b86d50c1d58b69dd93e502fe58ae31483e8ac53196c2ab87390b8610fc1f886c508f621fc4409619120615f43c852cd83aa4b32b13c1d503c9559e0819566aa970674aa5557b820655eaa24c50128921d72b12c87f1202564ab0cc86910de107c0c796188faf1f5c47655e1abc2078ab11c4ff084158863fd88eea5eb4bd42e9561f91da4f8c2e9561d817203c2b0dc163039d586603881d0ac2f068c0e8561587ee1222b09d3e30ba9541e3549506ac2314bc2a181caac1f01341f341cd8a860732b06c67d2999582e08181e6ac130fc4a9156078ade581633e876eac0716942a484a9079e557ab00c10d005157fe33e8768aac7558c28255fd8c520faaafdc06b047d57e633094c6a8a301e43309450abef1d0c3b755f5a7ae1742af9c097039157c63bf95ef8e861e6aaf6c09703a157ae3ea800aabd319dc30755e78c624d42af2c54303a1578e44088a8abc3148c23e55df892e548aaeec39b03b65472aedc6c5090211fc29195d98b06078aaebc6550d021bdc15d8d36abab10ccae9c3cd0a0557461c6879cab9f0e3435d87a2ab9b1a4435c55cb81ae0f3ca7f55c9879a1c449f255c78fd60782accc0d72b3157160cb834928e9570e44089030f2d4ee61e785ab2772140aae0c10311a556fea328504ab7b0e7ca7a55bb8e221412adcc04d07d156de23d94370f2156d60c98103036656ce9fa9588ab630fc408195b12b1154dea9b8504ab6321a420f55af90d21062ad6c421083e13fca0655858ab21c4428883cd0842561420c55ab84661d4432955a98d0219dc1f4554b83b6552aacdc7392b354b960c9810325c9569e2ac83cf02d255842c1888aab4b00640c255a38f3a1e6c1c686bb03d211fcad0c8810fed567ea7585a0a9131c44a44559d86aa06d42928760ab371b143c855998b5e1fac43a81e10b061172acbd4830e2e5192acac74b05ba1c3aac9c47b2b2316043c8558f8b0a1e4aac6caf7279250eea1d92cca63b157498e557d8e721e429c6d57d271a5312ac5c01f030922264448500a64f030c99355898fea21fc9725587aafa4e3496a55858a461d6c0dc55838ef253be39c8792a60b1c44a774487a60a121c22854c586925312ac0c3f7091555fe2258472aafb065c1a481b8aaf70fc423e55798cb65142abbc6e9083d55d605c80f8aae7159c2f25319834e4c62ab8c5670bb955be0c981d503c555b697f8500aad716a42e981d52ad3228c57b81e2aacf07849ccd39903c555969e585d2aac74bf445285d2aac30f3c281845b10f22232aa3c5a50e2e551aaafc50325fa557645285d0915716ac1e788ab0a051ed623d86ef0f6a2352433c41710ce116aaadc5550bad55662b58681298610daaabc39b03c9555632a876caaa718b41f45551819a03f40a6554fa8921402aa6c4490911552e3bc839b25c54d269639349059155262c1847caa8f174497f8504aa8b193411f55438a224cdc18955418efe1e7aa9fc5af02d251d41e79416912f1ebc44b553d8ef21e4a293c7570a4d54ee3a7879caa73188c1f454b1a7ea224c2ad94b128e954de9d981b2a68708c49a15535817a03e2a97d52f0eb954b632d8420aa53224ca94952d079a1c44288553380a618c41145531a73e175aa97c521082d54b632d8764aa572bdc45185d6aa5321a4449865b082e14843b155278efe1e6aa92d5090f35548e21f847aaa430c0c1368332aa23195413d54c98b52546aa61c53f0ed950ae9f293bb03060fa2a13c05107d1505e9d98502a80f1b1423d53f98c460f929f8c21f043a4d429f7c8fd0e014f763a3876ca76f1e9c3dd52cb868a4b2a9c3c043008e142a99fc1a7263f01a42a2531d8b62177298cc1a500514be622d847b105a21ca972c5c12a2123f6348931891f316fc9fc48f78b7e4fc247ac5bf27b90e161018384911713b444548f38b7e4be2478c1db299123a62a594c291cf16949db48e18aa6509a469c39f25c9232626293ee918b1724a0b48c38b7e501a109c61d042522e62df942a916f082c9c340b3840202ca458c359263d22b612a931c9143080c99f41e78b8a079a2ebc5bf0bad0b5e10282d685ab081416a42d9840a0b62169c20505a508be100822e845b0804116428384060a0a13fc20304fd0a1610182848503080c14043d787820f5a1ecc3c107b10f6e1e083da842307fc108447d8b8211f2282c4ed0a09140627685008bab16fc2ea47938b861e4a0f5c5c503d5078e2e281e283d317140f447958b861e523c8c5c30f211e662e187988907170424144818b82120223dc5c108f511fe2e0847e842b07fc10a420f83fe083a44ac8ad11291f5e45687d68fa322b43e847a991c21ea23dec8e10f791e9e47987a690b723cc42d484391e6210a3ffc8f30ffd21e6469887890df23a4437489391d2239a438c8f910e11ec647c87b090eb23e443a484b91fa224a0adc8fd02b520f647e883c8fab212c3ea489f9096230a431c84b10c51efe45087be8efb23243be483b919220ea3edc8c90fb522664788898888f23c422347a591e21e9244ec8f111891f2e47887ca8efb23dc3be489b91ea1df22f9c8b70be5226645885f2912f22e42f94587913e161a44ac89d0b0d224e44c858690e3226c2c34527912e149a437c8930a4d1f5e44a8526888f) (ReplayFast.packedGroup 6 0x3642067c00f014101766c4805d17fa2d1c42d81f3019e2d24651873903aa064ca358d86969337245a9856729ae2d241bc8b4c9b932d4465b856729ae36c6652837919512d462a781690b6a16b40c98aaf0fde1c446d58dbd1bb656f46e48b510fe9216e067944f03e61b945aa8ac1197205a42a787ef10b637ac2da87110f1a1e0ca278cb9032607cc56086e51b624bbc6e5807703660eec3ee8af72cb536c6a4680f70d7244ec30f875b228936ae2b394128fdf064c0ea854f02d216b4a9b8505110e223c57b87ef278e078a5a8d3f528152ac62a59560819f033c5a3498b832605a42d683492b8a4ed43ee871115ee57749c28dbe930f05a42d68b5115824e649da40cf8a9e05a42d681f30dca0b3c3de89871316329c548873f156232dc1a495bf019e32a2558c1970a9e05a42da85ad2ae2124c65494d311fe240448192fd27ea234428281b30e2201dcaeb8caa8f7b153c0b485b50b5a07540c98ab11b561ef46d3807703664fd43fa96449b57064c0ea854f02d216b439f92cd07421fcc97192fd0ee6518c2824ab195621cfca358ab2859f16d41678989131a329c65c877f1b4a50ec65b42cf82d216d42d681f3032636c43a9942f1b561dfc6d982cf2aae1f726d5c1930a9e05a42da85ad28761ef46d3807728c654da3dec19303aa15942ee87bd098607846ea8daaa877153c0b485ad06921ceca3195bea85f1d4c2a78ab116a22b0439d95bf27331dfca314db18326153c0b485b50b5a244442d8db11bb6372403b81b30fba2bdcaee8dbc9bb707542b292ef0bba374c26180d72ace376a6eac1032731216e0c981d50a9e05a42da85ad03e6159cab8942f10b652346ea81e111160f3c3f48dcb15ee130cb1c81e2a85f51e4412838d0e224dce0f293af0a0924460f9891112262afc5608da58ace597a3ded48b0b664bbc2ee8da7092612fc03b87bd1b55216e2d992ef0bba372c24984bf00ee37743dec3f12b69017602e8d908cef059c1aa88f88887059c19d88f880bb01745a34191809603c202ecbfd0f7a19dc5a781f71b2604640b48d89289e16b427685bf25a2228c45288a70fd64bf49fa85050a0618649b994830e26110c3ab835d00ba06440ca8193130e32e465483c1279216b427681d70ef207844258791007202c422a8da480bb16fc6c4944f03662244019840900ba01f43dd884310b60f5c2df943b296232a40eb8779285d52c64788386a87716fc65c8dbf03aa52441b4942f83c211544254443879a0f0496888a727ea228c416811902d223e40d894b10a4606440ca819300e200cc32a865b0cba195c4c38cb9195601f421a87b90926131c26987a5113232bc65684430d7a11ea9b9ccb71bd659346de47bd8cee1ef45fe4da58d8a1af4af54b5195620d2455f47bd8f7a2d446598dad1bc657143ee8af72ca51ef696888a315ee1ef458e965d16951ef696888a727ea228c57b8d8902d2377c47c87bd1b4a59ec6534da58692577465b47bd9b7a57146d242d1a5a2229c9fa81690366229497e85ad0a0600cc47c88a315ee16fc27682d11b62329ca41835d0eae07540f1889100b2102403e87bd2c9a4dca168d3c915ee0d24a1d8cb6859f37acae28db2819f0e743bc81d70e7e170c0cb81690b5a13b40da87dd0fbe20c49e488910fd64bf418f83230f32078428182cf05a2018431f86bd01a6033c30c8896904b1da430f877f0e861e343cd85bb2b9919de5fe8b4f1b1219dc0fb882516a232cca1795ad8e5636841bc8db8a85f064c0b4944f1bca1d1c2d6876b0ad637146dc95bd0fe61fd497e93f50a0650bc0d995d32cf120966c4944f0b5a4b4445292fd104a14140b48b1d16aa59345a6482582321d1c6c4944f0e221da43b586550ad620945a68b1d29a22d52412d2d1114a4bf42d681690a060f0445488d1114e4fd443488a30b7e13b46c4967b197232ac65484b52c0656b40eb87790dee1bbc479807b10960afc36286bd01621f54412567d8c3e1da233bc5ad0cee2d446598dad02d2064cb2987f30fea4bf49fa8503036a06cc1a28d372b76574e4e189c50ed2187c33695d329d637143c683cf0b76373ab29d5dd1b7119de2d692d1114a229c97e93f52ca62c744c4898d194e05a46ef947d0a0a23e40d98d370e22574c3b48cab0cee19b4b0194eb26c632b2b29d2d1114659ec9e48af7169650ecb29874316a959eeb349490acf301ec69b5677ab421202b3ac58d0bb959ce1aa93a0ace31dfc9ed874329d21e6ab37d44f1b3159b6ac688a2acd70f2c2d05655acaa174ab34c38d0775599e2d285d0accb1b4c2445663a7ae4b42b30c1d30f2d597e3bf87430f36525c3b787270e3a1904b20565dabba2d32b2dc38d29ea076c6c356599b9656f46da56578c821e1a9c6c0770cb64e32aabd3c915ee50ec6df81db2aad59561cd81db11462bdca8e5653a8762d54a1a838d2a3a076c5a65651906a20cc3fc964f920250eab26c1db073e1de49d8564b809608a2b24c7390ec1591e33786790c1d5916ade8da4abaf575c3b456438c4e5906348860e87bf19e41ef8430ac7f0d7432e8764abb3040caec847eac7b1a043b7563b820604bab1cc1031bb958de08181e2aba701c40d795d32ab10c8645393f5114620c40cb81b50372058c038830f04f20b2c1158320ab7b076cade563584b249da6efc1970326329a5a7d635169e))) (q (q (ReplayFast.packedGroup 6 0x35c2d795c6ad07156c0da56818aba16c42f0538d8ab64e32982c55b260a4b52ac9c6c507e2564ab3fc58108f54c1698281b4ace34f94b3893baacf34eec9f281612ce301440c25661874259849665663889e00a29c8c55f2721597e2af8438acbb0124026850aacb71dfca839524acb3024404380289bab012c6ea56538aaa174aaaec663113e201a441c3cf0b4a220c43a955cac8b19fc38056398ef22322af5d1c306d646f2aebd6632a39574e96a939f2805572e1ff810d0915440e30b92c726e208ba6cfc09b220520dea6988371b3d56d6a698d28aac71694ab155ad832623e2ad3c5490b521fcc57b87eb25fa228c0f0850308ae1742acbc5490b5a12c406b85d111e622942c18de29183198c03e87bf1181559e0cb88f8aac310fc23f54578e22515aaabc54d2b2d4fee96c93fb2bb9501e255843f07e2501aa9ec4ab087e5582a21c5b3288554561bc8cfea5d305a42a781d525d1543e26585e2a8830674a204bb18a9a155c5d854b5832e064c5e854b18e761ce462547d78fae1d8aa46c6bb0f35522e297879ca8d71704a204dad8b6636b2a32c56509b61792a31c65b23c951762d681972969514e0ea94f4a887135c2f1543ba8ca140296cc19d25b150be30386b8a81b11442d053fb8ff220d29f4d67703d54b661cd92d8a5d30674974951ca10b0fc48425253837644028fbd32d0f8d440e33f84dd08694406880829b052e0a848875101a202440c14c91f6a2030a4c14f9100a25b44b414c9252a79b013c9e3c62f04514e669cc8cbd073e380a9ccc39d074232fa97fce111c460e6c66752978b4a514a5dcc553177145360c992e929e943860289350a10b01dcada4f418aee174a5dcc54d0ab62ee26f5c6450c8615126f3c4ab27712ef65de85551e81378e43a84609bbf0a5c14d925490030844400838a85e30bc417a93fa85e30bc49144ddb8d5a1abc07a48c9919217426eac62b055208a26e9c5cb075937460cb81b49b9f1c5c2d595be9b8f0f3c2814db98ec236de9cf85d09b6b156c44993f50ec614940da4db3801e0a226d8c4c90bc536be2bc857725c50bc61789296906f20dc4834dad89aa178a6cfc39d25b132ce2b285e0995f510ca694cad88264772655c73b2a1e534a5a8d0e1210a049c8a64b4f87ee131421c4ab3897617524dcc55311e5262e2d481d5053e07824c3c09d0f7b068c980405d80ba3642168c16711f10b3ea83879c80bb2d1c6c482d103e62ff402e82cf29c61ef44c38a91195616b43568cad01ae12b4ad34987a9c659bc5a8819303aa153c0b485ad12222acc6da807703661f743ef86ad15ee1faca2e8dac92231ce40c981d528d51ef6a71854f03e624444c387bd1315261ea7185b50a9e07cc2d685672ae2504424984c9130e2a446558cad195e01dcae54987922207cc3de4911a9c616d42a781f31222261c4c5cca7196e32ac0cb83492a7e26e24c3c193130e1fbc3888b4f13164e146d94b4fa70a37aa488c5b50ea655c46d789110fde1c4437f8768957b59a43c942cf8a9e05a40f985ad157a32d40ea81931b760b3cade87f30fea1fac9fa81e10366035c03b8dd125de371a167cde9289e0b3a168c2d1168d2d263a393ce919323ec451482591e22d32338c6650ed1107697f948285a32d3c5fe8d89104a23241688671083a378c39c8cb303aa064ca358db8883b05a45a785ad0e8e4f3c6e295ad0ed2195433e8d3700f61ab46e783cf0a062234447886b0f6e503420e4671969e19c20c6c169233d06260c68011031119c633883bb071a1ab45a4873925a259ec4518ca9279254f25a4c5c302d216b42768cb71b7a374c0ea8779279a56f2338c67103261d1c9e7816919562d243958db096931da432a867d1a6e01ec3568ddb195919c66db8747279e05a42d686710e2214145a492fd195622942e884a913731ab465646718ed219f469b83510ed219f469b86710cca1d1c9e786ad0d4226e403d81b30fba4fd457b88a727d236b24dcc9bb1372367ca7595950c1d36dea3a87dd15ee1d1c9e7878f0d5a36b4a9f9659195536b665695bd1b6d0b461688dad1baa378cae287dd15ee4b346594dd5832e375419d83451b42583469b4dd582d216b49da87110ed219ec6e2953f0d5a373a6d3c4b101ae23ca168cd891b4e07dc08c8ddf1b520b445a48cb70692329a6d4c16911f1369e0b485ad1bbe369c388872b16924ed4653833b1949369e0b487690caa19f433d8d371baa0d146d3807b0d5a36a46edc4a9277137560b485ad28ea1f743ef92fd0a0637546d383cf0d5a36a26eacaf7259a328a464c05d1b2920965fe8b4f00ba36244128dd51192513c6f2967b197123260b485ad119227144e18dad1bc637940cb83490e7657143bf93b50fba1c4441886a92a0e50d43cd838d27b20c7c16593ea919305a42d68ddf2cf632e465b8ca70b961dfc1a495c5276a1f7c9fa871125fa229c35685030ba232b41e784970f1a32ac657858d119137566c48bfd00ba2d3c4128dd5138a270cb388de49bab36245fe8b4f00ba2094b3d8daf997226244c69670904b05a42d68de11bd2513c3bf8daf032e20946f383492b8a4ed43ef93f50e221fac97e88a70a0617443c685bb1ba2115c0f081d5196920964128cb50e222d226e5c56b0cf610c26e4c647047d2d260ea81690b5a14144438af710b754541dd405d80ba) (ReplayFast.packedGroup 6 0x201445d8813113a21843df803b085a187401f80b5016e0db420885bd08da04ea2dec5c9203e1a3c40a82831f5a02ac003970d20aa402a1b6c5c907ae114c09d836d023204840968fad0172044402b806b2e1a402a1b6c2c300fa1bac003901f05031a3c141413b8b92171c27085bd0dca046416140b780e2172429c85c70a561014219843708da1bfc2738119028e04ec03e80591f4502d6147842d007e18747cc80b7080a18d405a40b7851e0a041eb85e90dd602dc23680ef06d917a614782810b92171c16181190b7a0db425084b71e761ac479545bd8b92171c23684e286db17241b642818b92171c22980b705860464271828106db407c7b3868f102a0a0c7d680ab2df90a062e485c70962126c2568f22816f17242e386e50dd6138480f8f670d1e20541418fad015604dcb7e40b5885a10141ec83d709da16ac22985bd0bd21a3c40a8281050602dc05a86110dd61184439836d109518462de85390a560b0c30d84930c2210c230dc46110e620b442587790d921b1c31d847c8c2317242e384b109362aa433f8f3a8bd33d6c810842f203e1bac16083b5203110b62f4868f203900ee00282e9009a11bc31483e9080a184431a803a800b0ba41078005042100ee314804d08de0fa4216868f07da0ba42e387fd1006204c3ed82830156000c01d8f4f030203cc08c82bf05860ebc37581f91fba5b542138f668c230ba42028635085a1a3c018861126ea083a216d0210c3610b231ac6170dd218d4aae82108c2310141748031041e201440387bf113e184430b86e90c6a198a308c6112042186e213901f0dd604b41614611880a013414180ab000e01f42f5c11901e517a62e4901d102a0a0c7d580ab000e5c3482a90068077013423783ed07d213ec01d842d9eb610b4810403b85020a0c055800902ea03cc08c8375057d001630d86170c3a17ac2f4861105d200ac0018005006200ec7c78283102e20ac7b78fc320ca0c1c822836b05b13dbe23783e91e9e1ecc83796d51edd3d3e7a7842d1f893e660ff828f103e206c99688130426083c1088003007618442f4861b054e0a0c7c7d01d1f7a4094237850721c13de610782110c363e6430b8f930c3a3e3c018803b1e965b7c7bc571b80be5c32b8cc5cb07515c5e09b8112ae2b34f46a6839f19215b7e28396deae27017c117571182263ed2b87c7ab045d5c3631e822eae1717242e586f90dbd5bfeb848ff89af7017c31c822e8d3b17242e5869d2dfd2ab606186e0955707542d481e0955317242e38d7b093635da553c5c90b8e2aa45558aa709461ac4556570985523e72b83c1cf03f15c164519666adaf1cbcb6b56678a92599ab81c2171a795c062e48c9102063512b7fc64d0dc55bf60318110954f17242e38aab1552125c55356fb8b92172cb7cc6e50dbd5bde01b820eadeb1724061905580d6045a18ec31d20aa40bc12d8ff0ade715a42f04ff58ade1dba18ec31d2072097c7f6431d84ae09947fa431b863a149418d56f18ad615bc05256ef861a141c18544858d22193437d8484addb00dc9635355a66e0fa4023827aa68b10a499b486380be18e41619345045d1f06017841126aa01f443187c0add715a40f793feadd3040c252952b03cd5b9e1f8849d08f9295e52c8a5700515a5638482e29e5b010409b96949e4b3c9478f849d1e593c6e2578f1aadcb126424f8f1c9e37128c25a8f1a9e4b125c2548f24adc715842dc872927c95b8636883fd0911567e2dd959eadbf10b4311804707d55b5e2b7818127ce5b5c287563b893658eab6ec551093a1742b6dc5510bad240e28a85230ba24f5c0f2479189461b1448187910a2e14842e895e308f5240e481890511024f8c23d85150ba1570e36294070e7e570ab6cc551096a2322b6bc74703461db40e796d5808e188c21683e8ada71a5c31582a50d715b462448117029d5b3e151804b01f15b364be865b12e12cee1a9833d06aa2cea852d6cd243247cc12890a4ad9b5b34122825d215d5b36864824724715b2e46888a8ad9316e42dd9350ad4f10143414c6d802600840784bef98da19745f748838952220a927cbf70cb62fba855d0ab04b6093c133909ca1575a9c130824921554436886924ead4f5a9c850524fa4220a84897510d85360a7c8865201a49e0a4c14d9200a49f483414b924ead8f0a6414b910ca20f0a6414b9106a233446415091fead8b0c4c0b082e6ad87003c00f8186ad83003400c8186941f154c2578db8941b2834507943ead7f11b42735209a4920a5c90456bd8c56089292ec36b24b929865358a4f093e298250cca19144257744d156bb8fa622bab5cc0d702695ade1a394d8ad6b12fc2ee56b383e2536ab58c39b19755abe2dc87318e6218a49f256ada89e37b26dbcdb70ec55aae34e8286ad53027427456a784aa47b2a6cc5530cba53642e949b5936a259c06a8918ad4b18ac11155fb8c9a57eab51c5530ba5596e3bf85b92cb55a8623f969f8aea1742b4ec16327212d3e33f8b4ead37169c2e856998b4e12bc2e85697809a5a5605c80f2ad27013c2885691809e014c285568f8c06182436e568d87ba367a6d7c19d0e76154c1d08daf2cdb59b42e9565bacb61e32b45d283028e44ba982c89327ea4c12a98c553096a54c4a0f56899bc62292b43d62125a95a163fb88810fea171408183f110de15ec23e55c78fe6)) (q (ReplayFast.packedGroup 6 0x20ee2ea93d703cd0d8e4648005063a3e6469b80b50b92172c5608a7f06c637746f484a3107607b47d7906a90772afc7eb4363800a02d44648ac114fe508c0d580cd1f320c7434e82e90b920efc7fc905d03da07fc07b8fab08de2ae483385a50426200c41d884706c60d7c470838695831ab41df81ed01ed29fe4648005063a3e6469b80b50b8e378453f8abf03da3eba55fc5c90b8e14f429589c52d52074253fcf99000a232405a85c70b9237641df906b03da129c55d48c99eaa3e647af88c894eb040c55748c9800a0e347b78a750a7614aca6a88c894eb17242e585c716aa2b046f28ddd0326155408184a52a5607a2464c0050b8e364c1c680050b92363c7be88c903261554a488a751146175c2528a7e94eb2bdc9e481e90f26040c39c8abe91933df45a98a750aa61ce425288c90af25ba27bec5851eea2d4c53a85532dd13dd62bb858528013dbe0028ca29ebf02d47af83be995f156c65794c49ebf001418e8f991a6e050c1398f55051600146e98325208240a4987904c9eab0eec05a43ed809a18a41f640b5800a1a746c480b51ede3d547f682970516405a7aac0050d3a362405a8f6f1eaa0a4c1458fe89eab001434e829b1b1102d67de8f7d016a3d547af40b5800a0c0c45b80050d3a362429d853d1eea5c6419880b51f1a406a7bec0050d3a36247e88f7d05260a2c7e64f75800a1a746c497190a7614f419880b51eea40c27dec0050d3a36247de82250096013c0228f5f1efb3f4414f8f7c9f7b164c2c4862f0f193e3614c8f8c9f632b8c1cd8ade9f5f17242e396be9f5717242e3906b2d7e3e727d4c5c91f4f00340078116938b14f429595ec92bb2574499898d29222712456c20111593e96033809e9f4734dc7ccd04105363fe27cac01301f13e4e02596bc9eeb0a4c7ba4f8f8c4a3e0e02582249eff050c0fd4f758516406a148cff920520a448204f6f9ede3e1c14d8f7e9edf0a8414f8fec9edb096c14e8d369ed7005c1444f67a0823e7414a90288d3b1a741d797189ecb076ca7a4f558b8e3d540fd48838aae220a7adc6251eb53d7e2e3853d0a565c1a7adc2711eb301141124e4d84de39327aac09703f13d3e03e8f4d8f7e201276ac5ff0d71340e1a292e88d8f191c11e42c39a120f3c68140b58b961b1c76a82c3016a343276ac6c70b96339c75d839f1d4d227e44f902f1fda09147fe489f913e3f9c12b90029c9b191c1b6c067047900161b6800499e3193411c4c998d8a306a5fdc0c305552fd60358236959f17245678bf3999a040c7264bf1998238ac0818ac895530e7c5e64aa7979a3094b268c12913f090c7fc431d863a2aa4553902f048a097444f4aa9863a09047f68ff10496098c7f3861b1ea92a9e120824304ae0964801861b1ec9227e120831d1ffa186c7af489d80ce08ea410c067046d0db61b6901520824174120826304ca3dcc033823b0c8e41c230dc067085b191c11d436da082092c82e413b8b92172c40e8d4c800b0db4216861b075e0a3c002884710420afc820400586da0ebc14782e9071604ec2c98589000a0c243c64005800a077c7e4461b8b920464b8097108277001406682ab262e00141b682e9051e04ec1d7861b208120763628d448c370a3c9ad881f265a5bdc7fc413b875e3e947d396f70ffe207415f812b02763eb47d7861b113e3ec230dc5c90b961bec36f442d86da0ebc00280cd051e0ba410b82ab0c3610b47fc96f70ffe207444e8fb11f4e227c7d782bf027717242e38119024e04ac7a68fad0dfe04ea44fc3af0dd20b2408c803a913b3fe4b7b87ff103a0ebc9ad904090570524380442dadea030c2168272900f1cfcaa547fda6e25c6a1b6d71906da1a7683183b3076240ba30dd70b0d3a09d21b6c00506da3f9430d8119051e0ba48208ff926ca5bda363c6c70d930e641cb839319c91b1e2e58cd10c770e547094635a3ee037230dc5c703f5184611d801d0c1d0db610b836d1ab6171c6b485cb1ade3264a688bec86db085c29d853d2e060db4b8c83751792184418183308c23171c2e5852b17ea2fecb2685a70b4a2fc45f9873527cd0db6b81821706ea172c5e48bfb23a22fa2161c3a1073a33c2160ce1519820e7c71a421180b65c3205ac39b1da9015e326823a800b0a3c820800500ae0ba4b7f8031041e1ffc40e80b505865bec83940b58b920464090971080af001482096ff2e120ba402b82ab051e02d48118f6d06da0a3c2f48fb10bce404402085c90b96171c308906d0c2e08443fe87ff102620749b3836b06ce41248308325074e0ebc16086e50dda5afc834461180ce09bc051842f20d2049455345e98b925c5a05ac5c92e1602d48108f6b0bd25c5c7d745e9ae1617242e585e7262a403a05ac5c90b96185c10887ff103a02d47ad85e91e9a179c98a8f588bd317242e596f90b920b0c2dec119022502d62e485bd0c225c5c30b82110ffe207405a85e9058118462e485c708da1bec0a284e6816b185c10887ff103a02d416185e98dda407c7d685e7201516f62e485cb2629015e00296ff051e0ba41538f952e163e4c30b82110ffa22ec02b869d1f05015e2e48639045e015c02f8f750186045a216c5c900c6045a1b6c1431fbd04ee21784e8816f17242e586de800b3e741538004816b0ed482881251f5100ee2e49710800b0ba4b7f90411f3a3e6414780050ffa) (q (ReplayFast.packedGroup 6 0x5cc62c0845cae5f018c087572d8cba4792af3c0532bcd5cae1f383e5266e011c311827aae5318a41f257278e721de41cf94dcae4b4eac9c55723809e089ab90d65107420c7aac7c76111c62bdc9e4958f29e95c7e04d8278ae3b013cb67571b842e0c4ab62d6c506195c6605c810eae2f0584172528f85ea4a3aa17d6a916f51d2e3a8874b25b517e6064828c846317e4a174087810e08c413952e1840e082c155446384f6591c970445f88be15d42315711a5aa5884aee570b85e64a3aaa1c7352a855c26179926cae0f14bc2988332a5c309ec139864725c15c0e1cf8e58aa73109ca9c5701ae022e041a48e6eae030d5419e8b8eadff18ac11356fd8d2e0a32a7bc739032653dab7dc10308f93ec67d8839f07422b6ab7bc063013d5bd61d1953aadcf0d748eb560b84ea582c13d56e586520c9c2a252a5a4ee4a9437492a28a5714ac2d05447a54e511ab6fc4972d355b3e315822881eb02f407a560182165802b5fc62f044d5af607e814aad6f397c1cf8e1eac9f1fd4b2756b586921cec449883325aa0c7c38882cb061d5ace92a829b24090ffe1ff8490ad531ce4aa756838b920fdc82453678cc216ac1e79366ace71ce4a7b46a38d46183ab32c39f2b0556762a985d3114e224c9fa959cacc703f424850e18c524382227c3f7089d55b625483cf2ada1742b1fc48d09220fdc2755543a776157caa1560b80ce08faaf4c6610841561e103830aab03058c91e4ec59de2577476255718b4e594aab0c39f2c7155769fb9652aa9f064ca3449798cb65862364c6c912f23402aa3c00d001e043aa9ec56509864ef2a46c73729194c4e1cc953d0a324c4aa76c1db072253b4aa3554b887e040c0f195a108f92afe0c98739157e54ae57b93c92a55551e0ed8391273952e62d594b8957f0d6c2ad88e30fba1d841808abeaa7b1ce41cc83b7273a21342c288faaa570e64a78d4ef0b0a53d2a62c39329e24152a42caf72792079c2c294eea877156c1ad8762a61f4c3ca1d833d0cb63adaa1dc5570b560f3c38b9448a83f10fc1f892f8a8031cec39c8ebaa7e3085c139524f879213d42a24bef97de198492753e78b4e173a9e6c5cb09e616e43bf92c8a773039c0758028a6eb4fc413d53678a9a4d9a9b9d38b0c3e3b527b6d21d24ee4a8c7b6913a839b14bc0e652a7841a0824199529d8a5a521290fd2a7233e13fc94e49798722487a4bbc439086625ae311935092d3499c1b59294911313b42d588708f5b25dc4bc80288be725ac4b480288107222420b40818e2a1c4c16c87ad0be50006040800101050f4625583d108b51d7e3af85170ec94dc63628797286e55829b3d54f0ec94d960d195ec932f0c4c185870905cd26564ca899700514d6e0d0808d03954c3e2ab85ab079e1c5ca1d5307898e560297cc7390ef21b14adb52d78b864f24448857d29dd48f62d58dc6a43f0e3c1c98cee8c2308243084a0d8e9e2832431c24f10c547de2d4966ca3a31cecb5b4de78a96379a8e3c55b2b0d44662ad963ea20f1544a0f50d58aa6551a6a4c54b277122ae2a588aa827704ec6a44f259e363c92852c4a32dc92ef65dc8bbc8f63156ca62444789e21ec20adc4f102b50f161e284468fab0f143ea50258b964092837c5b32d6941b605e96ce9763156c5d842138ace525a0ffc1ff04251c360b585550b4a14144438af729e9181e38586070c021b7438687a2a0cb15242d2955e94ff157453f50638ad25aca830c309279941762da9570a0ab1de41c994eea0a31b14b3f8794a09b123c24683ff2cc51e7e2e784b51152234437b47878e9a1d243c393d90f3d41262799306a08b12741f8847a890f16840628486a06310fc97c4fab8962118c7d59666a05f10fcb73502589ea0f242b787430a891e463bc8790a047471c810c3b10766471280fc39b13a1407624884e0a0170f1c1e486030bf6157c805501b84760cca80cc0970d0d0ee61c683b8a02315742d893e49fe30f2c30483c90c06132c7f8500f878e0f2430185fb0aca136c805c4310866026c34250078e863fd2801c4d31f193ff639c96389fe31b6c2444fed8db612427f4c0fd00e2052a4a9c9530cb625227f3c6c513e9283e2d38a0e9fcb13747c64fdfa15642927eec3c7079215b421b4fd7a20e44627e8c39f0f263f3629281e49f8b19f413c4fc3802a008c35680f89f7b15b41e383c90cfe4b5a6f2c5ad1bc93d562e584f5079229563a78f5494970e7cb054a498926372c3568a49092e12a45254a4994aa12745244faf8b4e125c21f96892ccd3eae43c88a89f1b0f1c1e480990ada10ca7bec3cb079259926e5c3c70792372a7bcc56f29ad3dbe2b0850a9ebf15bc27a83c90e8e3d560d185449bd305ac0b389789bcb05bc0ea93729bc3085c13d4ddd8e5630162b79496958328a41e78a32957f0d6cb414abb842e0c3255cc7392ce5113e085844f09152ade93d923d049a090c86a8f5b243d2ad62d7855902d254f253fc5b10a1529d633695e88d33190434c860e91c315a49d148c994ea363a1b1c39b292100ee7cc800519460d8c4648119000a3e642e48c05020600ea1b1c0b5077e232408c83630b8e07dc8208f9d024e077c7b981c11f91232682083631f320c7434e82e9057e207c9968ff92dee3de2423c5c90b8e211c4648dd909423712464c4a5096e370a423c5c90b8e2aec55b849d1569) (ReplayFast.packedGroup 6 0x4532a84d7f12fc25424b738d68aa131dfca849490b00b064c1aa82d106f23b42a9dd8052a130e34a9d9508b00b064c0ea94f529221fd46b48f0f27ea0d74a3a57f3afe25f84a848a2506aa475aa84d7f323ad28963bf86a90e9e1e743cd838d292228dc51a8e872a1256549ec47879dee289c5129491071a1e1ac01c4d3013614241ee8721086a19bc96f58018956501c362843f07e221fcadb857d10dd5ffe9dd85110abe4cda3c3c7870f395ff678c951f1da53bee789951f1d9d3b2677d951f1d9156762d2816b0e2e5672ae7c7372b9d5fee25a84af1de95fe6b338efea9ef3c1477a8d6329ee2e92bfbd7412299353e6a78b3f06a62dca6a7c35506ba353abfac19306ba35bca8f8d5aafe722c459f83491aa95fc6bf08c14afdf5f84a128c62afdb013c0c557ebad7a079a459d3ab0d050fd61ba8e1e87e70dd471043d187ea0fcc1e888b2afd34ee40a557e790a64f8cb6d57dd95ee12d4bee57e5896a175abf0d7e123ad5f8e296848aafc30ed48e64f4191c63d0447657df84f254841394daf9b5e2c12beec8a32db555768a6948f0af25572bedd62128415f660d183a6afaf142caa993baafab0dd469e561f86fe3802a95c3751c4915de39c94dd0ec615dcb0f54dd8e7253729c7c3810d5e5392206c35b0326155c2e287392a560e6497188e30fba53d42be8763271e10343fa57d386ea2d6a59cc34f06b20d6c59c57cdaf9a307abe8c37f1d415f3e84d91b3048e46eabe6c37f1bf5045e0a58155098e045abbbd77702164bda02ac56d02fe01527a0d3c927c63d029d0c73927415f2e1ba8371181d5f261ca8e028c770e6431d53138572197498957c79c2e0dd460b54258b6a5092be2c73526fd5f0e9d1852f28695f060ea816722995efe126821096fb0dfc5be57bd8a122e52bddc34f0aa60e54ba782f510695ee632e82b90de91afe453957089e30134277c62926a10f4e2dc9542820b582423e84ef09e20f4420b86c30d7e041408383d2ae5b01c4bd95449add638ba203c54d09da1d74a2488e311da22449f184070ba13be60a680fd03c6063ca254d618ea61a2477c972d1ac15ede631865d17d95ed61f8849508311ef604c87bcaf67058c0e4406b80d608f20dbc1b71baf375ca5457b1910a1fec0f143d387a6225a226c44d09113b861a48e049db71d4c34491e50cb619846b54ed79dae12d424e8ee09daf3b5c2518edaaf5f2404449875ca05f05540a584cd01fa40bc7835447834607240e69446a5d7064c97581e2a6eb026c33f93751b3d4d9e0d791869b8f1f8469f40818b561534276819d0e76171433093672bf25c9c3eb88e311ca0fcc41893c925fa0c7ca778dc70eee0202afcc5572bf15c3632d8b0a916722ccb8655fd81ae0f3c4454f419e8253ba46bd5fd08e522f61ca819d2739226644c88d68e371c6c45e8662af5b03a40a64af995f2079a414c39923b20ebc1d442d985b220a411757ab81b62d2abd4c1631b695e9e8f491e50eb6475abd2c1db14955e8e57f821715f95e86964845087c75974079405587c64e1cb2e969100a9176e2ed86d3099216342c784890a7e1e6ab04c4952c115e7e451979725c55e7636188969af314241ee809909a653f26b8cd711e3e19846bc4d718cba196c6b857998ad2177aad7d5af114d20d639d819d063e20d49f187f92f315e6e05c8154ae9f5d3c47188ed15ee4f8cbccd2d32f2f15e42e9579586b6523abc9c37f06e2304a431c73b06860e540ce83230ec60edc43181e8af23473484d825923651d9632d855711261d942909420aa5f12aca97578f981e05a45ab578d86860d3c1ad8b6eaf170d64a6c576386a65d8abc4d6291e0d5e1e746833d1d7502060ac8080af0b0fc43eb552f8b560f3c32d952eae63221c44693c910f25cc43c95783a25e431408d916e969f02745a757818ea2544a07ac2a301e95dfe15b8d46aefb4e1c0e754ed857219741ac94ecaa5f155ca97577b8efe0e943ce577980e20722bbbc3f7098e25dabbac1a32ee7027498157718e661c8c3074b6382062d8abb7c4c9263951262a69448aedb1ce41cf87792e4e53bc480889305f61d723d5c7ab0f8d5dae32a87110eb952562559494aed35d7c5d4576782c60c4abb2c56509861772a97c501111a4bf443588e52a5d5d8e32e875ea6234c443b057618d3e1142bafc3cf27f155ee256843f2af55d7632d87b0a6ff15749bf43fb87920fea206c40d10dd39a61aa83491cd104ce3e68132aeb706cc0b18a7eae9353acba457598e225c42a82d3190e965412ae4c7c50f751d9644988690eca572420b5757909e0edaac7c35b0ab61ce41cc958eaeab0e647124af995f204c29fcd1db27f2477a2edc6d3099236c42ed85dcaa971714aa5451b8a3621c2aa5c43f0206126caa581e30a365d4e43887f2946328cc5188d671d66021c01457519ce2547c746574f8e760d0c3b046838c3e1a0a043c217010d5d3621f8888901322b402d8808a9e32bdc9e494f0ae9709f415557498f1a1c8496d5747aa3e3c5aba2c09b087152963af94a50ddd5d0eba18ed107323bbaba1c391073e3c5aba0ce2f2e7f0e4470f573d80f606e2b9dc66123a5486e17e921aae7308fc1fe864d09215cde2fd86030d095cd62fd86030d05236613988d904f53fb630183c90c120f2c7f657338cc23a3a2fec5fd0c0a1a12adfc54d2b7d))))) (q (q (q (ReplayFast.packedGroup 6 0x228c57b81d50392058c55580cd1755222e2d485570ba622943f581170392058c55580cd284605f40bb97e10ea6580c06d8f111b12196c62d82411116085c5fd8a3098b73c4420286891ace474c84c82630f3d2eae3bf879d071a5faa0e6c787022e5f84a118a25039201c40e695f30aae10145d58c632ff6196c62d969b114e21a421083cf18bd2eae3bf8557111e1e6c35d8c5d093a0fc45d5841f0cc22fb25d5c49d10ca21a441688a72c125fe2512c16318b6580c62f4787afc238bcbf097f10f0e154c51291f71c692896bf081171dea02642b696171c091e1ebf897e11dea38bc5128117013207542a985a90ba6228c4528af70fd63bdc5d5819d23a2078c07e87872fc234fa5d5c117013215b4b0b8baa9def5f847184ee186f63622766c65d298d3b26bf08e2e9b8f067c0bb81ca97575f847024a25822e02642b6961728461374bbd856d0a7e58440be89769117025c3c3d6732be506dea118c5e822f371c0db9443022d06debf08e2f2fe2500c45292fd0b521e1c51281b70ab6064cbf08efb1756222a3c3d7e11c5e5fc43c39402974705a42824787914e4fd451281b72fe2156c0c981172fc23bec764816909a606cc0388786944b06dcbf8855b2fc2289477b8e8706aa059cb734a25836e064c08b97e10e6a1424764974711175f84bf881b70326500c451855b022e1714356888b1fc247a48eb84b50eae478444884c107e23b320dbd7e11c5e5f8408b97f1036e28945d186b71b1216a4a0188a5114e1fac44993f51dc23f6432d87b11d6605a44c5879e9fb33adcae28f109dc31ab408b4bab82d256ea5d1d7f1022e5f843a786b71b122e8c1bd8ed097471dfcae89490944b2894bf097f11dee38ba512d7e1022e06dc5128ba31da23ad435683490e765774bed8f1497472894bf097f11dc25d0a512d7e12fe206dc717874f0efe500ca4888a9071a23443d186bb144a196c25a86ee944b0ba45128e30836f045cbf897e1036e389c2698ba301365f845d58787280638ba5d5d7e11c592e8ebf097f10efe06dca9d478782d216b40c981d51146229457b87eb03c655440f041b7822e5f843a981b71c4e134c9c8850920161cd429398032fe9149e0098025030906de3bf81172fe25f84bf986a92d1a1e1a08bd7e1022e16d4a12868b036e2e945d58ba30956196c2938baf1fb22e9c26593252ed13f6632d84ab087e0fc436287b48a4f16d43458ba3284a2eac32d84ab0efe4e8c2f1852f09961e6c5d386bb087e0fc43da41b7afc238a4bf88117036e5f84a1285b50d16149c71381931df65ff41e784ab0cb64fe455a84cb1d9906debf881170a4e064cbf081b71e0a547c76541b7a916045cbf893250996149c0c997e1036e3b36786951f1d9906debf094250326149cbfe865b0b8a156c992849307e23f64ba8835502ce523c0db807129ed3f6699284932f8a1cd40c19011079a54e420b8fd923c6474c43287571121532e6b78d6b1aca1ce4c00548b822e16d43458ef5afc2389a293c55b032616d434581d52fc217143bf93a32f865a042f18fe10a5e0e34265879b29ea1aec3f987f50fee1fec97e93f51102522c77a8eff1dfa16b40b4947507e2149c282548b8ab6389cb048f0702d248f27f4d72b23b9371ebf08b5c91df57ec13c488f8efe532a08bd7e116ba5f8471797f1022e223c0ea81932806228c57b81e301fa229c9fa88a50fd6156cbf0950902d23bea447d7e11c5e064cbf086771be207540c9940311462bdc0f180fd114e4fd445287eb0b72156ca8481632a85222e78c94d11da50b3e96480f8822f371c2ad81932fe20754bf08117059e23bc7808f0f02d20f3c91e888b110e223c0668af70f6e078c7f481b291df5f842ad81d50326500c4518af703c603f445393f5114a1facc049508859f156c0c981d52fc2522c51b8a351e025d04743835502ce523c8a687e30f6e53dc1c6886b11de01c41678f150cb612aca0a9420ae831cd4bf0948b1e0228d451b877f0ab6064c0ea8ed1300a5fdc1a48eb52b2a5d04a7a87f506f64fd46c481b3042e4b6c038823304e55fde2ad81d52fed601639a82e90b72156c0ea81632776144429783cd2e8253d43fa889310d2601478a865b0956105c2908421035e1d8ac02ca252ef50b3e3bf82cea91707540c9940311462bdc0f180fd114e4fd445287eb0cee156cbf095091be252441c6948aaa13064c0d980712a11522e39a85b90efe522aba1c73529220e342dc877f032623e4a45c16329164eea08bcdc7022e5fc2a7bc5af03aa1f743ef8af70fd6078c0f080fd29ed3bde0c986771be1045e2ad81d52fc26014ba1980b1e023b4477b8f0f1d0e16bc04d81692e8253d48a687f306920dec3f58eb51b1207840438217019a045c5fd814ab017064c0ea94031146229457b87eb03c603f4713809b2a1260260b48e2cae875f84c02877f0ab60754ba18a37146a3b4477b8e8701361cd49a981632e8245341a4837b1d6a3624aca82170d4e591c13d5743afc260140c981d52806228c4528af70fd6078c7138df1013603f49a9967382c6542655594f7819a052a6e3c1932fe25f84a849743080a53dc2d78dc71ad259cc78b4dc7afc2371ac03c4051db55d1eba38ed0ae875424bf897e12e855fd66a791d6ae87156c0c997f5300a3b24ba896e702c605a49a98efaadcf064c0ea88f92e86) (ReplayFast.packedGroup 6 0x1fdc57b888111465a820e2c3fd118906de0ed870c822f05ac94b410583260d54a5c4085893a56bcb6e4081822e021404b810501025f843569806810b045c04097e128920214bf881170392058c04081050aae5f842d485d3114a1fac35b8d8913160dec769865b0f3d05362d492f5155504160a680811dea134c08b8105038905360a697e1022e5124040414d829a075408b8ef50132020426980850ea6154c2d485d31146229457b87eb036e058c55580cd1df106de04c856d1b8e134c80195f326b6072c94e818f087210cc0f185fd07c203f4bd68028829b045c77a80990ada371cb0b808109a6400c04281052dd65f842e281b718c630fc630896d0b4a0674203816302fa1e1c4e2944b0a6e15040d0843907be00a4337844b01d2567c060814c8f0f1cec2a684ed18c62fb4bdb83471d9a1f5c47283ef25fa5752203c54d12da5bac63080990ada585c61f8dc709a6400caf9935b253a2fb42198ecd07c223b401493e32eee599c2518c5c838b15b404c81c9289615040cf843307c2062a082c11701025bacbf087532846158c04281051dea026480184d30a120f74a7e87110866600c1fb8a3513f228ec5088a2d12da154c39d833d094616a46dc4105810a045c2b180810ea64d946bc8085022e158c9b297e11ac102163568081822e5f842e2888f020a101c2ab80811e023bfc2da856911c250942ef84ed1e0a3c0c24984cb0e723bf41f886c512f25892040c407020a045cbf08837010a16d42b488e1284a177ca008493099602049878f132f123c42040c117010a15a420388e10b6a177c24984cb18ce16bc0ea97e1106e5004a128557020a020432d81c518b6025c3c396291e0e3ac4af983cf033a0e840b1923d110e5cc457b80cd2d7a07aa3c3cf131e1a28c4af941c58cb61e1cb148f0714563ac451781c48f0f50042ab85c51e263aec78684ed033a0d1cbc24081810a16d408b85690bbe132cbf0883711c25004a1284070aae04142e28f111e323adc51e8a391e160e840ce83f101024b5ca6588872b0257ca042c837111e0414bf080851d0e318475a8f0f067a1cec3c34837880e041408b97e1106e28942da856911c2177c9b2849309962914520865b2c523c1c5d5d617274e01c40b18de694833c446b58a411e1529167898d6f1e1a29069d3866114630fc40b188aa944b101c082888f2fc202147438f151e1e222e38b952e906f223cbf094251c5d101ebf084070b6a28c21e8c5370342506a082c88f022e5f842dc8563144a2fec5d581051e023abc4709425264a0cf47828f030926132c1d087651dfa21fc48083f120a104165d5855717f65f8408b888f144a158c445840711c24c94a0084930996319c2d78d69048220dc47188e511d6224c41893c910ea21ac0828a412c5228ac7588a2f033a0cf41d093c125ae0c8c3cb85810eee1dd41e84a41ac9e3ada082c82d2802155c5228a411e323c346b2865b07e210fc0824837a64a124c47094010ac6508c6b88837284258a419e8eb0906f3adc0ce88371da535c6a00978728423c626b4d7e1080a1d4c3448c5b06a65cea6b2c5c51d7651047864c5b8aae17146aa819d2995222e4478bfb2fc2045c51294251d6a06744458f17106e3b42445d7e1111e509451a8a371756101408b950711152feebf08117111e28942b185b926ca2eac5fd8f011ac62384a12932506a63c14781849309961ce43b28efd10fe2404ac94bfb822e158c5d593652fc2223c5128bfb1aca316c9928493099638d471896291c55319e08b97e12fde319cb148c5c98b7155c62d4d6787fa15126b2cbfb022e158c5d5855726ca5f844478a25284a316e6b48f1706a61984b938ed097f7045cbf0888f11c238ba445c77f0ac616e44454babafc216e42038a318d16389a512c5630b72508c7438e8311c2509434593251d1a3a247408493099658a4742441d883a4b42447c5cd080d222ea92962c8f0f15340b78dce880f0214bf08c15080737c41bc8e1485bb4fac9ec41c5874202061a38080810b5f8471780850f0e045cbf081c505ba025cc0342ddafc238a40428787038a155c202811728465f8416e8edb2be6058cb018f1323ee222a16eca2503910716bf08e29022e508c20281c5011e0f9c04b80710aae5f8425485a70ba2229c4348403079e0b72201c55708425ed48ed8661099a359216ec5571e261ce4ab08ece838b5f840e28e28839b1de4a6e41c58aae169c25485d1114a1fac451882d022e508cbf081c50392058c5128aab019a40ba0b9c52f2bc9021676487870aae045cbf081cd0b52174c4538893010a57e40b941c5af66580a0b9c405284638b47148d3f079e3fa2042c1cd0b521e1c2ab85d3114e21a408b94232fc202147598eaf2c060f3c25481632be635543309779084102160e685a90f0e155c2e988a710d2228c57b81d50b96101408b94232fc21d4c2e281a30e9e28c40388097010a1a240b98eff1e0635c4bfd841f08423f6c1f785230a42151420381c509fe46120b9c557095205cc32d8421079e38b20b9c5571e2235ac1e795e8810b508c202808f07ce025c042874f03464a9c3bf85cb05d206ac447879d0f363f8c8ee838d0d9e0f0456081e5080608ec0cd81990a8a0ccc8dd81c505ba0b6c1009187288e4f6401e80ab0e661e948f487d902e528c608b874f0b52155c2e988a50fd6)) (q (ReplayFast.packedGroup 6 0x5bca6f2c54f032607540b7914d05f63792a0ec5610b72190a9fcd6a91c3d4fa607b85bb25914f5e39c97af2cc94f0600882e6a4371dfcb9242ff85fe0c0490d53a987e2128408193e8a73f3fd43108c04a7231bf43c253718e72173a9b6c4af0ba91cb62b385b50e561cb4321536b808a027a989c359262501be037823a8f0b4ea43c295ee8c871e343b4876b0c8653aa0dac197069206d29b2c5370a52073a042c55107e20212396c72d2cf93b861ba8ee0a6c34d8405947a18e861e823fec647269508563fe8214a6b70a947ad530f802e003c04f42d78e0a0b5a7a6c0331e9a01f26e8c3411ba14c1626d85b78aca17721fdc55928650f861d095c287bb20b457b81d507c1015604c856d0b6e0f749c884d300aa10cc0bc83fb01d255fa97ac73f2e4105c624c937082b305640b852e387f210da061c00f0185057e0af81dc98e316942d385a918e14b5e0ea95690ba9030e0618d68a53b0754aeb5297840e08241394f4d9e9a07fa6dbc5531b6d48f62d48aab0fd622942ea52358aa655aa41dc1d5107548660f683be9e3315d4098d6bb02613c5e78b8f188b9f154c32d85cf273e1d728f1c045235f189411351ada50e1d6c945519da33a4a1c3739282a33b1bac37492baa3131c2417041eb83b606741cd81eaa30b0c24b91516980b200b408d807ca1331464291841e835b156429181ad083d41462b1946c9b5b36b45d8502fa05e365c6c481f1168e064ca8f8d86a05f36242b385b50bc207c475a805c9e17364c7858d96a0170b3419c92349fd3149447d4fe38aa6175a7ecc6d32be13f4694192a104ae489206ec03503be03727e6c25b2dd93dd605680de9e83481c90c824f23dd3c668d591ad04ca46ba1a9c35106a62d4a78bcf1704b6095c8e94f17a392097c8e24e818efe4f7a6f1c3af2f1a4b3a191c73f06450f7e4168af707bd15d62d384b10ba911ee46588d5105a4f8c2ea85d70aea145423d479982be06123c3c74f0f4511fe240847f0a425642364c4a50f0e228c74086c8890707a40f385230a4a160c2c28483286e1e62225c8a30895078e21f849b020616bc06b81d503c6378c3f942ffa33a0bfc8c44bb1a84a2abc6c68bfd01ee50b2345c5b51b2a2ec46cc8d8d0d16362c255865b1e32363c2658f169e3312aca0f8d86976336546c688e127461dfc2da968128ca2ec429785e31b22362c3cd84930996196c1e786bb1b1e58241f894be9e2f362c6c693252ebe364278ac7432c0d3c4e34b93789e2305a48a64677832619da785cca317fa16a46c3855311e23664a2796551b093c162d485d29dff05a45fe451f8732147a742c1a30e8e4a9a28fd3c915ee147a225c1e903ce14642254787905a2bdc3c346c98baa175c2ba8e848af328c445185788037006c010810e8c7718ec36449c58a92271234fc54b247917e634f85f89df70c949b5936d05193be62ab96189def0d249824ef58aae514276dc1f3077d3b4e25096849da3153ca9f4ec98a9e54da75dc49529fd11f61cf81db0206129423e4a4b8cd61d9a23eca4b120611f26f3c5511bcd3ade29087989bcf12dc0818de69d6b158439494129d67076c9e48af70ef23f42746c3990d8a35ba51dc19d14753a261ca83991d8115e608184a51af2175c2bc85750a2a079cad096fa9d0b14647344e818af21752734c1032f6211fa0e5c79d071a040c25281cb0a321454ad1858327d13586ac68d609bcf0fc423e4dcf82c6239a6e3c4a51461147e0f381e90b0a147a6dcc4b72db535e625285d51462228a47dc8fb109935c64518d6f95ee4f243ca87970b0a3f326b4d6ff055535963a2876e9ac3228c2ea4c67a7ae1752631ca7504f53186335876e98bb4fdc0d94c5ba1d6049c8b4489991321c625fdc71111cd29161fe848a87ff11241ff4a41a7c61fe4b29857929e928f62aa819307421cfcb368f750af24b8a51dc73f25c528e63a3830d0ed21dac31285310ad60ccca90941c946b584c4824a31905a2bdc0818a2f83d2079c2919548945b169cb2a4a2b9cd22dcc19e8b84944b154c7a04a119eea064c2a9873929e25e7a35cc62b042e1ae2431c18f039d113e263844e8ce719cc43145fd879e54b207ac04b01e907662a985fc80bf5eec02f81d890c7199c307483589ea59aa38dc29924a918de0e082788c2712ec2eb45738cb61bba205c20d2b0d0b66046930280bf0d0c2a9819d072a23dc1db873b05720acc02f85d30bae15e437694a125a5017e39d819d1146229c57b8831112657740f483230ec60e2402f86392e1e21120ecc5532e9e0d0c1ca88350e0a067447b83b70e7617140ec85d325a2175c2bc857325a61fd4449883310de1d8c191840b0c2618dc127871a83b30d0c1ca83b70e76067445188a715ee20c444995dd25a607a443183230ec6076402f82ad0c720b624fcc35b170527162d2850093170e44be449798cfe10c24b6c5c928b516064168af70b0a1604af048e58206576a462d3910a12058ca2b488f8aa6196cbf284b5114e5ea4a94478782061e1a41bc35d29b11f5e1d18b588f3f01dcabc4787abb2148c240470d856a1bda25ec449097a58522fec355291d11f63fb8af71102228cb4f847c83971e6c3ce86bb071a072c0f385790b061744af1847e8a8312942d385d111462bdc41683e0889715e42e844078e9e0e8c3d043e1887e0f7e08195e08397) (ReplayFast.packedGroup 6 0x2552aaac5b30bb92ade0c98ab6aaa3051c07b46a38d561a8a8d0c5a929b2149447c45f1a342077c89f407380e617c219cc2cd06720c7aaa4c37b184941de1bd8d849bff0de46ff4879823a41da22ec87908b94f2e3bc93caaa870ddc60753cba9de4f2cb5154f7a9ee0f1cb71553faa7e3892049c0930449521ea4d9486aa7f0de470046959bf20de460e4201840218f434a553b86f237eaa9bc257246537261398dc904f54c6e11f931aaa5b0d048eb4443832e110aa94c65b29b945fe8bf81b8a3b30e9c31d91d891671dfc45954498ace535a475c3f1093e1b14b3f957c90d701dc32d84b9284223ac476886b0fca5122a92d4f111c650eaa87c24524e550de3919436aa134eeca1688998c322262a83c169246d54063a39604a9ff003c11453c3a8824f0a45ec343117953f60ce965106454be625392f8a8bb1cbc9bf43dd89360f7297cc39908fd146e362957d09074be428d88fe88ff1b1423f810309054fb602493ed030d502e1cc8f109da7064c0f1457f9da621bc2bf9636a4db0d340b5948ea30b07548c294a6a46f1564a055213820612841f881932b660fea805d691278d2ade2ac80772b6127062e683da937b0d6c78840838a960f3c24a83f1010526ee1a0945c92270ce4166900b2426090c93646c79a6e00744e089bd122626ec36384b1079e2ada30dc33304df09bc30d4de783464e04199444b8206379c6e3844aa42f1d14332876ea3e347c493892370486485a8f8d4fd2416092c8f854fd848a095c91753938b7213ccb718729280a1da49c983c70c460144293853b0e8a1d043cc86930c1d08c63c09363046153de2b0872928e54f869f09474a9bf07b4af654cb812e07eaa63c01d004e06a492754c5a472096c91654bf8e861e84b2b879ca97301441f34f1183aa153c78848358046009c0ee8834a9671314b0a54a18e223a026a4c07b02d23522965c4b1259552360f9950e9b8b07548a64dc19b821274a6f4dc19b8a125c6e04465809a119221dc5a10efe10eaa45c56327c951c6050801701e151b627f91dca8cf011cb15545ba8a2515e87e91cd052a4702a28c28f01ed512e0f78080a89342641fd42d1869a0b42a23c18126fd3bde0cb8ef6a8830e646b7447f8ff6241c3fb888102061b1423f4a2f90fa1fcc51748dd8ad61d1cb1e43d98c3a0f64b1981fe90bf0d6ca62485980a65a4a2f8c3c10c320f5c42c885f11ba1c642f88705088e1e92a1cd7e7076d3fee816902b06323feaa1bc7812b2950ceac89044a85b05a4281542587325242a07c0db1f5d4f562df95df291a21ba0cac059032a06ca985c1f326154eee2d68ba287bb035c1ee87cd2c754e5600b80f2a65716b40b481e0a6471d0c9bd41b1ab0a058c0d881b30eb606b2975c5b90b414ba657b9626a5cb07bc9d652d380e24c0a92fc7450e824b6a157c2af2965025604a81ce826304c42ea518587ba1fa234dc69b08a145fe9fa9756a16b15ac343485b83aa216a2f6c62f230902ce45d8813264617b40595081a2fe45e4209908ca05f497c20990b49edf00cc8404eff813a4c02764d025148d3aeea0785d29b5b4cac34b80fb0511364e32e95009b23058c9bf48bd83aa22f26c7ccd9079e33725d8c4f705c92abe1b5904694ab2b9415d8f02931743e408d9094871f262c65e838f197d038e99980e290f7172c52a4861af4216823e7ce1519820e6c702465983460e921e8c19f07a10f6e6c983db168e15a432c868b8b6a177232cc68b03e207bc2b48bfd19462abc3e7811311922184a088d8d01ee1962430cd89155e365415e916e8f9f132425f887a8cb3035c87743db9b262ff46d68d891762365c2b3837f1b060f6ca6b8d8487b736b46c483db19462ec46cb856706fe360c0ea8341072a4b4c97487f51b224fd498e85b10e5e136c9dd8d8b02c615646e843db9b5a36245d88d970ace0f6c0cb8d8529ae51c21edcbb11b2e41746d68aaf1762365c2b384931dfe362c2ac807707b613542648d8d1b1e16bc06b8ec91d7636441e696e287b72abc5d88d971b5a1a2c77f8d8b00ee15642ec84931b12159c6ca82bd10f6114c25f8d8f07e23dbc3e7813501a63b246c883db10da1edc1fd8341069a36146c184198e8e4e521edcd9107e252a420c86590cbe0f341ed901114fe2184830880503fe4842764c3f10b82156427681690b5a3b240d987110fba1f8c448886b0e6e5554a544f6f8ab221a49fa841903660f340b181691ede364277fc68b0bb250e4267887a9b5b06ac34583af03e601745578ca317fa4c740c98eff1762365c81781ab0d160ebc02e931d09262ff465181d5032607cc55785670ab201dc6d684bf28ce3632817cbfd03561a2c1d7805d02c6059c9bf872f1b0536b655780770ab2064c6c796372b623b4c32a93d4976306ac3458bb1075e07cc02e8aaf19462ff498e81931b5a3bfe6c584c3099e363c0f18d8c9b5b06ac3458bb1075e017498e8ca31b5a3614817966e9b5b1a2c0f98aaf00ee2ff465181d50ab60d2497588c909924e346ca4bb19b1253845fe487b97fa36346ca8d89155e0af443d468ba84a2d1c34595030b66362c2ac8dad1b2a510c2f085e3155e159c24984bf00ee365c6c7865b07e252a44328af7105a4b94651468b97623634a128b471b2a4eb46cb868b155e12cc2da9681196636446c5865b00ee3bfc6a454258b6a))) (q (q (ReplayFast.packedGroup 6 0xcc4f3813303d60b344aa892914de260c22594c911462bdc42d89aa8a1f0f1c0b181690a1e29a2225c49d0946294cacf8a70859b07ac01d844b289e0b32225c015004e112c9cb8184859b00ec1668015004e061c4e780270c1a0b9c395830e8a27180c00e823e859b00ec0f585130599150e1bc897a859b0ba4013860d05ca00540c2844b289e24ec4a6892d059a05bc8cd451383d60ba4013803b002a0614225944f1bd20de4013860d05d20b9400a8023003a17cc166919a88971d0c2e583c70ac2142c2c7879d0746531a0f5c1332b0e2484523803b2b0e251c0198a3713ce25bc0f58a272b3e5a3caf841eb878e1274b7181ea860f228cb6f41eb946605a48328ac10d6e3b82099c98f026600cc4f7839f03b61554a7a8af70ff6228c48389e72b2a4b442eb8a4914c904ce49a803b8066161c01d81eb13ce112c099803b08960c1c01981eb0b0e279c2898927121653444944513abba1fec48394d31af229ba099c9a7121e26ac25281328897112c0f580150c12008c6ee95f1051a5a3c3568f1501e635a2225d007004e183401d831505ce07ac01983c7002a182401186030bf6007414480f12dc63774af88229047e5a3c3568f150cf61bf42ec91010d8d0c1e1cd839d135504ce51a94d2807707ac2b7803313ce182427a83c90046180c00e803b02660c1c43d8f5f0e8e581c08886e30a2613a42258a61093a12942518af28a2702743408fdc889741a47d68fe7159d0c1e1c689e7002a009c011801d1436246c25289188267279c01981eb0266286c48d84a5002a009c011801d0af104ce2b7860d004e068c3a3833129aa0b9201dc1eb0ade00543068027003a00ec225813303461d1c5a494130662028c1728307039d04ce301801d135a08f448d80331436279c00a8027004600740888995203e040c252917122ba371c128824b0265112e01d81eb0066279c00a8027004600741c686111436246c25285130a864f3c4ca844b1429144e0f5803b0c22246c0198a1b071a279c00a8027004600748128a1d0ef21b240518dcb09a2285c4ca85a7087e12942e081db020628bc2a0851310e11b262528015004e008c00e89950896285433d8fdc8c2315bc00a8603003a068c3a38b492826028c11d8de7039d00ee0f5856f0066279c27a83c9007629ac4938a1b094e21ec3088a6f134e0e3423f403b83d6279c00a80270046007401d86111c1e246c2538579932a15e4364839f0d761e8450e46118c12183430185fb03461d1c3088334807715bc4f3860d004e180c00e838d1292068c7af8747282608ec19982e5060a00ea4a4c015004e008c00e8e0f1236129c48cc5791329244eafa96268bb326c400a85fb140a089c4894587ab4625ec2d68a628877098c12892328673076c0eb895883d7279cac3803324320f1c51b96e3146613b42a485a503d6289c7c6809920063f942498fdd145228fc340843f135e1e44b338ec9148e228c453818f034651e43bf8ddd106220b49ea8a13071a27f4290833883d728dc1e396e31466169421d8af703d6266a21dca37093a5c1451941ebabba593450981a31d9100ceac389e7006610ec0f592e5124107ae4cd85c71ebe284c2e083c703b6040c0f587fb2dc616d482e896f106a28cc24987730efe13b42d68a470b0e120421f8a3f2b4228a221dd063006756044f489e70066561c4cd843b125e10fc22980152b02009c0c385c70b82008c27685ab275a07cc4ac80f3121e075c0b4849b01ae529c87a87e90bb2212c3b98834887700ccac089a3125e279c01995871336560448c8015004e061c2e383cb09ea008c301801d133e16ccad092ef014207744ac890f106a26a44ce81690efe01dc21d89ab0d8a424248cc56703e64ffc4cf4033ab0e279c1e380332dc616d482e84931232251c519894912424c1426f896f144e2ad451f4949878e5b8c51985ab032610fc0ed80731cd21dcc3bc86bb2bde291a48cd3ad0b6a0f1cb7181db0b8e07cc41a87730efe21bc4849591159616bc0394909887e076c2e085ab111201cc3f995bd125121be21f81db0b822534484895511121fccbd24445930629a45388ab514a501ce0c9954a8067159c2e3958713ce17041e396e3275a16d482e803300e6135c977890912462b2c0c9855907e213b441a890b0efe24a4ade839f0fea379443789190e6e5352039ca2903e62492019d05d092616d41e396e303b6171c3a989e70b8200540138023003a25244a58a57032613b42a79637106a25d43f987f50ee616b43f7816925fa4fd41bc8871285a42140d98445006601ca4a4c1db0d5a4bbc4a481932c6e1fd49fa8eb714a2299491b816912f93ade82e84930b6a171c0ed81932c6e1fd49fa8103106a1dcc3bf84811306564ca838a5289031fec48387f711021b141cf8eb70901252697786ad0206417424985b50b8e25444a483f1106a1dfc4aa86c52cee5e92ad7d6dd2cce252424984a31b962542ad1c5a90b4a5642532c3c72dc62992528d5a125de2942ad0c5672821567e26e8dca995b32b48f255958ef21b143ca5593878e5b8c5344a63878e5b8c5315591878e00540138023003a5b8c3d6558786ea258aac2c711042556061e38015004e29fc808872f0309143e2b0872f0a1d55fe3bf8834a3c709c48f1557983aa571cb1355698b32164c2a254f38aa253caab0c9b306ba) (ReplayFast.packedGroup 6 0x549a36cc8b511351836961860d25711b2643f890111d51b1e27f90f68c2305a4ab1460d89fe46a22c7c13d0865161e2a785ad0fe64bf4ac28ba288ff129c23f457983aa079a27ec93513e23f944f143078aa25824416830689c71bec8a1811d250512961e789e288b31b14a194033806627621dec38d2c4d0ec61d88da886734b742518c66839707b41de411182d23742019c03313e6258c4f3850f0396154c00a80270b520ce425185d1114622944538af727924bf49fa8407022224d41bc837b094a061c22c95c502d24eec38884e3289e2742271ca0b13960c4c10b89b32ac24682252c1cb0b52279c2a983390946174445193c9080e16e422289f488b329a4a278a1883d70d748d0411193ce072c19c84a30a1e04442e686090c1a009c01181eb08b2513c222828d05ce16ec273896888b307ac4f3811103960ce42d485530946174445193c9080e229c434803312520dec4e584592e6a294c32d948129e626cc03883791bc2282a22cc9e70222072c19c85a90aa6128c2e888a32792101c0f5837b1396173401984590d6e139a22cc56d078e0f242188433013a5cda222c5cb2afd101e3bc959a867304444f841cb93de143c8318111039625f44a8844b14e224444d441cb8a1e072c83183390896101c53487392a9e268a203c50f20c6161a19cc5871299072e22c81110066279c19c81d7002a13ec0138459030e044401989e70c12180c22586d90396101c977894b0dc6267a203d735080e05a44aa89530b1d101e8d391a90cb61b1452941cb8896005427d8027030e129421f84990396101c2228954880f16d42e3900f106a101c3b9877f1212255219cc01509f6009c0c384a50b8e24b42da84e312ea13f4807890b0672256441a877300e513f61e3973512e25b34a5544e3925a005400e92ef2e6a25c4b66849f2576135c2bc890a894b0f1c2d585ad12ea4bbcb9a96cd234e13f495b4459a0c6143a0e5c5c10ef2146a088c1cb022227ba166ca6f122225ea088c1110a1e279c2a989630d5a24d416685cb0776513c3bf838d106a16e422c8f650fea2bdc9fa88a32dbe285cae28a5888b3154c4cf845927ee5b7a22cc015004e008c00e944f134657144ca4407aafe26aa1efc55f030b16e41e38015004e061428542cd93ea53444c74111822207ae90c850e8223072c4f781110a1e279c0f59669094a154c1ef85a90ba2228c518899f059a3ff44d543df8672154cb74895883d70444492890f121616a447882cd125104460e589e7004600740f5856d1f7a101c0ed811107be154c2d388f10a825b7c49488a31eaa18421efc1db002a008c22980f3087e25ec49389b101ae126c08183df0f9a52f48744407921e279c24d843f039625644d385a901ae154cb4496de83d7114c0e5850f13ce008c00e84e3067204442038959121e26744d380d7110607ac4d14407802a008c22980f3087e0f1c203849b02060f7c87591771146116406b8971118625ea203c43f1216249c49185a90aa623c4b6f892911462bdc41695dd208a246c35d84068c232bdcaee891a83d7072c4f383c70ac616e42858163121e126c19c8959134e035c4dc41cb8a1e418c4c7850f13ce1b1c1dd81f303d6072c2c381db0b8e0e342da88350ee61dfc30894f50fee220436486e392ea244452f46c992122b2cabd8a4c8d8f0efc287461190de252a2f9d2510536480a2ecd24d053647fa240c2bd076d07ae1e38015079200742b281eb09b212020c2c18527c9163e36292c088b7128cb3388a510ea169421f83cf08b5161e1e38015004e29fc80881858e6a06122bcc0a100ee4372287d58713c1135627a83c90ac621ea240c09f086511f653f9061202111ee2e681f88897172c2da957e83d70f1c1e4856509b225e20e5c0150796008c2d9941125de13542ae88d70d6203c2099c47b0de900ee2b5963c806707ac3a185cb026600ec019958713ce51e4af8838d0d76072c51b894f289e286c4d394c7032e076c2b593a9149d072e0f595f10d761dfc3a185cb0266046401d958713ce0054301801d08962784a27968f047e531c2b580a11f8a24d42d38015004e008c00e81cb132a4b2c4c2444b93ca0b363bf85cb0b7620d20f5c2cd08fa143c4f381330896129408c803b2b0e0f1c0f5894b2dc61cac24086b7129a1da44a889330b4a56bc32a88a911a21c320f5c2cd08fa143c4f3813308961294ac38033007607ac08c85550bae228c4548eb311a215e439584810ed226a432a870c8af3267c35b898c88fb112c01d9587128e155409989e7006607ac1e396e31466169423e899a8a1f561c4f0844b13ce00cc01d813303d6169c21f8791094a1de42e0850f12a2546c4528a651112075c4be45438a9255b2287c2cd13ce00ec0999587089604642528481878e005430480230bf65b8c39586af1bb657fc3b483bf0512089437f8fd700b9112e4f38033007604cc0f5894f14c6269c3bc81192f4a24242258a5b0d5a29aa225c1030ef2129c24042cd80660b342a18a04859b279c019803b026607ac01d82cd12720de449642cd93ce04cc0198587094a0f1cb7182cd2a3622943f581190896259c0eb932b02d2529c4da86b713fd112e2aa847d06f22562166c015004e008c00e87ad06f2280a0f5c95514de12944c181d729920de44528a0b0fd6143ca538a5f06f61adc4e541338076)) (q (ReplayFast.packedGroup 6 0x5ac46f6496f964257745b74963873637b2464c00d2b491f26007958a8c43188c31093e48f7b004405144f583da1ef21c2d30503e90a7602791ae84ff13e45d8420f85f60be4473403585d226141c28035053a13d413f9027041e20143e48fc703be4da498b8fb289eb0e147fb429d870a0a747fb4385853e25bc10b80cd070a25ec13f90270b2e13cc2998535131e194cad582351e2609acb9c84f526ca0ed402e896302962324548496f930a09fc813829f054a34da464c14b11923e8227acfc103be0a7c5fe438584fe409c4c7864726b60a9429a8537053e0e14182936520263dc482d8fc720960ccc0d7831916950e1613f9027131e191c319935b054a1a5c4c2820b09ee13d4279829f1a6e29d4b239365266a0e147dd8fc126f226521c2c4f303be301c60597a3070a06bc1ad896e930b25ec13f90270a6614d44c289ad049a26bc4c782a50ca63d6c7b849af935a090c7fb49ada02626164c289ad0c8e26bc7f982651fdd26be12b825b20a526b64c28241113a26b47a982631fdd26b612b82591ec5261613f9027130a263e10584f709ea1a5c315860e930b191c4c2826304ce414a4c2c647130a3da41328f62930b17d4120827f204e0114152822492f73f1c13f90270416263c4c2894b03be404c4bd827517c925ee121897a930b19344c283129353093c6bd499b801e0a323d5c24f0f5635ea4cacf9f076a04749ac9712931f09fc81382a52d55206613a87cb1a6d09fe7e3827f019a09f4155881884ff09fc182898d8b1616643c64035806e00d47dc44ef89e614cc29484ef2e52011c21c427f84fe412a40cc29526b90e1682c84ff209d09fe13e80cd06d60a5405782e904fe20643e48fc703be0e1406e8c01056e0aac10b8bea930b13dc27a964292fb09ac44e497b849e3fca4bcc81304fd25c601b8257041d25be02e8f5092c704747d04953af7e09349ac495183be06bc581494d808e13ba4a5c64109ee13d430f964092930164090807c928f13cc27c80430382061a49dcfbf035e3d72295c5290a5524d697488a292470d5c6a94921896e12ec78f491b803a008c08749158a965112489c56d013a4ef236dc6db096612bc57846db95da12ec78e46098b1a1222287c3b727361e5227ec5db075112968c890b9035e496a17fc2ff05f20bdc17d918a89231014b1542118d1e084499e8282889705840c3416d806605b422584cd07960f24011801d021e1bec248444b889627bc0b684a50db627cc6e589e309521822252c16d122627d422589ef09fa278435689e50b4e12944f985530ba2228c9e4905513b112960b686ad13ca0f1cb718dcb13d2129495a44fd89fa143c22589ef02da0f1c35689e50db627ccb718dcb13d2278c1e791db20ca07b449a816912c51b6e22589ef02da1ab44f285a7131e244c4fa88f113b113f601983cb0792122c287898f02da03f422589ef0dca1ab44f284a913c613f46e5819313e648d44b146098d5a2792287c963089627bc48a816d002a008c35689e501e652ea225c44b006605b41e583c90992122c2e683c70d5a5dbca7189e513d2278c1e792b5095a2454357813907b6258c06d913e889700cc491816d82da112c0b6891b03970074011810f124105b6287894713de00cc1e5898f02da131c9838f8d01fa24d42aa81932ad6258a0b6c98f128e180c30489ef00660f2c1e4816d0db627d424484c113ca169cb2689d882db27bc4f189f1096a263c4a3803307960f244a484c10916258c07e893b02da064c1c681cb126925264f189f113de27944a493e6928f27c44f7850f1296278c24e88a315ee008c00e810f128e24824a5c9ef122a143c0198023003a043c49092f713ca15d44a4c8a315ee251ea2789d9131e57744e8450f8a1e27623e7c38f0f9d030e05c80c2927716a496b45fd895617f22bbc5530aed18462a48610836b156c0da40838b56020a1ecc03f07b124e62a7942c92671d0c9cf4929853a3f322a1c5a70a85249e0388f6e924b153c9dd49238b6a36c2490cfed0065246e7f8803292330aa47c940c981925d82489cf7d0065118e63184628f3f155c3cf490b832e5ad22fec54d0bf9239625388e492131264a0f47858b4e3eaa38fc5552ab919ee0ce92f48aa316ac558449d8aa25f921d1c555291d08e659c8d4e82671d0c803856f12120e8c4e789cd1bda19ec8318dfb026637f433e9217279e4e443c286d3047234e46f98df7093a47c4917927123c6094486d41338e86549c80389090e860e8c6f6867b1bde32ec0ed89cd139e0e342b794970caa4e7c099962f0e3e575c6fc41338d7637dc251813292131d0c9cf9007139e2734a5f467ba00e37bc65d83bf03e207b4aee8dfb181e2b0c57b85a91146230c6f9867b0d0237f415d8d3880db374c11f806d269d23ae3a286471fe9226e8e691d7049646ea441c5a9122522062588f1890f70104b0e4871970205a461d486f809a0fb4237965f2c5520eeb18928a8fef1fdc41d92ed04ca098c857483b8fee42b4916826724711fde3fb883b049a093c864483b8fee42ec12a92728fef092c129825121811f2e3fb87cb1e82092c129920c8fef1fdca62825704be48c23fbd1ef23da09948f947cb84860924a8747ad8f961f0a0b6c5a91075034e2d680d302da07823d0c1a30ac6537a3c8c5b50bc61a2c2b481f48e1b0e044e046e38a5e) (q (ReplayFast.packedGroup 6 0x3a6ca2a8b808b2b3c1445388932c923a643088b7e8b132f3c5f08be315f62ae45ed432f851e16442cd85950b3e36b488080bb159e0772049c3bf012624b40c48671099a00740f9944f075e1abc35686a9116e017488081c5028604e430084f70f0224bc00689430df212342c6878d0e3a162419783831cf23a844888b7a928709ec11d8fdf1a8d24be35786ad220211447e184cd0b9203e400f92c9089e41343c58a4905fe53a4900827b1aa25ccc74f492d803a0efc1d786a9286e1abc0e2805c91fb004c01281870815071635686a1116e440409c8fc308a223f40e2860e90b307540c993e1265519c61df81f319950cbe6438c35162631cc0828c82812700741df81f3289e0ebc35786ad00ba2d9c04986af116e4404066832e88a300847ca432f865a394c665945303aa1fcc3f5932a865b5adc66541e996ce024c72984ed124a16b44438af728a6347c68a8cfb1a5e170421f81d70ef2212a049cc530ce2320a011cc71004624bc9e58c2516da3964492888725fa2bdc4528f651a465b7c68d40238126008c79b8ee31e7a2edc63f8d212b7a05a40eb95a681272ed47978c77125a3462011d6df114a4bf40118e571846075c97e8925065e1de45e340239dce315c4928b9e803b008c1df845107760e34a1b86a9040e07cca2783af0d5e1ab4350805d003a183c16680930e220c140f4832d10b2250c4aa8ee71dc63b74a078c5692ab0dec611494398e224bc9e59548925f2d6c497861118b228445e9492f9dd2284467c485996ce21647728c5319f624b649293af28a52166729837b0ce331f45ee8c8903b656f43bc87f318e60cbe2e0974c83d31d4432a8f5b0dfe19a43238f8f0666053c0c780fd132a0cbc0f48589990e0dec77641e998e2174c4518af703d22ccc5f086111a4d0cbe197858918e2174c45188a715ee224c0f4875f166a0d7465045899b022f146448f4306ba52da197c7390eba238c51293c9290a560c67d409388a2081ca1b83bf0d521a840f983bb0046007430782cd0ea21abc19780930ce619142b88588865f1d44a43830f043a08cc0c381a50665024e10383bf08a21aa4a1b86af0d5a07cc1dd8023003a1a8430782cd0ea2579c1c6944f064a0cbc380864b0b1215c49ba809308690cbe0a48279065d162619395690f1a16242c596e4865f089402287f715610cb626693ee859b1cac338401d8d5a1abca1b83c9004e0f2c00a80331f86061c11285c914ca00749ba813d04f20cbc1968325249e0c3c395857080470efc22883bb071a50dc354820703e6513c2dc8eb50e6a1ab435788592ffe22dc1128303004608cc42b803307be1334166894f128624bc49694d112a90b36166896912fe25645088982859b29b451182cd134d25a6a488999133a267c2548968946744b414f82932239008e35685b90e6a5ffc18186a90d5e216411294310b3a50dc1038a33003a5c7cb83942a803b081c7ad86ff0df219a442b801d00460f24b684a3382863f0c13c866929d5114635784508e1f294c58c44878e1e121c8ca470f890e5c22298c2f914b5121e17c82eb2325114610383bf075e54ccb528d9f14a21ab43548dd52d9e5c740078011002a01140ee8451029e29d47d48aef0e1e017427985b914ae1444243852f0a624ca43808a3306651c3e1038a510d525b3c00a8aef008a5c746ea870f0f162546578912d12a22bce14c912e92a3491c858918d221e0c044a84af185260a7c88f4aef8b3a5b84a75470f94a254cc3c6932905e60a4c14f9113222241ec87881af05da2d5a179c70f0532491c92290b1231a0bcc4a8470fa2464484894907d21e6449c17681af08222dd2228c6a10d521ab41df83bb075e133437f845104f20cbc192823310ae53ac27b870f0f161c842d08f6700b92bb600f8acf802203e2560c7cb1563351c6a68d4b166e28446484a9196062f3c61d8a11187129d67d396ce94e313cc9754a6f9b0e360c1bc8bfc94d736846d18bff1b3a53446524a65899a122a531c013004a062a099c13316ad298600c800d0315297e2b18a5694b75e3c6fc4a59808a3d6c9e3876894af16e4526d5331499294e1bc8ba08a2316e42884a51850e06ec2fb94fe949f19dc5ad4a4da0164f92524c6910df24e0a523c6ad01ed28fe1bd8e7e946f007c00880f0946b19949d24289aa320a22519c26d281128c64f389f48aa310fc2a84a2f825a048462d40a1a63a16c42ae84f30b8e4e1c05084cf2eca10a453f8a298f921e64a064a278c4a1a1250ec64121691b8e37194da94370d747884a1980e25ae250bc65f298128560c985551105284e3889370941712ec37b4a058ca22272501c60126bd023e0f6808f03910b660d082d893ff1dfc9d549fda8f2384a4fac2e123121c2ca4e49f3801a08746e449f18b4e1f82157c0d5055d27be45c88a911a216a41ac82b92f165ee4ae7946e93d3026caac49e78e8e52724f2c37f1bdd218e0b188628bfb5cb42fe490ba7ea242c0b181b493c70624225830c93c32fa41ac8c4893b326d49908357067e2e324e8c71711cd273e53a8768939715bca6a49b9860a5afa4dac9b5167e4c845a249b5936a35541a48d6c936b0d049908d589367185c13092c6901317d476a425584aa20224d8c71d0e1d20260168808935f12cc8f049ad95964e346874995977a2ee42a4854f1785261657791e092f7) (ReplayFast.packedGroup 6 0x4a1c1248261246608dc862425784b6096412190dd046e490212ad2272422099c12790a923ea08de0a280672a8a1c02049c01d00d6024c1df406d80d6008c00e806d22020efc40c809319e234dc38084dd2a1a06a612b92272152099c908409384ea09ec0339545105501b61df806b00da18bc0498229008a1e2ca8b82372a66003400e934120c21c4410380230dca046413c823f0c6606a4a7b82c7090e3c2c5ab871b04a90b1e5788f0a83530ebc02e82c7090e06a212ad0f320fa06bc89141a9981e37e465d81b716ad024e036862f003a08dc103806b07761c8c1df86a10f121e2c04983bd1ba60eb441a93d88127144c307864f0c9a06a2036c23700d61ab400e806d00a658ac26e809b2c8a23bc0a7406d846e081c035801d00da5c74181804f07760efc04983bd04aa50c43bf83ac84ab1aa40c3802705ba0eb211ad1ad24ed024e03682370776081c00e851304aa08d4b6081c510ad01b611b8d9f040e01ac00e8511077e0eec3b481f30ae2024c2898255001a08d4b678857061e13dc385806c84ab0074aa2823f0c9e06a2049c3bf046e081c0358279077a04f404896cf061e09541e5809284ab0efc09e83bb0d52008c00e82552cb20b243c6878105cd0b262c685910195095616f93d9075908de3548225001a007411b8254858f0a7c149911b20f6445c209861504ce198c45f82c684ab01ac3548225008a088c3fb8d368447008c059caf115e64952041c41304a901ae37f80b3040e187c00e83bb044601ac8308303290e1be4334859510ae4fac1d6406b84460eec0598207003a01ac7c78fc30cd2020c18786f910ae1c2c0d4d5270759020e10386a12ee101ae11186ff01660efc0f982c91eb6008c00e8119029e01ac578808280d709b403540838d5a0f4caf386f90b2a1a847ad82070c3e19541798a33146a4d04bb886670ae2020c3348225001a00440d485310bce37aa041c5971ff640b47c296e1010624ec1a945e785323e1a298d027202e37aa179d12f05324934858922b2496491c8c6825100b6115c3e042238dfe02cc1648f5b040e187c011801d044608a4b2595330cd219fc0088015009e215c0e289512d2a0bcc149829f222614c487842c981660efc103861f075e270402e81c507760e344ae86ad0592088c33488568593081c30f943107a6060ca758669044901ae323806a8167008c3329101138200741d786e502320efc1dd805d071a25740e286711a6e17cc09e8e4d0e1e02cc902921122b619cc8fa40b3875e02cc92a916f24660bdc2f340b38dca0b2440f881b265a204c4788861102a02cc37c924290c3218488f48f1a1de218617b89708e1f496c93b9175247619ce16480b3103519c633882571c9a091493b82432475091612295368ce348749088263049642a472691f48ccb008c1d783bf1f86050c2cf805d038a17cc69b825d84ae487490882632151095e12e90cd04ae431212ec25d2c6917ce33482730412215a2ecc5d90526482a2cfd6b31bbe0a4c908459587920f2c244803288ef051c1df43bd8e02052413c4353af562e1a197c52d2985020e6218c41188a020c62342cd9b6608920dbc193124a221c1dd8af70779036e2d58914803b0074011c6af116d007600e83bf03e6513c35786ad0046114488089c91386256c4db94d11311008e1df801d0d5e06dc0f983bb071a008c75a944f01b61be498a82751581036e35086a90d5a0efc00e86af036e07cc1dd838d059a008c0e28eb5289e036c38081470292440413d8d3710323db41a9832514d61cd418640db8c1e1bfc33986690c8e036c8808143027256e417f832f0be6176423b82f705360414925915f048a00fc30e821488ef045c84f91fd22aa104412884771ae50cbe14b8293022e42841288ab085ff0bfc923829b23f10bfe14b8293240d0b367e1910112b906de01181b7038b16e43c087210f1906de35484cd077e0eec1c68023003a07cc0e2895d036e24c44e1895b292226220dbc6a915de50c453740db806619cc0db926701b648920dbcdc11bb237342548dc2822f47ac14991ec820b0a6c14b922a81b70a5c69b8d971b1636345a389f107b5024e1e48a650065007e3e4801f001e16e4b3885110abe58aa011c3bf075e008c357805c80470efc01180db03120a3c049801d0d5a22dc88080cd0272051c08287810e3a1e34a7482ff0b1a123408b81b706f639da0dbc1b71f5e0dec73a41b786f639ca08bcc33185e3ebc61841058d5a0a3c45b910108a23f0c148832f0d421aa40e288570cca485c3b485290f121e2c43040dba86e0b3447e892d0066215a011c28f012600741df81f3289e265406d83bb071a24b435680230e220c4c45b89e30092440206dc3bf03e62654049944f0d5a041406d81b7181e31c41dd838d022e167c9e58ce0836f0e0c60e87171845036e06d8383191e1c5c64240db99c630ec74d8e9510e2036c0a6410598e22654a27810507760e340db8595147e30ea2cac5951de60de4647459586aa1c3a0dbc1b70b3e16269e58cce836f162460e8a91036e0d544788b06836f315c0db8b168b130e0c08bc11706f639f208bc8f114222dc2082c1050b12165460e8c0f022e4e8458b45898b120e0c590861119b904160828ce307062f8a082c5951876323c63c8b19020a32122cac3830b29167e66a8cff164a2ae467c45958b2a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x44eb1781128ed70dd4393c37f1cf519662c383af0e1e15bca3c95f10cb20e94a6789e70c821c4439388e70d42586a38dc37513c91c3ebe686f19bba161e2c383af03ea5f82371c3751c0519ce76b8eeb1dae3b6476b849f1dbd161e33986e30ace1a54a3c838d198a161c5b046e38dc651e41d783a48dc71b8c58f83af03f21dfc3a184fb02d2461c0c4872b286e51fc3b492a727560dd467a899925bd1b8ea3c83af03f20e342c386e306ea2e72371c4fb0dc6062436e91868dc757c435d877f0e861caca6b943728fe1da42a391d7254e19549d586e31e0a22a446883b50de11b8e4a792df17651b760b78a5a8d2b135caaa43b183260ec4a4846738ce65f4a109c72b042519cea3c838d0b0e19cc82e84db099633346638ab5198519ce0b4947908a60ebc27d81f9230e06241d294d70ad652e48ee83cf06ea33ca2c3c3af03aa53d478883b50b0e07e48e6467186ea32fa1c2c385196519960b6962f1c91182e305859484ab1de42e182548c170dd470e45959c5a01ce0398c1c881715bc39594cd081653a4a3986ff0b29176625784a91e4d15f635081728ae302746e441d1834207420a9d79b02a5023e0be808e80e738742b8807306f61abc658407380e615f4831870f1ca515f62b88093159615f472085af289e176425885d511462bdcaee8e0a8bb301cc8318e528ae33874664807320c615c4a688e528ae339540398e1d0ae22b2c2be8e41199212cc83181ab1ca63964a2783bb1c160e340ce88830aa6395c1bc857b9bba04ca2b8d21900e5125e24b84991e7d01ce0398c1c8a3744bc87781252285121e006939480e7176470e8073090e0dec230c6af138101ce5b284870afa39043328acb00e611842b3851b0ae215ec4d089a30c1515eeaa7873729aa15ea28dc5b5088a146c4d08da48ae3121c5348a670e5a15c228dc1930ace16d42be8e41077611143a1838d1b4a5354abc81671401118638d8e59090e16d47249765289e3a043888e550ed6395cb888e0a80e715f47208665159616bc23a803308c2146c338877900e62684305c72d06f2337228dc0331b4a57c4302860b0db911862be8e410cca2b2c24d843f01ae16bc28d84610ce1146e24d843f0b821de40398d250a36349a338ced31a5111862d7944f1d021c44230887310ee2bdc449867125aa382a332c5b503e64c2ca32948d0cca19cc79b96a91a3919ce3bc85c30b5e10fc33995bd1fc25d4a339cd251a4e242468746658b6a52340f994652616199479b8f391e6a3c8445994628ccb07cc2da946526163964371944f07761aec1c68e372c1221fc44288930ff63d947058d252eba349a2ecc1d503ae33e2243cc1d1c3a2d9472986950afa39041bc84870ce63374a27897b2921121ea0188a911a2228c57b85550e561da432a85d9090e57c435d94e90cca12bc37745d9a89e17623fbc58d0b3a1e3234ace1d0fee1a5200ec01d0a611fde60e8b651ca61fdc2ecc5d9292233223fbd403114e228c57b944f077619c41c69491121633a23e0c5bb0e561acc321457d9c3a307435b857d06f627023b5cb2d19d226b4693471b9992064ca8f8e568afb114c2be8e528c3707cca2145f3834615bc973874727a63fd43b593810c351766b818cc88afb144c60e43359d66228c30985190a2e51a2137c56f0eda073c13783348a2738742be8e411c3a17642f9944f0e36395c45c88a315ee144c705471ba00e30142dd84450efe1adcaf8871d27565aac96f82070b3e26fa2f9c5f31c390ee61dc93ca8e1f534472c46a181324062339c57129a23372338cebf2bba349a332ce0f2bba3492331c739106d121e2438ce929a23b022ecce1d0afa176470e944f0be73964a688cc88bcf59a4ac145d99c3a382c5b2940311462bdc289457d86ea38b22bdc3791bf115c61bc8e9a8a6307dc1df4513abba3322243c5a90ba6228c57b93c92bba56d2098c2b50261120e1bf8cdc88ef3cd4340891288d7584c42943d386fe3a5a1ded10d0516167a1a9c6551bc10bce1bf8df881db03a407642dd915e1f4c15742c78afa0b1a02fc395033a017c49a88b8859316d42f142c78af656da12bc39f2b290956203843f090508f6235931c846f12a4b6d4117820a08e41a6834b1689041611c8b7f12463a2a049d219003901b60f695f2803b1abc00e406b85d60be48cd401d803a01ac356806d0126012c3548225077e051c0a1804b0e0203e413c80172a89024e0828117003a01ac03680930d5a08dc12b870104aa3f7c326823c84af051c8d5423780da11dc08b810500d601b4049801d046e095485080230d52480435682dd0bb246ac0f98d471a86350424b84351a8a0fdc4374255828646aa08bc10500d6008c00e806d012608dc90083af0dca04641648257028a04dc380915519e2045c127825484af0b24011806b00da00740498237240204141d786e50232427c12b806b004600740368093046e041408b8477058d0b26035806d003a024c1498236858f33c4380425784ce4d5c4564255a6ae35ea082c01d00d601b40498237053601b423b8023003a01ac0368093046e0b1c12a80312402095c30b86a90d5a1b9408c870105ba0b246788104847b08f416fc00d002e03e216ec405082a104cadc927a8593016c31c88c0858f008c0a182972379095e1248261020a208412ac297216108de69b825504ae) (ReplayFast.packedGroup 6 0x501439485b90ac259e429396e3078e01443e49319060e0dd45b84307a9220e34198401fa80a1ca400f89e70a4d007ea0296e300a20f1c39485b90ac213cc2e595f10efe2074b5789e72b9a1a9cb15801f2a0a28a2168c02505e501560888025060e0e3c42b94052dc6014416883a506ea0e9c42b837510a616a41bf8d61115a39ec56b84af00a90b462d481630b7213cc3cc839103aa0dd41688399284a4ec45be8773170650942d4837f1ac20ce4257896d16ed0b4643082d1106a39ba1c8c39106fe334a1c8c37f106a2c821c7c8570d825f44706837f100e39e2183c0250152120c28985a911e20f4a054d7cd004b0ebc34e872b11de16a41cb8747004a02a42798561280a5b8cb6b93dd030a058c0c1817b060e0e3c1ba8391284a2e7449f88c10702228ca72851f28823a3435b80fd0d762e5ca9c904c87232e8424b8d5e871f16a41ba8c97164a0d5c2aa8ebb11f201ec0c7842319e50c1ea0281830ac21cac9ee96d72dc616a4ad486b7060e0e44b269425071d0e461ba8876860f1adc1ba8381195102a61cb8f79015223bc1cb8025060e0e44a128b6487232efca4883911dd10c1e0128d251a52326c596830708ed02a647783971ef200942d485130e564df42ec85d511462bdc20c80a92c9a50945cc40a9977e02a4774441986ea33e2183c39319f10096a1b872b075e57c43bf8ddd292e1aec20c87690ad600949d58381060e11ac2fd92db29c90c1e183851288d757c423a8664872f23bc2a3846b072d174696d93f31495125e1ab95ac88ef500c15c8357287911aea11846b08ee524443884971106383a24bc5a92c9a5244a118b83284616a4395958d1146230223bc38d072a0e644fe446b86ea3394a028163284620d458f43978a8e23bc2d4851308ee0e5c47a8e54872f33a46928d29193612bc1cb846b293d11de47785470a2616a46648e892922174447a8e0f1e8a3584249849708ee176247ac5a90a2623c625785d511462bdc96e8e0a8ba32efc5dd8b89095e35822a3c77f28620ebc6ee81f928f20e3447785a90a26151c2e881d50b52524447a8bbb1712527c5a045d199d2349464d8b2d095e527c9e8951a8a8f144ca3c838d1bba16a43959323292e17642a385d111462bdc4788ce92a5a2cb2478ca1525ba2e22477c8ef11e2394c1d7942303f24762478c77f2862394a477c4191ca501564e68df51bda015496e97dd1be50ce62d48b7906722dba460c5d5093a12bcbde8b9285a3064c16848bf841a526a1fec3fd25e522b6a02816306ea5b8c1e685a906fe27dc1c094f71b3a39ec25d8ab3114a566435b8e72837301d41ab81b891330dd45634897872e570a43fce9d06f23baa183ce49060e38da42bc77f26ed122e2458032906b0d04ab3481d8e5216ec9c2411182221b722c8c59127f90c8e191830c8eef07540eb8cfe8eeb15b45a7476ba9964efa360c37f19bd0c2e0be822106150fce2588a18805305b401443a786fe399a088c31102210e3e1c08b4c86230ebc9c7426f9d420de477741118622044413783a70ed509be08883110e3609bc42b82bd10fd09be82e93ad075e07d426586df04de587c27d81890b0e46a4362837f1bed09be9d6905d075e07d426585b5070a13eca2483ab071e09bc93c92b105720acc40e8899138109be2b386951c7a391c709883516d904461f9871b02220c441fa83af07524b4445292fd0fd6228c57b85490e5616b4a9588ad0e8e068c137837502c632fc4e989d711ce140c55581d507324ec49e1851f2c4e186401c80ad0eee1dd4360819b0332225a456c375197e22aeb368e028f2f0e04a70473f8e7e5982088c71b02225f4a31dc6b71c31044608883f506ea380c1ba81690702361c35b8e192c06385c2b594d682230ba4188863b0b5a04441ba838117361e5c5a648998e56221610b971b13c65b040488dc8822305a41a0819711f227b44f581108c772db40b48341032e23e472f43a7875e51241d3863b25320ed443f4883973a201c598487f875e51241d3863b24f121de1c08dbe90e71ad4321487186ea2e82430c37f170117c61e785f090af4b944e587450e820dd448f891d25b61c3242accf3079e33d2429c37f1cfd1e5e96888af10aa228c9e48b710e56250449e873f072e4f14a4f87970eee1dd459e86c12e36058c42948319b1e336a415c1b302524caa3efc3cf255918fe259854b00f2197c1e796b9295a1082191d48906150c7e25f954c80df1514328806e8223170c27681970a9e1cfc08887dd11220e5c1a08831064618fc4dd831f0e0a1f7c97e93c90b5a0dfc41593c490a74b4445292fd0a92239c44c8502906f05bc43841158e7e170c966819d022904462a78110906b065c1a08ed090571ddca84481fa34a46a43759198902b152cafe470f87e21254455409582fa0252188c3110db906360c4818c8deb4bf434f46f18b5a51d49d989388dbb0dd471146d3aa4e1a9ca1f4659870253922c3c4fb0db911861c08460874b0dd41bf8cd486230c441d2877f2bde1b4c019837506fe27dc9ed94e886230e94af8872b29d100961068013004a081c0c38310874b161c32c94790e860ebc3bf879b0b9616d441a83a51d0a533c4f389ff0d224e9232cc6590de21daa32cc70f0a9216b42e988a911a219642c3856f0de2205415e84bb2be21aec37a86552bed20561ba837f15ad)) (q (ReplayFast.packedGroup 6 0x5aa458a43b1876238d21d0c39f074230f23f8d6211d991f8e2ab95288fbf09ec13984270c8e2bd20c1c1832b791f7639d950a8fa31b145874657803e195a3cfc01f18311e7609590ba8f33007c6124797824a04ac83a41298252439a3c8c8b113691df600f8c228ec3007c5f247078062098420a8f4f092d193e0c985552ad5188644e864f00ce10b43b0870689173c947948f31092a3cea0eeca3703b90f2e78d862087930f241e5848a819f005c06742318e3a08c207bcc6d25be03da3b5c6272cf91b4e35a86d28bef191c9c5423b8bea17dc7b5823a8ec3533c475823e854702f415181908eab3a7c1a48b7a8e7f2b2400f8a8086eb0dd461046659516007c57543ff80ca4c7a078c28f01e1018e0228665085e13a4051806307fd1c9e40687352bcd1c6e6b5801f17ed1c56717870d803e307a383c76f0ad6029a36dc4b90db5038e05780e286a308e408b835117591a663c0861f0d31071e0e381bf0a89192632086490edd0a1e14782868dfb18949a646fb84ea1934b0545fd808a3e9218fc5fd1799039618f852d20dd0386070800301c91bc6016807c8dc7579c213931c8dbb101427246cf8962396a1f4c40507d119c60d7815880c7018c3384665885e1992366c2a9028a03da365d5e7286254ca360c0310c6a125a34ec427266d199637e86648d2b1becae646858962248233dc00700f9038e01c80e307ad19c609f80a28ccb190413894e68cb318a4adc465798260e4c612463b99323092310d0a51e4612ac795431d863a397a2feca810b0b040c60d440d8b0a10322fdd70d162d17e635393a48bb3215467c428d9a3634a41e78d1281f71a5c2fc80fb051917168318c1e8af329546b142c38586341228fc04128e10c763628e4a80df0c7403745058ade1ca452b8a3105e111862fe869e818b03145384339867235a21c2c4f3070910665c28eb928962b721fac34919a509562d7849904a90ec671886c51c550e060ae9670858f1ce4362838107e20b1a1c0c7390b86196c36483f11df10dd600f8e3085a3007c6f84115867a555a030c16326a6344a00fc38129c2018420c88a727ea007c38d82d106b619c41ba83b10746182c0b185b926a61abc710888f1c2d01861fa80612e7e0fd400f83af00c20b440d581f90102064c0ea871b0ab60d6c6e285fb273a058c305805502290c4638887350c22182a100c21704010b463cb871b2fa60c442828097252e05b4168841911462bdc33892dd08c21b8a282c79700c20ebc0fd9021003e0b442a9871b2fa60c4420c942300c20ebc0fd86af0c16228c57b867103aa229c43481e5031e148c77f83751c2e388432d94950c750c461d786590a0a0c4416883750efe007c69e8e2113de12bc31d45058ce2007c16883af075214141ac8d3d29a23532282c3752eaa4a62280d49305a511e62b1876b2899118604b93f1046650dc96d43f580c2332a18dcabb04ea0b2c115831a8767284c70b43978c421a12168c06107e90456bbf8acc80c3007c16886710b8a075430584ed0a9a16b4230806106b6064c1ba85d90bf6045442c940b0de21f743f183b30e221c4c3868af711a23a0435b956f1c8e115422b884b0de61bdc346877d0cae1d54463889108f21b2a030c375003e0ebc338806128962d6a030c8990ce214041cc878f05a20ebc23092f90c160af42fd83750e1a1c6c03086b71c3614140ea83a916b638642b481a301ae12cc04a8af901fa0e5c70b83e70fbd141633884610a02007c98997d480c319c4168860b06ea01847014397813a4bc2030c4ed0732007c0ea83430e7e19ec51d83970d1a1c1c030450191321184168860b0b5a007c2a6867103aa0ebc15e83972a561dfc3c8849306ea1c3474087110d6a1a9c3f78a0d2a4e1e7435d838d0de6147c46588cd11aa233c57b87eb25fa1f4444985792c4e034c2808505020203fc29281990782077c3ae81350cb601fc3dc89d30f4918f629f89768a3f0d643f843c38d4e4b6cb2392e286ff1c44a97422f868627e2100c9e32e3504562d6837f003d018639f851f0c7a593c44987390a9a1d843b181150e2a093c1e180610402204411745fb937a007a2ecc01f0a9a05a4bca437f82d20d6c9da85252b7d0b461ba837f05a2508c6f74307a7f6383a168c01f2fa60d6c1688375060e32fa168c71b05a254aa230c37508c238822a3c49b2309147e1d094fc822f0ebc08b4513875e276224bc0311365120e3a089b088ef04dc43d446b8b5a24e2231c617125110ae0398c5e883322e400f43e3abe21b343678fd900664e920d8c55703610f4e94b846287a31ca4a0e43a789721e7a1d2c53d07a10e5e45e801e8723128455b438f96a2262c0908878870b4b241f14339ad220aaa183c01f0ab60754ac783990e2236448a642f3823a423a168c7351d01095e3bf943083a71aec215418383a6095a088c1632f8902a62e487511acd015639a971a804b37fc711401f8dba007c012805520ba1ca4a0296e30ed205fc234953880ab00949c98025003e1cbc9bf8183202216c42b383af2d020e140fa86952c55009600f81110b6a159c1ba870d05e6287c510872b10e5007e1888111004a0154168801f01520c1c1d283750e4e0dfca02872906ea15843a3876d03465b8c02884f3075e39fc1cc838114d61adc739962b2a7212bc21183a920bd0c1e1d2837f0e8e) (ReplayFast.packedGroup 6 0x130422495cb23be235c34480ed02ee01b20cac073006601740f38e2305d206b420292d1114615248fb88a727ea229497e87eb15ee07542d48b5b13a6275c0b48611032655bc331932b08d61c4c0d98195015a1bc401c87b9104e1e9416a8446835b01cc02e80331c461ce45ad81ad1c2d079e02e8cbe82b713d4679405d806601cc02e83c502b6333c0f38ce3154634cc0b7811521aa33bc25a84f51a25079e6668ccf02b6079c54984f5273221cc47f92fd0747520c65d41e7999e16a466193710e2e32ea0adc1d70a9216a42df81e725a2534445188a5114e0de441b8b811d46281c5048af725fa4fd4752814d074607ac47385032922064cab783650eae00e40d9840902b6065405693b722d1037e1bc8ce080bb017406f92190773534456942ef86f6366206fc05d01634864549405d80ba01cc05892d1114e4fd445292fd0fd6228c57b94d103ae152427685a90b7e05a4a4881932ade4cac235836906ca056c1bd8195007202b41e0884b08aa3dd43e387a914ba1adc4e340b1a9a22db202ec1d7006601cc02e8d35166a34cc96881690c2222940f5871106f61fac6508cb92656085c06682ab04021a9c4cd405d80660bbc3bc81d700e613b42d485bf25a2228c452884b0fd64bf402e8b3108d64cac1bd8455196a1adc68b405d83ae16a43bc85bf00e613b496888a31096229497e87eb003e2c7c308846b26560dec30c803908aa02c402e80df0d6e1f1c68c885d0e7206b41eb42ef8b520ee4667403380e600cc2be869905de1cf45718e7f03da083c8eb473d80e615248fb873d03da2b5c56d87ad82de2fec4f3473d8be6475c1078e6685df1a642be803300e6335454c816f03da17cc4fa88e723ae0bbc8e746998afa00cc03981890bb24b4445393f516b605a41d1820f1bdd17665928cd502d21f722bec0330af9163e1bc8a948afb079c1e2d4d12a7d079e1bc8cba806700cc0f3828da4322b1a0f3c0330ade01cc2a481d7299a272c7bc861f0e6e1d140f3828d15462b7c7d895d6851b1cac45f85a929a2243c54b8a9f0f820e7454d84af2c71079e0f6857c806701cc01992d111462bdc0f38d0110b62e820f3c07325a222a446888a525fa1cac3fb94cd0caa23f45ad846b2cf62a644cc81e7051a1f042dd84c10a5a1e3434c8488851b0f3439587f70bb215ac1fb84c7260e163c1df41e799fa33dc2519428806723f403981d7006611d41e292d11146229457b92fd03ce0dec235885b13560a320f3c72b0fee533459a95dd171e0eeca6b838d0a5a2924b3181e6878b075c174875309da16a42df87790e7a1844a0188a3114a0dec42587eb25fa4cac23580390162115430c80df0f8e1f0c46d83c50bde1c6239ed4d1163d00ce47e807300661cf496888a3114a2bdc97e8b6d06f611ac42d828da99a187c65c86b70d4e0a349f9856b29a91cf60eb94cd0caa0ba43a984ed0b5216fca6887790f5a1844a0188a3114a0dec9e4884b0fd64bf4995846b007202c422a861901be1f1c46d87190e7a2af23d6cb2b1662128c36296672d961bba084c7ad021104c625d8130918305f4460478581ae0f3c3c2491f82de580a48ec2170df50f8e2b783e3292d2456388947292270aec42948c380f2588a0c5c16d25b5009e01383c72dc6062a16ec5a9096e0b7446149098e8a544a47cd6c50c56521a3eec20f233d08ae11587dc91eb366c6ce888d1b4508fe1bd8dee845357fc33e960b0c5e08a452c800d047e3f12479c73926e20bec8834403803e100a478c4b50cb636da477d6030f62150a3b4c77f2be21e349c48768919b05b4a2f48c7a28a44ec3ad914691830874189485389625ae2097c553042e04bc479807102c63784bb583128643500c2aa873b2ba61c4419047b18e225d9a190c8a711260d243d8865506410ec637283b083bb02ec0ee435184820d422a5c54b29290d0600f83408aff12542bf47dd86921f7241ac3571069122e6f1885287970f2c24546db82321b6a366c46d0d991b8e371933690b301cc42c45fd84d617f245ed42314bd1966237865889071e0424141e9865a07a231fc2bb0c7d22663a294988687007c1a145cf8e221cd42e741ada806229c9fa88691126229497e88a30aaa16fc25a865b284206b4204422191323bca024c2210626012415548b19b2a0dec71048ad82c64d4c75e48999d5a47446af489185762cda2e7c61100e5105e32d85490b52589c4818525082e13fc2e7440989da05a42358891081206ca446d56529a5220e2ad835d2e7921ee5f1801f1a1921e604889f290e7534cac1887290ef342c00f8bdc90e733b4a688c488eb30d74a3d46718cba32ba284c5091615170613291e48b57099412591b8868f0d1c95143a7abba38420d8c4b900ee224c43493f503620e9a2c1c92500e5045639d8114860f2f7c1838c548aff0f3c2d5857e8687278419f834317f11176446858308b90d061a08b03066e2c12017c02f0ce112862ac84a085e70bcc841434186820d34613457f87e240c2250c5ab02d60f3ca0b926c82cf156c0b383551b890e468c3946d23d1040e79690fc80d30fc425085c10ab6064c0819213072256243ac857e80cb0194034930c8a9f153c0b481b290e3007c6094861803e303a42ccd09003e2f6a42ad1cb0eb64722429ca2b259d20d60d588b1068a3ae240ece83067a3aba408cbdf18aa))) (q (q (ReplayFast.packedGroup 6 0x4bc70486b7045104bea27812f1c8d04060c78e2100e600cc04781d5031e04c4204801502023892098d44f077104060b281630a9216a42e988a50fd6075406988af0fa6229c44988a3105a2bdc174878f11ca56341a98e231c36068c39c81011b0e04c469e971b2eea0eca098c4bb02c615242d485d31152234445787d3114e21a444982bb1b26083c35d8e17097a4c0c1f98e188203274c4eb84bb035616a400f80d5056a04c409a810101fe01c43d393031072385c16e835f220d063e04785a900e615242e988a315ee5344aee818f1c1e513c731420f8a9212dc77a86611185063e0478409006612ec03985490b52174c4518af72bba0deca68816303aa22bc3e988a710d20054114820f289e0eec35b8e11071a3824b138417031e381cbb993031a7601c4489420f8452058c03985490b5200cc2e988af0fa600547328e13034604bc723820f1a9a5c6cbba87112a5e38f2114cd99289e3612107c2bb0c7e214c9698e3c825f1adc6cc408f80e600cc015808f2b2e1adc662408f997e333401581e700e6058c2d485490ba6229497e808f041e04bc668944f0ba6229c449816d197a474439d8c912e36085c388875d0da6195437d420f8d6e00aa097c0330976075c03985490b52174c45787d3114e224c45193c9023213b42e685bf0ef2101c39c8cc5109655f466380d7087a1aecb1f80fd110204bc15d8c9083cf0054667406da79632e2015cca306f632fa013cb53104a2d5200ec1d52bae37b200ac0270ade01cc036816f0b9a00ac00e87dd11ce298c00a891480db1734015801d006601cc03681632b2e1ab46fa41c999aa334c4468ce280db17340158027003a00cc08c81b500561abc03985490b52174c452806d0b9a00ac013856f242e007411481c90e8657c480393cf11bd07262d488f506f60d4a0dac56f16921d1c4f381a32a02073c3108333266204ce00c87bc80db4bf42e6802b004e15bc00e807319aa264c4c8837b28e60f8c652871107761adc4e283ad169220c2013c5cd0056007403985870b9a00cc08c802b003a01b200ac015004d017692f949c805701cc01582e900ba04cc4fa816f11ce083c94741338f5a01ca02ec073006600ac0b782e902320722015c03300e600ac0da9479071a04cc2bd805c826707542a48193068e53d202ec5cd00ba04ca0dac02b00e6079c20483c50a92239c38889e703690d1e1a38a148813173401981190a61079e01581e7078a0fd66f794d11c010f167bc821483cf01cc0b481e7005700cc08c80730b9a00ac1e281ab02d2017403643c5805617342bd805d164100ae0158215875a0eea015c033023201cc2d483c5035605a42e681f7289e01cc2a485d311ce461c03688a50e2228e422594cd07764bf419283030056551c0218a490a0646ec8d991512f9e479c30c8214878b2c7c7bc8cba877359a4aeb8e0286a722ac712434782d21fcc3fa87eb27ea20aa146c5a929a259b45c141e796da53445ad41c98b9a01b20dace01035b47dc6f64195abae3b1a0add1d11941037e39588be811f0834103832280db06240fb9186806700cc04780df02b62b1a00ec06d0039056e90c83bb071a52445ad40df81262a62058c1d706f2575c56a408f806601cc04780b107760e34a27809303ae575c56240b18066023c04983b8811f00cc0498a9280db102c3958f7913961abcb0681770e820b9c47c4033806601cc047806d01be02c40ad81d5032a0eec1c695d71cce10747554195a89e00ca0adccfd1532335467f816f022a435467284b502b502c6a2783bb071a02c466a8b252b3a33fa06fc03300da1dfc047807328f25bd41c680df180a24cc80393ab032a2a6494e8ada832b1c440f686a11b9e072206fc07303121764058c1d5016101b6047828d00d902c6a4895d7170501b6036808f0066513c0ea807325a2228c57b80b12cd2575a058c85b170501b6039808f25a2229c9fa8033164a05a40368cff036a513c672408f806601cc04780b125a2228c1bc8af72bba5ab2058c0b1011e00cc039819501be4b44451837915ee513c4b1949112dd037e0c4807301be513c0d681692b3a0fd48cf41ad9642045459141958efe075c03994792dea0e340ca94912bae0de45b741958efe5bd43a1807306f20dec6698b21194a05a4308947d0d6e1c446498cdb26f6580c66c408f806601cc047819503ce4b444518af70359079e90c8a9e832b01cc96888a315ee06540d6d5dd289e383a0cac07325a2229c9fa85cd166205a4a27805d1c1e06d4698408f806601cc047819525a2228c57b95dd289e486456241958162023a076c65d068d023e047807325a2228c57b95dd00660eec1c694910fad023e04780330b9a14c4a27807301da05a4a0185cf114e0dec9fa819528fa06d464f8885196d0656039816919da329c0f58885192903b6a2780730a9216a45998b230e760dec58e86b716525a648e888a71636224c43c8217040223bc3888b270eba026c1a9408f80663774036c5cd00bb1d0caf894cd0e56513ca6a86410c3e1da42b58687077e080443c81f6806701cc019805d00da388c20e8dee80db0174712805d1c4200cc02e81e71c46065403680730a9247dc56384f51c0501b603992d11146229c43488a525fa16a45638739279220b40f68e1726e2196c25a845908c21c4445f808f03da05b470d8e190b76) (ReplayFast.packedGroup 6 0xc541d781d513da27ac70f8e5b1d665994a8f877911a6570447187e9119623fc48285190a3a06640cd80fd01fe392c41f953b05d2508c03985ad01a6225400587a70f521ebc21e8839102e20bc1c28e432c7e12cc22086bb0506364c1b7835f05ae59221c2ce4b08a64bdc3ea85751c710c6e00d944f077e07dc1468e5f0057006c35780152846513c0e5831b070a00ac65d848786f232fa015c8b9114e224c451882d15ee508c0d194d10056275471088e51c36121c70b874b2d05121e2d488f2870b22e445185f115250c6e00a94232a7d0a3600d944f05190bbe3568c76851b307c3578c2515022f342be8c208143513c612401b8036028465e4135a8325b12090c7110e6a160a06ac21729a624044198779073a32aca6e87110caa0c6a050c215003603543bf86b701423a043888b1f026a333c1a491c724ee049c090913b22ea121cb8c4135832e2a8453e8a99069252dc1bc807328622a52050c3bf01aa07da032c0770972035cabb8134804b12e432d909902421bda00dc215004a03541df85cb0efe1adc0fb85b51d02111438886b50d4e2d645628c110fde01cc2ae81c528620e1497086d3287e006c17980650141009606a828d042a1dfc2988e810e222b445b58c230fde01cca188024851b035414683ad098a0d2494c839b05dd13165b6880716b50a3606a83bf07761dfc1c681f70b6a3a0422287110d6a1a9c14681db27f65c445ab94310e4601cc47e860f0a9a1b4c9d584c5123a2cda2b8c6d327561bea146c19d051a589c3fa889325aa2d6a146c5712d0e2c1a06ac28d01aa1a0a2bac6bd097215ca06ac28d20c6383406a828d20c6397c4038e1e81ab0a341df90630672035470643398d6e1dfc2e5833881ab1abc2ba828d20c6171472e807320c6061435b81151bf6396c2a681d52a3a1fd444987f30fd63b3472194a71a8e058cb8d80d50e2254bc71c45c5851a418c56645758b8a0a3610a83bf0b961dfc35b8575179a08541df85cb0efe1adc1468575802a0ce627985b92846158c0e296af088a0ce41c286a725c250fc30786d32756173a146c6990ae22bdc45192d10aea01cc63b897512e6596c146469995062a345428a870aa628b21a9ca8906a62b8202ec90f121a29f402e872900291a162ad875881db090490d80ec8d07418c6654621a89e334219acc5719160cd46474611959a2b1c83196a914ed0a362a98f05051a3f8a2f8ceb3158d044e34285f08037006c48d811281632a045668ac7016201ca2f8c6db1e5212b479845e79aee0f3c6ba45d981b61ec4b01432984ca4372179d78305e6048409390ee864b2c8496a8cd2861b085c18996c313c65bf4024404386260c344f18329064e0c9402197de8ba31a0cb0541d18cda3592035c06b2e16467a045c08b03a1173e326864b038e09e22c3cc8d17be593462a457d866a304a2a7c54f00e515ee3a2856b18c106160c28e1e868f2a14547834715190e7e1cf8c128ae33044aee8c128a83064c3fa93f50a9d1316a7c96212a39130612991b482e32e540b88b96897b1a9c2e8445999f63bb45cd855b2cd25f02225c77f0f1a1c4460893fb0e762f5c5078bde87672c5c58a8b0d160a2bec2a9969928ee4b620b2cb9b173e2c942a98164874f0ecc1d38379285d111e7798cff173e28f475544438b5253445c787e1115a07aa20bcea919f6340c5cd440b86f23a7a204cafd2d522f22203c7390cba1d8cb9388ed07eb4f8cb4c86b717ad07662a993e30fca5a640ec969d18f10fce520871f11da0c04bb143e387c628f45ef867117c10f8e6468be3191e076c1cd87f129e90616706839b1995057627985610b721ca4b719405038a06140ae43c580e6564427985610b721ca4b719405038a05763c696710a4e014496d85930d6e58ac0ae89088773497494843b386f23a821d3c37919bd0e8e1bc8e6a86a70de456c434794e65aa453e43398d6e1dfc2e584f30b72158c1c280fb06710bbe9cc8e2485bb0e7c1ce8bd085b31554446428d896212ec63a422980a258aa110d0df21ae13fc849410f91222da2061c0c3021d083e99f936a83cf35fc00a8bf883a71694a6c41958aaa064c62e9652831f08847784133a7024cc409981ce82cb0a345d04131964a33542218ce480675344711402b9d6637ba00ecea506f23bca00ac02b002a00cc00e86af03aa01cc2a485a90ba6228c57b81650262577483b41658b520bbc1a9402b803a1abc0154033803a513c00a8e2506f61abc6cc40158b5201cc2a480330ba600744518119002a075475986ad1c3212c406b85412b2e386c0b18165090e5c641dd8785071a385c0e98d6e82cb38648a184c52e5217c470b4015802a32fc03985490b52174c45193c90bcd023e2e988a3011e3accac68eaa811f33fc4468cec802b01cc2a485a90ba6228c57b80150eee059404781e7031e0e9c098418fa5fe06520b2c073002a513c732808f8a9216a42e988a3199e3acc711401d811e01cc2a485a90ba6229497e8165289e0eec1c6818f2906007403985490b52174c45292fd0746063e1dd838d289e01cc00a81010eee04c4aeb83791cd905960398015011e15242d485d3114a4bf40129483025f0fd465d4101aa2a338206ac21705b215c2047c03300e6152404781d5020205346d380d5025e386435b8d86825f16a403985490ba6228c57b94d12bba)) (q (ReplayFast.packedGroup 6 0x3cc06a83a11422076206ac0f30aa61d4c5e88bd315f60d241f180d5081103ce58c8be31896316412280f28263029c080877f2862005403983bb071a4b4445188a715ee02c44858bd11eca30f2080c553003a04042dc80a702b6057c2d481c9117206b409888a682bf00740ad80a70202002c2a98c3b1852309c4b38c3712ca2c0c3bc867129a60e741a4952917ce2414616980327c65a64617415b814e04042dc801d07761dfc1c6878d0e22056c45c88a3114e2bdc449832503aa5244a8e8b6e82b730a46138bcf2e222c0a080c0150201044e2d485cd1a6633bc59a811302b504c6b808b811cde3a8c4478ef70abe3a42080cc0f003b0ba40d28015014e057c00e81311d6a040200ec1a502be029c00e878f002a534416d80339d6a00ca16dc2e92726111a0afc1a502be121a098c2e906f204c20afc01d014e0694a688a4e803b0ba40d28015014e4e4c032801d06f20b6a032c1c50b720ba42e5944f0efe1adc222806500d6149c3e4815f25b61b4c53886d70d350b6e5d086771a01069ea488b6c834b0ba405381a5078a05740c485a50a92174c3ee88a302d62bdc0d380b1a89e02c458241a59846069405388110aa6069439c80a705b60b741aa9531189e5aa45ea42dd95f62c1c2fd976c85b7154c0d2800b0f1e029c16e83552b3a01cc1ef82e117a6255c2038bc930060b6c5eb42e1873e284216ec55315f62c1c13fceb311465a6435b8b0c83b336bc57d41a5814e002c13f944f130632344c08b19191e2f8cace835500e616e44478c6f0abe076447681a517ca600c63c82db8b4e2a9a0d2d59d00e60d5417483f322321a141c687110e6e59c4b3c81a5066109fe13f8307191509fe053827f0d6e0b7461183552b3a0b6c03985b90896223c62742db814e1adc16e800b0efe0ba416d809b252e567403985b907be157c0e2878d00ca0f0c3d9806a85bb0ecc58342dba4362cec951865d17922fa49fd8bea84ff029c58c8c8f189609fcace94b5067652c403988c50b72157c63c8ef70d7d0b5e2d2807284ff32346258c8f18de52c419e88f10b4e095635b8c78848b0b74625839b17c5083e255865f1a91072e00583bf03e6307a0dbcbcd1eca304a058c0b1160d069e5838afb2c9a2c62099c54128a5044e697832119dd043e76d800a81e7154c48587f5114e5e5ca8e40c385960b6c1b793b92e9502c6aee8afa814f48640054065a3125064170405d861a00ae35a8a1c803716e4ba4400b8d5e002c1dd805d005636ac38e87111d6a418ca2481890ace1d1c3b78073289e171c00d81cb016201ac03292db0af6074432380a70666069c06182f31baa097469c40b1841a0c9c13f889925b500ae02e802b0015019649b89650fde2642015c5670b6a0eec1d686b72be23a0422295f7005619042fc405d801601943a38eb500ba0efc0fb856f1ef2068c4f380b11692581c0da92170266298480d40b18016279c38e8f7903563ad418a801b0ea60a3c1d781cb0d6e03cc275811301624a841b08dfb10720054421838a81e73a144f3871d0af64b6a058c4eb02264a8417582f9252a5c5c8d240758b32164c6f594ea80cb085402ec00b077e513c3bf86b70e8607dc4e589f5293a3fd424193ab00561e2c22292da8057008400980f325c1006e00d800b0056512475a8acb1b561c44831805d00ca2a642c78a7c80cb06dc540405d94f629cc1bc8a788057006c00582150ace16d483187431d021114a6a8729231236940c4806b122d006e00583bf0036009675a8acb289e07dc7bc8353002a1694015401b80160efc0fb801b00ba2a7200dc3bf03ee085400583bf0776377419c838d0161002e0128ccf00160eec1c6801b004a01d408781710d5e16d47118e611846553c75995bd0ef211fc28b852110ca1f343fd8e4f120e5d9435b87951c7601947224171a89e3992087d06316d501d656880258036002c2da9063289e0eec1c680750d5e043c0128171179a083c39c8245199a32fc661958310d623fc480835525fa06c465d8121061909169779765199a32fc6628cc703ae0952107c621003505c600d944f0016418c1dd838d0d5e043c012855b0b6a05c4a2987f30fea1fec97e8893120e083cb5494ef0ee61e3438881212c920d546f7420f80160eec1c6801b289e418c357810f004a05c4a2987f527ea064c2da820f1cc638f403b81b10a9d083e00d944f00160eec1c690630d5e043c01281710b6a4bbcbb28e471da639420b8cc252d52304a012cb6d163e1ce42da817116b63acca8f88d310ca232c5b4802516bd05c6977976516c6234c0b88b9c821f2a4c087855b0016418c00d944f068e01d41dd838d28a61fcc97e820f06aa2b0c10b81210d6e010c189931d20221ad4a1384290fbd083e78897c11b8a01cc0888ac2821f002c8318a7680eb1abc107801b289e002c831810f0b6a01d46488d4d2d5234f203ac07506ba433493b80a7261e5cbc15d976517e645d2107c01b289e002c2e68ad30c222a4a087ca770d5e2cdc0879277041e4a1c32e8b68841f40fc2e3938b0bee1a243a8824508761594908820f21890a36589819b973606361bc8b7a81ff063403940d38ac62034b4896bf291500ae53e8a852c9a2a3a005c28d0016397400d944f1cca00cc667400b851a0efc0fb801b00560c6c3578acd289e0cb41df81f7051e332c39c85c30356) (q (ReplayFast.packedGroup 6 0x3acc5e640338aa6184c61040278e7200645e68a811d66234c03688a30b0a36e43ba8c16804b3ad416b4019a89e009c0128093007600cc0218c230aa6006439c805d0cba304c0898aa72b0628942d385a5120a1a143ae8b0d00e64f8c388849d0a1101765ef8b152a9e3152021c027014100ee0f68042804b513c0138065004a023c02e803b014e309408993ca814f169403994232a85023e0478a8c804b017401d8027289e173475a85f3299e279c03980250caa1c442d292d111ce22a40b188d1014e161c15a8a0a814f3de40da408f991e2f8419a964d0b4e0bba036d6a9160101960138c12808717cc0138c231826009c5e68027289e309404984f5004e2fbc2a981132eda4f5cb328711120a4f8c610877909ea305c39c84b52db2599c2d18c0f20a201ca01dc005004e2f2c600944f181a34dc2e6964d0b4e16946018c071d6a302c2a996a915fe508c535976d0cba1ab46044027a89e001400a85a91d6a00ec0308093116e01b469b80271b2e0194021835d06ce496a036c0610076024c00a8eb5289e0dec2d48b5b2cf601b2043c2a105324812036cc971a0233fc3318cfc80cb16a469b80271b2e010ca48806c80c300ec02ec5cd0a61009e0138b1c80872d346dd8dbd0cc636fa01dc01528460014a2785cd007608fc535403b800a0de41c18d868067513c02e402b85324922005c563001500768e28267212d002e0bf977c800b002c0498004803310245f54005801600641dd92190056001439580d5042e08040218878800b00ac0058019243200740878005007623741468065003a00640059219272601cc1dd838d021e001435b8032807700ac10a801d0032002c90c939300e60eec1c6810f000a1adc3a1803b033600cc66f8ceb1a2a344419d81971da100ce0b48de50066514a015c00b00320eec1c69219003a043c002802b1d6a01cc04386b729ae15ac5b3806128a604cc3f992fd08d6179c03d8e38810f0074087800500ca007400c802b1d6a01cc0059219000a043c14683bb071a37946fd402b80560852030cd2b193a34541078d1080570074087800500560184032ccdf06f233ea015c0190e8657c4a66802b29a90186005801907760e3490c801d021e00149c9807300c206346f28f111aa20d147354061882e357200cc10f000a397405880a70032513c030810f000a0cb4032808f001600740878005165e269467d89a703ae1de4ac188ff107e4bf404381211575023e0478064810f085c04380c280cb0064a2780648163029c00c944f021e001403280b11dd62f04b548d2a816300140878019014e513c03280b116863574b548c9c816300640878005289e0cb4053865d011e2cbc67d855b06ba0732047c10f000a029c0584019803a043c00280a7011e3b0c5e18eed00323d1ca69839d120a1fe4a298d2c803300140878bc31d86018400e8257003234b40c280731a06079a047c005021e023c0538e5f199602c69fc8b66811f029c030801d021e001412b818500e60064058808f1a550066030825711fa002c1df877f042e00646e48149027a026c1e485710ba1006600c96c1132d02c603980b119d62e2c50d8d56816303b46a3408f9782286c6be4065821e001472f4061821e001472e80a700c2513c00e810f000a0e9c1468cfb1cf20cb40b34061803a043c002806108163bb2030c0a7003a043c002800b011e0194146826f00c2156c1a4887f016239e43bc94d30ce20e7465795291202354432a8e8f106608acb8f40b186920074087800506f21162032c5b9021e00143bf80650f1a39ac73c8b7b2eb2337a047c0a7003a043c002807307760e340588115011e33aa058ce6b16f61d5407f408f822a059c5c5406187463aa2019ce8f1d261bd43f9401d83960016002801d00c2005475a8ccf000a0074030808f00660052047c0151d6a05c2030c061003a513c75a86b718e22a9a030c0051845017675a810100e50076002801d00ba00542d480612846095c05880d5011e111cb2685551665035639a88bf0b725b8c2b086b5078e190a058c01504ae508c06a80b11a69035612b8735117e13ecac986b507a102c67638bc706c63bca030c015001648641dd815d071a2dfca488ce080bb017405380610d6e2f4c5eb8afb17a2169c16c406180ba029c35b80612c9a201c2d38c4280c32c1c51e8c3c80bb00740308bcf014e2f8c002877f28622f8439594cd2be20174a4b406180c2029c0588b1907760e3462c8f6515ee228cab8825481630eec3bf838d286201cc96888a315ee06dc0584061803a029c1dd838d160630a47b28af7114655c435b8c2e800b03cc2d480052cd201849e58cbe80c359a400280f3014e53445088b5a800b002c00e80d5289e03cc00a80a7025e1cd445f80050b7213cc45c88a3107a59a40988d331a0226ac59a81d700c23284043821700aa2aeca2f82cb01ce0aac13e836f0ee603ea098d66901e60354a2780a7034d01862d481eb0fc20182079c13101e6154c0ad8bdf17a6560c1fa890482b704c407980a70aa62844583827f162904c60798113873e2aa45e941018b4a2a9a079c0a101ab0404053813101aa005407993990b521d4c2e696a32796229c0b2890b29223392079c1131172228c57b8ec50226069c5b680f30642384a079c8b9114e224c2d485530ea65c540c78ecd0885035609880a70202) (ReplayFast.packedGroup 6 0xd4eb7893dc8693488420990a6868f104c20790c6868b390456584b109363cca091c125023e41f208dc123023504a662d812d02510d0631a92c686770cec57484b31cb50cee25884af15d50ce619c8f09094e2ba219cc4bb09462b9a19ac17900510cc600f8b18865b1aec2bf40b7800a02da193cc29003e39c2192c389003e0e1a08dca2f18b6046c894432186822c24615833b187d0c3e00f830e86370c6c63e849f18d50c6e25a84a318d10c4e37b96cb0bad0c3e1b98c12861b18ac10d82148617375405941cb8e821d140c5401583960052147c28f24a5006e00d801480ff0a3c03f4307851e2932002c00500290126024801485ff0a3c28f423b851e08ea118c28f04610bce1478f5885df0a3c7c141dd851e0772173c28f0d950b8614788bc85bf0a3c34a42dd851e4fb2100c20100290b6e185801480ab015400a41c9839200520e2c1c500290b3614782cc859f0a3c16742d9851e55d216bc28f08a10b4614782de85970a3c40442ab851e4fa2154c28f08f906461478190854f0a3c23b42a5ae3600520ddc28f037506b60d6801485430a3caa84299851e3c4a14ac28f2b990a36147846485130a3cb254283851e5b3a13fc28f2e3909f614788b6830b061400a426fa7e2005212cc28f26e5095e1478f5a84ab0a3c9934245851e5872121c28f265d08e61479328845b1a9c00a422b8552005210cc219002908a61538014844b0a9400a4217842e005210dc28f04490856358801481f30a3c07c420f8d6a00520ffc21b002907b6355801483d70aac00a40e781ce0052075c0eb0029072e3c087890395062e0c5801481df03bc00a41e786ea076661080051161072e35a81ca83af06dc3b641cda04e0a4c14b8fea82db191c5134113800a044c3178225001e3e0c00a81bb0165044e002932f0c5608940278511001e246400a80730376044a03ac16d00e9006e0b6801a839705b425e41c982da5fa20e2c16d0da506de0b693f2836b05b44e741ad82da1a8a0d3c16d2c0106960b69770833705b41d2419782da1cb20c7c16d07a106360b683d2830b05b43a5417182da4c620b3c16d1b4905960b6964682bf05b4b17415d82da53aa0adc16d274904ee0b6943e826705b496f413182da183a097c28b216d0486682801f17ad04762028686822f08e408b8d6c822b15bc3b641139076040414a810fa28e1b1c89f4101a4d6464427f926281ff40fc14a8f9a81ef46cc14b91c081e7001452840a9815203b600f895e81ab1adc00a40a981522772064c01f1301031e105820725c2440400a40a9939a082c103820d01520bdc17592148187082c103859e816f0b4460740b1800a22da030c19d072a152403040a9800a0bfc00a408f82da0064002872b299a22fc118861f07a202a44e786a50d2e02c405b8aed27da023a05bc00501660052058c16d299a006439580050462187c05488bf139e1a5c3368015243203dc05940a9ad8a521c9e08224814f05b43b585b50ace190a050c6af0029024e20790d2811f0b9c187406f854e54d2036c46d2aa900561ed8bfd003e362403780150ac213cc03683c70e5216e404794d50c52164445f853b0d264fca047cbfd003e362400a806f011e270453585052725023e42b801480ff1cac3b4406d80da5b8c037cbfd1382007c7858d8880db2ff400f8d89002a0f6a032d23304a24312030c8f7293d000e3a781a3254e000a02ecf01003e31ca021c4a3095e38fa001c74f2a4e13542b180032d5e0714b20403b87060ddc1be8c4c8067467494492c10dda4afa005c7611a7d000e3a886010bfe002c0d18563284613cc00188bd00660ccc01d97811bd6151440c84010512181430185630b7213cc88086592916142c3c48179283500ee0d184f30ac600cc05485c7113e3e6469b881904e619a43378097108e13a483540338ea21944119806f1f45009e013811d024a44d2013d173025643a2001c56309e6068c05487510016508c2dc86af0d6e000c069823300860ccc01397811bd65f5c13c8637012e13944c24027800a171c9c0847880071adc00581a30ac616e42798003291600ecb154003804e1adc35787510c0a180c00581a30ac606ac2dc84f30f12000c96497810a8a5f5c200817927724b12001c2a7051e18cc18a8ff9208240a405b90730d1e00cc3239015048608b49b0880b101e3ed43ff933b0f7e17a40ff82831ee6419c00180072c56101403f4033a0e614e4ad5907104b604ea013c6b70d5e002c2dc82ab00861e2401380b70b72002c35b82ab00861e2401385c70d5e0014147856309e6068c05481ab09f600cc27384e1023202642028ff91f3a41047b9825900020f643dd90670ffe54e4231907080871adc0d185630b7213cc286948b045200eebc085930f1900ce2b184f3034602a400594230b721e2434580270a724104839906b1ff23e7437583cb025600cc7e481df05fa30da019c5630a0e53ec33240278ac613cc0d180a901921d4430286032f0215142d097d70802031ca2c400b834616e40054025800a024c5234019a89e006401280151d6a00cc3d083bb071a009c5b6949119a100ce0308024804f16a401394d10b11009e5ad9491197d0096a278c251826009c5e68c23004a5932013c77900321ce40138093006601b45e640338f4213d403985a502263084b6c8c16804f009c54080331146))))) (q (q (q (ReplayFast.packedGroup 6 0x549c002827d289e418c3bf85cb002e032c0c880b281970a3c0e681dc802f001400b80cf2a8a09e408981cd055607aa046c5670edd018e0b38213015100f606f8196806b01cc767402f806a018c01784f301aa579a01ac02f09e6579c06580d50a6614a421c802f09e6579c1218035013a00f415186972aaa0a1c04640cb89e600bc23495e6811b07f41684063805e090c01e866f131d00f6279902707da03fa01ac5330a52134cba2402f806a038c017830305d208941159027007a410c7c5836b015e0c944bc8840807b00d4071802f061208948138203040e13dc0c58633042e0c0c174803d207a40cc8158705078218641b58325108a210445a82850d1e0c547fd8cf1207500f6071802f060600d41848225204e08ac10384f70316028410b8005009e018c046803d04ca098c1258f571f023ffc802900d085e0ed407a403d8a6a14dc1999027000a165c2c580cb129619ac01e8327085e02640e096152f320d0c38d83391fa9032e00285330a6a14a421b84310eda032c19381c106862a942bc8d6d17da035c7ed875b1f2d0236071802f060600d411290270456081c27b818b0142085c002804f0a6614a4323864d086e10c406585fd03823f6c132871b0dd22abc04640f5a0120dac22b8eca807b00f47c5902d20023d8c82b80af049a084201ec00501ea00f47c440f586d603d400f83b51ff630f207acd5b1d4e3fec18c82631ead00f68158f611ffe411c09383b512a500d6017838b0a6a14a407180350a6610c421b803d01fe409c031821f04d60e6c4c7403d805e018c2998529006a10dc2188947028a03d4a2d4035805e0e2c071830300c614d429b95210cfe09b4b699027052640ac7fd82e4805f038c03185330a6a14dc294898d0c5e0c1401a803d086e4c0c0178159059a0bbc813902d205609b4340802512760dac1998b9f045e2e420acc02f0a5214cc01e8433086e018c07f835f204d00be0718217000a263429b803d260600d418282e902b20b34813902d1f7e40ac7ae893b06d62e4459e801f067e0a5c0174159844a038c4c68537007a4c0c01a8305204e40b47df902b1f0a24ec1b581df160d00f601a80e3131a0c14174902d1f7e40cc815803d063a085c112822b204e3e141b581df02b10c76071898d060a00d4815862f00c614cc29a85370a520bcc12b826b08620ccc7fd82df0ca6263c81382e586d6380a0acc005189a2fac1ab833f02b20a5e14287d8806b0e7481382e5006902361da82651ab500d6071898d060a0e74813831d006a018c27985350a6e3e247c58f7701fe0dac1da8025042e3b3c6268d5b02d20a5c1328b9106663e44046842c873b0c744c6862f00c614cc29a8529131e08949ad82f3086209ac1cdc2df0ca50c7603185330a5210dc219831d06bf1bfcb69431d8b32166c071898d060a409c29b9303006a165c2c58293042e0c747c48f8b1eee0d7c1b58263035e2cf218ed02705cb0a4c11542cd80c641b214bc0351f1609941258f911c9a3e02065c59b0b2e13e4044813f019600a20c3cc2105723052071c4f309f25fb427b84f905ca01ae03580b680c7035418e84cf09a2134c20285330a52038c3158187086e0bcc07f809d204e1a5c1438062830f18ac07f9027131e1a5c33782cc81c711b418e406383fa3f4c27984f9008a018c0c38fdb1f6e185414b822b1fa6114c7bd8225204e077c0714297852e0b4218ec5970a66162c2948473086610c412b822a85e301cc5d4801f16210b9e4308b7285a33dec14f8fce852f0a5c151902705263f3a14bc2970516409a150c29f046902c625784bb150d00ae1cd802a804b001401280b1016507a61cd9124831f4874914875b244d01fe17880b6804b0014012945102860efa012c025000a0e7c48c8dd50c560b2c14a807e811f1f4458c407f800a0b5c0ae807f28a23b6c02580f9017e0b6490c82d107760efca1882a105ba1234047944f2a4e4c6c297863c811f0574a188073000a0b9c04780190759023e0f3815d28620c74306871103d101fe00294511db6012c07c80bf05b241b490c82d7031e023ca66872b00fe0efc173807305ba079c34082a1091a0c741e592bd073a13fc959439f8516167c002439da32e0a4c8c7439b853e0a4c88a41dd83ba11c21a3c415068e4a6a1cac3ff013d0a5e14b8fca871718ac027821a810f021c00241f3877e07cc356800528a20e2613e80b2810f021cb63911e810f021c002430b90c230aa14dc30b0b3d0a2614d91fa847f167c14480b2816f08fc05b43878d5a514211fc23f181d056eaf894970c921b540ad43858b4e4db20ebc37703ad0c7e08c831e87075bfc0f54337869e0cda176c4950aa100be176802e86fb23f40544287850e00121bbc8bf0151018e138806286eb18ec0f341eb816607aa1b7cdeb26dd0c9e3c88513064e26d21b1d0db0f3a41fa193c835175909fe5b18b1e82530c0c13f4027804e448c8b2811f24e1046e2c697e2822f045c86d83270235048e1ac8357162d046e091908a822f046c0944105822e04121b0c725288d0b56247848d0a5a59d2169d31d03110a16409882705a60b5400485ef05090c9e1938a2f21b50cde00f833718910d7e7a48f4b0b410d5681b90390b410c9e5178796807700ec193837b06e630aa1a8c01f069e0d3458b411785d20d4408b42998532053a052c4050149) (ReplayFast.packedGroup 6 0x213c42895271126234435d875f0de6196c24983098b6e0642183c33b06120c1c25d830a868f0d1c94f43a185f2007c5ec40df9d02189ca1a80df2a81089e022897d140a17d405a822685c30dac170439f98ea007c185411f8a360e7c08f812b22dd0e7e271917c8603320400f830085571e7c1604005800a0aaa136c00504d907ce00281f2873b0014bec41dd800a077207fc00501fd0e6e002840281c700140714327800a0c9a082c0050209048600281208677001419d4321800a0c8202ec00500b90e1e002887a8687001440e4341800a122a19fc00507610cf60028bf0858700141614339800a106219bc0050f9d0cd60029400816b001405a41fb800a07ea199c00513bd0c7600289da863700144ee41f9800a07e20fac00503e90c660028944862f001477e430b800a3c0a184c0051e010c1e0028ae4860b00147834301800a3c3217fc005174d0be60028d0685df001475842e7800a3c3a172c00517090b8e0028bae85c300145c842d5800a290a168c00507510b060028e288553001471742a7800a2d72150c0051a1509de0028ce68413001468440fb800a3302015c0051c69008e00284fd0b6a001401186f90992177429684890b3a14a410482d50bb6171c07d827702720aac01580a084ef171c26480230bba14a437c852d0912167407d86ad0142514405942098bca178c29686088047001427e80228267082410381a4812712b40994023800a132435680232a7a4c74b9481910126176c15541a59fbe046e13b800a8047046c011862b077a07b2011c4c90046081c02287010d221b44098820701420a0c3c085b5034a1e32011c02303d504de11081908237132415081370286179408d85e285430e1c05042518542231a122c0051c550816279802f266906260b989ca82af02640c8414d8a92557a016d1d7005a46cc17b80b6805b00b417c80b6805b00140549187031223243e4804f2d0200a40ab8161239e0814175886106160b9c74389fb19ae15542d4814d2922193c0ca802d062e0d9402c80ad0a0108f61288263245d08e621a8190844347948f0840f23b9080e04e819081b71a7c18080da83fb1df40e341f7aa0606420f8d68b239907a63e5800a83b3058c9df4081800a02020e3c0051c6506be00288711c29061e0028186833f001439f40a786ee029a0c8d7c7032100ee395803a832300147134171842e09ea0b3c00503f904ce0b48166801700140054113800a3dfa080c0051c0903ce0d1819f05c503960028714819700143cc80cb03f611ec072800503ce1e64989800a81cb0e640f380e501e60ed42bb86ed0dd235c47f140f3800a0eac93c40e5800a079c07283a924f1039604b83b50aee195413c92a504664d1a065c8290f3101ce0028c14804b081c10582cc803305743c640178a860c04b01400580323b6c00b8005221a009400b806d85160b3200bc113003205c40258017000a171c079821f077e07c415182450322514405f80bb026616cc97786ad2d8601cc17f83eb03b211b403681010a52039409d81e90196207c90f81af044105c61c48004802f005c00c413b8f121682099c23d0551040610386df14060ff40994033838618dc0de8650803300141de801905060a6c00781ba8033009400286b30d4a080c13e80b308da119c00280b300320ef4103812902260efc1448293207e040409d803303cd04ee08980050c9a09e40a182a702760b0436f41018c02059432286410912079c339837b0635006681382cd0226087c10383bb077e006409d812902021d441d641298b76057409987230f190406166902707760efc00c813b075a0b3408983bf000a08cc0fb82e1034601cc19980b3025208e423781008277044c10f82070b76172c3bf878d0d4a1c8c09d81310f364eac326864b04f2071c0fb4019859a044c1dd83bf043e001410385bb00321dfc3c686a50e4604ec098879b275619341688278803348641d6801902e22d9a168c143016505c6a1b82cd02260efc10e8005040e04cc1198751016603a40a181712fbe1292166c59f01a90b062248a448557195c1604123803e048a14bc28905230a3420890b905264312147c289051a103c943829324d10a3693f829324c50a26941829324cd0a1e72584991c8509fe2ee81470bc1073627b81cd04161a5c098426d8b7229c429580b5060e0a42132c6ad0142012c07c80bb0406375405a94511232081c354802f0cfe367c04d84dd2d9221bc14683f902b9093690482930511090e8659275024e44e20cdc5632cba066a11fc4b30d9d061e0c38be4846320ec1108127021d08be01b8340842745fc7f483b6807700ec079c213000a08bc079823e845f00141cf910c84271acc01241b58d4a08c439581b48127024c86892a908264aba049c093219e105495540938822024a0f4c1e9052645b48b384ff229507a68b0916309fe4522015c02b03d10846022828284071ab4012417f82fe0cd20f9c877095e04820eec33718ca0cf461f416d84da05b200ac0150f19074638882a482cf035c2d788150d3e0f3c22e41598ace0744053871d031503fe1c687870f9d03d60038f4c81c72da45d384991749037e348813a819f50dc0c5408d8e8e0232043c13b0f35005e00280170a5e1d243a6802500da09f404382070265005e0f98016819709fc53b401780c6009497788b30c36)) (q (ReplayFast.packedGroup 6 0x81c3c1878102ca5e9a016d5e7266e009c980820702fe508c02986312d92034c4c3802501ce5a5c05f819b279a1e0c3c0839d000a059481182792e720cf48a74027808e009c01686312bce4cdcb649423013a034a016c0272daa011c012802f0c5a554c9a88099013a10a400580a1263a00ec0169224805f009cb6a8025045a083c050894d28ce14342b18099013a10a40e0800b00824c940fe803b031e00b6950825f2575009e4a69467005a1cd405a8425008e009410796c9004e5b541bb96ef005e0614824832b03d100be39a8134805b519c2148047004a083cb64894d004e00bc3d98729005a026c082921d233e0bf405b402f8abe59e403f4027808e009431882052bce4cdc9a2855f045a00bc013802d805a07d4992402d82ce00b2020c72903ad00d61c097fe804f067c1158207016a085c1ca96f7064e009a017c025044a08ac050822d266e579c2af80470c625b249a282072daa026c044872707065ffc1748303119a075c0f3800b089e07f432e802f006a44dc92c9273251a0ae41b59339114100d60fe835d0246038a017c1fd24ca4a7c949835d02460b82012c3890516012c020805d033e00d403680250d5a0b34236846f08ce095c1088919075600bc07880bb036a04ec0fe81e7056a08d2017c257005e409c0c882930b3616648199035081e0d52025c3bd00ba012c1518388809702cc48c804b0506081c02e821f28a211b423786a502520a5c300819100de10d2036d45100bb0e240368659032201740a1814705160a5a036c0bd017219ac3378667123201b412c40b9817a187c05c8025018604a46ea40c380da02e605e861f01d2030c05c80b51baa3e62074c02f039902e605c80e8818702f430f80c302b903a601a82ce817b01741c48147028602f432c846f009a18a443784ef0a720fe416b803502ba0b3a05ec05d0712050c0a380b1052610d40c880bd01d203dc208828b24c903de145926081d3050c149812e817b050c1498147086a064405e840f082a0a2c85940bd8286051c145902e816310d40c880b1017a0dd485f40bd881e105485e40b1886a064494090c1082249f2037c62502ca086a02ec0b100de03a40dd806f016211bc02e8145059a246412b809b051e0642037c0b100ba0514020806f0b3e18ac48c809b04ae4d5409b405d816203dc05e805c81ef009416b40b980960ef202ec0b100ba19640c880b908da0a5a05cc0b9016203e402580f68173167c05880e9021e0b2c0a980bb017202fc01a89191baa18ac05a86b905be0574349852b04fe0eca087c1530162017432c810f03210176058805d08de0fb4026862905ae03e403780bf0176054c26e826c80bb02c405e8133016201743c187810b3e081c0b2891880bb04cc30f80b1006a03dc10389191baa01743378128826700d40588133086a11b426e82cb0516062402e80f683131dfc0ae862b04990176017805c829b088c0fe40bd817a06ea08fd2bb08264ad2058c27d28ad01760258dd5016a0b3a01dc19f060e08fc00f805d01620e7a01ac5b90b760ef401a85b50b1a1e2c01d819f28a204840c8819f2bce124c05996d3023e1c04a5982570cfe0e2c1188344823f02cc12a811e824312dc256805c80770ef43c585bb006a00ec05996d3044607f4090825704a104860598493053100ee1de862b0b7216ecaf380350b6a1634025906d05b200ec132819109260a4412b828e8077124c0f38295091a010a01ac035019a443401a803b019a16ec090835f0165048601a829f0f1603342dd80b32da6088c040c23503f900ee01a829f250500d62dd814d28a200d409081f1028e05142dd803b20da0ef201dc78b0b7616e4b079451051a167c14d82c3010207f40c482dd0076475c9b3909a83e30a2c1444121829a04842dc85bb09e104860a685bb28a200d42da85b9077a012c83680f90512113c3c58919028e27a40fe8081054221640908faf05f105362dd9143016644343c5835f2da6088c46381fc806b16ec01a819f28a20ac48974035806a07c42dc85bb077a579c836826503220a240a386cd021f1bfc1e040358b46007c0f882b30b7600d40878163029a0f3415681912c063062159c5b50e190ab66cf84dd00160ab4894410f8b6a16e401a8163021e16e460e410f803e0b9c91e8858806b043c01a837283e3079c15981f086e716e4215837318a100d62dc801f06f600d2087c78b0b7216ec88695e7021d00eea0285bb2bce00ec17881f907210726038814a82f7193c07e81d50b52058c0bd8195294e01c40e4819e8793130c0c843c783de067a07fc0ff00090f1688490e3135243fa111c0a1077a088c6ea960d1231093600282d104990abe25688e910da1f4c15780a0878715b40c843c1995a426a1dfd1cd23c21bb48f243bb84f606a60d4800a84ef1914320848e84eb2f4400f827683d309d40f441f383ce02040f943b38a6600bc80e43b1a11e45ec209918086eb49ec2099280848b306c00f8244867f0dd400f833e84db0b2c0ae826c850f10dc0c8404380860a1a1d7d2ef03210eae05a828280eb01d43c6403b8076029a1c7d76503210ca613183288297052c1c7819e864f06dc0c28326849318e412491028753246407b43a789ba064210ec029043a265a14ed1e3053a073a1d2d43d2ab50e8e1fb8190867715940c8430b9d021c4498883b70e6e) (q (ReplayFast.packedGroup 6 0x229c43488a50fd6011415380fb00aa02842ca8aab0a92058c05781010146285c1e140af8b52175445287eb155605bc05b8549003e47448fb81fd1bba00aa051d3bf02864e9a050c0d101b216a42ea88a911a2229497e88a3105a2bdc0ea85bf003e0c7405081df003a050c02a859509da152447385032c060f541e68455078603b442582450e06160408380a3015e1bbcaef865507de0a1a057c68d0d8a1b0c36c40a386d21dec0f2890303325e74a914055a8460e6a022c1ab03f201140729403114a1fac0d581f9003e009405980fb29220e340518595000a0e6c19b874f268601543bf831102f64d8c16040a383aa500c45287eb02d24cac06685a90c9e065407e81c8813f03140824067835e0de41b88072807f11a41f4403b804a00fc8f0801d239a00ec00581e701d202bc04f806700af026c0aa403b807e00ec00e83bf0102002a01fc03b2ae6478401f81e7096a039201fc025042a00ecab991e102420074012800b03da19f402b82208077028c01d81e723c2009400e91cd001607b407480dd23660854033805723ba187401f97e12691015e1f480eb00ad03768e691e104e2086484d812d082205548ee80ef07d1028e01d818b014502be10a81e6814700ec0f391e1003a4734005802503da019c04f815500ae088404d409fa3c2473403381e7004a07b400e800b045603ac04f809b0775027e1f4822080cf04b4092812b2136040c8a8403b8082478416486e5007607f202bc155013602441f440458016007644d801d00ae007432382412696052c02282411231015e323824111390116120801d0c8e2274bc8401d84823c5c051801d239247141349095008a027c03389190c565bfc87c82f305d2089441091bd015e011418a8057137217b48e195eb23060a143e180dc80af471442a835303f900762e082411e2e028c8e9801d013e246487d829f044a46fc057806723a6015c8ea86e90502204c40d97e10589028e05185ab23a6093c8db40a3a39213048e2409f9e2e09040338045013e028c1e1813303360adc15d822b03ce0c3409a80730582035c7bd419b9e2e01141208067013e028c1e18fcf026b20840d1813482670bcc11d813283230e8c07680f680db01b4184411781f2009c0824047808e045a0c7d3ad028641720b6c33b02d9062e35681e683130e8c076848e830b15bc9df417f83be44f20bcc213076e145c47d4173874603e20b6c07f0bbd059e02082aa8187020406183a302090596082896b01ed0466038828681470464051415d82321b7204fc119013d056e08c81f482ab05540cf415182a2067a076c0ed033d05661d3819e8137026c0cf415782ae067a077c0ef033d054e26b819e829f13340cf41498996067a0a0c141033d051e0a3819e827304e40cf414589be067a09fc13f033d050e0a4819e812302440cf410d821a067a075c0eb033d04f60a1819e8217042c0cf413b827a067a09bc347047100ee0f9803a826b09ac11340cf804a033a099c3a928ad01560128054825f0094152406f804a01ba094c0250459049e012820e81471014051411f880a0f9208bc40507cd043e2028688820b10e40c840f98862064207bc433032103ce213819081e310a40c840ed898e0642074c67f0321026e04d819081cf19bc0c840e38cf2064206ac66b0321034e33a8190819310bc0c840c587f20642061c56b03210306172801f160902fe17f801f161d02f6177801f188902ee19882e281730c6400f892a816b032416a40b381da0c6a050c333003e258204ec0250401026624f82c6812f00940e2408b823e436a044c01f01f50206340819080ff064426d819e80eb0fc432d87b480df0564a2480a880db13640c8406b812e067a029c0250141010ea50952e8083009406a40358ade056a016c0250315006e012801a802b579c00a9337005a1c9c3188207004a00d200ac02d0c624cdcaf38207004a005440680358cde006a00ac025042e579c99b855f001600b434e80530c625b2410380150dc61fdc050816d0dfa079cb0a804325064a84125923e805b00b4af393370abe014c31896c9040e009c0128041003601ac3c680a10b2600d410b81e703fa002c32e92a306524a1a01ad5e7266e157c102880d04f200d4328406ba66e18c4af38207004a006c2af8041005a009c393873504f208cc326834101424a940f3405d822e012e0a7819e8083009439481cb0ed900be19f81e6805b009c02995e7266e18c4b64802d2ffe1c84a11855f039e03cc035402d805a06f43d995e72846014c31896c901a64cdc2af8205040e009401784270c6e006c3c685930ca100beaf382070c62009401780a1045600b40de817900a64cdc10280270066067c0f3814f034e010c83580250abe0dbc00d4033823207ea017c02d2bce508c02986312d92034c1028207004a171c0178033003500be0128027040e18c499b80532d92579ca1180d30f6600b4053822b045a00bc0f7819f29c6079c15e80b70b8e06f4102869d084605940c2870b0082090c1b182f5025a049c898404183fa0bec17581dd0686035c899402f805a06f4af387b300a618c4b6493370abe081c03a87b3040e009404081cb022900b6af3942300a618c4b6480d3266e157c04582072bce05fc3d9942300a618c4b6480d3266e009c980853d005a00bc0a580c1018900be0b9937b03fa) (ReplayFast.packedGroup 6 0xf0c19d81f880571dfc031802a81f702a401640ef847a42fa000c001045d03a60008186811f000404740e380020c82070c001063d035e00086c081a3000440040cd80024da2064c00102e902be00080e0814700046084093800231ea048c001160102260008c84810b0004612407b80023072039c001179901b6106820b035e01b41b3836524ad01b6106820b077206ba034c00100e5019694282f524dd015606280e7050d014e32f8661029a079a000c001073500ae9d596a6804741740a393ac803f0f1cb794001804a000400f8023075d007e00f802300a6000200fc1e70056008c036800b0576007c02a81fd0cba0194943800b0192289c12e406583ce01b4005801f00560aec01180690192191c032927680d301b400581e7003e01540fe865d294600aa02ac0010056002c15d807b00460cec93b8055018a03543a288eb0c92194a02ac02b00160aec03d8055250e533c1348253218a0db49194055800201ec01183c906760324034401f83ce00ac00f805503ce00ac036800b05764a0a036c07b0056008400080230676080c10b826f0776191c071806d010a04c41b0808901ba01a2044c8c10e120b6a042c07b0002008c19d869100d20e8c226406d804601ec101800106760f24034c02b003e03ec16082450a8e218c0f1405589660b02029c5b500d9008e0118069003e014c01197c50001014e0c082a68047007c07d804100aa07f40158001003e014c005807905560f740428023055e0c12042c1e70c7e182a029c01f058200ac02a81fd03aa007c2ca8053102a079c0b1837f054901ee0518069805606ac034845300f602bc00f80fb00f600ac03480d70b5e00040ea8193010a51740b192fb246d021601581ab02b600042d8806900f6024c03b80850112079c0fe81b10fda0444a5340898002007c0119681060902160158001003e0f74b40820880f7000401581ab02b601a403d801f01f63b4c122407b80460f244d781e680d300ac0d5815b0002007c03d808503fa00ac000801f011201a404881e7004603a2048c08503fa00ac04480690356056c000801f0972478412284bf05810216000802b0356056c9d6407b83ee0b02015c001010a0f1c00f82a7019a000404283c700f6007c15380fb03fa00ac48881ae80f7000403d807f20b901ee012804101a2000400f8091058201ec32a865f03ce051498e8701065a165203dc08501a2024400083c7003e0a9c07d819300820b0424a80ef03fa01ec2ac8d4929521654436945d0f6e5182077c07b0ab219846eb88828123002c06883f10082000404283c7003e02cc07d82a70582064c2ac85af087e1254077859501fa02442d8855d042e1cc443383cd20221c94397827302e2191c0d696a6812316c42ae855900e2024420f886d0e621edc1f4975a81fb000400f800b01de165410b80852a22050c98e40ef81a2007c02082c1092a000404283c7054e0fc40b483cf0e1e03bc32a807102e103be00f80fb054e064c2ac87e7036503460008085078e007c06882a681d31ab418b40dd86760e8c0b240d1819a000412281490002007c07d802b20ba07f4b5481ae819b000404283c7003e1dfca1880fb0002182c7408711124a221c57b9453071a0df406f4085800202140a482450002007c06680d111c20a9a068c0cd0002021403f83f101a210fc0a281e7275a07f432d85570926007c06c838705c615a4a11860b09da152c5d5886506720cd40ce946a81b31b1403a40cd8002021403f80d1028a079c0a48493156a182c2ae93a301990346000808502a60aaa042c01f00820b0400085b5010a05b40f384ab23c10336122843f03ce000401793ad00ea07f2057c01f054e165404982c08147007c15340218042004c2f580c6814312cc0b34085828a0b2202ac03d0003007c00080410581000600f82a90002011e257804580a6079a000c01f008a0a9c051801f01f6075415485a90baa22943f58025008e002c45488d125fa011415380b30a92000404280b7042e0c8c2ec83c30406436c02a816303c2529c066817102b203b413981eb0caa039c0f38efb0dde00b4303802e810b05bca41891f294e07f40ab80a08003007c15485a90baa2294012804700164bf402282a700e2000404280b7014315bc2a485a902de247c473850301021c441e681150a7e0a1a042c01f008e002c0008071055216a42ea88a525fa085c2ec808102e10006038801f05521524023800b0b52175445292fd0fd603ec0ea8045054e071c20e80b7004a085c2ec83c300aa058ca5381710002195407487bf03ce208c15f831280ab085c9df81cf03423722023c04700e2007c15485a90baa229497e87eb01f607542df8045054e01542ca8549010a0f0c05081e111ce140c22a88890ee61c0c02981e7003e01542ca88e70b52175445292fd0a92140c30c839b003e01542ca802501f60ba405781fd0e3237743b8802b1092534419240af8a9216a42ea88a911a2228c57b801f01f6197418986ef04c61aec0e9852501fe589a050c01f0b5217544518af701f6058c9df81012bba06ba042c5a90baa229443a9603079e077c22f4047808e00cc00e4047810a436c00f82a9008a0a9c02a859523c2114c0ab8113008e580c1e7817e810b007c15485a9008a0a9c05081e702b2053c1228085079e028e02a85948143007c15485a90baa)))) (q (q (ReplayFast.packedGroup 6 0x59c003803382aa47840a78031826a0cec2f24027876a4a8200cc13b02822fd40779270802706a40b340118786080c082803f050d003e1e18164801b4eb40fe400987460f2407c4007801a01a2000c0250032185c009825b00020ed417b80d08003009400c86170026096c0038001045244ea000c0ad0001001e0038009028604fc8a84007801200fc32a801107620094114801302ba006412d8009007e0044013861701da04440079075211200dc00080070491003e30b8497006220143df800f00fa016c87240278caa42348bc908121da03d406b40118026006412d815d02261954013814123cd0026009801904b6185c0ae802504520044019804b0072118c01b88050f7e00240078aad21b1002600886550116004c00c815d004a08a4025803908c6200c3ed861704b600040048037002218a4099811f00a213ec55691a305fa032201cc02504520044556914080670044019917c8033044c0088019244900ce09d91e0803300640a181132365008681180688033004c0ae80250452044c32a801900a6008401f8349004e00cc08884752152104c493910522ae03340568059021100ce32a81a4804f121408d40218026057401282290226004401040198026057401282290226004400c802180962ab491140198026057401282290226195401f80ed0032008408890ab004e421c8519079213a00e43d580cc804f1954493802721c6454c0419156804f25243dc87bb11761f1406683c48043057491090a722b2442c01c8267129257240664019822605040d284852361004e0899211004a08a400980112252006483e814321f10066012801304520044894803f224e104c1308f4d00b2439c0a090f88027004c05596fc8027009430b800104be49da008c14d0022004c013927e802700941148113029a052c24980a100962ab4895920f2186035c003870680230094114814d02261854207912f242200dc050845707ae4ccc057400f8cf60002006c1b1006600640368569061e085c010800d1d021a2c04b87230e6604a40af81150082080a006c30f0032085c0369423006600f4006815b001e09ec139864700f20204093812c801f01b400c8203061e003c38882a503820b44811400f80da00cc01e81fd2846059c0ba807a801b0064036803303620044009800f001a15a404a817d03460872040c3c901b901e6017816901c216f48b540198032041c00540198066002c036803d20ba02dc01f834b007a02a42da8569011a006403c90cc803302040a380d301aa0062040c081050d023601e80a9275a15a42e381bf014e416c44c871d005901b6036809080df065c05b406d80da00cc01e803300da159c0378655015202349ef87670f06049c0db408d80da00cc054806f0caa159c38e8d650059020619780c50e561c7407d406d806601bc32a81fd018601dc0b3815b06b6156c036833b014206bc42f80050332213404083ef0a46045c8bf803f02310206180882d005e548a03bc33b079203ca037c1af00660c3c0ad806f00ee002c04081fd2f9602441ad855b00da00141db884f112636d43af816303a101b62da81ad071a01b406f408180c602d40cb97ca80ef041c019803d2f9501be019813100de002c03b834b01c501de037800b07261de40ad83b7109a213c9e493f50f26149428b81b9012101be09883930ef200cc0ad806f076e21349e494d30122056c1db884d27921e4c292884f27ea143c0a9803302f20fec040808d017a0f2403b406f80de0d34071c03d016d01be05c819700de038a098c15b03fa217c0484033806604c20d8d793016d04c60ad91cc81e70e8c08b404581e60112015c02b008901d603a8044823b04740224041808a0104098404380860112010c0410041036606c8044823f010408f402f805e011208bc041022d04b60968044821f043c022416580820592013c041004d037602080dc835b0c2c022410382060112065c0cb008903a60748044811f023c02241a9870a0112030c0610089069e23080448307060c022412b825601120d0c7e30089026604c8044824b0494022419f912e01120cec3e100890486090804483371b240224199890201120cac45b0089064e02090e0831b15cc022418b893a01120c3c88b00890606a76804482ff5ee4022417b8eca01120bad52f008905c6a528044822b04540224113808a0104089416fa80e0112088c111008905a6b7c804482bb1ba4022415b857a01120acc2b90089054e3628044829f12ac022414d8dda01120a5c6e70089030e32d804480ef01c403b80c2828f1c7406a802c8143028402241458aa601c40ab806b046e12a400588a706b2198443494151b6d04d60ab80568267010424840f9867603e2083c10703f903ce37280f280571b94015411d8dca0472098c6e502b900be372802e825b1b94b53410f8dca043a065c6e5019503a637280e882571b9437e41258dca0e5a090c6e526990456372818c82271b94b6941118dca4c22083c2b7295d015e08081f900ae002a081c0e50946091207bc3c302ae03da079ca27021e1914078c33b01ed019e03380b6807f00fc08180f301e200540d44103807e03c400a80f304f50136b6d80e4807f00fc0818015009a07aa081d6fd001e00fe314803e813f039c04f401580820052080c1f9003903fe20d8515084100ee0fc803a81fb) (ReplayFast.packedGroup 5 0xe40c682f1119e157439a8009016d01ae0a4800080d3059c0a2806880cb0e940344061819601a200bc01702cd017e06d816680bb0bb40b3405b80c201a202cc1a702cd015e03484a102cd01460b3819f00d1013e02f8068809706740b34047832a059a022d43900d1010e0c3816680830604034403d82fe01a201dd5df02cd00e60ba8166806f150c0b34033a87601a2018c16f02cd00b6b01816680570f3c0b34029887e059a013c5a702cd008e1ab8068803b0d64034401b86b601a200cc15900d100560a781668023011c0b3400f873201a2004c16700d2053c1a7817a800301cc03480070002002418780eb001e00b400885b5067601dc0b6813d0272020413b812480230024007802d0746002c000800702020f0c07b801d022e188c09c81210311003e0b380690012002c0ac800700020c3c075905d020200ac2b783a302ae03dc08b81650c46035400a400982ce003c0a780090002001c01181fd23c20f1c008808500d207f406183990e725494048401182ce010c98e807a801f002419d868a8013000400380090746026c01280eb00760f0c07b800f0022027c3118015a84602a400d4001800200260b38069029e009c9414001802a001c00480010052049c06383a3026a015c00c80fd0022039c07b801b03264efc46c401582ce001c00480010052002c0748031074604d400c80fd020a1ff400a804701c900c60b3802b829e4a0a014c16702a2012c0fc813500d6053c7e8800a800316d4000838e802b482c85f8247245d00060b3814f23c2001c1e38009024e07ac000806920ba07f4048835b002a00ac32b8085081a068200ac167029e4aea004c01502ce001c0048032803300c40aa400982ce01a40148007061e006453f905d078e07f4004814f018600b40ff8217016e0d440c382f1157e0224015929e805b002c087802c80130e8c07880090276026c09581888033001c0fc8019074603da00cc167029e07e40148007003200b4005806b008a436a016c16700d2053c0ac8053250100660fc80070c4a006409d806b04ee047200cc167029e07e4003805d005a002c08780e9030a0062016c069061e085c0d8402982ce01a406380070b92013c18780370072053c01e81f9038206f40e190db00ba042c086802909f205840bb804103fe01146f5812d090600b2022c06901620ed409b4041816e002c2f6829d01d2014c032403d80d200e401b830f000e41741e381fd018600f4169821700160114074812324e500f60b3806920ba07f4061814f007a09c494083b5253d00f602785ed014a4044b604039806e001c07e819102e604ec09a809b0c4a06240c78120806f)) (q (ReplayFast.packedGroup 4 0x3a401180e500220192001c1ab000301cc0048001012203940818007004e00140fe8069009e018412280b30146000c03d8047078600349df816320ca27441e680b700aa033a006c00b008206ba002c103001a004c4518085000a00bc6b7400d8026228c416802728f257c41c686bb035e09140ed8903007500060048091000200fc006801903fa5b8c072807b0002001c076802d006e058c388801d001604bc00b80b6803b001c00080ed005a058c015818b114e21a4249805300b603fc03881850145006603080e4801b001c00080ed001a14bc2b7856303fa006400580e50316229445392fd10d201ec02c80370086070c388812f016d00663bf80010926001c0768019003a007c01e86bb0f460e3402280e4803f0004249800701da23549f1804c801b00340fe8ddd015200d2006c007000203b4072802700d20034001807b03b200b2006c007009e028a004c007001215a403580288013007c00480070072052401483c7001a091404c80848053007c00a80090176023c05f8029009600c403a80c110fa07f4a248eb525fa02dc02f82f08073005400480070b6a00042ef905d078e07f405d80bf0052036200fc0070b6a05b41e380908013001c004833b00fe1a2a004c0070b6a007c05c81290efe049c04386bb00c607f47408711002a) (q (ReplayFast.packedGroup 3 0xc003807e800b000419d80028003002400080050016030c39c803311c6224c0cd83a1001e53c2005c0090002000c00281fd20ba00fcb71800b10b20e8402e816b00a202dca24827480170024000800303fa417401f96e3000a1e3c007800b0126015c01580b7255a51241d6400b800200140c181ae800b000c000800503fa4174031803f016a0e1cb71808900ae01ba002c0c3002a00140424009800e01ac00140058002000c00d8e810e2205c405986bb012d000e001800503f20b4401040058002000c00281fd003607e48eb400580060094af8885728f20e34033872b000a0a9404e96c30dc20122002c0010016) (ReplayFast.packedGroup 0 0x10006001434540018002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31457 : (runProg 6 (evenMask 217) (s31457,get4 s31457 0) p31457).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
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
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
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
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6273 := (m.poolC false [15, 51] [40] 0 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h30 h64 h78 h79 h87 h88 h92 h93 h118 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s31457 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3491,(R Z6362 u92 92),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4446,Z7418,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u107 Z1830 107),(R (R Z5091 u78 78) u93 93),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2512 113),(R (R Z5520 u23 23) u87 87),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z166,Z3684,Z6724,Z166⟩,⟨(R Z1064 u23 23),(R (R (R Z4754 u23 23) u78 78) u87 87),(R Z7673 u88 88),(R Z1064 u23 23)⟩,⟨Z2021,(R Z5177 u78 78),Z2021,Z2021⟩,⟨Z2674,Z5608,Z2674,Z2674⟩⟩,⟨⟨Z305,Z3883,Z6933,Z305⟩,⟨(R u30 Z1326 30),(R (R (R Z4907 u23 23) u78 78) u87 87),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨Z2176,(R (R Z5267 u79 79) u93 93),Z2176,Z2176⟩,⟨(R (R Z2891 u88 88) u128 128),Z5763,(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨Z501,(R Z4186 u78 78),(R (R Z7166 u64 64) u128 128),Z501⟩,⟨(R u30 Z1533 30),Z4990,(R u30 Z1533 30),(R u30 Z1533 30)⟩,⟨(R u45 Z2309 45),Z5411,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u126 (R u109 Z3137 109) 126),Z6046,(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3548,Z6432,(R u65 Z29 65)⟩,⟨Z926,(R Z4532 u93 93),Z7471,Z926⟩,⟨Z1863,(R (R (R Z5111 u23 23) u78 78) u87 87),Z1863,Z1863⟩,⟨(R u113 Z2550 113),(R (R (R Z5538 u23 23) u87 87) u93 93),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z189,Z3756,(R Z6781 u88 88),Z189⟩,⟨(R u30 Z1112 30),(R Z4781 u79 79),(R (R (R Z7758 u64 64) u92 92) u128 128),(R u30 Z1112 30)⟩,⟨Z2056,(R Z5207 u79 79),Z2056,Z2056⟩,⟨(R u126 (R u118 Z2762 118) 126),Z5646,(R u126 (R u118 Z2762 118) 126),(R u126 (R u118 Z2762 118) 126)⟩⟩,⟨⟨Z359,Z4012,(R Z6971 u88 88),Z359⟩,⟨Z1384,(R Z4924 u79 79),Z1384,Z1384⟩,⟨(R u43 Z2222 43),(R Z5295 u79 79),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u126 Z2978 126),Z5796,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4230 u79 79),(R (R Z7277 u64 64) u128 128),(R u107 Z547 107)⟩,⟨Z1591,(R Z5011 u93 93),Z1591,Z1591⟩,⟨(R u109 Z2328 109),Z5438,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3262 u128 128),(R Z6106 u16 16),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3598,(R (R (R Z6492 u64 64) u88 88) u128 128),(R u65 Z62 65)⟩,⟨Z989,Z4585,(R (R Z7560 u64 64) u128 128),Z989⟩,⟨(R u45 Z1898 45),(R Z5129 u78 78),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2602 113),(R (R Z5560 u23 23) u87 87),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3799,(R Z6824 u88 88),(R u65 Z231 65)⟩,⟨(R Z1223 u23 23),Z4812,(R (R Z7847 u64 64) u128 128),(R Z1223 u23 23)⟩,⟨Z2079,(R (R (R Z5225 u23 23) u79 79) u87 87),Z2079,Z2079⟩,⟨Z2792,Z5697,Z2792,Z2792⟩⟩,⟨⟨Z388,(R Z4079 u93 93),Z7024,Z388⟩,⟨Z1419,Z4946,Z1419,Z1419⟩,⟨(R u107 Z2239 107),(R (R Z5331 u23 23) u87 87),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u107 Z3028 107),Z5854,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z602,Z4348,(R (R (R Z7331 u16 16) u64 64) u128 128),Z602⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5047,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5473,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3359,(R Z6194 u92 92),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3639,Z6620,(R u1 Z104 1)⟩,⟨Z1005,Z4656,Z7613,Z1005⟩,⟨(R Z1967 u54 54),(R Z5152 u78 78),(R Z1967 u54 54),(R Z1967 u54 54)⟩,⟨Z2648,(R (R Z5581 u23 23) u87 87),Z2648,Z2648⟩⟩,⟨⟨Z271,Z3854,(R Z6885 u16 16),Z271⟩,⟨(R Z1302 u93 93),(R Z4854 u93 93),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨Z2096,(R Z5244 u79 79),Z2096,Z2096⟩,⟨(R Z2838 u87 87),(R Z5734 u93 93),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4135 u23 23) u78 78) u87 87),Z7100,(R u65 Z440 65)⟩,⟨Z1436,(R (R Z4971 u23 23) u87 87),Z1436,Z1436⟩,⟨(R u107 Z2271 107),Z5373,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R Z3075 u64 64),Z5986,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4384 u23 23) u87 87),(R (R (R Z7387 u16 16) u64 64) u128 128),(R Z693 u16 16)⟩,⟨Z1770,(R (R Z5070 u78 78) u79 79),Z1770,Z1770⟩,⟨(R Z2484 u128 128),Z5499,(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3434,(R (R (R Z6289 u16 16) u64 64) u128 128),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3498,Z6378,(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4467,(R Z7426 u88 88),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1841,(R Z5098 u78 78),Z1841,Z1841⟩,⟨(R u113 Z2516 113),(R (R Z5524 u23 23) u87 87),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z174,Z3708,Z6734,Z174⟩,⟨(R Z1091 u87 87),(R Z4763 u78 78),(R (R (R Z7686 u64 64) u88 88) u128 128),(R Z1091 u87 87)⟩,⟨Z2043,(R Z5186 u78 78),Z2043,Z2043⟩,⟨Z2679,Z5613,Z2679,Z2679⟩⟩,⟨⟨(R Z323 u23 23),Z3976,Z6941,(R Z323 u23 23)⟩,⟨Z1353,(R Z4911 u78 78),Z1353,Z1353⟩,⟨Z2202,(R Z5271 u79 79),Z2202,Z2202⟩,⟨(R u113 Z2928 113),Z5769,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4194 u79 79),(R Z7192 u92 92),(R Z508 u78 78)⟩,⟨(R (R u30 Z1544 30) u62 62),Z4996,(R (R u30 Z1544 30) u62 62),(R (R u30 Z1544 30) u62 62)⟩,⟨(R u109 Z2313 109),(R (R Z5421 u23 23) u87 87),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u126 (R u118 Z3189 118) 126),Z6058,(R u126 (R u118 Z3189 118) 126),(R u126 (R u118 Z3189 118) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3555,(R (R Z6448 u64 64) u128 128),(R u65 Z34 65)⟩,⟨Z934,Z4560,(R (R Z7488 u64 64) u128 128),Z934⟩,⟨Z1876,(R (R Z5116 u78 78) u93 93),Z1876,Z1876⟩,⟨(R u118 (R u113 Z2554 113) 118),(R (R Z5543 u23 23) u87 87),(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩⟩,⟨⟨Z193,Z3761,(R (R Z6792 u64 64) u128 128),Z193⟩,⟨(R u118 Z1140 118),Z4792,Z7797,(R u118 Z1140 118)⟩,⟨Z2060,(R (R Z5211 u79 79) u93 93),Z2060,Z2060⟩,⟨(R u126 (R u118 Z2771 118) 126),(R Z5658 u93 93),(R u126 (R u118 Z2771 118) 126),(R u126 (R u118 Z2771 118) 126)⟩⟩,⟨⟨Z366,Z4048,(R Z6976 u88 88),Z366⟩,⟨Z1399,(R Z4929 u79 79),Z1399,Z1399⟩,⟨(R u107 Z2226 107),(R Z5302 u79 79),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 Z2984 126),Z5807,(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R Z559 u79 79),(R Z4240 u79 79),(R (R Z7291 u64 64) u128 128),(R Z559 u79 79)⟩,⟨(R (R (R Z1622 u79 79) u87 87) u93 93),Z5015,(R (R (R Z1622 u79 79) u87 87) u93 93),(R (R (R Z1622 u79 79) u87 87) u93 93)⟩,⟨(R u45 Z2333 45),Z5446,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3321,(R Z6132 u92 92),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3604,Z6524,(R u65 Z66 65)⟩,⟨Z993,Z4592,(R Z7570 u88 88),Z993⟩,⟨(R u109 Z1918 109),(R Z5135 u78 78),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2612 113),(R (R Z5566 u23 23) u87 87),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3823,(R Z6843 u92 92),(R u65 Z239 65)⟩,⟨Z1227,(R (R Z4816 u23 23) u87 87),Z1227,Z1227⟩,⟨Z2083,(R (R (R Z5229 u23 23) u79 79) u87 87),Z2083,Z2083⟩,⟨(R Z2811 u23 23),(R Z5708 u93 93),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨Z397,Z4088,Z7040,Z397⟩,⟨Z1423,Z4953,Z1423,Z1423⟩,⟨(R u43 Z2243 43),(R (R Z5336 u23 23) u87 87),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u107 Z3037 107),Z5954,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z612 u92 92),Z4366,(R (R Z7338 u16 16) u88 88),(R Z612 u92 92)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5057 u78 78) u79 79),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5478,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3378,(R (R Z6232 u64 64) u128 128),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3654,Z6664,(R u65 Z118 65)⟩,⟨Z1009,Z4692,(R (R Z7626 u64 64) u128 128),Z1009⟩,⟨(R u118 Z1981 118),(R Z5158 u78 78),(R u118 Z1981 118),(R u118 Z1981 118)⟩,⟨Z2661,Z5588,Z2661,Z2661⟩⟩,⟨⟨Z277,Z3861,(R Z6891 u92 92),Z277⟩,⟨Z1307,Z4863,Z1307,Z1307⟩,⟨Z2100,(R Z5252 u79 79),Z2100,Z2100⟩,⟨Z2847,(R Z5742 u93 93),Z2847,Z2847⟩⟩,⟨⟨Z472,(R Z4142 u78 78),(R Z7112 u88 88),Z472⟩,⟨(R u30 Z1470 30),(R (R Z4975 u23 23) u87 87),(R u30 Z1470 30),(R u30 Z1470 30)⟩,⟨(R u107 Z2275 107),Z5377,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R (R Z3100 u92 92) u128 128),Z6010,(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4400 u23 23) u87 87),(R (R (R Z7397 u16 16) u64 64) u128 128),(R Z749 u16 16)⟩,⟨Z1780,(R Z5076 u78 78),Z1780,Z1780⟩,⟨(R u49 Z2491 49),Z5505,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3451,Z6300,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3506,Z6392,(R u65 Z21 65)⟩,⟨Z905,Z4474,(R (R (R Z7433 u64 64) u88 88) u128 128),Z905⟩,⟨Z1850,(R (R (R Z5103 u23 23) u78 78) u87 87),Z1850,Z1850⟩,⟨Z2522,(R (R Z5529 u23 23) u87 87),Z2522,Z2522⟩⟩,⟨⟨Z179,Z3716,Z6761,Z179⟩,⟨Z1096,(R Z4769 u79 79),(R (R Z7711 u64 64) u128 128),Z1096⟩,⟨Z2048,(R (R (R Z5194 u23 23) u79 79) u87 87),Z2048,Z2048⟩,⟨(R u118 (R u113 Z2708 113) 118),Z5624,(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨(R Z348 u79 79),Z3990,Z6960,(R Z348 u79 79)⟩,⟨(R Z1357 u92 92),(R Z4915 u78 78),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2206,(R Z5280 u79 79),Z2206,Z2206⟩,⟨Z2946,Z5775,Z2946,Z2946⟩⟩,⟨⟨(R u43 Z516 43),(R Z4202 u79 79),(R (R Z7226 u64 64) u128 128),(R u43 Z516 43)⟩,⟨Z1575,(R Z5002 u93 93),Z1575,Z1575⟩,⟨(R u109 Z2317 109),(R (R Z5425 u23 23) u87 87),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3232 u64 64),Z6082,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3572,(R Z6464 u88 88),(R u1 Z38 1)⟩,⟨Z970,Z4566,(R Z7507 u88 88),Z970⟩,⟨Z1884,(R Z5120 u78 78),Z1884,Z1884⟩,⟨(R u113 Z2558 113),(R (R Z5547 u23 23) u87 87),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3765,(R Z6806 u88 88),(R u1 Z201 1)⟩,⟨Z1215,Z4801,(R (R Z7816 u64 64) u128 128),Z1215⟩,⟨Z2064,(R Z5216 u79 79),Z2064,Z2064⟩,⟨(R u118 Z2776 118),Z5665,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨(R Z377 u16 16),Z4062,Z6986,(R Z377 u16 16)⟩,⟨(R Z1409 u92 92),(R Z4933 u79 79),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2230 107),(R Z5307 u79 79),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u126 Z2989 126),Z5828,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R Z586 u16 16),Z4296,(R Z7304 u16 16),(R Z586 u16 16)⟩,⟨(R u30 Z1626 30),Z5023,(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R u109 Z2356 109),Z5451,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3327,Z6160,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3617,(R Z6548 u92 92),(R u65 Z70 65)⟩,⟨Z997,Z4608,(R Z7575 u88 88),Z997⟩,⟨Z1939,(R (R Z5142 u78 78) u93 93),Z1939,Z1939⟩,⟨(R u113 Z2617 113),(R (R Z5571 u23 23) u87 87),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z256,Z3829,Z6857,Z256⟩,⟨Z1267,(R (R Z4823 u23 23) u87 87),Z1267,Z1267⟩,⟨Z2087,(R (R (R Z5234 u23 23) u79 79) u87 87),Z2087,Z2087⟩,⟨Z2819,(R Z5712 u93 93),Z2819,Z2819⟩⟩,⟨⟨(R Z403 u88 88),Z4108,(R (R (R Z7067 u16 16) u64 64) u128 128),(R Z403 u88 88)⟩,⟨Z1427,Z4961,Z1427,Z1427⟩,⟨(R u43 Z2247 43),Z5347,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u107 Z3045 107),(R Z5966 u16 16),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z616 u92 92),(R (R Z4376 u23 23) u87 87),(R (R Z7354 u16 16) u92 92),(R Z616 u92 92)⟩,⟨Z1743,(R (R Z5061 u78 78) u79 79),Z1743,Z1743⟩,⟨(R Z2457 u16 16),Z5484,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3397,(R (R Z6248 u16 16) u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z141,Z3670,(R (R Z6688 u64 64) u128 128),Z141⟩,⟨Z1031,Z4720,(R (R Z7646 u88 88) u92 92),Z1031⟩,⟨(R u118 Z1989 118),(R Z5166 u78 78),(R u118 Z1989 118),(R u118 Z1989 118)⟩,⟨Z2665,(R Z5598 u93 93),Z2665,Z2665⟩⟩,⟨⟨(R Z294 u78 78),Z3866,Z6904,(R Z294 u78 78)⟩,⟨(R u30 Z1312 30),Z4871,(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z5258 u79 79) u93 93),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R (R Z2862 u54 54) u64 64),(R Z5749 u93 93),(R (R Z2862 u54 54) u64 64),(R (R Z2862 u54 54) u64 64)⟩⟩,⟨⟨Z480,(R Z4156 u78 78),(R Z7129 u92 92),Z480⟩,⟨(R u30 Z1520 30),(R Z4980 u93 93),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨Z2294,Z5382,Z2294,Z2294⟩,⟨(R (R Z3104 u92 92) u128 128),(R (R Z6026 u64 64) u128 128),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨Z822,(R (R Z4408 u23 23) u87 87),Z7405,Z822⟩,⟨(R u43 Z1789 43),(R Z5080 u78 78),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2503 49),(R (R Z5511 u23 23) u87 87),(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3460,(R Z6312 u92 92),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3524,(R Z6412 u92 92),(R u65 Z25 65)⟩,⟨Z921,Z4492,(R Z7448 u92 92),Z921⟩,⟨Z1859,(R (R (R Z5107 u23 23) u78 78) u87 87),Z1859,Z1859⟩,⟨(R u49 Z2530 49),(R (R (R Z5534 u23 23) u87 87) u93 93),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z185,Z3733,(R Z6774 u16 16),Z185⟩,⟨(R u30 Z1103 30),(R (R Z4773 u79 79) u93 93),(R (R (R Z7747 u64 64) u92 92) u128 128),(R u30 Z1103 30)⟩,⟨Z2052,(R Z5198 u79 79),Z2052,Z2052⟩,⟨(R u113 Z2718 113),Z5640,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z353,Z4000,Z6965,Z353⟩,⟨Z1362,(R Z4920 u78 78),Z1362,Z1362⟩,⟨(R u43 Z2214 43),(R Z5289 u79 79),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2968 u62 62),Z5785,(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4212 u79 79) u93 93),(R (R (R Z7237 u64 64) u88 88) u128 128),(R u43 Z525 43)⟩,⟨Z1582,(R Z5006 u93 93),Z1582,Z1582⟩,⟨(R u109 Z2323 109),(R (R Z5430 u23 23) u87 87),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3237,Z6096,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3582,(R Z6476 u88 88),(R u1 Z42 1)⟩,⟨(R Z984 u87 87),Z4573,(R Z7526 u92 92),(R Z984 u87 87)⟩,⟨Z1888,(R Z5124 u78 78),Z1888,Z1888⟩,⟨(R u49 Z2579 49),(R (R Z5554 u23 23) u87 87),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3773,(R (R Z6817 u64 64) u128 128),(R u65 Z221 65)⟩,⟨Z1219,Z4807,(R (R Z7831 u64 64) u128 128),Z1219⟩,⟨Z2068,(R Z5221 u79 79),Z2068,Z2068⟩,⟨(R u118 Z2783 118),Z5669,(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨Z381,Z4072,(R Z6999 u92 92),Z381⟩,⟨Z1415,Z4939,Z1415,Z1415⟩,⟨(R u107 Z2235 107),(R (R Z5327 u23 23) u87 87),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u43 Z3005 43),Z5842,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R Z590 u16 16),Z4334,(R Z7315 u16 16),(R Z590 u16 16)⟩,⟨(R (R (R Z1672 u88 88) u92 92) u94 94),Z5042,(R (R (R Z1672 u88 88) u92 92) u94 94),(R (R (R Z1672 u88 88) u92 92) u94 94)⟩,⟨(R u126 (R u109 Z2361 109) 126),(R Z5459 u93 93),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,⟨Z3351,Z6174,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3632,(R Z6562 u92 92),(R u1 Z89 1)⟩,⟨Z1001,Z4628,(R Z7592 u92 92),Z1001⟩,⟨Z1961,(R (R Z5147 u78 78) u93 93),Z1961,Z1961⟩,⟨Z2640,(R (R Z5576 u23 23) u87 87),Z2640,Z2640⟩⟩,⟨⟨Z265,Z3843,Z6871,Z265⟩,⟨Z1279,Z4833,Z1279,Z1279⟩,⟨Z2092,(R Z5238 u79 79),Z2092,Z2092⟩,⟨Z2834,(R Z5720 u93 93),Z2834,Z2834⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4124 u78 78) u79 79),Z7079,(R u1 Z414 1)⟩,⟨Z1431,(R (R Z4967 u23 23) u87 87),Z1431,Z1431⟩,⟨(R u43 Z2251 43),Z5360,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3061,Z5976,Z3061,Z3061⟩⟩,⟨⟨(R u45 Z631 45),(R (R (R Z4380 u23 23) u87 87) u93 93),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u45 Z631 45)⟩,⟨Z1755,(R (R Z5066 u78 78) u79 79),Z1755,Z1755⟩,⟨Z2476,Z5489,Z2476,Z2476⟩,⟨Z3412,(R Z6273 u16 16),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z160,Z3675,Z6716,Z160⟩,⟨(R (R Z1040 u88 88) u92 92),Z4738,(R (R (R Z7666 u64 64) u88 88) u128 128),(R (R Z1040 u88 88) u92 92)⟩,⟨Z2015,(R Z5171 u78 78),Z2015,Z2015⟩,⟨Z2670,(R Z5603 u93 93),Z2670,Z2670⟩⟩,⟨⟨(R Z298 u78 78),Z3875,(R (R Z6920 u16 16) u88 88),(R Z298 u78 78)⟩,⟨(R u30 Z1319 30),Z4885,(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5262 u79 79) u93 93),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u118 Z2867 118),Z5757,(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨Z489,(R Z4168 u78 78),Z7155,Z489⟩,⟨(R u30 Z1525 30),Z4984,(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u45 Z2301 45),Z5393,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u45 Z3121 45),Z6036,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R (R Z826 u78 78) u79 79),Z4430,(R Z7413 u92 92),(R (R Z826 u78 78) u79 79)⟩,⟨(R u107 Z1818 107),(R Z5085 u78 78),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2508 113),(R (R Z5515 u23 23) u87 87),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3465,(R (R Z6348 u64 64) u128 128),Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3493,(R Z6364 u92 92),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4448,Z7420,(R u49 (R u1 Z849 1) 49)⟩,⟨Z1833,(R Z5094 u78 78),Z1833,Z1833⟩,⟨(R u113 Z2513 113),(R (R (R Z5521 u23 23) u87 87) u93 93),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z167,Z3686,(R (R Z6730 u64 64) u128 128),Z167⟩,⟨(R Z1065 u23 23),(R Z4756 u78 78),(R (R (R Z7677 u64 64) u88 88) u128 128),(R Z1065 u23 23)⟩,⟨Z2022,(R Z5178 u78 78),Z2022,Z2022⟩,⟨Z2675,Z5609,Z2675,Z2675⟩⟩,⟨⟨Z309,Z3884,(R Z6934 u88 88),Z309⟩,⟨Z1341,(R Z4908 u78 78),Z1341,Z1341⟩,⟨Z2177,(R Z5268 u79 79),Z2177,Z2177⟩,⟨(R u49 Z2898 49),Z5764,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨Z505,(R Z4188 u78 78),(R (R Z7176 u16 16) u88 88),Z505⟩,⟨(R u30 Z1536 30),(R Z4991 u93 93),(R u30 Z1536 30),(R u30 Z1536 30)⟩,⟨(R u45 Z2310 45),(R (R Z5418 u23 23) u87 87),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u126 (R u109 Z3139 109) 126),Z6048,(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3550,Z6440,(R u65 Z30 65)⟩,⟨Z931,(R Z4536 u93 93),Z7476,Z931⟩,⟨Z1866,(R (R (R Z5112 u23 23) u78 78) u87 87),Z1866,Z1866⟩,⟨(R u113 Z2551 113),(R (R (R Z5539 u23 23) u87 87) u93 93),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z190,Z3758,Z6786,Z190⟩,⟨Z1127,(R Z4783 u79 79),(R (R (R Z7762 u64 64) u92 92) u128 128),Z1127⟩,⟨Z2057,(R (R (R Z5208 u23 23) u79 79) u87 87),Z2057,Z2057⟩,⟨(R u118 Z2764 118),Z5649,(R u118 Z2764 118),(R u118 Z2764 118)⟩⟩,⟨⟨Z360,Z4016,(R (R Z6972 u88 88) u92 92),Z360⟩,⟨Z1385,(R Z4925 u79 79),Z1385,Z1385⟩,⟨(R u43 Z2223 43),(R Z5297 u79 79),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u126 Z2979 126),Z5797,(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4232 u79 79),Z7280,(R u107 Z548 107)⟩,⟨Z1605,Z5012,Z1605,Z1605⟩,⟨Z2329,Z5442,Z2329,Z2329⟩,⟨Z3263,(R Z6108 u16 16),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3599,(R Z6494 u92 92),(R u65 Z63 65)⟩,⟨Z990,Z4586,(R (R Z7565 u64 64) u128 128),Z990⟩,⟨(R u45 Z1899 45),(R Z5130 u78 78),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2603 113),(R (R Z5561 u23 23) u87 87),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3800,(R Z6826 u88 88),(R u65 Z232 65)⟩,⟨(R Z1224 u23 23),(R (R Z4813 u23 23) u87 87),(R (R Z7852 u64 64) u128 128),(R Z1224 u23 23)⟩,⟨Z2080,(R (R (R Z5226 u23 23) u79 79) u87 87),Z2080,Z2080⟩,⟨Z2793,Z5699,Z2793,Z2793⟩⟩,⟨⟨Z390,(R Z4080 u93 93),(R (R Z7026 u64 64) u128 128),Z390⟩,⟨Z1420,Z4947,Z1420,Z1420⟩,⟨(R u107 Z2240 107),(R (R Z5332 u23 23) u87 87),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u107 Z3031 107),Z5856,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z604,Z4350,(R (R Z7332 u16 16) u88 88),Z604⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5048,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5474,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3372,Z6208,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3641,(R (R Z6628 u64 64) u128 128),(R u65 Z115 65)⟩,⟨Z1006,Z4676,(R (R Z7617 u64 64) u128 128),Z1006⟩,⟨(R Z1969 u54 54),(R Z5153 u78 78),(R Z1969 u54 54),(R Z1969 u54 54)⟩,⟨Z2651,(R (R Z5583 u23 23) u87 87),Z2651,Z2651⟩⟩,⟨⟨Z272,Z3858,Z6886,Z272⟩,⟨Z1304,(R Z4858 u93 93),Z1304,Z1304⟩,⟨Z2097,(R Z5246 u79 79),Z2097,Z2097⟩,⟨(R Z2839 u87 87),(R Z5735 u93 93),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z459,(R (R (R Z4136 u23 23) u78 78) u87 87),Z7105,Z459⟩,⟨Z1439,(R (R Z4972 u23 23) u87 87),Z1439,Z1439⟩,⟨(R u107 Z2272 107),Z5374,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R Z3077 u64 64),(R Z5990 u92 92),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4388 u23 23) u87 87),(R Z7390 u16 16),(R Z746 u16 16)⟩,⟨Z1772,(R (R Z5072 u78 78) u79 79),Z1772,Z1772⟩,⟨(R Z2485 u128 128),Z5500,(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3436,(R (R (R Z6290 u16 16) u64 64) u128 128),Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3500,Z6380,(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4468,(R Z7428 u88 88),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1843,(R Z5099 u78 78),Z1843,Z1843⟩,⟨(R u113 Z2517 113),(R (R Z5526 u23 23) u87 87),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z175,Z3710,(R Z6736 u88 88),Z175⟩,⟨(R Z1093 u93 93),(R Z4764 u78 78),(R (R (R Z7687 u64 64) u88 88) u128 128),(R Z1093 u93 93)⟩,⟨Z2044,(R Z5187 u78 78),Z2044,Z2044⟩,⟨Z2680,Z5614,Z2680,Z2680⟩⟩,⟨⟨Z330,(R Z3980 u78 78),Z6943,Z330⟩,⟨(R (R Z1354 u92 92) u94 94),(R Z4912 u78 78),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨Z2203,(R Z5272 u79 79),Z2203,Z2203⟩,⟨(R u113 Z2934 113),Z5770,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4195 u79 79),Z7200,(R Z510 u78 78)⟩,⟨(R (R u30 Z1545 30) u62 62),Z4997,(R (R u30 Z1545 30) u62 62),(R (R u30 Z1545 30) u62 62)⟩,⟨(R u109 Z2314 109),(R (R Z5422 u23 23) u87 87),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u126 (R u118 Z3201 118) 126),(R Z6062 u92 92),(R u126 (R u118 Z3201 118) 126),(R u126 (R u118 Z3201 118) 126)⟩⟩⟩,⟨⟨⟨Z35,Z3557,(R Z6450 u88 88),Z35⟩,⟨Z936,Z4561,(R Z7489 u88 88),Z936⟩,⟨Z1877,(R Z5117 u78 78),Z1877,Z1877⟩,⟨(R u118 (R u113 Z2555 113) 118),(R (R Z5544 u23 23) u87 87),(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩⟩,⟨⟨Z194,Z3762,(R Z6794 u88 88),Z194⟩,⟨(R (R Z1142 u88 88) u94 94),Z4794,Z7798,(R (R Z1142 u88 88) u94 94)⟩,⟨Z2061,(R Z5213 u79 79),Z2061,Z2061⟩,⟨(R u118 Z2773 118),(R Z5660 u93 93),(R u118 Z2773 118),(R u118 Z2773 118)⟩⟩,⟨⟨Z369,(R Z4050 u78 78),(R Z6979 u88 88),Z369⟩,⟨Z1400,(R Z4930 u79 79),Z1400,Z1400⟩,⟨(R u107 Z2227 107),(R Z5303 u79 79),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u126 Z2985 126),Z5818,(R u126 Z2985 126),(R u126 Z2985 126)⟩⟩,⟨⟨Z565,(R Z4252 u79 79),(R (R Z7295 u16 16) u88 88),Z565⟩,⟨(R (R Z1623 u79 79) u87 87),Z5017,(R (R Z1623 u79 79) u87 87),(R (R Z1623 u79 79) u87 87)⟩,⟨(R u45 Z2334 45),Z5447,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3322,Z6144,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3613,(R (R Z6530 u64 64) u128 128),(R u65 Z67 65)⟩,⟨Z994,Z4596,(R Z7571 u88 88),Z994⟩,⟨(R u109 Z1925 109),(R Z5137 u78 78),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2613 113),(R (R Z5567 u23 23) u87 87),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z244,Z3826,(R Z6846 u92 92),Z244⟩,⟨Z1254,(R (R Z4820 u23 23) u87 87),Z1254,Z1254⟩,⟨Z2084,(R (R (R Z5230 u23 23) u79 79) u87 87),Z2084,Z2084⟩,⟨(R Z2813 u23 23),(R Z5709 u93 93),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R Z400 u88 88),Z4092,(R Z7041 u88 88),(R Z400 u88 88)⟩,⟨Z1424,Z4954,Z1424,Z1424⟩,⟨(R u43 Z2244 43),(R (R Z5337 u23 23) u87 87),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u107 Z3041 107),Z5956,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z613,Z4368,(R (R Z7341 u16 16) u88 88),Z613⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5058 u78 78) u79 79),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5480,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3382,(R Z6234 u16 16),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3656,(R (R Z6672 u64 64) u128 128),(R u65 Z126 65)⟩,⟨Z1018,Z4696,(R (R Z7632 u64 64) u128 128),Z1018⟩,⟨Z1982,(R Z5160 u78 78),Z1982,Z1982⟩,⟨Z2662,Z5593,Z2662,Z2662⟩⟩,⟨⟨Z285,Z3862,Z6895,Z285⟩,⟨(R u30 Z1308 30),Z4864,(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨Z2101,(R Z5253 u79 79),Z2101,Z2101⟩,⟨Z2850,(R Z5743 u93 93),Z2850,Z2850⟩⟩,⟨⟨Z475,(R Z4144 u78 78),(R Z7115 u88 88),Z475⟩,⟨(R u30 Z1471 30),(R (R Z4976 u23 23) u87 87),(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u107 Z2276 107),Z5378,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R (R Z3101 u92 92) u128 128),Z6012,(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨Z750,(R (R Z4401 u23 23) u87 87),Z7398,Z750⟩,⟨Z1781,(R (R Z5077 u78 78) u93 93),Z1781,Z1781⟩,⟨(R u49 Z2492 49),Z5507,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3452,(R Z6302 u88 88),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3517,(R (R Z6398 u64 64) u128 128),(R u65 Z22 65)⟩,⟨Z906,Z4476,(R Z7434 u92 92),Z906⟩,⟨Z1853,(R (R (R (R Z5104 u23 23) u78 78) u87 87) u93 93),Z1853,Z1853⟩,⟨(R u49 Z2524 49),(R (R Z5531 u23 23) u87 87),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z180,Z3719,(R (R Z6763 u64 64) u128 128),Z180⟩,⟨(R u30 Z1097 30),(R (R (R Z4770 u23 23) u79 79) u87 87),Z7718,(R u30 Z1097 30)⟩,⟨Z2049,(R Z5195 u79 79),Z2049,Z2049⟩,⟨(R u118 (R u113 Z2712 113) 118),Z5627,(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩⟩,⟨⟨(R (R Z350 u79 79) u87 87),Z3992,(R Z6961 u92 92),(R (R Z350 u79 79) u87 87)⟩,⟨(R (R Z1359 u92 92) u94 94),(R Z4916 u78 78),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u43 Z2210 43),(R Z5284 u79 79),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2949,Z5778,Z2949,Z2949⟩⟩,⟨⟨(R u43 Z519 43),(R Z4204 u79 79),(R Z7227 u88 88),(R u43 Z519 43)⟩,⟨Z1576,(R Z5003 u93 93),Z1576,Z1576⟩,⟨(R u109 Z2320 109),(R (R Z5426 u23 23) u87 87),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3234 u64 64),Z6084,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3575,(R Z6466 u88 88),(R u1 Z39 1)⟩,⟨Z971,Z4568,(R (R (R Z7511 u64 64) u88 88) u128 128),Z971⟩,⟨Z1885,(R Z5121 u78 78),Z1885,Z1885⟩,⟨Z2575,(R (R Z5548 u23 23) u87 87),Z2575,Z2575⟩⟩,⟨⟨(R u1 Z206 1),Z3767,Z6811,(R u1 Z206 1)⟩,⟨Z1216,(R Z4802 u93 93),Z7820,Z1216⟩,⟨Z2065,(R Z5217 u79 79),Z2065,Z2065⟩,⟨(R u126 (R u118 Z2777 118) 126),Z5666,(R u126 (R u118 Z2777 118) 126),(R u126 (R u118 Z2777 118) 126)⟩⟩,⟨⟨(R Z378 u16 16),Z4064,Z6990,(R Z378 u16 16)⟩,⟨(R Z1410 u92 92),(R Z4934 u79 79),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2232 107),(R Z5309 u79 79),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 Z2990 126),Z5838,(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨(R Z587 u16 16),Z4312,(R (R (R Z7306 u16 16) u64 64) u128 128),(R Z587 u16 16)⟩,⟨(R u30 Z1627 30),Z5031,(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u109 Z2357 109),Z5453,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3328,(R (R Z6166 u64 64) u128 128),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3618,(R Z6550 u92 92),(R u65 Z71 65)⟩,⟨Z998,Z4620,(R Z7576 u88 88),Z998⟩,⟨Z1943,(R (R Z5143 u78 78) u93 93),Z1943,Z1943⟩,⟨Z2626,(R (R Z5572 u23 23) u87 87),Z2626,Z2626⟩⟩,⟨⟨Z258,Z3830,Z6858,Z258⟩,⟨Z1275,(R (R Z4825 u23 23) u87 87),Z1275,Z1275⟩,⟨Z2088,(R Z5235 u79 79),Z2088,Z2088⟩,⟨Z2821,(R Z5713 u93 93),Z2821,Z2821⟩⟩,⟨⟨(R Z404 u88 88),Z4112,Z7068,(R Z404 u88 88)⟩,⟨Z1428,Z4963,Z1428,Z1428⟩,⟨(R u43 Z2248 43),Z5349,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3052,Z5970,Z3052,Z3052⟩⟩,⟨⟨(R Z617 u92 92),(R (R (R Z4377 u23 23) u87 87) u93 93),(R (R Z7357 u16 16) u92 92),(R Z617 u92 92)⟩,⟨Z1744,(R (R (R Z5062 u78 78) u79 79) u93 93),Z1744,Z1744⟩,⟨(R (R Z2458 u16 16) u64 64),Z5485,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3399,(R Z6266 u16 16),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z146,Z3671,(R (R Z6708 u64 64) u128 128),Z146⟩,⟨(R (R Z1036 u88 88) u92 92),(R Z4733 u78 78),(R (R Z7647 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1991,(R Z5167 u78 78),Z1991,Z1991⟩,⟨Z2666,(R Z5600 u93 93),Z2666,Z2666⟩⟩,⟨⟨(R Z295 u78 78),Z3868,(R Z6905 u88 88),(R Z295 u78 78)⟩,⟨(R u30 Z1313 30),Z4872,(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5259 u79 79) u93 93),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R (R Z2864 u54 54) u64 64),(R Z5751 u93 93),(R (R Z2864 u54 54) u64 64),(R (R Z2864 u54 54) u64 64)⟩⟩,⟨⟨Z483,(R Z4158 u78 78),(R Z7131 u92 92),Z483⟩,⟨(R u30 Z1521 30),Z4981,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u45 Z2298 45),Z5383,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3105,(R (R Z6028 u64 64) u128 128),Z3105,Z3105⟩⟩,⟨⟨Z823,(R (R Z4412 u23 23) u87 87),Z7406,Z823⟩,⟨(R u43 Z1792 43),(R Z5082 u78 78),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2505 49),(R (R Z5512 u23 23) u87 87),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3462,Z6330,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3545,Z6420,(R u65 Z26 65)⟩,⟨Z922,Z4496,(R Z7451 u92 92),Z922⟩,⟨Z1860,(R (R (R Z5108 u23 23) u78 78) u87 87),Z1860,Z1860⟩,⟨(R u49 Z2531 49),(R (R (R Z5535 u23 23) u87 87) u93 93),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z186,Z3735,(R (R (R Z6778 u16 16) u64 64) u128 128),Z186⟩,⟨(R u30 Z1106 30),(R Z4776 u79 79),(R Z7748 u92 92),(R u30 Z1106 30)⟩,⟨Z2053,(R Z5202 u79 79),Z2053,Z2053⟩,⟨(R u113 Z2719 113),Z5642,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z354,Z4004,Z6966,Z354⟩,⟨Z1381,(R Z4921 u79 79),Z1381,Z1381⟩,⟨(R u43 Z2216 43),(R Z5291 u79 79),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R Z2971 u62 62),Z5789,(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨(R u43 Z530 43),(R Z4216 u79 79),(R (R Z7247 u64 64) u128 128),(R u43 Z530 43)⟩,⟨Z1584,(R Z5007 u93 93),Z1584,Z1584⟩,⟨(R u109 Z2324 109),Z5431,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3258 u128 128),(R (R Z6098 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3585,(R Z6482 u88 88),(R u1 Z43 1)⟩,⟨(R Z985 u87 87),Z4574,(R (R (R Z7530 u64 64) u92 92) u128 128),(R Z985 u87 87)⟩,⟨Z1889,(R Z5126 u78 78),Z1889,Z1889⟩,⟨(R u49 Z2587 49),(R (R Z5556 u23 23) u87 87),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3774,(R (R Z6819 u88 88) u92 92),(R u65 Z225 65)⟩,⟨Z1220,Z4808,(R (R Z7836 u64 64) u128 128),Z1220⟩,⟨Z2069,(R (R (R Z5222 u23 23) u79 79) u87 87),Z2069,Z2069⟩,⟨Z2787,Z5671,Z2787,Z2787⟩⟩,⟨⟨Z383,Z4076,(R (R (R Z7000 u64 64) u92 92) u128 128),Z383⟩,⟨Z1416,Z4940,Z1416,Z1416⟩,⟨(R u107 Z2236 107),(R (R Z5328 u23 23) u87 87),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u43 Z3009 43),Z5843,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R Z591 u16 16),Z4336,(R (R (R Z7319 u16 16) u64 64) u128 128),(R Z591 u16 16)⟩,⟨(R (R (R (R Z1673 u88 88) u92 92) u94 94) u128 128),Z5043,(R (R (R (R Z1673 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1673 u88 88) u92 92) u94 94) u128 128)⟩,⟨(R u126 (R u109 Z2363 109) 126),(R Z5460 u93 93),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,⟨Z3352,Z6178,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3633,(R (R (R Z6566 u64 64) u92 92) u128 128),(R u1 Z91 1)⟩,⟨Z1002,Z4632,(R (R (R Z7596 u64 64) u92 92) u128 128),Z1002⟩,⟨(R Z1964 u54 54),(R Z5149 u78 78),(R Z1964 u54 54),(R Z1964 u54 54)⟩,⟨Z2645,(R (R Z5577 u23 23) u87 87),Z2645,Z2645⟩⟩,⟨⟨Z267,Z3845,(R (R Z6873 u64 64) u128 128),Z267⟩,⟨Z1283,(R Z4838 u93 93),Z1283,Z1283⟩,⟨Z2093,(R Z5239 u79 79),Z2093,Z2093⟩,⟨(R Z2835 u87 87),(R Z5721 u93 93),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z429,(R Z4130 u78 78),(R (R Z7081 u64 64) u128 128),Z429⟩,⟨Z1432,(R (R (R Z4968 u23 23) u87 87) u93 93),Z1432,Z1432⟩,⟨(R u43 Z2252 43),(R Z5363 u93 93),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3067,Z5980,Z3067,Z3067⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4381 u23 23) u87 87),(R Z7377 u16 16),(R u45 Z634 45)⟩,⟨Z1756,(R (R Z5067 u78 78) u79 79),Z1756,Z1756⟩,⟨Z2479,Z5491,Z2479,Z2479⟩,⟨Z3417,(R Z6274 u16 16),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z161,Z3680,Z6718,Z161⟩,⟨(R (R Z1041 u88 88) u92 92),(R Z4740 u93 93),(R Z7667 u88 88),(R (R Z1041 u88 88) u92 92)⟩,⟨Z2017,(R Z5172 u78 78),Z2017,Z2017⟩,⟨Z2671,(R Z5604 u93 93),Z2671,Z2671⟩⟩,⟨⟨(R Z299 u78 78),Z3880,(R (R Z6922 u16 16) u92 92),(R Z299 u78 78)⟩,⟨(R u30 Z1320 30),(R (R Z4904 u78 78) u79 79),(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨Z2155,(R (R Z5263 u79 79) u93 93),Z2155,Z2155⟩,⟨(R u118 Z2869 118),Z5760,(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨Z495,(R Z4172 u78 78),(R (R Z7157 u64 64) u128 128),Z495⟩,⟨(R u30 Z1527 30),Z4986,(R u30 Z1527 30),(R u30 Z1527 30)⟩,⟨(R u45 Z2306 45),Z5398,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u45 Z3125 45),(R Z6038 u16 16),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨(R (R Z827 u78 78) u79 79),Z4431,Z7415,(R (R Z827 u78 78) u79 79)⟩,⟨(R u107 Z1819 107),(R Z5087 u78 78),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2509 113),(R (R Z5516 u23 23) u87 87),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3467,(R Z6354 u88 88),Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3495,Z6374,(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4452,(R (R Z7422 u64 64) u128 128),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1837,(R Z5095 u78 78),Z1837,Z1837⟩,⟨(R u113 Z2514 113),(R (R Z5522 u23 23) u87 87),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z172,Z3688,(R Z6732 u16 16),Z172⟩,⟨Z1067,(R (R Z4757 u78 78) u93 93),(R Z7680 u88 88),Z1067⟩,⟨Z2032,(R Z5182 u78 78),Z2032,Z2032⟩,⟨Z2676,Z5610,Z2676,Z2676⟩⟩,⟨⟨Z315,Z3885,Z6939,Z315⟩,⟨Z1342,(R Z4909 u78 78),Z1342,Z1342⟩,⟨Z2178,(R Z5269 u79 79),Z2178,Z2178⟩,⟨(R u49 Z2902 49),Z5767,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4192 u79 79),(R Z7183 u16 16),(R Z506 u78 78)⟩,⟨(R u30 Z1540 30),Z4992,(R u30 Z1540 30),(R u30 Z1540 30)⟩,⟨(R u45 Z2311 45),(R (R Z5419 u23 23) u87 87),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u109 Z3143 109),(R Z6054 u88 88),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3551,Z6444,(R u65 Z31 65)⟩,⟨Z932,Z4554,(R (R Z7478 u64 64) u128 128),Z932⟩,⟨Z1867,(R (R (R Z5114 u23 23) u78 78) u87 87),Z1867,Z1867⟩,⟨(R u113 Z2552 113),(R (R (R Z5541 u23 23) u87 87) u93 93),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z191,Z3759,Z6788,Z191⟩,⟨(R u118 Z1128 118),Z4789,(R (R (R Z7767 u64 64) u92 92) u128 128),(R u118 Z1128 118)⟩,⟨Z2058,(R Z5209 u79 79),Z2058,Z2058⟩,⟨(R u126 (R u118 Z2768 118) 126),Z5651,(R u126 (R u118 Z2768 118) 126),(R u126 (R u118 Z2768 118) 126)⟩⟩,⟨⟨Z363,Z4020,(R Z6974 u88 88),Z363⟩,⟨Z1397,(R (R Z4926 u79 79) u93 93),Z1397,Z1397⟩,⟨(R u43 Z2224 43),(R Z5299 u79 79),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2982,Z5798,Z2982,Z2982⟩⟩,⟨⟨(R u107 Z554 107),(R Z4234 u79 79),(R (R Z7282 u64 64) u128 128),(R u107 Z554 107)⟩,⟨(R (R (R Z1619 u79 79) u87 87) u93 93),Z5013,(R (R (R Z1619 u79 79) u87 87) u93 93),(R (R (R Z1619 u79 79) u87 87) u93 93)⟩,⟨(R u45 Z2330 45),(R Z5443 u93 93),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3317,Z6112,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3601,Z6508,(R u65 Z64 65)⟩,⟨Z991,Z4587,(R Z7567 u88 88),Z991⟩,⟨(R u45 Z1905 45),(R Z5131 u78 78),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2604 113),(R (R Z5563 u23 23) u87 87),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3818,(R (R (R Z6828 u64 64) u88 88) u128 128),(R u65 Z233 65)⟩,⟨(R Z1225 u23 23),(R (R Z4814 u23 23) u87 87),(R Z1225 u23 23),(R Z1225 u23 23)⟩,⟨Z2081,(R (R (R Z5227 u23 23) u79 79) u87 87),Z2081,Z2081⟩,⟨Z2795,Z5704,Z2795,Z2795⟩⟩,⟨⟨Z392,Z4082,(R (R Z7030 u64 64) u128 128),Z392⟩,⟨Z1421,Z4949,Z1421,Z1421⟩,⟨(R u107 Z2241 107),(R (R Z5333 u23 23) u87 87),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u107 Z3033 107),Z5859,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z606,Z4352,(R (R (R Z7333 u16 16) u88 88) u92 92),Z606⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5050,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5476,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3373,Z6216,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3652,Z6648,(R u65 Z116 65)⟩,⟨Z1007,Z4680,Z7618,Z1007⟩,⟨Z1976,(R Z5154 u78 78),Z1976,Z1976⟩,⟨Z2659,(R (R Z5585 u23 23) u87 87),Z2659,Z2659⟩⟩,⟨⟨Z273,Z3859,Z6887,Z273⟩,⟨(R Z1305 u93 93),Z4860,(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨Z2098,(R (R Z5247 u79 79) u93 93),Z2098,Z2098⟩,⟨Z2840,(R Z5738 u93 93),Z2840,Z2840⟩⟩,⟨⟨Z466,(R Z4138 u78 78),(R (R Z7108 u88 88) u92 92),Z466⟩,⟨(R u30 Z1467 30),(R (R Z4973 u23 23) u87 87),(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u107 Z2273 107),Z5375,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z3078 u64 64),(R Z5992 u92 92),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4392 u23 23) u87 87),(R (R (R Z7391 u16 16) u64 64) u128 128),(R Z747 u16 16)⟩,⟨Z1778,(R (R (R Z5074 u23 23) u78 78) u87 87),Z1778,Z1778⟩,⟨(R Z2486 u128 128),Z5502,(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3437,(R (R (R Z6292 u16 16) u64 64) u128 128),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3501,Z6382,(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4470 u93 93),(R Z7429 u88 88),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1847,(R Z5101 u78 78),Z1847,Z1847⟩,⟨(R u113 Z2518 113),(R (R Z5527 u23 23) u87 87),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z176,Z3712,Z6745,Z176⟩,⟨(R (R Z1094 u87 87) u93 93),(R Z4765 u78 78),(R Z7692 u92 92),(R (R Z1094 u87 87) u93 93)⟩,⟨Z2046,(R Z5189 u78 78),Z2046,Z2046⟩,⟨(R u49 Z2692 49),Z5616,(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨Z333,(R Z3982 u79 79),(R (R Z6945 u64 64) u128 128),Z333⟩,⟨(R (R Z1355 u92 92) u94 94),(R Z4913 u78 78),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨Z2204,(R Z5276 u79 79),Z2204,Z2204⟩,⟨(R u113 Z2937 113),Z5773,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z511 u78 78),(R Z4196 u79 79),(R Z7215 u88 88),(R Z511 u78 78)⟩,⟨Z1572,Z4999,Z1572,Z1572⟩,⟨(R u109 Z2315 109),(R (R Z5423 u23 23) u87 87),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R u126 (R Z3207 u94 94) 126) u128 128),Z6072,(R (R u126 (R Z3207 u94 94) 126) u128 128),(R (R u126 (R Z3207 u94 94) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3559,(R (R Z6454 u88 88) u92 92),(R u1 Z36 1)⟩,⟨(R Z958 u23 23),Z4562,(R (R Z7502 u88 88) u92 92),(R Z958 u23 23)⟩,⟨Z1879,(R Z5118 u78 78),Z1879,Z1879⟩,⟨(R u113 Z2556 113),(R (R Z5545 u23 23) u87 87),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3763,(R Z6796 u92 92),(R u1 Z195 1)⟩,⟨Z1212,Z4795,(R (R Z7802 u64 64) u128 128),Z1212⟩,⟨Z2062,(R Z5214 u79 79),Z2062,Z2062⟩,⟨(R u126 (R u118 Z2774 118) 126),(R Z5662 u93 93),(R u126 (R u118 Z2774 118) 126),(R u126 (R u118 Z2774 118) 126)⟩⟩,⟨⟨Z372,(R Z4052 u78 78),(R Z6980 u88 88),Z372⟩,⟨Z1403,(R Z4931 u79 79),Z1403,Z1403⟩,⟨(R u107 Z2228 107),(R Z5304 u79 79),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2987,Z5819,Z2987,Z2987⟩⟩,⟨⟨Z573,Z4268,(R (R Z7297 u16 16) u92 92),Z573⟩,⟨(R (R (R Z1624 u79 79) u87 87) u93 93),Z5018,(R (R (R Z1624 u79 79) u87 87) u93 93),(R (R (R Z1624 u79 79) u87 87) u93 93)⟩,⟨(R u45 Z2336 45),Z5449,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3324,Z6148,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3614,(R (R Z6532 u64 64) u128 128),(R u65 Z68 65)⟩,⟨Z995,Z4600,(R Z7572 u88 88),Z995⟩,⟨(R u109 Z1930 109),(R (R Z5138 u78 78) u93 93),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2614 113),(R (R Z5568 u23 23) u87 87),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z247,Z3827,(R (R (R Z6847 u64 64) u92 92) u128 128),Z247⟩,⟨Z1255,(R (R Z4821 u23 23) u87 87),Z1255,Z1255⟩,⟨Z2085,(R (R (R Z5231 u23 23) u79 79) u87 87),Z2085,Z2085⟩,⟨Z2815,(R Z5710 u93 93),Z2815,Z2815⟩⟩,⟨⟨Z401,Z4100,(R (R Z7056 u16 16) u88 88),Z401⟩,⟨Z1425,(R Z4955 u93 93),Z1425,Z1425⟩,⟨(R u43 Z2245 43),(R (R Z5339 u23 23) u87 87),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u107 Z3042 107),Z5960,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z614 u92 92),(R (R Z4370 u23 23) u87 87),(R (R (R (R Z7342 u16 16) u64 64) u88 88) u128 128),(R Z614 u92 92)⟩,⟨Z1731,(R (R (R (R Z5059 u23 23) u78 78) u79 79) u87 87),Z1731,Z1731⟩,⟨Z2435,Z5481,Z2435,Z2435⟩,⟨Z3392,(R Z6244 u16 16),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3660,Z6680,(R u65 Z128 65)⟩,⟨Z1019,Z4700,(R (R Z7633 u88 88) u92 92),Z1019⟩,⟨(R u118 Z1985 118),(R Z5161 u78 78),(R u118 Z1985 118),(R u118 Z1985 118)⟩,⟨Z2663,Z5595,Z2663,Z2663⟩⟩,⟨⟨Z286,Z3863,Z6898,Z286⟩,⟨Z1310,Z4868,Z1310,Z1310⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5255 u79 79),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2859,(R Z5744 u93 93),Z2859,Z2859⟩⟩,⟨⟨Z477,(R Z4150 u78 78),(R Z7116 u88 88),Z477⟩,⟨(R u30 Z1475 30),(R (R Z4978 u23 23) u87 87),(R u30 Z1475 30),(R u30 Z1475 30)⟩,⟨(R u107 Z2277 107),Z5379,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R Z3102 u92 92),Z6020,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z820,(R (R Z4403 u23 23) u87 87),(R Z7399 u88 88),Z820⟩,⟨Z1782,(R Z5078 u78 78),Z1782,Z1782⟩,⟨(R u49 Z2495 49),(R (R Z5509 u23 23) u87 87),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3454,(R Z6304 u88 88),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3519,(R (R Z6400 u64 64) u128 128),(R u65 Z23 65)⟩,⟨Z907,Z4480,(R (R Z7443 u64 64) u128 128),Z907⟩,⟨Z1856,(R (R (R Z5105 u23 23) u78 78) u87 87),Z1856,Z1856⟩,⟨(R u49 Z2525 49),(R (R (R Z5532 u23 23) u87 87) u93 93),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z181,Z3722,(R (R Z6767 u16 16) u88 88),Z181⟩,⟨Z1098,(R Z4771 u79 79),(R (R Z7722 u64 64) u128 128),Z1098⟩,⟨Z2050,(R Z5196 u79 79),Z2050,Z2050⟩,⟨(R u118 (R u113 Z2713 113) 118),Z5631,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨(R (R Z351 u79 79) u87 87),(R (R Z3996 u23 23) u87 87),Z6963,(R (R Z351 u79 79) u87 87)⟩,⟨Z1360,(R Z4917 u78 78),Z1360,Z1360⟩,⟨(R u43 Z2212 43),(R Z5287 u79 79),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2960,Z5779,Z2960,Z2960⟩⟩,⟨⟨(R u43 Z521 43),(R Z4206 u79 79),(R (R Z7228 u88 88) u92 92),(R u43 Z521 43)⟩,⟨Z1578,(R Z5004 u93 93),Z1578,Z1578⟩,⟨(R u109 Z2321 109),(R (R Z5427 u23 23) u87 87),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3235 u64 64),Z6092,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3578,(R Z6470 u88 88),(R u1 Z40 1)⟩,⟨Z972,Z4570,(R Z7512 u92 92),Z972⟩,⟨Z1886,(R Z5122 u78 78),Z1886,Z1886⟩,⟨(R u49 Z2576 49),(R (R Z5550 u23 23) u87 87),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3769,Z6812,(R u1 Z211 1)⟩,⟨Z1217,Z4804,(R (R Z7822 u64 64) u128 128),Z1217⟩,⟨Z2066,(R Z5218 u79 79),Z2066,Z2066⟩,⟨(R u126 (R u118 Z2778 118) 126),Z5667,(R u126 (R u118 Z2778 118) 126),(R u126 (R u118 Z2778 118) 126)⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4068 u23 23) u87 87),(R Z6995 u92 92),(R Z379 u16 16)⟩,⟨(R Z1411 u92 92),(R Z4936 u79 79),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2233 107),(R Z5311 u79 79),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 Z2991 126),Z5839,(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨(R Z588 u16 16),Z4320,(R (R Z7308 u16 16) u88 88),(R Z588 u16 16)⟩,⟨(R u30 Z1636 30),Z5033,(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R Z5455 u93 93),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,⟨Z3337,(R (R Z6168 u64 64) u128 128),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z87,Z3619,(R Z6552 u92 92),Z87⟩,⟨Z999,Z4624,(R (R (R Z7577 u64 64) u88 88) u128 128),Z999⟩,⟨Z1950,(R (R Z5144 u78 78) u93 93),Z1950,Z1950⟩,⟨Z2628,(R (R Z5573 u23 23) u87 87),Z2628,Z2628⟩⟩,⟨⟨Z261,Z3831,Z6863,Z261⟩,⟨Z1276,Z4826,Z1276,Z1276⟩,⟨Z2089,(R (R Z5236 u79 79) u93 93),Z2089,Z2089⟩,⟨Z2827,(R Z5716 u93 93),Z2827,Z2827⟩⟩,⟨⟨(R Z405 u88 88),Z4120,Z7069,(R Z405 u88 88)⟩,⟨Z1429,Z4965,Z1429,Z1429⟩,⟨(R u43 Z2249 43),Z5353,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3054,Z5972,Z3054,Z3054⟩⟩,⟨⟨(R u45 Z622 45),(R (R (R Z4378 u23 23) u87 87) u93 93),(R (R Z7359 u16 16) u92 92),(R u45 Z622 45)⟩,⟨Z1748,(R (R Z5064 u78 78) u79 79),Z1748,Z1748⟩,⟨(R (R Z2459 u16 16) u64 64),Z5487,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3401,(R Z6270 u16 16),Z3401,Z3401⟩⟩⟩,⟨⟨⟨Z158,Z3672,Z6713,Z158⟩,⟨(R (R Z1037 u88 88) u92 92),Z4736,(R (R Z7650 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1996,(R Z5168 u78 78),Z1996,Z1996⟩,⟨Z2668,(R Z5601 u93 93),Z2668,Z2668⟩⟩,⟨⟨Z296,Z3869,Z6911,Z296⟩,⟨(R u30 Z1314 30),Z4876,(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5260 u79 79) u93 93),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2865 u64 64),Z5753,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z484,(R Z4160 u78 78),(R (R (R Z7136 u64 64) u92 92) u128 128),Z484⟩,⟨(R u30 Z1522 30),Z4982,(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u45 Z2299 45),Z5385,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u45 Z3117 45),Z6032,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R (R Z824 u78 78) u79 79),(R (R Z4420 u23 23) u87 87),(R (R Z7410 u64 64) u128 128),(R (R Z824 u78 78) u79 79)⟩,⟨(R u43 Z1793 43),(R Z5083 u78 78),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2506 113),(R (R Z5513 u23 23) u87 87),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3463,Z6332,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3546,Z6424,(R u65 Z27 65)⟩,⟨Z923,Z4512,(R (R (R Z7452 u64 64) u92 92) u128 128),Z923⟩,⟨Z1861,(R (R (R Z5109 u23 23) u78 78) u87 87),Z1861,Z1861⟩,⟨(R u49 Z2532 49),(R (R (R Z5536 u23 23) u87 87) u93 93),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z187,Z3739,Z6779,Z187⟩,⟨Z1107,(R Z4779 u79 79),(R (R (R Z7753 u64 64) u92 92) u128 128),Z1107⟩,⟨Z2054,(R Z5203 u79 79),Z2054,Z2054⟩,⟨(R u113 Z2720 113),Z5643,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z356,(R Z4006 u93 93),Z6969,Z356⟩,⟨Z1382,(R Z4922 u79 79),Z1382,Z1382⟩,⟨(R u43 Z2218 43),(R Z5292 u79 79),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u126 Z2973 126),Z5791,(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4220 u79 79),(R Z7255 u92 92),(R u43 Z531 43)⟩,⟨Z1585,(R Z5008 u93 93),Z1585,Z1585⟩,⟨(R u109 Z2325 109),(R Z5432 u93 93),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3260 u128 128),(R (R Z6100 u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3589,(R Z6486 u88 88),(R u1 Z44 1)⟩,⟨Z986,Z4575,Z7546,Z986⟩,⟨Z1890,(R (R Z5127 u78 78) u93 93),Z1890,Z1890⟩,⟨(R u49 Z2588 49),(R (R Z5558 u23 23) u87 87),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3794,(R Z6822 u88 88),(R u65 Z226 65)⟩,⟨Z1221,Z4809,Z7840,Z1221⟩,⟨Z2076,(R (R (R Z5223 u23 23) u79 79) u87 87),Z2076,Z2076⟩,⟨Z2789,Z5679,Z2789,Z2789⟩⟩,⟨⟨Z384,(R Z4077 u93 93),Z7016,Z384⟩,⟨Z1417,(R Z4941 u93 93),Z1417,Z1417⟩,⟨(R u107 Z2237 107),(R (R (R Z5329 u23 23) u87 87) u93 93),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u43 Z3011 43),Z5851,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z592,Z4340,(R (R Z7320 u16 16) u88 88),Z592⟩,⟨(R (R (R Z1676 u88 88) u92 92) u128 128),Z5044,(R (R (R Z1676 u88 88) u92 92) u128 128),(R (R (R Z1676 u88 88) u92 92) u128 128)⟩,⟨Z2382,(R Z5461 u93 93),Z2382,Z2382⟩,⟨Z3353,Z6184,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3635,(R (R (R Z6568 u64 64) u92 92) u128 128),(R u1 Z92 1)⟩,⟨Z1003,Z4645,(R (R Z7611 u64 64) u128 128),Z1003⟩,⟨Z1965,(R Z5150 u78 78),Z1965,Z1965⟩,⟨Z2646,(R (R Z5578 u23 23) u87 87),Z2646,Z2646⟩⟩,⟨⟨Z268,Z3847,(R (R Z6877 u64 64) u128 128),Z268⟩,⟨Z1284,Z4839,Z1284,Z1284⟩,⟨Z2094,(R Z5241 u79 79),Z2094,Z2094⟩,⟨(R Z2836 u87 87),(R Z5729 u93 93),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4132 u78 78),Z7087,(R u65 Z434 65)⟩,⟨Z1433,(R (R Z4969 u23 23) u87 87),Z1433,Z1433⟩,⟨(R u107 Z2269 107),(R Z5368 u93 93),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R Z3073 u64 64),(R Z5982 u88 88),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R (R Z665 u78 78) u79 79) u93 93),(R (R Z4382 u23 23) u87 87),(R (R (R Z7382 u16 16) u64 64) u128 128),(R (R (R Z665 u78 78) u79 79) u93 93)⟩,⟨Z1768,(R (R Z5068 u78 78) u79 79),Z1768,Z1768⟩,⟨(R Z2482 u128 128),Z5493,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3432,(R Z6276 u16 16),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z164,Z3682,(R Z6719 u88 88),Z164⟩,⟨Z1042,(R (R Z4751 u78 78) u79 79),(R Z7668 u88 88),Z1042⟩,⟨Z2018,(R Z5173 u78 78),Z2018,Z2018⟩,⟨Z2672,(R Z5605 u93 93),Z2672,Z2672⟩⟩,⟨⟨Z300,Z3881,(R (R (R Z6931 u16 16) u64 64) u128 128),Z300⟩,⟨(R u30 Z1324 30),(R Z4905 u78 78),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2173,(R (R Z5264 u79 79) u93 93),Z2173,Z2173⟩,⟨Z2872,Z5761,Z2872,Z2872⟩⟩,⟨⟨Z499,(R Z4176 u78 78),(R (R Z7162 u64 64) u128 128),Z499⟩,⟨(R u30 Z1530 30),Z4987,(R u30 Z1530 30),(R u30 Z1530 30)⟩,⟨(R u45 Z2307 45),Z5408,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R Z3127 u62 62),(R Z6040 u16 16),(R Z3127 u62 62),(R Z3127 u62 62)⟩⟩,⟨⟨(R Z829 u78 78),Z4432,Z7416,(R Z829 u78 78)⟩,⟨(R u107 Z1827 107),(R (R (R Z5088 u23 23) u78 78) u87 87),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2510 113),(R (R Z5517 u23 23) u87 87),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3488,(R Z6356 u88 88),Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3496,Z6376,(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4465,(R (R Z7424 u88 88) u92 92),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1838,(R Z5096 u78 78),Z1838,Z1838⟩,⟨(R u113 Z2515 113),(R (R Z5523 u23 23) u87 87),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z173,Z3707,Z6733,Z173⟩,⟨(R (R Z1090 u87 87) u93 93),(R Z4760 u78 78),(R (R (R Z7681 u64 64) u88 88) u128 128),(R (R Z1090 u87 87) u93 93)⟩,⟨Z2038,(R Z5184 u78 78),Z2038,Z2038⟩,⟨Z2677,Z5612,Z2677,Z2677⟩⟩,⟨⟨Z318,Z3886,Z6940,Z318⟩,⟨Z1343,(R (R Z4910 u78 78) u93 93),Z1343,Z1343⟩,⟨Z2201,(R Z5270 u79 79),Z2201,Z2201⟩,⟨(R u49 Z2911 49),Z5768,(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4193 u79 79),(R (R (R Z7187 u16 16) u64 64) u128 128),(R Z507 u78 78)⟩,⟨(R (R u30 Z1541 30) u62 62),Z4994,(R (R u30 Z1541 30) u62 62),(R (R u30 Z1541 30) u62 62)⟩,⟨(R u45 Z2312 45),(R (R (R Z5420 u23 23) u87 87) u93 93),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 Z3145 109),(R Z6056 u88 88),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3553,(R (R Z6446 u64 64) u128 128),(R u65 Z32 65)⟩,⟨Z933,Z4556,(R (R Z7482 u64 64) u128 128),Z933⟩,⟨Z1875,(R Z5115 u78 78),Z1875,Z1875⟩,⟨(R u118 (R u113 Z2553 113) 118),(R (R Z5542 u23 23) u87 87),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩⟩,⟨⟨Z192,Z3760,Z6790,Z192⟩,⟨(R u118 Z1131 118),Z4791,(R (R (R Z7768 u64 64) u92 92) u128 128),(R u118 Z1131 118)⟩,⟨Z2059,(R Z5210 u79 79),Z2059,Z2059⟩,⟨(R u126 (R u118 Z2769 118) 126),(R Z5653 u93 93),(R u126 (R u118 Z2769 118) 126),(R u126 (R u118 Z2769 118) 126)⟩⟩,⟨⟨Z365,Z4032,(R Z6975 u88 88),Z365⟩,⟨Z1398,(R Z4928 u79 79),Z1398,Z1398⟩,⟨(R u43 Z2225 43),(R Z5300 u79 79),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u126 Z2983 126),Z5803,(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4236 u79 79),(R (R Z7286 u64 64) u128 128),(R u107 Z558 107)⟩,⟨(R (R Z1621 u79 79) u93 93),Z5014,(R (R Z1621 u79 79) u93 93),(R (R Z1621 u79 79) u93 93)⟩,⟨(R u45 Z2331 45),Z5445,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3319,(R Z6124 u88 88),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3602,Z6522,(R u65 Z65 65)⟩,⟨Z992,Z4588,(R (R Z7568 u88 88) u92 92),Z992⟩,⟨Z1913,(R Z5132 u78 78),Z1913,Z1913⟩,⟨(R u113 Z2605 113),(R (R Z5565 u23 23) u87 87),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3822,(R Z6842 u92 92),(R u65 Z237 65)⟩,⟨(R Z1226 u23 23),(R (R (R Z4815 u23 23) u87 87) u93 93),(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨Z2082,(R (R (R Z5228 u23 23) u79 79) u87 87),Z2082,Z2082⟩,⟨(R Z2809 u23 23),Z5706,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨Z394,Z4084,(R (R Z7036 u64 64) u128 128),Z394⟩,⟨Z1422,(R (R Z4952 u23 23) u87 87),Z1422,Z1422⟩,⟨Z2242,(R (R Z5335 u23 23) u87 87),Z2242,Z2242⟩,⟨(R u107 Z3035 107),Z5867,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z609,Z4365,(R (R Z7335 u16 16) u88 88),Z609⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5055,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5477,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3375,(R (R Z6230 u64 64) u128 128),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3653,(R (R Z6652 u64 64) u128 128),(R u65 Z117 65)⟩,⟨Z1008,Z4690,(R (R Z7622 u64 64) u128 128),Z1008⟩,⟨(R u118 Z1979 118),(R Z5156 u78 78),(R u118 Z1979 118),(R u118 Z1979 118)⟩,⟨Z2660,(R Z5587 u93 93),Z2660,Z2660⟩⟩,⟨⟨Z276,Z3860,(R Z6889 u88 88),Z276⟩,⟨(R Z1306 u93 93),Z4861,(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z2099,(R Z5248 u79 79),Z2099,Z2099⟩,⟨Z2846,(R Z5740 u93 93),Z2846,Z2846⟩⟩,⟨⟨Z471,(R Z4140 u78 78),(R Z7111 u88 88),Z471⟩,⟨(R u30 Z1468 30),(R (R Z4974 u23 23) u87 87),(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u107 Z2274 107),Z5376,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R Z3099 u128 128),Z6008,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4396 u23 23) u87 87),(R (R (R Z7396 u16 16) u64 64) u128 128),(R Z748 u16 16)⟩,⟨Z1779,(R Z5075 u78 78),Z1779,Z1779⟩,⟨(R u49 Z2490 49),Z5503,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3439,Z6296,Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3505,Z6384,(R u65 Z20 65)⟩,⟨Z904,(R Z4472 u93 93),(R Z7431 u88 88),Z904⟩,⟨Z1849,(R (R (R Z5102 u23 23) u78 78) u87 87),Z1849,Z1849⟩,⟨(R u113 Z2521 113),(R (R Z5528 u23 23) u87 87),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z178,Z3715,(R (R Z6747 u64 64) u128 128),Z178⟩,⟨Z1095,(R Z4767 u78 78),(R (R (R Z7696 u64 64) u92 92) u128 128),Z1095⟩,⟨Z2047,(R Z5191 u78 78),Z2047,Z2047⟩,⟨(R u49 Z2694 49),Z5620,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R (R Z347 u79 79) u87 87),(R Z3984 u79 79),(R Z6959 u88 88),(R (R Z347 u79 79) u87 87)⟩,⟨(R (R Z1356 u92 92) u94 94),(R Z4914 u78 78),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨Z2205,(R Z5279 u79 79),Z2205,Z2205⟩,⟨Z2942,Z5774,Z2942,Z2942⟩⟩,⟨⟨Z512,(R (R (R Z4200 u23 23) u79 79) u87 87),Z7221,Z512⟩,⟨Z1573,Z5001,Z1573,Z1573⟩,⟨(R u109 Z2316 109),(R (R Z5424 u23 23) u87 87),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3211,Z6076,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3560,(R (R Z6456 u88 88) u92 92),(R u1 Z37 1)⟩,⟨(R Z959 u23 23),Z4563,(R Z7506 u88 88),(R Z959 u23 23)⟩,⟨Z1882,(R Z5119 u78 78),Z1882,Z1882⟩,⟨(R u113 Z2557 113),(R (R Z5546 u23 23) u87 87),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3764,Z6801,(R u1 Z200 1)⟩,⟨Z1213,(R (R Z4799 u23 23) u87 87),Z7803,Z1213⟩,⟨Z2063,(R Z5215 u79 79),Z2063,Z2063⟩,⟨(R u126 (R u118 Z2775 118) 126),Z5664,(R u126 (R u118 Z2775 118) 126),(R u126 (R u118 Z2775 118) 126)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4056 u79 79),(R (R (R Z6981 u64 64) u88 88) u128 128),(R Z375 u16 16)⟩,⟨Z1404,(R Z4932 u79 79),Z1404,Z1404⟩,⟨(R u107 Z2229 107),(R Z5306 u79 79),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2988,Z5825,Z2988,Z2988⟩⟩,⟨⟨Z579,Z4276,(R Z7302 u16 16),Z579⟩,⟨Z1625,Z5020,Z1625,Z1625⟩,⟨(R u45 Z2338 45),Z5450,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3325,Z6152,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3616,(R Z6542 u92 92),(R u65 Z69 65)⟩,⟨Z996,Z4604,(R Z7573 u88 88),Z996⟩,⟨(R u109 Z1931 109),(R (R Z5139 u78 78) u93 93),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2616 113),(R (R Z5569 u23 23) u87 87),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z249,Z3828,Z6856,Z249⟩,⟨Z1266,(R (R Z4822 u23 23) u87 87),Z1266,Z1266⟩,⟨Z2086,(R (R (R Z5232 u23 23) u79 79) u87 87),Z2086,Z2086⟩,⟨Z2818,(R Z5711 u93 93),Z2818,Z2818⟩⟩,⟨⟨(R Z402 u88 88),Z4104,(R Z7060 u16 16),(R Z402 u88 88)⟩,⟨Z1426,Z4960,Z1426,Z1426⟩,⟨(R u43 Z2246 43),Z5342,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u107 Z3044 107),Z5964,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R Z615 u92 92),(R (R Z4372 u23 23) u87 87),(R (R (R Z7352 u16 16) u64 64) u128 128),(R Z615 u92 92)⟩,⟨Z1742,(R (R Z5060 u78 78) u79 79),Z1742,Z1742⟩,⟨(R Z2456 u64 64),Z5483,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3394,(R (R Z6246 u16 16) u88 88),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3661,Z6684,(R u65 Z130 65)⟩,⟨Z1025,Z4708,(R Z7638 u88 88),Z1025⟩,⟨(R u118 Z1988 118),(R Z5164 u78 78),(R u118 Z1988 118),(R u118 Z1988 118)⟩,⟨Z2664,Z5597,Z2664,Z2664⟩⟩,⟨⟨Z289,Z3864,(R (R Z6900 u64 64) u128 128),Z289⟩,⟨Z1311,Z4869,Z1311,Z1311⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z5257 u79 79),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R (R Z2861 u54 54) u64 64),(R Z5746 u93 93),(R (R Z2861 u54 54) u64 64),(R (R Z2861 u54 54) u64 64)⟩⟩,⟨⟨Z478,(R Z4152 u78 78),(R (R (R Z7117 u64 64) u88 88) u128 128),Z478⟩,⟨Z1492,Z4979,Z1492,Z1492⟩,⟨(R u107 Z2278 107),Z5381,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R (R Z3103 u92 92) u128 128),Z6024,(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨Z821,(R (R Z4404 u23 23) u87 87),(R Z7401 u92 92),Z821⟩,⟨Z1784,(R Z5079 u78 78),Z1784,Z1784⟩,⟨(R u49 Z2499 49),(R (R (R Z5510 u23 23) u87 87) u93 93),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3458,(R Z6310 u92 92),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3521,(R Z6404 u88 88),(R u65 Z24 65)⟩,⟨Z920,Z4484,(R Z7447 u92 92),Z920⟩,⟨Z1858,(R (R (R Z5106 u23 23) u78 78) u87 87),Z1858,Z1858⟩,⟨(R u49 Z2526 49),(R (R (R Z5533 u23 23) u87 87) u93 93),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z184,Z3724,(R (R Z6769 u16 16) u92 92),Z184⟩,⟨(R u30 Z1100 30),(R Z4772 u79 79),(R (R Z7732 u64 64) u128 128),(R u30 Z1100 30)⟩,⟨Z2051,(R (R Z5197 u79 79) u93 93),Z2051,Z2051⟩,⟨(R u118 (R u113 Z2714 113) 118),Z5639,(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩⟩,⟨⟨(R (R Z352 u79 79) u87 87),Z3998,Z6964,(R (R Z352 u79 79) u87 87)⟩,⟨Z1361,(R Z4918 u78 78),Z1361,Z1361⟩,⟨(R u43 Z2213 43),(R Z5288 u79 79),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2962,Z5782,Z2962,Z2962⟩⟩,⟨⟨(R u43 Z522 43),(R Z4208 u79 79),(R Z7232 u88 88),(R u43 Z522 43)⟩,⟨Z1579,(R Z5005 u93 93),Z1579,Z1579⟩,⟨(R u109 Z2322 109),(R (R Z5428 u23 23) u87 87),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3236 u64 64),Z6094,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3579,(R Z6474 u88 88),(R u1 Z41 1)⟩,⟨(R Z983 u87 87),Z4572,(R Z7525 u92 92),(R Z983 u87 87)⟩,⟨Z1887,(R Z5123 u78 78),Z1887,Z1887⟩,⟨(R u49 Z2578 49),(R (R Z5553 u23 23) u87 87),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3771,Z6813,(R u1 Z213 1)⟩,⟨Z1218,Z4806,(R (R Z7826 u64 64) u128 128),Z1218⟩,⟨Z2067,(R Z5219 u79 79),Z2067,Z2067⟩,⟨(R u126 (R u118 Z2780 118) 126),Z5668,(R u126 (R u118 Z2780 118) 126),(R u126 (R u118 Z2780 118) 126)⟩⟩,⟨⟨Z380,Z4070,(R Z6996 u92 92),Z380⟩,⟨Z1414,(R (R Z4938 u23 23) u87 87),Z1414,Z1414⟩,⟨(R u107 Z2234 107),(R (R Z5313 u23 23) u87 87),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2999,Z5840,Z2999,Z2999⟩⟩,⟨⟨Z589,(R Z4326 u93 93),(R (R Z7310 u16 16) u92 92),Z589⟩,⟨(R (R Z1650 u16 16) u64 64),Z5039,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 Z2360 109),(R Z5456 u93 93),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3339,(R Z6170 u16 16),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z88,Z3620,(R Z6558 u92 92),Z88⟩,⟨Z1000,Z4626,(R (R Z7587 u64 64) u128 128),Z1000⟩,⟨Z1956,(R (R Z5145 u78 78) u93 93),Z1956,Z1956⟩,⟨Z2633,(R (R Z5574 u23 23) u87 87),Z2633,Z2633⟩⟩,⟨⟨Z262,Z3842,(R (R Z6868 u64 64) u128 128),Z262⟩,⟨Z1278,(R Z4827 u93 93),Z1278,Z1278⟩,⟨Z2090,(R Z5237 u79 79),Z2090,Z2090⟩,⟨Z2830,(R Z5718 u93 93),Z2830,Z2830⟩⟩,⟨⟨Z406,(R (R Z4122 u78 78) u79 79),Z7075,Z406⟩,⟨Z1430,(R (R Z4966 u23 23) u87 87),Z1430,Z1430⟩,⟨(R u43 Z2250 43),Z5358,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3056,Z5974,Z3056,Z3056⟩⟩,⟨⟨(R u45 Z628 45),(R (R (R Z4379 u23 23) u87 87) u93 93),(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),(R u45 Z628 45)⟩,⟨Z1754,(R (R Z5065 u78 78) u79 79),Z1754,Z1754⟩,⟨(R (R Z2460 u16 16) u64 64),Z5488,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3403,(R Z6272 u16 16),Z3403,Z3403⟩⟩⟩,⟨⟨⟨Z159,Z3674,(R Z6715 u16 16),Z159⟩,⟨(R Z1038 u88 88),(R (R Z4737 u23 23) u87 87),(R (R (R (R Z7651 u64 64) u88 88) u92 92) u128 128),(R Z1038 u88 88)⟩,⟨Z2006,(R Z5169 u78 78),Z2006,Z2006⟩,⟨Z2669,(R Z5602 u93 93),Z2669,Z2669⟩⟩,⟨⟨(R Z297 u78 78),Z3870,(R (R Z6916 u64 64) u128 128),(R Z297 u78 78)⟩,⟨(R u30 Z1318 30),Z4879,(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5261 u79 79) u93 93),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R (R Z2866 u54 54) u64 64),Z5756,(R (R Z2866 u54 54) u64 64),(R (R Z2866 u54 54) u64 64)⟩⟩,⟨⟨Z488,(R Z4166 u78 78),Z7152,Z488⟩,⟨(R u30 Z1524 30),Z4983,(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨(R u45 Z2300 45),Z5392,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u45 Z3119 45),Z6034,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R (R Z825 u78 78) u79 79),(R Z4426 u93 93),(R Z7411 u88 88),(R (R Z825 u78 78) u79 79)⟩,⟨(R u107 Z1815 107),(R Z5084 u78 78),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2507 113),(R (R Z5514 u23 23) u87 87),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3464,(R (R Z6346 u64 64) u128 128),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3547,Z6428,(R u65 Z28 65)⟩,⟨Z924,(R Z4530 u93 93),Z7468,Z924⟩,⟨Z1862,(R (R (R Z5110 u23 23) u78 78) u87 87),Z1862,Z1862⟩,⟨(R u118 (R u113 Z2549 113) 118),(R (R (R Z5537 u23 23) u87 87) u93 93),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩⟩,⟨⟨Z188,Z3741,Z6780,Z188⟩,⟨(R u30 Z1109 30),(R Z4780 u79 79),(R Z7754 u92 92),(R u30 Z1109 30)⟩,⟨Z2055,(R Z5205 u79 79),Z2055,Z2055⟩,⟨(R u113 Z2726 113),Z5644,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z357,(R Z4008 u93 93),(R (R Z6970 u64 64) u128 128),Z357⟩,⟨Z1383,(R (R (R Z4923 u23 23) u79 79) u87 87),Z1383,Z1383⟩,⟨(R u43 Z2221 43),(R Z5293 u79 79),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2975,Z5792,Z2975,Z2975⟩⟩,⟨⟨(R u107 Z542 107),(R Z4224 u79 79),(R (R (R Z7256 u64 64) u92 92) u128 128),(R u107 Z542 107)⟩,⟨Z1588,(R Z5009 u93 93),Z1588,Z1588⟩,⟨(R u109 Z2327 109),Z5434,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3261 u128 128),Z6102,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3591,(R (R (R Z6490 u64 64) u88 88) u128 128),(R u1 Z45 1)⟩,⟨(R Z988 u87 87),Z4576,(R (R Z7556 u64 64) u128 128),(R Z988 u87 87)⟩,⟨(R u45 Z1892 45),(R Z5128 u78 78),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2591 49),(R (R Z5559 u23 23) u87 87),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3795,(R Z6823 u88 88),(R u65 Z227 65)⟩,⟨(R Z1222 u23 23),Z4810,(R (R Z7841 u64 64) u128 128),(R Z1222 u23 23)⟩,⟨Z2077,(R (R (R (R Z5224 u23 23) u79 79) u87 87) u93 93),Z2077,Z2077⟩,⟨Z2790,Z5695,Z2790,Z2790⟩⟩,⟨⟨Z386,(R Z4078 u93 93),(R (R Z7021 u64 64) u128 128),Z386⟩,⟨Z1418,Z4942,Z1418,Z1418⟩,⟨(R u107 Z2238 107),(R (R Z5330 u23 23) u87 87),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u43 Z3018 43),Z5853,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z596,Z4346,(R (R Z7322 u16 16) u92 92),Z596⟩,⟨(R (R (R (R Z1677 u88 88) u92 92) u94 94) u128 128),Z5046,(R (R (R (R Z1677 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1677 u88 88) u92 92) u94 94) u128 128)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z5463 u93 93),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3357,(R Z6186 u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3637,Z6608,(R u1 Z100 1)⟩,⟨Z1004,Z4648,Z7612,Z1004⟩,⟨(R Z1966 u54 54),(R Z5151 u78 78),(R Z1966 u54 54),(R Z1966 u54 54)⟩,⟨Z2647,(R (R Z5580 u23 23) u87 87),Z2647,Z2647⟩⟩,⟨⟨Z270,Z3849,(R (R Z6883 u64 64) u128 128),Z270⟩,⟨Z1290,Z4848,Z1290,Z1290⟩,⟨Z2095,(R Z5242 u79 79),Z2095,Z2095⟩,⟨(R Z2837 u87 87),(R Z5733 u93 93),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4134 u23 23) u78 78) u87 87),(R Z7095 u88 88),(R u65 Z437 65)⟩,⟨Z1434,(R (R Z4970 u23 23) u87 87),Z1434,Z1434⟩,⟨(R u107 Z2270 107),(R Z5372 u93 93),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z3074 u64 64),(R Z5984 u88 88),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u30 Z688 30),(R (R Z4383 u23 23) u87 87),(R Z7383 u16 16),(R u30 Z688 30)⟩,⟨Z1769,(R (R Z5069 u78 78) u79 79),Z1769,Z1769⟩,⟨Z2483,Z5494,Z2483,Z2483⟩,⟨Z3433,(R Z6284 u16 16),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z165,Z3683,(R Z6721 u92 92),Z165⟩,⟨(R Z1063 u23 23),(R Z4753 u78 78),(R (R (R Z7672 u64 64) u88 88) u128 128),(R Z1063 u23 23)⟩,⟨Z2020,(R Z5175 u78 78),Z2020,Z2020⟩,⟨Z2673,(R Z5607 u93 93),Z2673,Z2673⟩⟩,⟨⟨Z302,Z3882,Z6932,Z302⟩,⟨(R u30 Z1325 30),(R Z4906 u78 78),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2175,(R (R Z5265 u79 79) u93 93),Z2175,Z2175⟩,⟨(R u118 Z2878 118),Z5762,(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨Z500,(R Z4180 u78 78),Z7164,Z500⟩,⟨(R u30 Z1531 30),Z4988,(R u30 Z1531 30),(R u30 Z1531 30)⟩,⟨(R u45 Z2308 45),Z5409,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u126 (R u109 Z3134 109) 126),Z6044,(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4440,Z7417,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u107 Z1828 107),(R Z5089 u78 78),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2511 113),(R (R Z5518 u23 23) u87 87),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3489,Z6358,Z3489,Z3489⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31457 ok31457)
